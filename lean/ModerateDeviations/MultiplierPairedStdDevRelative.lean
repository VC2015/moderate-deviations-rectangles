import ModerateDeviations.SignedContrastUnequalMarginals
import ModerateDeviations.SignedContrastRelative
import RectangleCLTArxivV1.GaussianMaximumCap

/-! Conditional rectangle calibration for the four actual multiplier laws
from signed-contrast accuracy and paired marginal standard-deviation bounds. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators Matrix

noncomputable section

/-- The common loss for the raw and standardized copied Gaussian laws. -/
def multiplierPairedStdDevComparisonConstant (L : ℝ) : ℝ :=
  2 * (2 + max L 1) * signedContrastPairComparisonConstant + 4 * gaussianRectangleMultiplicativeConstant

/-- Logarithmic cost of the original dimension and the replication count. -/
def multiplierPairedStdDevLog (d : ℕ) (α : ℝ) : ℝ := dimensionLog d + Real.log (1 / α)

private theorem signedPairVariance_gram_nonneg_for_multiplier {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    0 ≤ signedPairVariance (A * A.transpose) s j k := by
  rcases hs with rfl | rfl
  · have h := signedRepresentative_rowNorm_sq A false j k
    simp only [Bool.false_eq_true, if_false] at h
    rw [← h]
    exact sq_nonneg _
  · have h := signedRepresentative_rowNorm_sq A true j k
    simp only [if_true] at h
    rw [← h]
    exact sq_nonneg _

private theorem gaussianBlockFactor_unit_of_unit {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (i : Fin (k * d)) :
    (gaussianBlockFactor k A * (gaussianBlockFactor k A).transpose) i i = 1 := by
  obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
  rw [gaussianBlockFactor_gram_apply]
  simpa only [blockDiagonal, if_pos rfl] using hA j

/-- Within-copy pairs retain their standard-deviation bound. Across copies
the signed reference variance is two and the marginal error suffices. -/
theorem gaussianBlockFactor_stdDevGap {d k : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    {δ L : ℝ} (hA : ∀ j, (A * A.transpose) j j = 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2)
    (hB : ∀ j, |(B * B.transpose) j j - 1| ≤ δ)
    (hGap : ∀ j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (gaussianFactorMarginalStdDev B j - gaussianFactorMarginalStdDev B l)^2 ≤
        L * δ * signedPairVariance (A * A.transpose) s j l) :
    ∀ i j, i ≠ j → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (gaussianFactorMarginalStdDev (gaussianBlockFactor k B) i -
        gaussianFactorMarginalStdDev (gaussianBlockFactor k B) j)^2 ≤
        max L 1 * δ * signedPairVariance (gaussianBlockFactor k A * (gaussianBlockFactor k A).transpose) s i j := by
  intro i j hij s hs
  obtain ⟨⟨r,i⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
  obtain ⟨⟨q,j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective j
  rcases eq_or_ne r q with rfl | hRQ
  · have hIJ : i ≠ j := by
      intro hEq
      apply hij
      rw [hEq]
    simp only [gaussianFactorMarginalStdDev, signedPairVariance, gaussianBlockFactor_gram_apply,
      blockDiagonal, if_pos rfl]
    have hDiff := (hGap i j hIJ s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left L 1) hδ) (signedPairVariance_gram_nonneg_for_multiplier A i j hs))
    exact hDiff
  · simp only [gaussianFactorMarginalStdDev, signedPairVariance, gaussianBlockFactor_gram_apply,
      blockDiagonal, if_pos rfl, if_true, if_neg hRQ, if_neg hRQ.symm, hA, add_zero, mul_zero]
    have hLarge : 1 ≤ max L 1 := le_max_right _ _
    exact (gaussianFactorMarginalStdDev_gap_sq_le B hδ₁ hB i j).trans (by
      nlinarith only [mul_nonneg hδ (show 0 ≤ max L 1 - 1 by linarith),
        mul_nonneg hδ (show 0 ≤ 1 - δ by linarith)])

private theorem multiplierLaw_standardized_eq_gaussianLaw_normalize {n d : ℕ} (hn : 0 < n)
    (centered : Bool) (sample : Fin n → Vector d) (D : Matrix (Fin d) (Fin d) ℝ)
    (hD : D * D.transpose = multiplierCoefficients centered false sample *
      (multiplierCoefficients centered false sample).transpose) :
    multiplierLaw centered true sample = gaussianLaw (gaussianFactorMarginalNormalize D) := by
  let σ := gaussianFactorMarginalStdDev D
  let F := multiplierCoefficients centered false sample
  have hNorm (j : Fin d) : ‖clusterGaussianRow F j‖ = σ j := by
    dsimp only [σ, gaussianFactorMarginalStdDev]
    rw [hD, ← factorRows_norm_sq F j, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hRaw := multiplierLaw_eq_gaussianLaw_of_gram centered false sample D hD
  rw [gaussianFactorMarginalNormalize, ← gaussianLaw_map_diagonalScale, ← hRaw]
  unfold multiplierLaw
  rw [Measure.map_map (measurable_diagonalScale _) (measurable_multiplierDraw_fixed _ _ _)]
  congr 1
  funext e j
  rw [multiplierDraw_standardized_eq_div_clusterRowNorm hn centered sample e j, hNorm]
  exact div_eq_inv_mul _ _

private theorem gaussianFactorMarginalNormalize_unit_for_multiplier {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, 0 < (A * A.transpose) j j) (j : Fin d) :
    (gaussianFactorMarginalNormalize A * (gaussianFactorMarginalNormalize A).transpose) j j = 1 := by
  have hσ : 0 < gaussianFactorMarginalStdDev A j := Real.sqrt_pos.mpr (hA j)
  have hSq : gaussianFactorMarginalStdDev A j^2 = (A * A.transpose) j j := Real.sq_sqrt (hA j).le
  rw [gaussianFactorMarginalNormalize, scaledFactor_gram, ← hSq]
  field_simp [hσ.ne']
  ring

private theorem gaussianMaximumMean_sq_le_four_dimensionLog {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A * A.transpose) j j = 1) :
    (gaussianMaximumMean A)^2 ≤ 4 * dimensionLog d := by
  have hWidth : gaussianMaximumMean A ≤ 2 * Real.sqrt (dimensionLog d) := by
    simpa only [one_mul] using gaussianMaximumMean_le_of_diagonal_le hd A zero_le_one
      (fun j => (hA j).le)
  have hLog : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one hd)
  have h := pow_le_pow_left₀ (gaussianMaximumMean_nonneg _) hWidth 2
  simpa only [mul_pow, Real.sq_sqrt hLog, show (2 : ℝ)^2 = 4 by norm_num] using h

/-- Additive comparison of the actual replicated Gaussian laws, pointwise
for both choices of centering and both choices of standardization. -/
theorem multiplier_copies_rectangleDistance_of_pairedStdDev {n d k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (sample : Fin n → Vector d)
    (centered standardized : Bool) {δ L : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2) (hL : 0 ≤ L)
    (hContrast : SignedContrastError (covariance (multiplierLaw centered false sample) id)
      (A * A.transpose) δ)
    (hGap : ∀ j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (Real.sqrt (covariance (multiplierLaw centered false sample) id j j) -
        Real.sqrt (covariance (multiplierLaw centered false sample) id l l))^2 ≤
      L * δ * signedPairVariance (A * A.transpose) s j l) :
    ∃ D : Matrix (Fin d) (Fin d) ℝ, multiplierLaw centered standardized sample = gaussianLaw D ∧
      rectangleDistance (gaussianLaw (gaussianBlockFactor k D)) id (gaussianBlockFactor k A) ≤
        multiplierPairedStdDevComparisonConstant L * dimensionLog (k*d) * δ := by
  let F := multiplierCoefficients centered false sample
  have hPSD : (F * F.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose F
  obtain ⟨D, hD⟩ := gaussianComparison_factor_exists hPSD
  have hCov : covariance (multiplierLaw centered false sample) id = D * D.transpose := by
    rw [multiplierLaw_covariance, hD]
  rw [hCov] at hContrast hGap
  have hDvar (j : Fin d) : |(D * D.transpose) j j - 1| ≤ δ := by
    simpa only [hA, mul_one] using hContrast.coordinate j
  have hDpos (j : Fin d) : 0 < (D * D.transpose) j j := by
    linarith only [(abs_le.mp (hDvar j)).1, hδ₁]
  have hGap' : ∀ j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (gaussianFactorMarginalStdDev D j - gaussianFactorMarginalStdDev D l)^2 ≤
      L * δ * signedPairVariance (A * A.transpose) s j l := hGap
  let K := signedContrastPairComparisonConstant
  let M := gaussianRectangleMultiplicativeConstant
  let Λ := multiplierPairedStdDevComparisonConstant L
  let g := gaussianMaximumMean (gaussianBlockFactor k A)
  let J := dimensionLog (k*d)
  have hDim := Nat.mul_pos hk hd
  have hJ : 0 ≤ J := zero_le_one.trans (log_exp_mul_nat_ge_one hDim)
  have hK : 0 ≤ K := by unfold K signedContrastPairComparisonConstant; positivity
  have hM : 0 ≤ M := by unfold M gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant; positivity
  have hA' := gaussianBlockFactor_unit_of_unit (k := k) A hA
  have hG : g^2 ≤ 4 * J := gaussianMaximumMean_sq_le_four_dimensionLog hDim _ hA'
  cases standardized
  · refine ⟨D, multiplierLaw_eq_gaussianLaw_of_gram centered false sample D hD, ?_⟩
    have hB := (signedContrastError_gaussianBlockFactor_iff hk D A δ).mpr hContrast
    have hPaired := gaussianBlockFactor_stdDevGap (k := k) A D hA hδ hδ₁ hDvar hGap'
    have hOne : 0 ≤ max L 1 := zero_le_one.trans (le_max_right _ _)
    refine (signedContrast_gaussianComparison_of_stdDev_gap hDim _ _ hB hA' hδ hδ₁ hOne hPaired).trans ?_
    change (2 * (2 + max L 1) * K * J + M * g^2) * δ ≤ Λ * J * δ
    unfold Λ multiplierPairedStdDevComparisonConstant
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hM) hδ
    change M * g ^ 2 * δ ≤ M * (4 * J) * δ at h
    dsimp only [K, M] at *
    linarith only [h]
  · let N := gaussianFactorMarginalNormalize D
    refine ⟨N, multiplierLaw_standardized_eq_gaussianLaw_normalize hn centered sample D hD, ?_⟩
    have hN := gaussianFactorMarginalNormalize_unit_for_multiplier D hDpos
    have hNcontrast := hContrast.marginalNormalize_of_stdDev_gap hA hδ hδ₁ hL hGap'
    have hB := (signedContrastError_gaussianBlockFactor_iff hk N A _).mpr hNcontrast
    refine (signedContrast_gaussianComparison_unit hDim _ _ hB hA'
      (gaussianBlockFactor_unit_of_unit N hN) (by positivity)).trans ?_
    change K * J * (2 * (2 + L) * δ) ≤ Λ * J * δ
    have hCoeff : 2 * (2 + L) * K ≤ Λ := by
      exact (by gcongr; exact le_max_left L 1 : 2 * (2 + L) * K ≤ 2 * (2 + max L 1) * K).trans
        (le_add_of_nonneg_right (show 0 ≤ 4 * M by positivity))
    exact (by ring : K * J * (2 * (2 + L) * δ) = (2 * (2 + L) * K) * J * δ).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hJ) hδ)

/-- The paired standard-deviation event controls all four actual conditional
multiplier laws, at every eligible rectangle and tail level. -/
theorem Observations.multiplier_relative_all_of_pairedStdDev
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (sample : Fin n → Vector d)
    {δ L : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (hL : 0 ≤ L)
    (hContrast : ∀ centered, SignedContrastError (covariance (multiplierLaw centered false sample) id)
      (correlation μ X) δ)
    (hGap : ∀ centered j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (Real.sqrt (covariance (multiplierLaw centered false sample) id j j) -
        Real.sqrt (covariance (multiplierLaw centered false sample) id l l))^2 ≤
      L * δ * signedPairVariance (correlation μ X) s j l)
    {α : ℝ} (hα : 0 < α)
    (hSmall : multiplierPairedStdDevComparisonConstant L * multiplierPairedStdDevLog d α * δ ≤ 1 / 8)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A) :
    ∀ centered standardized,
      |gaussianExitProbability (multiplierLaw centered standardized sample) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (multiplierPairedStdDevComparisonConstant L * multiplierPairedStdDevLog d α * δ) := by
  intro centered standardized
  let p := gaussianExitProbability h.gaussianTarget A
  let q := gaussianExitProbability (multiplierLaw centered standardized sample) A
  let k := replicationCount p
  let P := h.gaussianFactor
  have hp : 0 < p := hα.trans_le hEligible
  have hpOne : p ≤ 1 := measureReal_le_one
  have hq : 0 ≤ q := measureReal_nonneg
  have hqOne : q ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hpOne
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkBound : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hEligible hpOne
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hP : P * P.transpose = correlation μ X := h.gaussianFactor_covariance
  have hPunit (j : Fin d) : (P * P.transpose) j j = 1 := by rw [hP, h.correlation_diagonal]
  have hPcontrast : SignedContrastError (covariance (multiplierLaw centered false sample) id)
      (P * P.transpose) δ := hP.symm ▸ hContrast centered
  have hPgap : ∀ j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (Real.sqrt (covariance (multiplierLaw centered false sample) id j j) -
        Real.sqrt (covariance (multiplierLaw centered false sample) id l l))^2 ≤
      L * δ * signedPairVariance (P * P.transpose) s j l := by
    rw [hP]
    exact hGap centered
  obtain ⟨D, hD, hAdd⟩ := multiplier_copies_rectangleDistance_of_pairedStdDev hn h.dimension hk P
    hPunit sample centered standardized hδ hδ₁ hL hPcontrast hPgap
  have hLog : dimensionLog (k*d) ≤ multiplierPairedStdDevLog d α := by
    have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr h.dimension
    unfold dimensionLog multiplierPairedStdDevLog
    rw [Nat.cast_mul, show Real.exp 1 * ((k : ℝ) * d) = (Real.exp 1 * d) * (k : ℝ) by ring,
      Real.log_mul (by positivity) hkR.ne']
    exact add_le_add_left (Real.log_le_log hkR hkBound) _
  have hConst : 0 ≤ multiplierPairedStdDevComparisonConstant L := by
    unfold multiplierPairedStdDevComparisonConstant signedContrastPairComparisonConstant
      gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
    have : 0 ≤ max L 1 := zero_le_one.trans (le_max_right _ _)
    positivity
  have hRate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hConst) hδ
  have hCopies := (rectangleError_le_rectangleDistance (gaussianLaw (gaussianBlockFactor k D)) id
    (gaussianBlockFactor k P) (copyRectangle (k := k) A).toRect).trans (hAdd.trans hRate)
  change |(gaussianLaw (gaussianBlockFactor k D)).real (copyRectangle (k := k) A).carrier -
    (gaussianLaw (gaussianBlockFactor k P)).real (copyRectangle (k := k) A).carrier| ≤ _ at hCopies
  rw [gaussianBlockFactor_survival, gaussianBlockFactor_survival, ← hD] at hCopies
  have hPow : |(1 - q)^k - (1 - p)^k| ≤
      multiplierPairedStdDevComparisonConstant L * multiplierPairedStdDevLog d α * δ := hCopies
  exact root hp hpOne hq hqOne hSmall hPow

/-- The covariance and paired standard-deviation event before passing from
its linear standard-deviation bound to the squared mismatch condition. -/
def multiplierPairedStdDevEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n d : ℕ}
    (X : Fin n → Ω → Vector d) (δ : ℝ) : Set Ω :=
  {ω | ∀ centered, let S := covariance (multiplierLaw centered false (fun i => X i ω)) id
    SignedContrastError S (correlation μ X) δ ∧
      ∀ j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
        |Real.sqrt (S j j) - Real.sqrt (S l l)| ≤ δ * Real.sqrt (signedPairVariance (correlation μ X) s j l)}

/-- The common concentration event is measurable on the actual sample space. -/
theorem Observations.measurableSet_multiplierPairedStdDevEvent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (δ : ℝ) :
    MeasurableSet (multiplierPairedStdDevEvent μ X δ) := by
  let R := correlation μ X
  let S (c : Bool) (ω : Ω) := covariance (multiplierLaw c false (fun i => X i ω)) id
  let F (c : Bool) (j l : Fin d) (s : ℝ) (ω : Ω) :=
    |Real.sqrt (S c ω j j) - Real.sqrt (S c ω l l)| ≤ δ * Real.sqrt (signedPairVariance R s j l)
  have hn : n ≠ 0 := ((by decide : 0 < 2).trans_le h.sampleSize).ne'
  have hVar (c : Bool) (v : Fin d × Fin d) :
      Measurable (fun ω => sampleContrastVariance (S c ω) v) := by
    have hSample (i : Fin n) : Measurable (fun ω => sampleContrast v (X i ω)) := by
      unfold sampleContrast
      split_ifs
      · exact (measurable_pi_apply _).comp (h.measurable i)
      · exact ((measurable_pi_apply _).comp (h.measurable i)).add
          ((measurable_pi_apply _).comp (h.measurable i))
      · exact ((measurable_pi_apply _).comp (h.measurable i)).sub
          ((measurable_pi_apply _).comp (h.measurable i))
    have hMean : Measurable (fun ω => scalarSampleMean (fun i => sampleContrast v (X i ω))) :=
      (Finset.measurable_sum _ (fun i _ => hSample i)).div_const _
    have hSq : Measurable (fun ω => scalarSampleSecondMoment (fun i => sampleContrast v (X i ω))) :=
      (Finset.measurable_sum _ (fun i _ => (hSample i).pow_const 2)).div_const _
    simp_rw [S, multiplierLaw_sampleContrastVariance hn]
    cases c
    · simpa using hSq
    · simpa using hSq.sub (hMean.pow_const 2)
  have hDiag (c : Bool) (j : Fin d) : Measurable (fun ω => S c ω j j) := by
    simpa only [sampleContrastVariance, if_pos rfl] using hVar c (j,j)
  have hF (c : Bool) (j l : Fin d) (s : ℝ) : MeasurableSet {ω | F c j l s ω} :=
    measurableSet_le (((hDiag c j).sqrt.sub (hDiag c l).sqrt).abs) measurable_const
  have hPair (c : Bool) (j l : Fin d) :
      MeasurableSet {ω | j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) → F c j l s ω} := by
    by_cases hjl : j = l
    · simp [hjl]
    · have hPairSet : {ω | j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) → F c j l s ω} =
          {ω | F c j l (-1) ω} ∩ {ω | F c j l 1 ω} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
        constructor
        · intro hAll
          exact ⟨hAll hjl (-1) (Or.inl rfl), hAll hjl 1 (Or.inr rfl)⟩
        · rintro ⟨hMinus, hPlus⟩ _ s (rfl | rfl)
          · exact hMinus
          · exact hPlus
      rw [hPairSet]
      exact (hF c j l (-1)).inter (hF c j l 1)
  have hMeasContrast (c : Bool) : MeasurableSet {ω | SignedContrastError (S c ω) R δ} := by
    simp only [signedContrastError_iff_sampleContrastVariance, Set.setOf_forall]
    exact MeasurableSet.iInter (fun v => measurableSet_le ((hVar c v).sub_const _).abs measurable_const)
  have hEvent : multiplierPairedStdDevEvent μ X δ = ⋂ c : Bool,
      {ω | SignedContrastError (S c ω) R δ} ∩
        ⋂ j : Fin d, ⋂ l : Fin d, {ω | j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) → F c j l s ω} := by
    ext ω
    simp only [multiplierPairedStdDevEvent, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, R, S, F]
  rw [hEvent]
  exact MeasurableSet.iInter (fun c => (hMeasContrast c).inter
    (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun l => hPair c j l))))

/-- Any tail estimate for the actual joint covariance and paired-gap event
gives one measurable event for all eligible multiplier rectangle tails. -/
theorem Observations.multiplier_relative_event_of_pairedStdDev
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {δ β : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2)
    (hTail : μ.real (multiplierPairedStdDevEvent μ X δ)ᶜ ≤ β) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - β ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (α : ℝ), 0 < α →
        multiplierPairedStdDevComparisonConstant 1 * multiplierPairedStdDevLog d α * δ ≤ 1 / 8 →
        ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
          ∀ centered standardized,
            |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
              gaussianExitProbability h.gaussianTarget A - 1| ≤
              16 * (multiplierPairedStdDevComparisonConstant 1 * multiplierPairedStdDevLog d α * δ) := by
  let E := multiplierPairedStdDevEvent μ X δ
  have hE := h.measurableSet_multiplierPairedStdDevEvent δ
  refine ⟨E, hE, ?_, ?_⟩
  · change μ.real Eᶜ ≤ β at hTail
    rw [measureReal_compl hE, measureReal_univ_eq_one] at hTail
    linarith
  · intro ω hω α hα hSmall A hEligible
    have hOn := (show ω ∈ multiplierPairedStdDevEvent μ X δ from hω)
    refine h.multiplier_relative_all_of_pairedStdDev (fun i => X i ω) hδ hδ₁ zero_le_one
      (fun c => (hOn c).1) ?_ hα hSmall A hEligible
    intro c j l hjl s hs
    let S := covariance (multiplierLaw c false (fun i => X i ω)) id
    let σ := Real.sqrt (S j j) - Real.sqrt (S l l)
    let r := signedPairVariance (correlation μ X) s j l
    change σ^2 ≤ 1 * δ * r
    have hr : 0 ≤ r := by
      unfold r
      rw [← h.gaussianFactor_covariance]
      exact signedPairVariance_gram_nonneg_for_multiplier _ j l hs
    have hGap : |σ| ≤ δ * Real.sqrt r := (hOn c).2 j l hjl s hs
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hGap 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hr] at hSq
    have hDelta : δ^2 ≤ 1 * δ := by
      nlinarith only [mul_nonneg hδ (show 0 ≤ 1-δ by linarith)]
    exact hSq.trans (mul_le_mul_of_nonneg_right hDelta hr)

end

end ModerateDeviations
