import ModerateDeviations.EnvelopeTruncation
import RectangleCLTCompanion.SubexponentialGaussian

/-! Gaussian covariance restoration for a retained mask in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

variable {n d : ℕ}

/-- The common retention mass `θ_*`, with value one for the empty array. -/
def envelopeRetentionMass (laws : Fin n → Measure (Vector d)) (T : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold min 1 (fun i => (laws i).real (goodTruncationSet T))

variable (laws : Fin n → Measure (Vector d))

theorem envelopeRetentionMass_nonneg (T : ℝ) : 0 ≤ envelopeRetentionMass laws T :=
  (Finset.le_fold_min _).mpr ⟨zero_le_one, fun _ _ => measureReal_nonneg⟩

theorem envelopeRetentionMass_le_one (T : ℝ) : envelopeRetentionMass laws T ≤ 1 :=
  (Finset.fold_min_le _).mpr (Or.inl le_rfl)

theorem envelopeRetentionMass_le (T : ℝ) (i : Fin n) :
    envelopeRetentionMass laws T ≤ (laws i).real (goodTruncationSet T) :=
  (Finset.fold_min_le _).mpr (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)

/-- The covariance of the independent Gaussian remainder in Step 2. -/
def envelopeGaussianRemainder (laws : Fin n → Measure (Vector d)) (T : ℝ)
    (mask : Fin n → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  originalAverageCovariance laws - envelopeRetentionMass laws T • conditionalCovarianceForMask laws T mask

private def envelopeOmissionWeight (laws : Fin n → Measure (Vector d)) (T : ℝ)
    (mask : Fin n → Bool) (i : Fin n) : ℝ :=
  (laws i).real (goodTruncationSet T) - (if mask i then 0 else envelopeRetentionMass laws T)

private theorem envelopeOmissionWeight_nonneg (T : ℝ) (mask : Fin n → Bool) (i : Fin n) :
    0 ≤ envelopeOmissionWeight laws T mask i := by
  unfold envelopeOmissionWeight
  split
  · simpa only [sub_zero] using (measureReal_nonneg (μ := laws i) (s := goodTruncationSet T))
  · exact sub_nonneg.mpr (envelopeRetentionMass_le laws T i)

variable [∀ i, IsProbabilityMeasure (laws i)]

private theorem envelopeGaussianRemainder_decomposition {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 1 ≤ n) (mask : Fin n → Bool) :
    envelopeGaussianRemainder laws T mask = conditionalResidualCovariance laws T +
      Matrix.of (fun j k => (1 / (n : ℝ)) * ∑ i, envelopeOmissionWeight laws T mask i *
        covariance (goodConditionalLaw (laws i) T) id j k) := by
  ext j k
  let θ := envelopeRetentionMass laws T
  let C (i : Fin n) := covariance (goodConditionalLaw (laws i) T) id j k
  have hScale : θ * ((1 / (n : ℝ)) * ∑ i, if mask i then 0 else C i) =
      (1 / (n : ℝ)) * ∑ i, θ * (if mask i then 0 else C i) := by
    rw [← Finset.mul_sum]
    ring
  simp only [envelopeGaussianRemainder, Matrix.sub_apply, originalAverageCovariance,
    Matrix.smul_apply, smul_eq_mul, conditionalCovarianceForMask, Matrix.add_apply, Matrix.of_apply,
    conditionalResidualCovariance_eq_average laws hMom hn]
  change ((1 / (n : ℝ)) * ∑ i, covariance (laws i) id j k) -
      θ * ((1 / (n : ℝ)) * ∑ i, if mask i then 0 else C i) = _
  rw [hScale, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hSingle := congrFun (congrFun (conditional_covariance_restoration_single (laws i) (hMom i)) j) k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hSingle
  have hMass := measureReal_add_measureReal_compl (μ := laws i) (measurableSet_goodTruncationSet T)
  rw [measureReal_univ_eq_one] at hMass
  change covariance (laws i) id j k - θ * (if mask i then 0 else C i) =
    covariance (laws i) (conditionalExceptionalPart (laws i) T) j k +
      ((laws i).real (goodTruncationSet T) - (if mask i then 0 else θ)) * C i
  change C i + covariance (laws i) (conditionalExceptionalPart (laws i) T) j k =
    covariance (laws i) id j k + (laws i).real (goodTruncationSet T)ᶜ * C i at hSingle
  cases hi : mask i <;>
    simp only [hi, Bool.false_eq_true, if_true, if_false, sub_zero, mul_zero] <;>
      nlinarith only [hSingle, congrArg (fun x : ℝ => x * C i) hMass]

/-- The scaled retained covariance has a positive semidefinite remainder
for each mask, including singular original covariances. -/
theorem envelopeGaussianRemainder_posSemidef {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 1 ≤ n) (hT : 0 ≤ T) (mask : Fin n → Bool) :
    (envelopeGaussianRemainder laws T mask).PosSemidef := by
  obtain ⟨D, hD⟩ := conditionalResidualCovariance_factor_exists laws hMom
  have hResidual : (conditionalResidualCovariance laws T).PosSemidef := by
    rw [← hD]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose D
  rw [envelopeGaussianRemainder_decomposition laws hMom hn]
  apply hResidual.add
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [Matrix.transpose_apply, Matrix.of_apply, covariance, mul_comm]
  · intro v
    have hq := matrixQuadratic_average
      (fun i => envelopeOmissionWeight laws T mask i • covariance (goodConditionalLaw (laws i) T) id)
      (1 / (n : ℝ)) v
    have hnonneg : 0 ≤ (1 / (n : ℝ)) * ∑ i, matrixQuadratic
        (envelopeOmissionWeight laws T mask i • covariance (goodConditionalLaw (laws i) T) id) v := by
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro i _
      rw [matrixQuadratic_smul_real]
      exact mul_nonneg (envelopeOmissionWeight_nonneg laws T mask i)
        (goodConditional_covariance_quadratic_nonneg (laws i) hT v)
    have hq0 : 0 ≤ matrixQuadratic (fun j k => (1 / (n : ℝ)) * ∑ i,
        (envelopeOmissionWeight laws T mask i • covariance (goodConditionalLaw (laws i) T) id) j k) v := by
      rw [hq]
      exact hnonneg
    have hQuad (M : Matrix (Fin d) (Fin d) ℝ) :
        dotProduct (star v) (M.mulVec v) = matrixQuadratic M v := by
      simp only [matrixQuadratic, Matrix.mulVec, dotProduct, star_trivial]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    rw [hQuad]
    exact hq0

theorem envelopeRetentionMass_deficit_le {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hB : 0 ≤ B) (hT : 1 ≤ T) :
    1 - envelopeRetentionMass laws T ≤ truncationVarianceBudget B T q := by
  have hv : 0 ≤ truncationVarianceBudget B T q := by
    unfold truncationVarianceBudget
    positivity
  have hLower : 1 - truncationVarianceBudget B T q ≤ envelopeRetentionMass laws T := by
    apply (Finset.le_fold_min _).mpr
    refine ⟨sub_le_self _ hv, fun i _ => ?_⟩
    have hBad := (le_mul_of_one_le_right (measureReal_nonneg (μ := laws i) (s := (goodTruncationSet T)ᶜ))
      (show 1 ≤ T ^ 2 by nlinarith)).trans (hMom i).bad_probability_mul_threshold_sq_le
    have hMass := measureReal_add_measureReal_compl (μ := laws i) (measurableSet_goodTruncationSet T)
    rw [measureReal_univ_eq_one] at hMass
    linarith only [hBad, hMass]
  linarith only [hLower]

theorem envelopeGaussianRemainder_diagonal_le {B T q L : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 1 ≤ n) (hB : 0 ≤ B) (hT : 1 ≤ T) (mask : Fin n → Bool)
    (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hDiag : ∀ j, originalAverageCovariance laws j j = 1) (j : Fin d) :
    envelopeGaussianRemainder laws T mask j j ≤ (5 * B ^ q + 2 * L) * T ^ (2 - q) := by
  let C := conditionalCovarianceForMask laws T mask
  let θ := envelopeRetentionMass laws T
  let E := (4 * B ^ q + 2 * L) * T ^ (2 - q)
  have hNorm : |C j j - 1| ≤ E := by
    let D := C - originalAverageCovariance laws
    have hEntry := (norm_le_pi_norm (D j) j).trans (norm_le_pi_norm (fun k l => D k l) j)
    have hEntry' : |C j j - 1| ≤ matrixMaxEntryNorm D := by
      simpa only [Real.norm_eq_abs, D, Matrix.sub_apply, hDiag, matrixMaxEntryNorm] using hEntry
    exact hEntry'.trans (conditionalEnvelope_covarianceBound laws mask hMom hn (by linarith) hCount)
  have hSub : 1 - C j j ≤ E := by linarith only [(abs_le.mp hNorm).1]
  have hE : 0 ≤ E := (abs_nonneg _).trans hNorm
  have hθ := envelopeRetentionMass_deficit_le laws hMom hB hT
  change 1 - θ ≤ B ^ q * T ^ (2 - q) at hθ
  have hC : θ * (1 - C j j) ≤ E :=
    (mul_le_mul_of_nonneg_left hSub (envelopeRetentionMass_nonneg laws T)).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (envelopeRetentionMass_le_one laws T) hE)
  simp only [envelopeGaussianRemainder, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hDiag]
  change 1 - θ * C j j ≤ _
  calc
    _ = (1 - θ) + θ * (1 - C j j) := by ring
    _ ≤ B ^ q * T ^ (2 - q) + E := add_le_add hθ hC
    _ = _ := by unfold E; ring

private def appendGaussianFactors (A D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin (d + d)) ℝ := fun j => Fin.append (A j) (D j)

private theorem appendGaussianFactors_gram (A D : Matrix (Fin d) (Fin d) ℝ) :
    appendGaussianFactors A D * (appendGaussianFactors A D).transpose =
      A * A.transpose + D * D.transpose := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, appendGaussianFactors,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem envelopeRemainderCoupling_rows
    (A D : Matrix (Fin d) (Fin d) ℝ) (κ : Vector d) (hκ : ∀ j, 0 ≤ κ j)
    (hA : ∀ j, (A * A.transpose) j j = 1)
    (hD : ∀ j, (D * D.transpose) j j = 1 - κ j ^ 2) :
    ∀ j, (∑ k, (appendGaussianFactors (scaledFactor κ A) D j k -
      appendGaussianFactors A 0 j k) ^ 2) = 2 * (1 - κ j) ∧
      (∑ k, (appendGaussianFactors (scaledFactor κ A) D j k -
        appendGaussianFactors A 0 j k) ^ 2) ≤ 2 * (D * D.transpose) j j := by
  let F := appendGaussianFactors (scaledFactor κ A) D
  let G := appendGaussianFactors A 0
  have hDiff : F - G = appendGaussianFactors (scaledFactor (fun j => κ j - 1) A) D := by
    ext j k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [F, G, Matrix.sub_apply, appendGaussianFactors, Fin.append_left, scaledFactor,
        sub_mul, one_mul]
    · simp only [F, G, Matrix.sub_apply, appendGaussianFactors, Fin.append_right,
        Matrix.zero_apply, sub_zero]
  intro j
  change (∑ k, (F j k - G j k) ^ 2) = _ ∧ (∑ k, (F j k - G j k) ^ 2) ≤ _
  have hRow : (∑ k, (F j k - G j k) ^ 2) = ((F - G) * (F - G).transpose) j j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, pow_two]
  have hEq : (∑ k, (F j k - G j k) ^ 2) = 2 * (1 - κ j) := by
    rw [hRow, hDiff, appendGaussianFactors_gram, Matrix.add_apply, scaledFactor_gram, hA, hD]
    ring
  refine ⟨hEq, ?_⟩
  rw [hEq, hD]
  have hNonneg : 0 ≤ (D * D.transpose) j j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (D j i))
  rw [hD] at hNonneg
  have hκ₁ : κ j ≤ 1 := by nlinarith only [hNonneg, hκ j]
  nlinarith only [mul_nonneg (hκ j) (sub_nonneg.mpr hκ₁)]

/-- The retained standardized Gaussian and the original Gaussian share a
standard Gaussian draw. The independent remainder occupies separate columns,
and the difference has variance at most twice the remainder diagonal. -/
theorem envelopeGaussian_coupling {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 1 ≤ n) (hT : 0 ≤ T) (mask : Fin n → Bool)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = originalAverageCovariance laws)
    (hDiag : ∀ j, originalAverageCovariance laws j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask -
      originalAverageCovariance laws) ≤ 1 / 2)
    (hRet : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask)) :
    ∃ F G : Matrix (Fin d) (Fin (d + d)) ℝ,
      (standardGaussian (d + d)).map F.mulVec = gaussianLaw A ∧
      (standardGaussian (d + d)).map G.mulVec = hRet.gaussianTarget ∧
      ∀ j, (∑ k, (F j k - G j k) ^ 2) ≤ 2 * envelopeGaussianRemainder laws T mask j j := by
  let θ := envelopeRetentionMass laws T
  let C := conditionalCovarianceForMask laws T mask
  let s := retainedEnvelopeScale laws T mask
  let κ (j : Fin d) := Real.sqrt θ * s j
  let AR := hRet.gaussianFactor
  have hθ : 0 ≤ θ := envelopeRetentionMass_nonneg laws T
  have hs (j : Fin d) : 0 < s j := lt_of_lt_of_le (by norm_num)
    (retainedEnvelopeScale_ge_half laws mask hT (originalAverageCovariance laws) hDiag hGood j)
  have hκ (j : Fin d) : 0 ≤ κ j := mul_nonneg (Real.sqrt_nonneg _) (hs j).le
  have hAR (j : Fin d) : (AR * AR.transpose) j j = 1 := by
    unfold AR
    rw [hRet.gaussianFactor_covariance, hRet.correlation_diagonal]
  have hScale : scaledFactor κ AR * (scaledFactor κ AR).transpose = θ • C := by
    ext j k
    unfold AR
    rw [scaledFactor_gram, hRet.gaussianFactor_covariance,
      standardizedRetainedEnvelope_correlation_apply laws mask hT]
    change (Real.sqrt θ * s j) * (Real.sqrt θ * s k) * ((s j)⁻¹ * (s k)⁻¹ * C j k) =
      θ * C j k
    calc
      _ = Real.sqrt θ * Real.sqrt θ * (s j * (s j)⁻¹) * (s k * (s k)⁻¹) * C j k := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hs j).ne', mul_inv_cancel₀ (hs k).ne', mul_one, mul_one,
        Real.mul_self_sqrt hθ]
  have hPSD := envelopeGaussianRemainder_posSemidef laws hMom hn hT mask
  let D := hPSD.sqrt
  have hD : D * D.transpose = envelopeGaussianRemainder laws T mask := by
    have hSym : D.transpose = D := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hPSD.posSemidef_sqrt.isHermitian
    rw [hSym]
    exact hPSD.sqrt_mul_self
  have hDdiag (j : Fin d) : (D * D.transpose) j j = 1 - κ j ^ 2 := by
    have hScaled := congrFun (congrFun hScale j) j
    rw [scaledFactor_gram, hAR] at hScaled
    change κ j * κ j * 1 = θ * C j j at hScaled
    rw [hD]
    change originalAverageCovariance laws j j - θ * C j j = _
    rw [hDiag]
    nlinarith only [hScaled]
  let F := appendGaussianFactors (scaledFactor κ AR) D
  let G := appendGaussianFactors AR 0
  refine ⟨F, G, ?_, ?_, fun j => ?_⟩
  · change rectangularGaussianLaw F = gaussianLaw A
    apply rectangularGaussianLaw_eq_gaussianLaw
    rw [hA]
    unfold F
    rw [appendGaussianFactors_gram, hScale, hD]
    change θ • C + (originalAverageCovariance laws - θ • C) = _
    abel
  · change rectangularGaussianLaw G = gaussianLaw AR
    apply rectangularGaussianLaw_eq_gaussianLaw
    unfold G
    simp only [appendGaussianFactors_gram, Matrix.transpose_zero, mul_zero, add_zero]
  · rw [← hD]
    exact (envelopeRemainderCoupling_rows AR D κ hκ hAR hDdiag j).2

/-- The actual observation laws determine both Gaussian marginals. On a good
count mask the common-draw displacement has the variance scale `T^(2-q)`. -/
theorem envelopeGaussian_coupling_actual
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2) :
    let ν := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let V := 2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))
    ∃ hRet : Observations (conditionalGoodProductLaw ν T) (standardizedRetainedEnvelope ν T mask),
      ∃ F G : Matrix (Fin d) (Fin (d + d)) ℝ,
        (standardGaussian (d + d)).map F.mulVec = h.gaussianTarget ∧
        (standardGaussian (d + d)).map G.mulVec = hRet.gaussianTarget ∧
        (∀ j, (∑ k, (F j k - G j k) ^ 2) ≤ V) ∧
        ∀ s : ℝ, 0 ≤ s →
          (standardGaussian (d + d)).real {z | Real.sqrt V * Real.sqrt (2 * s) <
            ‖F.mulVec z - G.mulVec z‖} ≤ 2 * (d : ℝ) * Real.exp (-s) := by
  let ν := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let V := 2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hContract (i : Fin n) : ConditionalTruncationMomentHypotheses (ν i) B T q :=
    conditionalTruncationMomentHypotheses_marginal μ X h.measurable hB hT hq hMom hBudget h.centered i
  have hCov : originalAverageCovariance ν = correlation μ X := originalAverageCovariance_marginals h
  have hDiag (j : Fin d) : originalAverageCovariance ν j j = 1 := by
    rw [hCov, h.correlation_diagonal]
  have hGood := (conditionalEnvelope_covarianceBound ν mask hContract hn hT₀ hCount).trans hSmall
  have hRet := standardizedRetainedEnvelope_observations ν mask hT₀.le h.sampleSize h.dimension
    (originalAverageCovariance ν) hDiag hGood
  obtain ⟨F, G, hF, hG, hDiff⟩ := envelopeGaussian_coupling ν hContract hn hT₀.le mask
    h.gaussianFactor (h.gaussianFactor_covariance.trans hCov.symm) hDiag hGood hRet
  have hRows (j : Fin d) : (∑ k, (F j k - G j k) ^ 2) ≤ V :=
    (hDiff j).trans (mul_le_mul_of_nonneg_left
      (envelopeGaussianRemainder_diagonal_le ν hContract hn (zero_le_one.trans hB)
        hT₁ mask hCount hDiag j) (by norm_num))
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨hRet, F, G, hF, hG, hRows, fun s hs => ?_⟩
  have hRows' (j : Fin d) : (∑ k, ((F - G) j k) ^ 2) ≤ Real.sqrt V ^ 2 := by
    rw [Real.sq_sqrt hV]
    exact hRows j
  simpa only [Matrix.sub_mulVec] using
    standardGaussian_rectangular_norm_tail (F - G) (Real.sqrt_nonneg V) hs hRows'

/-- At the balanced cutoff the Gaussian anti-concentration cost from Step 2
is at most the leading finite-envelope rate. -/
theorem envelopeTruncation_gaussianScale_le_rate {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 1 ≤ ell) (hq : 0 < q) :
    let T := envelopeTruncationCutoff N H ell q
    H * T ^ (1 - q / 2) ≤ Real.sqrt (N * H) * T ^ (1 - q) := by
  let T := envelopeTruncationCutoff N H ell q
  have hT : 0 < T := envelopeTruncationCutoff_pos hN hH (zero_lt_one.trans_le hell)
  have hell' : 1 ≤ Real.sqrt ell := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hell
  have hMul : H * T ^ q ≤ N := by
    rw [envelopeTruncationCutoff_pow hN hH hq]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hH (Real.sqrt_pos.mpr (zero_lt_one.trans_le hell)))).2
    have h := le_mul_of_one_le_right hH.le hell'
    nlinarith only [mul_le_mul_of_nonneg_left h hN.le]
  change H * T ^ (1 - q / 2) ≤ Real.sqrt (N * H) * T ^ (1 - q)
  have hPow (x : ℝ) : (T ^ x) ^ 2 = T ^ (2 * x) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hT.le, mul_comm]
  have hLeft : 2 * (1 - q / 2) = q + 2 * (1 - q) := by ring
  have hR : (H * T ^ (1 - q / 2)) ^ 2 ≤ (Real.sqrt (N * H) * T ^ (1 - q)) ^ 2 := by
    rw [mul_pow, mul_pow, hPow, hPow, hLeft, Real.rpow_add hT, Real.sq_sqrt (mul_nonneg hN.le hH.le)]
    calc
      _ = H * (H * T ^ q) * T ^ (2 * (1 - q)) := by ring
      _ ≤ H * N * T ^ (2 * (1 - q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMul hH.le) (Real.rpow_nonneg hT.le _)
      _ = _ := by ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hR

end

end ModerateDeviations
