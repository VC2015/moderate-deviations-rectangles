import ModerateDeviations.EnvelopeGaussianCoupling
import ModerateDeviations.Additive
import ModerateDeviations.Denominator
import RectangleCLTCompanion.SubexponentialTransfer

/-! Removal of the conditional means from the retained self-normalized sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The distance between normalized vectors is controlled by the
perturbation relative to the reference norm, including a zero perturbed vector. -/
theorem unitNormalization_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y z : E) (hz : 0 < ‖z‖) :
    ‖‖y‖⁻¹ • y - ‖z‖⁻¹ • z‖ ≤ 2 * ‖y - z‖ / ‖z‖ := by
  by_cases hy : y = 0
  · subst y
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hz.le)]
    rw [inv_mul_cancel₀ hz.ne', mul_div_cancel_right₀ _ hz.ne']
    norm_num
  have hyNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hAbs : |‖y‖⁻¹ - ‖z‖⁻¹| * ‖y‖ = |‖z‖ - ‖y‖| / ‖z‖ := by
    calc
      _ = |(‖y‖⁻¹ - ‖z‖⁻¹) * ‖y‖| := by rw [abs_mul, abs_of_pos hyNorm]
      _ = |(‖z‖ - ‖y‖) / ‖z‖| := by
        congr 1
        field_simp [hyNorm.ne', hz.ne']
        ring
      _ = _ := by rw [abs_div, abs_of_pos hz]
  calc
    _ = ‖(‖y‖⁻¹ - ‖z‖⁻¹) • y + ‖z‖⁻¹ • (y - z)‖ := by
      congr 1
      rw [sub_smul, smul_sub]
      abel
    _ ≤ ‖(‖y‖⁻¹ - ‖z‖⁻¹) • y‖ + ‖‖z‖⁻¹ • (y - z)‖ := norm_add_le _ _
    _ = |‖z‖ - ‖y‖| / ‖z‖ + ‖y - z‖ / ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, hAbs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hz.le), div_eq_inv_mul ‖y - z‖]
    _ ≤ ‖y - z‖ / ‖z‖ + ‖y - z‖ / ‖z‖ := by
      have h := div_le_div_of_nonneg_right ((abs_norm_sub_norm_le z y).trans_eq (norm_sub_rev z y)) hz.le
      exact add_le_add_right h _
    _ = _ := by rw [← add_div]; congr 1; ring

private def euclideanColumn {n : ℕ} (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 _).symm u

private def normalizedColumn {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  (∑ i, u i) / Real.sqrt (∑ i, u i ^ 2)

private theorem normalizedColumn_mul_pos {n : ℕ} (u : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedColumn (fun i => c * u i) = normalizedColumn u := by
  have hsum : (∑ i, c * u i) = c * ∑ i, u i := (Finset.mul_sum Finset.univ u c).symm
  have hsq : (∑ i, (c * u i) ^ 2) = c ^ 2 * ∑ i, u i ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  simp only [normalizedColumn, hsum, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  exact mul_div_mul_left _ _ hc.ne'

private theorem euclideanColumn_norm {n : ℕ} (u : Fin n → ℝ) :
    ‖euclideanColumn u‖ = Real.sqrt (∑ i, u i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [euclideanColumn, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]

private theorem abs_sum_euclidean_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    |∑ i, u i| ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Real.norm_eq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |u i|)

/-- A column's self-normalized sum is Lipschitz under a Euclidean perturbation
relative to the original denominator. This includes a zero perturbed column. -/
private theorem normalizedColumn_sub_le {n : ℕ} (y z : Fin n → ℝ)
    (hz : 0 < ∑ i, z i ^ 2) :
    |normalizedColumn y - normalizedColumn z| ≤
      Real.sqrt (n : ℝ) *
        (2 * Real.sqrt (∑ i, (y i - z i) ^ 2) / Real.sqrt (∑ i, z i ^ 2)) := by
  let Y := euclideanColumn y
  let Z := euclideanColumn z
  let u := ‖Y‖⁻¹ • Y - ‖Z‖⁻¹ • Z
  have hZ : 0 < ‖Z‖ := by rw [euclideanColumn_norm]; exact Real.sqrt_pos.mpr hz
  have hdiff : Y - Z = euclideanColumn (fun i => y i - z i) := rfl
  have hproj : (∑ i, u i) = normalizedColumn y - normalizedColumn z := by
    simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Y, Z,
      euclideanColumn_norm,
      Finset.sum_sub_distrib, ← Finset.mul_sum, normalizedColumn, div_eq_inv_mul]
    simp only [euclideanColumn, WithLp.equiv_symm_pi_apply]
  rw [← hproj]
  refine (abs_sum_euclidean_le u).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h := unitNormalization_sub_le Y Z hZ
  rw [hdiff, euclideanColumn_norm (fun i => y i - z i), euclideanColumn_norm z] at h
  simpa only [u, Y, Z, euclideanColumn_norm] using h

private theorem selfNormalizedSum_eq_column {Ω : Type*} {n d : ℕ}
    (hn : 0 < n) (Y : Fin n → Ω → Vector d) (x : Ω) (j : Fin d) :
    selfNormalizedSum Y x j = normalizedColumn (fun i => Y i x j) := by
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hc₀ : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hc : 1 / (n : ℝ) = c ^ 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment]
  change (c * ∑ i, Y i x j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, Y i x j ^ 2) = _
  rw [hc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc₀.le]
  exact mul_div_mul_left _ _ hc₀.ne'

variable {n d : ℕ}

/-- The uncentered retained array, with zeros at discarded indices. -/
def rawRetainedEnvelope (mask : Fin n → Bool) (i : Fin n) (x : Fin n → Vector d) : Vector d :=
  if mask i then 0 else x i

variable (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]

/-- The standardized conditional means can be removed on the denominator event
with a deterministic maximum-coordinate error of order `√n T^(1-q)`. -/
theorem retainedEnvelope_centering_displacement {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 0 < n) (hB : 0 ≤ B) (hT : 0 ≤ T) (mask : Fin n → Bool)
    (R : Matrix (Fin d) (Fin d) ℝ) (hDiag : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2)
    (x : Fin n → Vector d)
    (hDen : ∀ j, (1 / 2 : ℝ) ≤ empiricalSecondMoment (standardizedRetainedEnvelope laws T mask) x j) :
    ‖selfNormalizedSum (rawRetainedEnvelope mask) x -
      selfNormalizedSum (standardizedRetainedEnvelope laws T mask) x‖ ≤
      16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) := by
  let Y := standardizedRetainedEnvelope laws T mask
  let σ := retainedEnvelopeScale laws T mask
  let b := 4 * B ^ q * T ^ (1 - q)
  have hnℝ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb : 0 ≤ b := by unfold b; positivity
  have hRadius : 0 ≤ 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) := by positivity
  apply (pi_norm_le_iff_of_nonneg hRadius).2
  intro j
  have hσLower : (1 / 2 : ℝ) ≤ σ j := retainedEnvelopeScale_ge_half laws mask hT R hDiag hGood j
  have hσ : 0 < σ j := lt_of_lt_of_le (by norm_num) hσLower
  have hσInv : (σ j)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hσ).2 (by linarith)
  let z (i : Fin n) := Y i x j
  let y (i : Fin n) := (σ j)⁻¹ * rawRetainedEnvelope mask i x j
  have hyz (i : Fin n) : |y i - z i| ≤ b := by
    have hShift : y i - z i =
        if mask i then 0 else (σ j)⁻¹ * conditionalGoodMean (laws i) T j := by
      unfold y z Y standardizedRetainedEnvelope rawRetainedEnvelope conditionalRetainedSummand
      split
      · simp only [Pi.zero_apply, diagonalScale, mul_zero, sub_zero]
      · simp only [diagonalScale, Pi.sub_apply, σ]
        ring
    rw [hShift]
    split
    · simpa only [abs_zero] using hb
    · have hMean : |conditionalGoodMean (laws i) T j| ≤ 2 * B ^ q * T ^ (1 - q) := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (conditionalGoodMean (laws i) T) j).trans
          (hMom i).norm_mean_le_polynomial_tail
      rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
      calc
        _ ≤ 2 * (2 * B ^ q * T ^ (1 - q)) :=
          mul_le_mul hσInv hMean (abs_nonneg _) (by norm_num)
        _ = _ := by unfold b; ring
  have hz : (n : ℝ) / 2 ≤ ∑ i, z i ^ 2 := by
    have h := hDen j
    change (1 / 2 : ℝ) ≤ (1 / (n : ℝ)) * ∑ i, z i ^ 2 at h
    have hh : (1 / 2 : ℝ) ≤ (∑ i, z i ^ 2) / (n : ℝ) := by
      simpa only [one_div, div_eq_inv_mul, mul_one] using h
    nlinarith only [(le_div_iff₀ hnℝ).mp hh]
  have hzPos : 0 < ∑ i, z i ^ 2 := (div_pos hnℝ (by norm_num)).trans_le hz
  have hsDen := Real.sqrt_pos.mpr hzPos
  have hnHalf : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (∑ i, z i ^ 2) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [div_pow, Real.sq_sqrt hnℝ.le, Real.sq_sqrt hzPos.le]
    linarith only [hz, hnℝ]
  have hDiff : Real.sqrt (∑ i, (y i - z i) ^ 2) ≤ Real.sqrt (n : ℝ) * b := by
    rw [← Real.sqrt_sq hb, ← Real.sqrt_mul hnℝ.le]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Fin n, b ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (y i - z i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hyz i) 2
      _ = _ := by simp
  have hRatio : 2 * Real.sqrt (∑ i, (y i - z i) ^ 2) / Real.sqrt (∑ i, z i ^ 2) ≤ 4 * b := by
    apply (div_le_iff₀ hsDen).2
    nlinarith only [hDiff, mul_le_mul_of_nonneg_right hnHalf hb]
  rw [Real.norm_eq_abs, Pi.sub_apply, selfNormalizedSum_eq_column hn, selfNormalizedSum_eq_column hn]
  have hScale : normalizedColumn y = normalizedColumn (fun i => rawRetainedEnvelope mask i x j) :=
    normalizedColumn_mul_pos _ (inv_pos.mpr hσ)
  rw [← hScale]
  exact (normalizedColumn_sub_le y z hzPos).trans
    ((mul_le_mul_of_nonneg_left hRatio (Real.sqrt_nonneg _)).trans_eq (by unfold b; ring))

/-- The uncentered retained statistic is measurable on the conditional sample space. -/
theorem measurable_selfNormalizedSum_rawRetainedEnvelope (mask : Fin n → Bool) :
    Measurable (selfNormalizedSum (rawRetainedEnvelope (d := d) mask)) := by
  apply measurable_pi_lambda
  intro j
  have hMeas (i : Fin n) : Measurable (fun x : Fin n → Vector d => rawRetainedEnvelope mask i x j) := by
    unfold rawRetainedEnvelope
    split
    · exact measurable_const
    · exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  apply Measurable.div
  · simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    exact (Finset.measurable_sum _ (fun i _ => hMeas i)).const_mul _
  · change Measurable (fun x => Real.sqrt ((1 / (n : ℝ)) * ∑ i, rawRetainedEnvelope mask i x j ^ 2))
    exact Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ (fun i _ => (hMeas i).pow_const 2)).const_mul _)

/-- One Bernstein event controls both the conditional-centering and the
self-normalization displacements from the standardized retained ordinary sum. -/
theorem retainedEnvelope_ordinary_displacement_tail {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (mask : Fin n → Bool)
    (R : Matrix (Fin d) (Fin d) ℝ) (hDiag : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2)
    (hRet : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask))
    (hr : empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2) :
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    let r₁ := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) +
      2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
    (conditionalGoodProductLaw laws T).real {x | r₁ <
      ‖selfNormalizedSum (rawRetainedEnvelope mask) x -
        ordinarySum (standardizedRetainedEnvelope laws T mask) x‖} ≤ 4 / (n : ℝ) ^ 2 := by
  let ν := conditionalGoodProductLaw laws T
  let Y := standardizedRetainedEnvelope laws T mask
  let W := selfNormalizedSum (rawRetainedEnvelope (d := d) mask)
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  let a := ordinarySumRadius (4 * T) n u
  let b := empiricalSecondMomentRadius (4 * T) n u
  let c := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q)
  let E : Set (Fin n → Vector d) := {x | (∃ j, a < |ordinarySum Y x j|) ∨
    (∃ j, b < |empiricalSecondMoment Y x j - 1|)}
  have hBound := standardizedRetainedEnvelope_boundedIndependent laws mask hT R hDiag hGood
  have hTail : ν.real E ≤ 4 / (n : ℝ) ^ 2 :=
    hRet.ordinarySum_empiricalSecondMoment_log_tail hBound.delta_nonneg hBound.bounded
  have hSub : {x | c + 2 * a * b < ‖W x - ordinarySum Y x‖} ⊆ E := by
    intro x hx
    by_contra hNot
    have hOrd (j : Fin d) : |ordinarySum Y x j| ≤ a :=
      le_of_not_gt (fun hj => hNot (Or.inl ⟨j, hj⟩))
    have hVar (j : Fin d) : |empiricalSecondMoment Y x j - 1| ≤ b :=
      le_of_not_gt (fun hj => hNot (Or.inr ⟨j, hj⟩))
    have hDen (j : Fin d) : (1 / 2 : ℝ) ≤ empiricalSecondMoment Y x j := by
      linarith only [(abs_le.mp (hVar j)).1, hr]
    have hCenter : ‖W x - selfNormalizedSum Y x‖ ≤ c :=
      retainedEnvelope_centering_displacement laws hMom ((by decide : 0 < 2).trans_le hRet.sampleSize)
        hB hT mask R hDiag hGood x hDen
    let j₀ : Fin d := ⟨0, hRet.dimension⟩
    have hRadius : 0 ≤ 2 * a * b :=
      mul_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hOrd j₀)))
        ((abs_nonneg _).trans (hVar j₀))
    have hDenShift : ‖selfNormalizedSum Y x - ordinarySum Y x‖ ≤ 2 * a * b := by
      apply (pi_norm_le_iff_of_nonneg hRadius).2
      intro j
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        selfNormalizedSum_sub_le Y x j (hOrd j) (hVar j) hr
    have hDist : ‖W x - ordinarySum Y x‖ ≤ c + 2 * a * b := by
      calc
        _ = ‖(W x - selfNormalizedSum Y x) + (selfNormalizedSum Y x - ordinarySum Y x)‖ := by
          congr 1
          abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hCenter hDenShift)
    exact (not_lt_of_ge hDist) hx
  exact (measureReal_mono hSub).trans hTail

/-- The uncentered retained self-normalized statistic is compared with the
original Gaussian using the actual bounded retained array and two couplings. -/
theorem retainedEnvelope_selfNormalized_additive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L s : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2)
    (hRadius : empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    let r₁ := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) +
      2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
    let r₂ := Real.sqrt (2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))) * Real.sqrt (2 * s)
    ∃ hRet : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask),
      ∀ A : Rect d, rectangleError (conditionalGoodProductLaw laws T)
        (selfNormalizedSum (rawRetainedEnvelope mask)) h.gaussianFactor A ≤
        intrinsicUniversalConstant * ((4 * T * hRet.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) *
          Real.sqrt (dimensionLog n)) +
        12 * Real.exp (3 / 2 : ℝ) * (r₁ + r₂) * Real.sqrt (dimensionLog d) +
        4 / (n : ℝ) ^ 2 + 2 * (d : ℝ) * Real.exp (-s) := by
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let ν := conditionalGoodProductLaw laws T
  let Y := standardizedRetainedEnvelope laws T mask
  let W := selfNormalizedSum (rawRetainedEnvelope (d := d) mask)
  let Ξ := standardGaussian (d + d)
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  let r₁ := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) +
    2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
  let r₂ := Real.sqrt (2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))) * Real.sqrt (2 * s)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hT₀ : 0 < T := by linarith
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hContract (i : Fin n) : ConditionalTruncationMomentHypotheses (laws i) B T q :=
    conditionalTruncationMomentHypotheses_marginal μ X h.measurable hB hT hq hMom hBudget h.centered i
  have hCov : originalAverageCovariance laws = correlation μ X := originalAverageCovariance_marginals h
  have hDiag (j : Fin d) : originalAverageCovariance laws j j = 1 := by
    rw [hCov, h.correlation_diagonal]
  have hGood := (conditionalEnvelope_covarianceBound laws mask hContract hn hT₀ hCount).trans hSmall
  obtain ⟨hRet, F, G, hF, hG, _, hTail⟩ :=
    envelopeGaussian_coupling_actual h hB hT hq hL hMom hBudget mask hCount hSmall
  have hBound := standardizedRetainedEnvelope_boundedIndependent laws mask hT₀.le
    (originalAverageCovariance laws) hDiag hGood
  have hBadW : ν.real {x | r₁ < ‖W x - ordinarySum Y x‖} ≤ 4 / (n : ℝ) ^ 2 :=
    retainedEnvelope_ordinary_displacement_tail laws hContract hB₀.le hT₀.le mask
      (originalAverageCovariance laws) hDiag hGood hRet hRadius
  have hBadZ : Ξ.real {z | r₂ < ‖G.mulVec z - F.mulVec z‖} ≤ 2 * (d : ℝ) * Real.exp (-s) := by
    simpa only [norm_sub_rev] using hTail s hs
  have hu : 0 ≤ u := by
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d from h.dimension)))
  have hr : 0 < r₁ + r₂ := by
    have hCenter : 0 < 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) := by positivity
    have hDenShift : 0 ≤ 2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u := by
      unfold ordinarySumRadius empiricalSecondMomentRadius
      positivity
    unfold r₁ r₂
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hCenter hDenShift) (by positivity)
  have hOriginalDiag (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  let C := intrinsicUniversalConstant *
    ((4 * T * hRet.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n))
  have hCompare (A : Rect d) : |ν.real (ordinarySum Y ⁻¹' A.carrier) - Ξ.real (G.mulVec ⁻¹' A.carrier)| ≤ C := by
    rw [probability_eq_gaussian_of_map_eq Ξ G.mulVec (measurable_rectangular_mulVec G)
      hRet.gaussianFactor hG A]
    exact (rectangleError_le_rectangleDistance ν (ordinarySum Y) hRet.gaussianFactor A).trans
      (boundedOrdinary_rectangleDistance hRet hBound.bounded)
  refine ⟨hRet, fun A => ?_⟩
  exact rectangleError_le_of_two_couplings h.dimension ν Ξ W (ordinarySum Y) F.mulVec G.mulVec
    (measurable_selfNormalizedSum_rawRetainedEnvelope mask) (measurable_rectangular_mulVec F)
    h.gaussianFactor hF hOriginalDiag hr hCompare hBadW hBadZ A

end

end ModerateDeviations
