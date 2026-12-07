import ModerateDeviations.Model
import RectangleCLTArxivV1.BernsteinMixedTail
import RectangleCLTArxivV1.TransfersCovarianceRestoration
import RectangleCLTCompanion.SplitV4.ConditionalPolynomial

/-!
# The retained sample in the finite-envelope argument

For a fixed discarded mask, the pinned conditional product law gives the
actual retained observations. Their covariance is computed before the
positive coordinate scales are chosen.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

theorem originalAverageCovariance_marginals
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) :
    originalAverageCovariance (fun i => μ.map (X i)) = correlation μ X := by
  ext j k
  rw [h.correlation_apply]
  unfold originalAverageCovariance
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_map_of_measurable μ (X i) (h.measurable i) id measurable_id]
  simp only [covariance, id_eq, h.centered, mul_zero, sub_zero]

variable {d n : ℕ}

/-- The conditional standard deviations, on the scale of the normalized sum. -/
def retainedEnvelopeScale (laws : Fin n → Measure (Vector d)) (T : ℝ)
    (mask : Fin n → Bool) (j : Fin d) : ℝ :=
  Real.sqrt (conditionalCovarianceForMask laws T mask j j)

/-- Center and standardize the retained observations, leaving zero summands
at the discarded indices. -/
def standardizedRetainedEnvelope (laws : Fin n → Measure (Vector d)) (T : ℝ)
    (mask : Fin n → Bool) (i : Fin n) (x : Fin n → Vector d) : Vector d :=
  diagonalScale (fun j => (retainedEnvelopeScale laws T mask j)⁻¹)
    (conditionalRetainedSummand laws T mask i x)

theorem ordinarySum_standardizedRetainedEnvelope (laws : Fin n → Measure (Vector d))
    (T : ℝ) (mask : Fin n → Bool) :
    ordinarySum (standardizedRetainedEnvelope laws T mask) = fun x =>
      diagonalScale (fun j => (retainedEnvelopeScale laws T mask j)⁻¹)
        (ordinarySum (conditionalRetainedSummand laws T mask) x) := by
  funext x j
  unfold ordinarySum normalizedObservationSum standardizedRetainedEnvelope
  rw [sumVector_diagonalScale]
  simp only [Pi.smul_apply, smul_eq_mul, diagonalScale]
  ring

variable (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
  {T : ℝ} (mask : Fin n → Bool)

theorem retainedEnvelopeScale_ge_half (hT : 0 ≤ T)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2)
    (j : Fin d) : (1 / 2 : ℝ) ≤ retainedEnvelopeScale laws T mask j := by
  have hLower := conditionalRetained_marginal_lower_bound laws hT mask R hR hGood j
  rw [conditionalRetained_normalized_covariance laws hT mask j j] at hLower
  have hQuarter : (1 / 4 : ℝ) ≤ conditionalCovarianceForMask laws T mask j j := hLower
  have hSqrt := Real.sqrt_le_sqrt hQuarter
  simpa only [retainedEnvelopeScale, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] using hSqrt

/-- On a good covariance mask, standardization costs at most a factor two
beyond the centered retained envelope. -/
theorem standardizedRetainedEnvelope_boundedIndependent (hT : 0 ≤ T)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2) :
    BoundedIndependentHypotheses (conditionalGoodProductLaw laws T)
      (standardizedRetainedEnvelope laws T mask) (4 * T) := by
  have hStd := boundedIndependent_standardize
    (conditionalRetained_boundedIndependent laws hT mask)
    (retainedEnvelopeScale laws T mask) (retainedEnvelopeScale_ge_half laws mask hT R hR hGood)
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hStd

theorem standardizedRetainedEnvelope_correlation_apply (hT : 0 ≤ T) (j k : Fin d) :
    correlation (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask) j k =
      (retainedEnvelopeScale laws T mask j)⁻¹ * (retainedEnvelopeScale laws T mask k)⁻¹ *
        conditionalCovarianceForMask laws T mask j k := by
  unfold correlation
  rw [ordinarySum_standardizedRetainedEnvelope, covariance_diagonalScale,
    conditionalRetained_normalized_covariance laws hT mask j k] <;> rfl

/-- The actual conditional array used in the bounded relative comparison.
Its aggregate variances are one, even when the retained laws are unequal. -/
theorem standardizedRetainedEnvelope_observations (hT : 0 ≤ T) (hn : 2 ≤ n) (hd : 0 < d)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2) :
    Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask) := by
  let Y := standardizedRetainedEnvelope laws T mask
  let ν := conditionalGoodProductLaw laws T
  have hBound := standardizedRetainedEnvelope_boundedIndependent laws mask hT R hR hGood
  have hLp (i : Fin n) (j : Fin d) : MemLp (fun x => Y i x j) 2 ν := by
    have hm : Measurable (fun x => Y i x j) := (measurable_pi_apply j).comp (hBound.measurable i)
    have hae : ∀ᵐ x ∂ν, |Y i x j| ≤ 4 * T := by
      filter_upwards [hBound.bounded i] with x hx
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (Y i x) j).trans hx
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (integrable_and_sq_of_ae_bound _ hm (4 * T) hBound.delta_nonneg hae).2
  refine ⟨hn, hd, hBound.measurable, hBound.independent, hBound.centered, hLp, ?_⟩
  intro j
  have hCv := normalizedSummands_covariance_diagonal hBound.independent hLp hBound.centered j
  rw [sumVector_normalizedSummands] at hCv
  change correlation ν Y j j = _ at hCv
  have hσ : 0 < retainedEnvelopeScale laws T mask j :=
    lt_of_lt_of_le (by norm_num) (retainedEnvelopeScale_ge_half laws mask hT R hR hGood j)
  have hC : 0 < conditionalCovarianceForMask laws T mask j j := Real.sqrt_pos.mp hσ
  have hSq : (retainedEnvelopeScale laws T mask j) ^ 2 =
      conditionalCovarianceForMask laws T mask j j := Real.sq_sqrt hC.le
  have hUnit : correlation ν Y j j = 1 := by
    change correlation (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask) j j = 1
    rw [standardizedRetainedEnvelope_correlation_apply laws mask hT, ← hSq]
    field_simp [hσ.ne'] <;> ring
  exact hCv.symm.trans hUnit

/-- The standardized target is the Gaussian obtained by rescaling an
actual Gaussian factor of the covariance of the retained sum. -/
theorem standardizedRetainedEnvelope_gaussianTarget (hT : 0 ≤ T)
    (hObs : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask))
    (C : Matrix (Fin d) (Fin d) ℝ) (hC : C * C.transpose = conditionalCovarianceForMask laws T mask) :
    hObs.gaussianTarget = gaussianLaw (scaledFactor (fun j => (retainedEnvelopeScale laws T mask j)⁻¹) C) := by
  unfold Observations.gaussianTarget
  apply gaussianLaw_eq_of_factor_covariance
  rw [hObs.gaussianFactor_covariance]
  ext j k
  rw [scaledFactor_gram, hC, standardizedRetainedEnvelope_correlation_apply laws mask hT]

/-- The covariance error on a mask whose discarded count has the scale in
Appendix C.1. The exceptional probability of that mask condition is a
separate estimate. -/
theorem conditionalEnvelope_covarianceBound
    {B q L : ℝ} (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 1 ≤ n) (hT : 0 < T) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q)) :
    matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - originalAverageCovariance laws) ≤
      (4 * B ^ q + 2 * L) * T ^ (2 - q) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hPower : T ^ 2 * T ^ (-q) = T ^ (2 - q) := by
    simpa only [Real.rpow_two, sub_eq_add_neg] using (Real.rpow_add hT 2 (-q)).symm
  have hError := conditional_covariance_max_deviation_le laws hMom hn mask
  calc
    _ ≤ 4 * truncationVarianceBudget B T q + (2 * T ^ 2 / (n : ℝ)) * exceptionalCount mask := hError
    _ ≤ 4 * truncationVarianceBudget B T q + (2 * T ^ 2 / (n : ℝ)) * (L * (n : ℝ) * T ^ (-q)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hCount (by positivity)) _
    _ = _ := by
      unfold truncationVarianceBudget
      rw [show (2 * T ^ 2 / (n : ℝ)) * (L * (n : ℝ) * T ^ (-q)) =
        (2 * L) * (T ^ 2 * T ^ (-q)) by field_simp [hnR.ne'] <;> ring,
        hPower, add_mul]
      ring

/-- The actual deletion covariance identity, transferred back to the
covariance of the original independent observation array. -/
theorem originalCorrelation_conditional_covariance_restoration
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q) :
    let ν := fun i => μ.map (X i)
    conditionalAllCovariance ν T + conditionalResidualCovariance ν T =
      correlation μ X + conditionalOmittedCovariance ν T := by
  let ν := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) :=
    isProbabilityMeasure_map (h.measurable i).aemeasurable
  have hContract (i : Fin n) : ConditionalTruncationMomentHypotheses (ν i) B T q :=
    conditionalTruncationMomentHypotheses_marginal μ X h.measurable hB hT hq hMom hBudget h.centered i
  have hId := conditional_covariance_restoration ν hContract
    ((show 1 ≤ 2 by decide).trans h.sampleSize)
  rw [show originalAverageCovariance ν = correlation μ X from originalAverageCovariance_marginals h] at hId
  exact hId

/-- The balanced cutoff in Appendix C.1. -/
def envelopeTruncationCutoff (N H ell q : ℝ) : ℝ :=
  (N / (H * Real.sqrt ell)) ^ (1 / q)

theorem envelopeTruncationCutoff_pos {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) : 0 < envelopeTruncationCutoff N H ell q :=
  Real.rpow_pos_of_pos (div_pos hN (mul_pos hH (Real.sqrt_pos.mpr hell))) _

theorem envelopeTruncationCutoff_pow {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hq : 0 < q) :
    envelopeTruncationCutoff N H ell q ^ q = N / (H * Real.sqrt ell) := by
  unfold envelopeTruncationCutoff
  rw [← Real.rpow_mul (div_nonneg hN.le (mul_nonneg hH.le (Real.sqrt_nonneg _))),
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Restoring the discarded observations and applying the bounded comparison
to the retained observations have the same leading rate. -/
theorem envelopeTruncation_balance {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) (hq : 0 < q) :
    let T := envelopeTruncationCutoff N H ell q
    Real.sqrt (N * H) * T ^ (1 - q) = T * H * Real.sqrt H * Real.sqrt ell / Real.sqrt N := by
  let T := envelopeTruncationCutoff N H ell q
  have hT : 0 < T := envelopeTruncationCutoff_pos hN hH hell
  have hPow : T ^ q = N / (H * Real.sqrt ell) := envelopeTruncationCutoff_pow hN hH hq
  have hSqrtN := Real.sqrt_pos.mpr hN
  have hCancel : Real.sqrt N / N = 1 / Real.sqrt N := by
    apply (div_eq_div_iff hN.ne' hSqrtN.ne').2
    simpa only [one_mul] using Real.mul_self_sqrt hN.le
  change Real.sqrt (N * H) * T ^ (1 - q) = T * H * Real.sqrt H * Real.sqrt ell / Real.sqrt N
  rw [Real.rpow_sub hT, Real.rpow_one, hPow, Real.sqrt_mul hN.le]
  calc
    _ = (T * H * Real.sqrt H * Real.sqrt ell) * (Real.sqrt N / N) := by
      rw [div_div_eq_mul_div]
      ring
    _ = _ := by rw [hCancel]; ring

/-- The power of the balanced rate is the printed finite-envelope criterion. -/
theorem envelopeTruncation_balance_power {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) (hq : 0 < q) :
    let T := envelopeTruncationCutoff N H ell q
    (Real.sqrt (N * H) * T ^ (1 - q)) ^ (2 * q) = H ^ (3 * q - 2) * ell ^ (q - 1) / N ^ (q - 2) := by
  let T := envelopeTruncationCutoff N H ell q
  have hT : 0 < T := envelopeTruncationCutoff_pos hN hH hell
  have hPow : T ^ q = N / (H * Real.sqrt ell) := envelopeTruncationCutoff_pow hN hH hq
  have hT2 : T ^ (2 * q) = (N / (H * Real.sqrt ell)) ^ 2 := by
    rw [mul_comm 2 q, Real.rpow_mul hT.le, hPow, Real.rpow_two]
  have hSqrtPow (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x) ^ (2 * q) = x ^ q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    congr 1
    ring
  have hHpow : H ^ (2 * q) * H ^ q = H ^ (3 * q) := by
    rw [← Real.rpow_add hH]
    congr 1
    ring
  change (Real.sqrt (N * H) * T ^ (1 - q)) ^ (2 * q) = H ^ (3 * q - 2) * ell ^ (q - 1) / N ^ (q - 2)
  rw [envelopeTruncation_balance hN hH hell hq]
  rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
    Real.mul_rpow (by positivity : 0 ≤ T * H * Real.sqrt H) (Real.sqrt_nonneg ell),
    Real.mul_rpow (mul_nonneg hT.le hH.le) (Real.sqrt_nonneg H),
    Real.mul_rpow hT.le hH.le, hSqrtPow H hH.le, hSqrtPow ell hell.le, hSqrtPow N hN.le]
  calc
    _ = T ^ (2 * q) * (H ^ (2 * q) * H ^ q) * ell ^ q / N ^ q := by ring
    _ = (N / (H * Real.sqrt ell)) ^ 2 * H ^ (3 * q) * ell ^ q / N ^ q := by rw [hT2, hHpow]
    _ = _ := by
      rw [div_pow, mul_pow, Real.sq_sqrt hell.le, Real.rpow_sub hH, Real.rpow_sub hell, Real.rpow_sub hN]
      simp only [Real.rpow_two, Real.rpow_one]
      field_simp [hN.ne', hH.ne', hell.ne', (Real.rpow_pos_of_pos hN q).ne']
      ring

/-- Restoring the intermediate observations is exactly a face-threshold
change on a positive retained denominator. -/
theorem restoredEnvelope_exceedance_iff {S Q Snew Qnew t : ℝ} (hQ : 0 < Q) (hQnew : 0 ≤ Qnew) :
    t < (S + Snew) / Real.sqrt (Q + Qnew) ↔
      t * Real.sqrt (1 + Qnew / Q) - Snew / Real.sqrt Q < S / Real.sqrt Q := by
  have hScale : 0 < Real.sqrt (1 + Qnew / Q) :=
    Real.sqrt_pos.mpr (by positivity)
  have hDen : Real.sqrt (Q + Qnew) = Real.sqrt Q * Real.sqrt (1 + Qnew / Q) := by
    rw [← Real.sqrt_mul hQ.le]
    congr 1
    rw [mul_add, mul_one, mul_div_cancel₀ _ hQ.ne']
  rw [hDen, lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hQ) hScale),
    sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (Real.sqrt_pos.mpr hQ)]
  rw [show t * (Real.sqrt Q * Real.sqrt (1 + Qnew / Q)) =
    t * Real.sqrt (1 + Qnew / Q) * Real.sqrt Q by ring]

/-- The new threshold in Appendix C.1 moves by at most `v h² + h`,
which is no more than `3 h / 2` on the typical event. -/
theorem restoredEnvelope_threshold_displacement {t ζ ξ v h : ℝ}
    (ht : |t| ≤ v) (hζ : |ζ| ≤ h) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ h ^ 2)
    (hTypical : (1 + v) * h ≤ 1 / 2) :
    |t * Real.sqrt (1 + ξ) - ζ - t| ≤ 3 * h / 2 := by
  have hv : 0 ≤ v := (abs_nonneg _).trans ht
  have hh : 0 ≤ h := (abs_nonneg _).trans hζ
  have hOne : 1 ≤ Real.sqrt (1 + ξ) := Real.one_le_sqrt.mpr (by linarith)
  have hRoot : Real.sqrt (1 + ξ) - 1 ≤ ξ := by
    have hle : Real.sqrt (1 + ξ) ≤ 1 + ξ :=
      (Real.sqrt_le_left (show 0 ≤ 1 + ξ by linarith)).2
        (by nlinarith only [hξ, sq_nonneg ξ])
    linarith
  have hProd : v * h ≤ 1 / 2 := by nlinarith only [hh, hTypical]
  calc
    |t * Real.sqrt (1 + ξ) - ζ - t| = |t * (Real.sqrt (1 + ξ) - 1) - ζ| := by
      congr 1
      ring
    _ ≤ |t * (Real.sqrt (1 + ξ) - 1)| + |ζ| := abs_sub _ _
    _ = |t| * (Real.sqrt (1 + ξ) - 1) + |ζ| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hOne)]
    _ ≤ v * h ^ 2 + h :=
      add_le_add (mul_le_mul ht (hRoot.trans hξ') (sub_nonneg.mpr hOne) hv) hζ
    _ ≤ 3 * h / 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hProd hh]

end

end ModerateDeviations
