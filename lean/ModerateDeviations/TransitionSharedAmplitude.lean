import ModerateDeviations.SharpnessActivation
import ModerateDeviations.MaximumReduction

/-! The shared random amplitude construction for the transition lower bound. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal

noncomputable section

/-- An exceptional mark scales every coordinate of an observation. Each
coordinate keeps its own independent fair sign even without a mark. -/
def sharedAmplitudeRow {d : ℕ} (a : ℝ) (s : ActivationRowState d) : Vector d :=
  fun j => activatedCoordinate s.1 (activationSign (s.2 j.succ)) a (activationSign (s.2 j.succ))

/-- Population standardization of the shared-amplitude rows. -/
def sharedAmplitudeNormalizedRow {d : ℕ} (p : ℝ≥0∞) (a : ℝ)
    (s : ActivationRowState d) : Vector d :=
  (activationSigma p a)⁻¹ • sharedAmplitudeRow a s

def sharedAmplitudeSampleRows {n d : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n)
    (s : Fin n → ActivationRowState d) : Vector d :=
  sharedAmplitudeNormalizedRow p a (s i)

theorem sharedAmplitudeRow_centered {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j : Fin d) :
    (∫ s, sharedAmplitudeRow a s j ∂activationRowLaw d p hp) = 0 := by
  have h (s : ActivationRowState d) :
      sharedAmplitudeRow a s j =
        if s.1 then a * activationSign (s.2 j.succ) else activationSign (s.2 j.succ) := by
    cases hs : s.1 <;> simp [sharedAmplitudeRow, activatedCoordinate, hs]
  simp_rw [h]
  rw [integral_activationRowLaw_split (fun e => a * activationSign (e j.succ))
    (fun e => activationSign (e j.succ)), integral_const_mul, integral_fairActivationSign]
  simp

theorem sharedAmplitudeRow_crossMoment {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j k : Fin d) :
    (∫ s, sharedAmplitudeRow a s j * sharedAmplitudeRow a s k ∂activationRowLaw d p hp) =
      if j = k then activationVariance p a else 0 := by
  have h (s : ActivationRowState d) :
      sharedAmplitudeRow a s j * sharedAmplitudeRow a s k =
        if s.1 then a ^ 2 * (activationSign (s.2 j.succ) * activationSign (s.2 k.succ))
        else activationSign (s.2 j.succ) * activationSign (s.2 k.succ) := by
    cases hs : s.1 <;> simp [sharedAmplitudeRow, activatedCoordinate, hs]
    ring
  simp_rw [h]
  rw [integral_activationRowLaw_split
    (fun e => a ^ 2 * (activationSign (e j.succ) * activationSign (e k.succ)))
    (fun e => activationSign (e j.succ) * activationSign (e k.succ)),
    integral_const_mul, integral_fairActivationSign_mul]
  by_cases hj : j = k <;> simp [hj, activationVariance]

theorem sharedAmplitudeNormalizedRow_centered {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j : Fin d) :
    (∫ s, sharedAmplitudeNormalizedRow p a s j ∂activationRowLaw d p hp) = 0 := by
  simp [sharedAmplitudeNormalizedRow, integral_const_mul, sharedAmplitudeRow_centered p hp a j]

theorem sharedAmplitudeNormalizedRow_crossMoment {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (hσ : 0 < activationSigma p a) (j k : Fin d) :
    (∫ s, sharedAmplitudeNormalizedRow p a s j * sharedAmplitudeNormalizedRow p a s k
      ∂activationRowLaw d p hp) = if j = k then 1 else 0 := by
  have h (s : ActivationRowState d) :
      sharedAmplitudeNormalizedRow p a s j * sharedAmplitudeNormalizedRow p a s k =
        (activationVariance p a)⁻¹ * (sharedAmplitudeRow a s j * sharedAmplitudeRow a s k) := by
    simp only [sharedAmplitudeNormalizedRow, activationSigma, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ((Real.sqrt (activationVariance p a))⁻¹) ^ 2 *
        (sharedAmplitudeRow a s j * sharedAmplitudeRow a s k) := by ring
      _ = _ := by rw [inv_pow, Real.sq_sqrt (activationVariance_nonneg hp a)]
  simp_rw [h, integral_const_mul, sharedAmplitudeRow_crossMoment p hp a j k]
  split_ifs
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mp hσ).ne'
  · exact mul_zero _

theorem sharedAmplitudeSample_observations {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) :
    Observations (activationSampleLaw n d p hp) (sharedAmplitudeSampleRows p a) := by
  have hMeas (i : Fin n) : Measurable (sharedAmplitudeSampleRows (d := d) p a i) :=
    measurable_of_finite _
  refine ⟨hn, hd, hMeas, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_copy_eval n (activationRowLaw d p hp)).comp
      (fun _ => sharedAmplitudeNormalizedRow p a) (fun _ => measurable_of_finite _)
  · intro i j
    exact (integral_copy_eval n (activationRowLaw d p hp) i (f := fun s =>
      sharedAmplitudeNormalizedRow p a s j) (measurable_of_finite _)).trans
      (sharedAmplitudeNormalizedRow_centered p hp a j)
  · intro i j
    exact (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp
      (hMeas i)).aestronglyMeasurable).mpr Integrable.of_finite
  · intro j
    have hr (i : Fin n) :
        (∫ s, sharedAmplitudeSampleRows p a i s j ^ 2 ∂activationSampleLaw n d p hp) = 1 := by
      simp only [pow_two]
      exact (integral_copy_eval n (activationRowLaw d p hp) i (f := fun s =>
        sharedAmplitudeNormalizedRow p a s j * sharedAmplitudeNormalizedRow p a s j)
        (measurable_of_finite _)).trans (by simp [sharedAmplitudeNormalizedRow_crossMoment p hp a hσ])
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hr, hn₀]

/-- The shared mark creates no marginal coordinate correlations. -/
theorem sharedAmplitudeSample_correlation {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) :
    correlation (activationSampleLaw n d p hp) (sharedAmplitudeSampleRows p a) = 1 := by
  classical
  let h := sharedAmplitudeSample_observations hn hd p hp a hσ
  have hRow (i : Fin n) (j k : Fin d) :
      (∫ s, sharedAmplitudeSampleRows p a i s j * sharedAmplitudeSampleRows p a i s k
        ∂activationSampleLaw n d p hp) = if j = k then 1 else 0 :=
    (integral_copy_eval n (activationRowLaw d p hp) i
      (f := fun s : ActivationRowState d => sharedAmplitudeNormalizedRow p a s j *
        sharedAmplitudeNormalizedRow p a s k) (measurable_of_finite _)).trans
      (sharedAmplitudeNormalizedRow_crossMoment p hp a hσ j k)
  ext j k
  rw [h.correlation_apply, Matrix.one_apply]
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [hRow, hn₀]

theorem sharedAmplitudeSample_gaussianTarget {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) :
    (sharedAmplitudeSample_observations hn hd p hp a hσ).gaussianTarget = standardGaussian d := by
  let h := sharedAmplitudeSample_observations hn hd p hp a hσ
  change gaussianLaw h.gaussianFactor = standardGaussian d
  have hG : h.gaussianFactor * h.gaussianFactor.transpose = 1 :=
    h.gaussianFactor_covariance.trans (sharedAmplitudeSample_correlation hn hd p hp a hσ)
  have hId : gaussianLaw (1 : Matrix (Fin d) (Fin d) ℝ) = standardGaussian d := by
    unfold gaussianLaw
    rw [show (1 : Matrix (Fin d) (Fin d) ℝ).mulVec = id from funext (fun x => Matrix.one_mulVec x), Measure.map_id]
  rw [← hId]
  apply gaussianLaw_eq_of_factor_covariance
  simpa only [Matrix.transpose_one, mul_one] using hG

private theorem sharedAmplitudeRow_norm {d : ℕ} (hd : 0 < d) (a : ℝ) (s : ActivationRowState d) :
    ‖sharedAmplitudeRow a s‖ = if s.1 then |a| else 1 := by
  let r := if s.1 then |a| else 1
  have hr : 0 ≤ r := by dsimp [r]; split <;> positivity
  have hCoord (j : Fin d) : ‖sharedAmplitudeRow a s j‖ = r := by
    have hs : |activationSign (s.2 j.succ)| = 1 := by
      cases h : s.2 j.succ <;> simp [activationSign, h]
    rw [Real.norm_eq_abs]
    cases h : s.1 <;> simp [sharedAmplitudeRow, activatedCoordinate, r, h, abs_mul, hs]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr (fun j => (hCoord j).le))
    ((hCoord ⟨0, hd⟩).symm.le.trans (norm_le_pi_norm _ _))

/-- The normalized envelope moment equals the manuscript's explicit budget. -/
theorem sharedAmplitudeNormalizedRow_envelopeMoment {d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a q : ℝ) (hσ : 0 < activationSigma p a) :
    (∫ s, ‖sharedAmplitudeNormalizedRow p a s‖ ^ q ∂activationRowLaw d p hp) =
      (1 - p.toReal + p.toReal * |a| ^ q) / (activationSigma p a) ^ q := by
  let σ := activationSigma p a
  have h (s : ActivationRowState d) :
      ‖sharedAmplitudeNormalizedRow p a s‖ ^ q =
        if s.1 then (|a| / σ) ^ q else (1 / σ) ^ q := by
    change ‖σ⁻¹ • sharedAmplitudeRow a s‖ ^ q = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ),
      sharedAmplitudeRow_norm hd a s]
    cases hs : s.1 <;> simp [hs, div_eq_inv_mul, σ]
  simp_rw [h]
  rw [integral_activationRowLaw_split (fun _ => (|a| / σ) ^ q) (fun _ => (1 / σ) ^ q)]
  simp only [integral_const, measureReal_univ_eq_one, one_smul]
  change (1 - p.toReal) * (1 / σ) ^ q + p.toReal * (|a| / σ) ^ q =
    (1 - p.toReal + p.toReal * |a| ^ q) / σ ^ q
  have hσ' : 0 < σ := hσ
  rw [Real.div_rpow (abs_nonneg a) hσ'.le, Real.div_rpow zero_le_one hσ'.le, Real.one_rpow]
  ring

/-- The exact common denominator before the population rescaling. -/
theorem sharedAmplitudeSample_sum_squares {n d : ℕ} (a : ℝ)
    (s : Fin n → ActivationRowState d) (j : Fin d) :
    (∑ i, sharedAmplitudeRow a (s i) j ^ 2) =
      (n : ℝ) - (activationSampleCount s : ℝ) + (activationSampleCount s : ℝ) * a ^ 2 :=
  activation_sum_squares (fun i => (s i).1) (fun i => activationSign ((s i).2 j.succ))
    (fun i k => activationSign ((s i).2 k.succ)) a
    (fun i => activationSign_sq ((s i).2 j.succ)) (fun i k => activationSign_sq ((s i).2 k.succ)) j

/-- The scalar normalizing factor cancels exactly in every column. -/
theorem selfNormalizedSum_sharedAmplitudeSampleRows {n d : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (a : ℝ) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (j : Fin d) :
    selfNormalizedSum (sharedAmplitudeSampleRows p a) s j =
      (∑ i, sharedAmplitudeRow a (s i) j) /
        Real.sqrt ((n : ℝ) - (activationSampleCount s : ℝ) + (activationSampleCount s : ℝ) * a ^ 2) := by
  let σ := activationSigma p a
  let Y : Fin n → ℝ := fun i => sharedAmplitudeRow a (s i) j
  let Q := ∑ i, Y i ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← sharedAmplitudeSample_sum_squares a s j]
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    sharedAmplitudeSampleRows, sharedAmplitudeNormalizedRow, empiricalSecondMoment,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_pow, ← Finset.mul_sum]
  change ((Real.sqrt (n : ℝ))⁻¹ * (σ⁻¹ * ∑ i, Y i)) /
    Real.sqrt ((1 / (n : ℝ)) * (σ⁻¹ ^ 2 * Q)) = (∑ i, Y i) / Real.sqrt Q
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hσ.le), Real.sqrt_div zero_le_one, Real.sqrt_one,
    one_div]
  by_cases hq : Real.sqrt Q = 0
  · simp [hq]
  · field_simp [hq, hσ.ne', (Real.sqrt_pos.mpr hnR).ne']
    dsimp only [σ]
    ring

/-- The expected count and amplitude used in the matching construction. -/
def sharedAmplitudeRate (n : ℕ) (B q x : ℝ) : ℝ :=
  B ^ q * (n : ℝ) ^ (1 - q / 2) * x ^ q

def sharedAmplitudeSpike (n : ℕ) (t x : ℝ) : ℝ := t * Real.sqrt n / x

/-- The normalized moment formula has the printed spike term. -/
theorem sharedAmplitude_rate_times_spike_rpow {n : ℕ} (hn : 0 < n) {B q x t : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) :
    (sharedAmplitudeRate n B q x / (n : ℝ)) * sharedAmplitudeSpike n t x ^ q = t ^ q * B ^ q := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold sharedAmplitudeRate sharedAmplitudeSpike
  rw [Real.div_rpow (by positivity) hx.le, Real.mul_rpow ht (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
  have hp : (n : ℝ) ^ (1 - q / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) * q) = (n : ℝ) := by
    rw [← Real.rpow_add hn', show (1 - q / 2) + (1 / 2 : ℝ) * q = 1 by ring, Real.rpow_one]
  have hxq : x ^ q ≠ 0 := (Real.rpow_pos_of_pos hx q).ne'
  calc
    _ = (t ^ q * B ^ q) *
      (((n : ℝ) ^ (1 - q / 2) * (n : ℝ) ^ ((1 / 2 : ℝ) * q)) / (n : ℝ)) *
      (x ^ q / x ^ q) := by ring
    _ = _ := by rw [hp, div_self hn'.ne', div_self hxq, mul_one, mul_one]

/-- Exact variance at the exceptional amplitude. -/
theorem sharedAmplitude_spike_variance {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞)
    {B q x t : ℝ} (hx : 0 < x) (hp : p.toReal = sharedAmplitudeRate n B q x / (n : ℝ)) :
    activationVariance p (sharedAmplitudeSpike n t x) =
      1 - sharedAmplitudeRate n B q x / (n : ℝ) + sharedAmplitudeRate n B q x * t ^ 2 / x ^ 2 := by
  unfold activationVariance sharedAmplitudeSpike
  rw [hp, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hx.ne', (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  ring

end

end ModerateDeviations
