import ModerateDeviations.Denominator
import ModerateDeviations.Multipliers
import ModerateDeviations.SignedContrasts
import ModerateDeviations.OrliczClipping

/-! Concentration of the signed contrasts of the actual Gaussian multiplier laws. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The diagonal encodes coordinates, the upper triangle sums, and the lower
triangle differences. Reversing a difference has no effect on its variance. -/
def sampleContrast {d : ℕ} (v : Fin d × Fin d) (x : Vector d) : ℝ :=
  if v.1 = v.2 then x v.1
  else if v.1 < v.2 then x v.1 + x v.2 else x v.1 - x v.2

private theorem measurable_sampleContrast {d : ℕ} (v : Fin d × Fin d) :
    Measurable (sampleContrast v) := by
  unfold sampleContrast
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).add (measurable_pi_apply _)
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- Quadratic form for the contrast encoded by `v`. -/
def sampleContrastVariance {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d × Fin d) : ℝ :=
  if v.1 = v.2 then R v.1 v.1
  else signedPairVariance R (if v.1 < v.2 then 1 else -1) v.1 v.2

private theorem sampleContrast_eq_signed {d : ℕ} (v : Fin d × Fin d)
    (hv : v.1 ≠ v.2) (x : Vector d) :
    sampleContrast v x = x v.1 + (if v.1 < v.2 then (1 : ℝ) else -1) * x v.2 := by
  unfold sampleContrast
  rw [if_neg hv]
  split_ifs <;> ring

private theorem signedPairVariance_comm {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (j k : Fin d) : signedPairVariance R s j k = signedPairVariance R s k j := by
  unfold signedPairVariance
  ring

/-- One test for each of `d²` indices is equivalent to the full signed contrast bound. -/
theorem signedContrastError_iff_sampleContrastVariance {d : ℕ}
    (S R : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    SignedContrastError S R δ ↔ ∀ v,
      |sampleContrastVariance S v - sampleContrastVariance R v| ≤
        δ * sampleContrastVariance R v := by
  constructor
  · intro h v
    unfold sampleContrastVariance
    by_cases heq : v.1 = v.2
    · simpa only [if_pos heq] using h.coordinate v.1
    · simp only [if_neg heq]
      split_ifs
      · exact h.pair _ _ heq _ (Or.inr rfl)
      · exact h.pair _ _ heq _ (Or.inl rfl)
  · intro h
    refine ⟨fun j => ?_, fun j k hjk s hs => ?_⟩
    · simpa [sampleContrastVariance] using h (j, j)
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · rcases hs with rfl | rfl
        · have hh := h (k, j)
          simpa [sampleContrastVariance, hjk.symm, not_lt_of_ge hjk'.le,
            signedPairVariance_comm _ (-1) k j] using hh
        · simpa [sampleContrastVariance, hjk, hjk'] using h (j, k)
      · rcases hs with rfl | rfl
        · simpa [sampleContrastVariance, hjk, not_lt_of_ge hkj'.le] using h (j, k)
        · have hh := h (k, j)
          simpa [sampleContrastVariance, hjk.symm, hkj',
            signedPairVariance_comm _ 1 k j] using hh

section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

omit [IsProbabilityMeasure μ] in
theorem Observations.sampleContrast_memLp (h : Observations μ X) (v : Fin d × Fin d)
    (i : Fin n) : MemLp (fun ω => sampleContrast v (X i ω)) 2 μ := by
  simp only [sampleContrast]
  split_ifs
  · exact h.squareIntegrable i _
  · exact (h.squareIntegrable i _).add (h.squareIntegrable i _)
  · exact (h.squareIntegrable i _).sub (h.squareIntegrable i _)

private theorem observationContrast_mean_zero (h : Observations μ X) (v : Fin d × Fin d)
    (i : Fin n) : (∫ ω, sampleContrast v (X i ω) ∂μ) = 0 := by
  have hint (j : Fin d) := (h.squareIntegrable i j).integrable (by norm_num)
  simp only [sampleContrast]
  split_ifs
  · exact h.centered i _
  · rw [integral_add (hint _) (hint _), h.centered, h.centered, add_zero]
  · rw [integral_sub (hint _) (hint _), h.centered, h.centered, sub_zero]

/-- The population contrast variance is its aggregate second moment. -/
theorem Observations.sampleContrastVariance_eq (h : Observations μ X) (v : Fin d × Fin d) :
    sampleContrastVariance (correlation μ X) v =
      (∑ i, ∫ ω, (sampleContrast v (X i ω)) ^ 2 ∂μ) / (n : ℝ) := by
  by_cases hv : v.1 = v.2
  · simp only [sampleContrastVariance, sampleContrast, if_pos hv, h.correlation_apply, pow_two]
    ring
  · let s : ℝ := if v.1 < v.2 then 1 else -1
    have hs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hExpand (i : Fin n) :
        (∫ ω, (sampleContrast v (X i ω)) ^ 2 ∂μ) =
          (∫ ω, X i ω v.1 ^ 2 ∂μ) + (∫ ω, X i ω v.2 ^ 2 ∂μ) +
            s * ((∫ ω, X i ω v.1 * X i ω v.2 ∂μ) + (∫ ω, X i ω v.2 * X i ω v.1 ∂μ)) := by
      have hprod (j k : Fin d) := (h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k)
      have hsq (j : Fin d) : Integrable (fun ω => X i ω j ^ 2) μ := by
        simpa only [pow_two] using hprod j j
      simp_rw [sampleContrast_eq_signed v hv]
      change (∫ ω, (X i ω v.1 + s * X i ω v.2) ^ 2 ∂μ) = _
      rw [show (fun ω => (X i ω v.1 + s * X i ω v.2) ^ 2) =
          (fun ω => (X i ω v.1 ^ 2 + X i ω v.2 ^ 2) +
            s * (X i ω v.1 * X i ω v.2 + X i ω v.2 * X i ω v.1)) by
              funext ω
              calc
                _ = X i ω v.1 ^ 2 + s ^ 2 * X i ω v.2 ^ 2 +
                    s * (X i ω v.1 * X i ω v.2 + X i ω v.2 * X i ω v.1) := by ring
                _ = _ := by rw [hs, one_mul]]
      let a : Ω → ℝ := fun ω => X i ω v.1 ^ 2
      let b : Ω → ℝ := fun ω => X i ω v.2 ^ 2
      let c : Ω → ℝ := fun ω => X i ω v.1 * X i ω v.2
      let e : Ω → ℝ := fun ω => X i ω v.2 * X i ω v.1
      change (∫ ω, ((a + b) + s • (c + e)) ω ∂μ) = _
      calc
        _ = (∫ ω, (a + b) ω ∂μ) + (∫ ω, (s • (c + e)) ω ∂μ) :=
          integral_add (f := a + b) (g := s • (c + e)) ((hsq v.1).add (hsq v.2))
            (((hprod v.1 v.2).add (hprod v.2 v.1)).smul s)
        _ = _ := by
          have ha : (∫ ω, (a + b) ω ∂μ) = (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) :=
            integral_add (f := a) (g := b) (hsq v.1) (hsq v.2)
          have hc : (∫ ω, (c + e) ω ∂μ) = (∫ ω, c ω ∂μ) + (∫ ω, e ω ∂μ) :=
            integral_add (f := c) (g := e) (hprod v.1 v.2) (hprod v.2 v.1)
          have hm : (∫ ω, (s • (c + e)) ω ∂μ) = s * (∫ ω, (c + e) ω ∂μ) :=
            integral_smul s (c + e)
          exact congrArg₂ (· + ·) ha (hm.trans (congrArg (s * ·) hc))
    simp only [sampleContrastVariance, if_neg hv, signedPairVariance, h.correlation_apply]
    simp_rw [hExpand]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pow_two, s]
    ring

/-- Every zero population contrast vanishes in every observation almost surely. -/
theorem Observations.ae_sampleContrast_eq_zero (h : Observations μ X) :
    ∀ᵐ ω ∂μ, ∀ v, sampleContrastVariance (correlation μ X) v = 0 →
      ∀ i, sampleContrast v (X i ω) = 0 := by
  rw [ae_all_iff]
  intro v
  by_cases hv : sampleContrastVariance (correlation μ X) v = 0
  · let m (i : Fin n) := ∫ ω, sampleContrast v (X i ω) ^ 2 ∂μ
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.sampleSize; omega)
    have hsum : ∑ i, m i = 0 := (div_eq_zero_iff.mp ((h.sampleContrastVariance_eq v).symm.trans hv)).resolve_right hn
    have hm0 (i : Fin n) : m i = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _))).mp
        hsum i (Finset.mem_univ i)
    have hae (i : Fin n) : ∀ᵐ ω ∂μ, sampleContrast v (X i ω) = 0 := by
      have hi := h.sampleContrast_memLp v i
      have hiSq : Integrable (fun ω => sampleContrast v (X i ω) ^ 2) μ := by
        simpa only [pow_two] using hi.integrable_mul hi
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hiSq).mp (hm0 i)]
        with ω hω
      exact sq_eq_zero_iff.mp hω
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    exact fun _ => hω
  · exact ae_of_all _ (fun _ hv' => (hv hv').elim)

end Observations

/-- Empirical first moment of a scalar sample. -/
def scalarSampleMean {n : ℕ} (Z : Fin n → ℝ) : ℝ :=
  (∑ i, Z i) / (n : ℝ)

/-- Empirical raw second moment of a scalar sample. -/
def scalarSampleSecondMoment {n : ℕ} (Z : Fin n → ℝ) : ℝ :=
  (∑ i, (Z i) ^ 2) / (n : ℝ)

private theorem scalarCenteredSecondMoment {n : ℕ} (hn : n ≠ 0) (Z : Fin n → ℝ) :
    scalarSampleSecondMoment (fun i => Z i - scalarSampleMean Z) =
      scalarSampleSecondMoment Z - (scalarSampleMean Z) ^ 2 := by
  unfold scalarSampleSecondMoment
  have hExpand (z : ℝ) : (z - scalarSampleMean Z) ^ 2 =
      z ^ 2 - z * (2 * scalarSampleMean Z) + (scalarSampleMean Z) ^ 2 := by ring
  simp_rw [hExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold scalarSampleMean
  field_simp [Nat.cast_ne_zero.mpr hn] <;> ring

private theorem multiplierCovariance_eq {n d : ℕ} (centered : Bool)
    (sample : Fin n → Vector d) (j k : Fin d) :
    covariance (multiplierLaw centered false sample) id j k =
      (∑ i, multiplierResidual centered sample i j * multiplierResidual centered sample i k) /
        (n : ℝ) := by
  rw [multiplierLaw_covariance]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, multiplierCoefficients, multiplierDenominator,
    Bool.false_eq_true, if_false, div_mul_div_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_div]

/-- The contrast variance of the conditional multiplier law is its empirical
second moment; centering subtracts the square of the empirical mean. -/
theorem multiplierLaw_sampleContrastVariance {n d : ℕ} (hn : n ≠ 0) (centered : Bool)
    (sample : Fin n → Vector d) (v : Fin d × Fin d) :
    sampleContrastVariance (covariance (multiplierLaw centered false sample) id) v =
      scalarSampleSecondMoment (fun i => sampleContrast v (sample i)) -
        if centered then scalarSampleMean (fun i => sampleContrast v (sample i)) ^ 2 else 0 := by
  have hr (i : Fin n) : sampleContrast v (fun j => multiplierResidual centered sample i j) =
      sampleContrast v (sample i) -
        if centered then scalarSampleMean (fun k => sampleContrast v (sample k)) else 0 := by
    cases centered
    · simp [multiplierResidual]
    · unfold sampleContrast scalarSampleMean multiplierResidual multiplierSampleMean
      simp only [if_true]
      split_ifs <;> simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv] <;> ring
  have hvar :
      sampleContrastVariance (covariance (multiplierLaw centered false sample) id) v =
        scalarSampleSecondMoment
          (fun i => sampleContrast v (fun j => multiplierResidual centered sample i j)) := by
    unfold sampleContrastVariance scalarSampleSecondMoment
    by_cases hv : v.1 = v.2
    · simp only [sampleContrast, if_pos hv, multiplierCovariance_eq, pow_two]
    · simp only [if_neg hv, signedPairVariance, multiplierCovariance_eq, sampleContrast_eq_signed v hv,
        div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
  rw [hvar]
  simp_rw [hr]
  cases centered
  · simp
  · simpa using scalarCenteredSecondMoment hn (fun i => sampleContrast v (sample i))

/-- The same scalar contrast in population standard-deviation units. -/
def standardizedSampleContrast {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (v : Fin d × Fin d) (i : Fin n) (ω : Ω) : ℝ :=
  sampleContrast v (X i ω) / Real.sqrt (sampleContrastVariance (correlation μ X) v)

section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- A population contrast variance is nonnegative, including degenerate contrasts. -/
theorem Observations.sampleContrastVariance_nonneg (h : Observations μ X)
    (v : Fin d × Fin d) : 0 ≤ sampleContrastVariance (correlation μ X) v := by
  rw [h.sampleContrastVariance_eq]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _)))
    (Nat.cast_nonneg n)

private theorem Observations.standardizedSampleContrast_properties (h : Observations μ X)
    (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance (correlation μ X) v) :
    let Z := standardizedSampleContrast μ X v
    (∀ i, Measurable (Z i)) ∧ iIndepFun Z μ ∧
      (∀ i, (∫ ω, Z i ω ∂μ) = 0) ∧ (∀ i, MemLp (Z i) 2 μ) ∧
      (1 / (n : ℝ)) * (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) = 1 := by
  let σ := Real.sqrt (sampleContrastVariance (correlation μ X) v)
  let f : Vector d → ℝ := fun x => sampleContrast v x / σ
  have hf : Measurable f := (measurable_sampleContrast v).div_const _
  refine ⟨fun i => hf.comp (h.measurable i), h.independent.comp (fun _ => f) (fun _ => hf),
    fun i => ?_, fun i => ?_, ?_⟩
  · change (∫ ω, sampleContrast v (X i ω) / σ ∂μ) = 0
    rw [integral_div, observationContrast_mean_zero h v i, zero_div]
  · change MemLp (fun ω => sampleContrast v (X i ω) / σ) 2 μ
    simpa only [div_eq_mul_inv, mul_comm] using (h.sampleContrast_memLp v i).const_mul σ⁻¹
  · simp only [standardizedSampleContrast, div_pow, Real.sq_sqrt hv.le, integral_div,
      ← Finset.sum_div, one_div]
    rw [mul_div_assoc', mul_comm (n : ℝ)⁻¹, ← div_eq_mul_inv, ← h.sampleContrastVariance_eq,
      div_self hv.ne']

private theorem scalarMoments_scale {n : ℕ} (hn : n ≠ 0) (Z : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    scalarSampleSecondMoment Z = σ ^ 2 * scalarSampleSecondMoment (fun i => Z i / σ) ∧
      scalarSampleMean Z = σ * scalarSampleMean (fun i => Z i / σ) := by
  constructor
  · simp only [scalarSampleSecondMoment, div_pow, ← Finset.sum_div]
    field_simp [hσ, Nat.cast_ne_zero.mpr hn] <;> ring
  · simp only [scalarSampleMean, ← Finset.sum_div]
    field_simp [hσ, Nat.cast_ne_zero.mpr hn] <;> ring

/-- Contrast-specific scalar moment bounds transfer to one common covariance
bound for the raw and centered Gaussian multiplier laws. -/
theorem Observations.multiplier_sampleContrast_tail_of_scalar_tails (h : Observations μ X)
    {A M : Fin d × Fin d → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hScalar : ∀ v, 0 < sampleContrastVariance (correlation μ X) v →
      μ.real {ω | A v < |scalarSampleSecondMoment (fun i => standardizedSampleContrast μ X v i ω) - 1|} ≤ b ∧
      μ.real {ω | M v < scalarSampleMean (fun i => standardizedSampleContrast μ X v i ω) ^ 2} ≤ b) :
    μ.real {ω | ¬ ∀ (centered : Bool) v,
      |sampleContrastVariance (covariance (multiplierLaw centered false (fun i => X i ω)) id) v -
        sampleContrastVariance (correlation μ X) v| ≤
        (A v + M v) * sampleContrastVariance (correlation μ X) v} ≤ 2 * (d : ℝ) ^ 2 * b := by
  let Q (v : Fin d × Fin d) : Set Ω := {ω | 0 < sampleContrastVariance (correlation μ X) v ∧
    A v < |scalarSampleSecondMoment (fun i => standardizedSampleContrast μ X v i ω) - 1|}
  let P (v : Fin d × Fin d) : Set Ω := {ω | 0 < sampleContrastVariance (correlation μ X) v ∧
    M v < scalarSampleMean (fun i => standardizedSampleContrast μ X v i ω) ^ 2}
  let E : Set Ω := {ω | ¬ ∀ (centered : Bool) v,
    |sampleContrastVariance (covariance (multiplierLaw centered false (fun i => X i ω)) id) v -
      sampleContrastVariance (correlation μ X) v| ≤
      (A v + M v) * sampleContrastVariance (correlation μ X) v}
  let U : Set Ω := ⋃ v, Q v ∪ P v
  have hSubset : ∀ᵐ ω ∂μ, ω ∈ E → ω ∈ U := by
    filter_upwards [h.ae_sampleContrast_eq_zero] with ω hZero
    intro hBad
    by_contra hω
    apply hBad
    intro centered v
    have hn : n ≠ 0 := by have := h.sampleSize; omega
    rw [multiplierLaw_sampleContrastVariance hn]
    rcases (h.sampleContrastVariance_nonneg v).eq_or_lt with hv | hv
    · simp [hZero v hv.symm, hv.symm, scalarSampleSecondMoment, scalarSampleMean]
    · have hNotQ : ω ∉ Q v := fun hq => hω (Set.mem_iUnion.mpr ⟨v, Or.inl hq⟩)
      have hNotP : ω ∉ P v := fun hp => hω (Set.mem_iUnion.mpr ⟨v, Or.inr hp⟩)
      have ha : |scalarSampleSecondMoment (fun i => standardizedSampleContrast μ X v i ω) - 1| ≤ A v :=
        le_of_not_gt (fun ha' => hNotQ ⟨hv, ha'⟩)
      have hm : scalarSampleMean (fun i => standardizedSampleContrast μ X v i ω) ^ 2 ≤ M v :=
        le_of_not_gt (fun hm' => hNotP ⟨hv, hm'⟩)
      have hm₀ : 0 ≤ M v := (sq_nonneg _).trans hm
      let R := sampleContrastVariance (correlation μ X) v
      let Z := fun i => standardizedSampleContrast μ X v i ω
      obtain ⟨hSq, hMean⟩ := scalarMoments_scale hn (fun i => sampleContrast v (X i ω))
        (Real.sqrt_pos.mpr hv).ne'
      change scalarSampleSecondMoment (fun i => sampleContrast v (X i ω)) =
        Real.sqrt R ^ 2 * scalarSampleSecondMoment Z at hSq
      change scalarSampleMean (fun i => sampleContrast v (X i ω)) = Real.sqrt R * scalarSampleMean Z at hMean
      rw [Real.sq_sqrt hv.le] at hSq
      cases centered
      · simp only [Bool.false_eq_true, if_false, sub_zero, hSq]
        change |R * scalarSampleSecondMoment Z - R| ≤ (A v + M v) * R
        rw [show R * scalarSampleSecondMoment Z - R = R * (scalarSampleSecondMoment Z - 1) by ring,
          abs_mul, abs_of_nonneg hv.le]
        exact (mul_le_mul_of_nonneg_left ha hv.le).trans (by nlinarith [mul_nonneg hm₀ hv.le])
      · simp only [if_true, hSq, hMean, mul_pow, Real.sq_sqrt (show 0 ≤ R from hv.le)]
        change |R * scalarSampleSecondMoment Z - R * scalarSampleMean Z ^ 2 - R| ≤ (A v + M v) * R
        rw [← mul_sub, show R * (scalarSampleSecondMoment Z - scalarSampleMean Z ^ 2) - R =
          R * (scalarSampleSecondMoment Z - scalarSampleMean Z ^ 2 - 1) by ring,
          abs_mul, abs_of_nonneg hv.le]
        have ht : |scalarSampleSecondMoment Z - scalarSampleMean Z ^ 2 - 1| ≤ A v + M v := by
          rw [sub_right_comm]
          calc
            _ ≤ |scalarSampleSecondMoment Z - 1| + |scalarSampleMean Z ^ 2| := by
              simpa only [sub_zero, zero_sub, abs_neg] using
                abs_sub_le (scalarSampleSecondMoment Z - 1) 0 (scalarSampleMean Z ^ 2)
            _ = |scalarSampleSecondMoment Z - 1| + scalarSampleMean Z ^ 2 :=
              congrArg (|scalarSampleSecondMoment Z - 1| + ·) (abs_of_nonneg (sq_nonneg (scalarSampleMean Z)))
            _ ≤ _ := add_le_add ha hm
        exact (mul_le_mul_of_nonneg_left ht hv.le).trans_eq (mul_comm _ _)
  change μ.real E ≤ _
  calc
    _ ≤ μ.real U := ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono_ae hSubset)
    _ ≤ ∑ v, μ.real (Q v ∪ P v) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d × Fin d, (b + b) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : 0 < sampleContrastVariance (correlation μ X) v
      · obtain ⟨hQ, hP⟩ := hScalar v hv
        exact (measureReal_union_le _ _).trans (by simpa only [Q, P, hv, true_and] using add_le_add hQ hP)
      · simp [Q, P, hv, add_nonneg hb hb]
    _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul] <;> ring

/-- Separate scalar second-moment and squared-mean bounds transfer to a common
probability bound for the raw and centered Gaussian multiplier covariances. -/
theorem Observations.multiplier_signedContrast_tail_of_scalar_tails (h : Observations μ X)
    {A M b : ℝ} (hb : 0 ≤ b)
    (hScalar : ∀ v, 0 < sampleContrastVariance (correlation μ X) v →
      μ.real {ω | A < |scalarSampleSecondMoment (fun i => standardizedSampleContrast μ X v i ω) - 1|} ≤ b ∧
      μ.real {ω | M < scalarSampleMean (fun i => standardizedSampleContrast μ X v i ω) ^ 2} ≤ b) :
    μ.real {ω | ¬ ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) (A + M)} ≤ 2 * (d : ℝ) ^ 2 * b := by
  simpa only [signedContrastError_iff_sampleContrastVariance] using
    h.multiplier_sampleContrast_tail_of_scalar_tails (A := fun _ => A) (M := fun _ => M) hb hScalar

/-- The confidence parameter for the `d²` contrasts and the two scalar bounds. -/
def signedContrastConfidence (d : ℕ) (u : ℝ) : ℝ := Real.log (2 * (d : ℝ) ^ 2) + u

omit [IsProbabilityMeasure μ] in
theorem signedContrastConfidence_pos (h : Observations μ X) {u : ℝ} (hu : 0 < u) :
    0 < signedContrastConfidence d u := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (d : ℝ) ^ 2 by nlinarith)
  unfold signedContrastConfidence
  linarith

omit [IsProbabilityMeasure μ] in
theorem signedContrastConfidence_probability (h : Observations μ X) (u : ℝ) :
    2 * (d : ℝ) ^ 2 * (2 * Real.exp (-signedContrastConfidence d u)) = 2 * Real.exp (-u) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr h.dimension
  unfold signedContrastConfidence
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- Bernstein's explicit radius for the raw and centered covariances under a
uniform bound on the standardized scalar contrasts. -/
def boundedSignedContrastRadius (K : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  empiricalSecondMomentRadius K n t + (ordinarySumRadius K n t / Real.sqrt (n : ℝ)) ^ 2

/-- Bernstein's bounds for the empirical raw second moment and the squared
sample mean of one nondegenerate standardized contrast. -/
theorem Observations.scalarContrast_bernstein (h : Observations μ X)
    (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance (correlation μ X) v)
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, |standardizedSampleContrast μ X v i ω| ≤ K) :
    let Z := standardizedSampleContrast μ X v
    μ.real {ω | empiricalSecondMomentRadius K n t < |scalarSampleSecondMoment (fun i => Z i ω) - 1|} ≤
        2 * Real.exp (-t) ∧
      μ.real {ω | (ordinarySumRadius K n t / Real.sqrt (n : ℝ)) ^ 2 < scalarSampleMean (fun i => Z i ω) ^ 2} ≤
        2 * Real.exp (-t) := by
  let Z := standardizedSampleContrast μ X v
  rcases h.standardizedSampleContrast_properties v hv with ⟨hZm, hZi, hZC, hZLp, hZa⟩
  let Y : Fin n → Ω → Vector 1 := fun i ω _ => Z i ω
  have hY : Observations μ Y := ⟨h.sampleSize, by decide,
    fun i => measurable_pi_lambda _ (fun _ => hZm i),
    hZi.comp (fun _ z (_ : Fin 1) => z) (fun _ => measurable_pi_lambda _ (fun _ => measurable_id)),
    fun i _ => hZC i, fun i _ => hZLp i, fun _ => hZa⟩
  have hYB (i : Fin n) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ K := by
    filter_upwards [hEnvelope i] with ω hω
    rw [pi_norm_le_iff_of_nonneg hK]
    exact fun _ => by simpa only [Y, Z, Real.norm_eq_abs] using hω
  have hQ (ω : Ω) : empiricalSecondMoment Y ω 0 = scalarSampleSecondMoment (fun i => Z i ω) := by
    simp only [empiricalSecondMoment, scalarSampleSecondMoment, Y, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one]
  refine ⟨by simpa only [hQ] using hY.empiricalSecondMoment_coordinate_tail hK hYB ht 0, ?_⟩
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.sampleSize; omega)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn
  have hW (ω : Ω) : ordinarySum Y ω 0 = Real.sqrt (n : ℝ) * scalarSampleMean (fun i => Z i ω) := by
    simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, scalarSampleMean, Y]
    have he := Real.mul_self_sqrt hn.le
    field_simp [hs.ne', hn.ne']
    nlinarith only [congrArg (fun b : ℝ => b * (∑ i, Z i ω)) he]
  apply (measureReal_mono ?_).trans (hY.ordinarySum_coordinate_tail hK hYB ht 0)
  intro ω hω
  have he : ordinarySumRadius K n t / Real.sqrt (n : ℝ) < |scalarSampleMean (fun i => Z i ω)| := by
    by_contra hh
    have habs : |scalarSampleMean (fun i => Z i ω)| ≤ ordinarySumRadius K n t / Real.sqrt (n : ℝ) :=
      le_of_not_gt hh
    have hle := pow_le_pow_left₀ (abs_nonneg (scalarSampleMean (fun i => Z i ω))) habs 2
    exact (not_lt_of_ge (by simpa only [sq_abs] using hle)) hω
  change ordinarySumRadius K n t < |ordinarySum Y ω 0|
  rw [hW, abs_mul, abs_of_pos hs, mul_comm]
  exact (div_lt_iff₀ hs).mp he

/-- Actual multiplier contrast concentration for bounded standardized contrasts.
The bound holds for the raw and centered laws on one common event. -/
theorem Observations.multiplier_signedContrast_tail_bounded (h : Observations μ X)
    {K u : ℝ} (hK : 0 ≤ K) (hu : 0 < u)
    (hEnvelope : ∀ v, 0 < sampleContrastVariance (correlation μ X) v →
      ∀ i, ∀ᵐ ω ∂μ, |standardizedSampleContrast μ X v i ω| ≤ K) :
    μ.real {ω | ¬ ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) (boundedSignedContrastRadius K n (signedContrastConfidence d u))} ≤
      2 * Real.exp (-u) := by
  unfold boundedSignedContrastRadius
  rw [← signedContrastConfidence_probability h u]
  apply h.multiplier_signedContrast_tail_of_scalar_tails (by positivity)
  intro v hv
  exact h.scalarContrast_bernstein v hv hK (signedContrastConfidence_pos h hu) (hEnvelope v hv)

end Observations

/-- Scalar concentration input in the standardized unit-variance model. The
second-moment inequality is the centered-square sub-Weibull sum estimate;
the mean inequality is Bernstein at confidence parameters `t ≤ 2n`. -/
def SubWeibullContrastConcentrationInput (K γ C : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (Z : Fin n → Ω → ℝ),
    2 ≤ n → (∀ i, Measurable (Z i)) → iIndepFun Z μ →
    (∀ i, (∫ ω, Z i ω ∂μ) = 0) → (∀ i, MemLp (Z i) 2 μ) →
    (1 / (n : ℝ)) * (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) = 1 →
    (∀ i, OrliczMomentBound μ (Z i) K γ) → ∀ t : ℝ, 1 ≤ t → t ≤ 2 * (n : ℝ) →
    (μ.real {ω | C * (Real.sqrt (t / (n : ℝ)) + t ^ (2 / γ) / (n : ℝ)) <
      |scalarSampleSecondMoment (fun i => Z i ω) - 1|} ≤ 2 * Real.exp (-t)) ∧
    (μ.real {ω | C * (t / (n : ℝ)) < scalarSampleMean (fun i => Z i ω) ^ 2} ≤ 2 * Real.exp (-t))

/-- The confidence scale `log(e d) + u` in Section 3.1. -/
def signedContrastLogScale (d : ℕ) (u : ℝ) : ℝ := Real.log (Real.exp 1 * (d : ℝ)) + u

theorem signedContrastConfidence_le {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 1 ≤ u) :
    signedContrastConfidence d u ≤ 2 * signedContrastLogScale d u := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [signedContrastConfidence, signedContrastLogScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (pow_ne_zero 2 hd'.ne'), Real.log_pow, Real.log_mul (Real.exp_ne_zero _) hd'.ne', Real.log_exp]
  norm_num
  have hl : Real.log 2 ≤ (2 : ℝ) := Real.log_le_sub_one_of_pos (by norm_num) |>.trans (by norm_num)
  linarith

/-- Section 3.1's sub-Weibull rate for the two actual unstandardized Gaussian
multiplier laws on a single event, conditional on the one-dimensional
concentration input. The coefficient is uniform over all contrasts. -/
theorem Observations.multiplier_signedContrast_tail_subWeibull_of_input
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K γ C u : ℝ} (hγ : 1 ≤ γ) (hC : 0 ≤ C) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hInput : SubWeibullContrastConcentrationInput K γ C)
    (hEnvelope : ∀ v, 0 < sampleContrastVariance (correlation μ X) v →
      ∀ i, OrliczMomentBound μ (standardizedSampleContrast μ X v i) K γ) :
    let L := signedContrastLogScale d u
    μ.real {ω | ¬ ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) (4 * C * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ)))} ≤
      2 * Real.exp (-u) := by
  let L := signedContrastLogScale d u
  let t := signedContrastConfidence d u
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have ht : 1 ≤ t := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (d : ℝ) ^ 2 by nlinarith)
    exact hu.trans (le_add_of_nonneg_left hl)
  have htL : t ≤ 2 * L := signedContrastConfidence_le h.dimension hu
  have htN : t ≤ 2 * (n : ℝ) := htL.trans (by linarith only [hL])
  have hL₀ : 0 ≤ L := by linarith only [ht, htL]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.sampleSize; omega)
  have hx₀ : 0 ≤ L / (n : ℝ) := div_nonneg hL₀ hn.le
  have hx₁ : L / (n : ℝ) ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using hL)
  have hs₁ : Real.sqrt (L / (n : ℝ)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hx₁
  have hsmall : L / (n : ℝ) ≤ Real.sqrt (L / (n : ℝ)) := by
    simpa only [← pow_two, Real.sq_sqrt hx₀, mul_one] using
      mul_le_mul_of_nonneg_left hs₁ (Real.sqrt_nonneg (L / (n : ℝ)))
  have htdiv : t / (n : ℝ) ≤ 2 * (L / (n : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right htL hn.le
  have hroot : Real.sqrt (t / (n : ℝ)) ≤ 2 * Real.sqrt (L / (n : ℝ)) := by
    have ht' : t / (n : ℝ) ≤ 4 * (L / (n : ℝ)) := htdiv.trans (by linarith only [hx₀])
    calc
      _ ≤ Real.sqrt (4 * (L / (n : ℝ))) := Real.sqrt_le_sqrt ht'
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by norm_num]
  have hpow : t ^ (2 / γ) / (n : ℝ) ≤ 4 * (L ^ (2 / γ) / (n : ℝ)) := by
    have hγ₀ : 0 < γ := by linarith
    have hEx : 2 / γ ≤ (2 : ℝ) := (div_le_iff₀ hγ₀).mpr (by linarith only [hγ])
    have h2 : (2 : ℝ) ^ (2 / γ) ≤ 4 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hEx
      exact hh.trans_eq (by rw [Real.rpow_two]; norm_num)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn.le
    calc
      _ ≤ (2 * L) ^ (2 / γ) := Real.rpow_le_rpow (by linarith only [ht]) htL (by positivity)
      _ = (2 : ℝ) ^ (2 / γ) * L ^ (2 / γ) := Real.mul_rpow (by norm_num) hL₀
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL₀ _)
  let A := C * (Real.sqrt (t / (n : ℝ)) + t ^ (2 / γ) / (n : ℝ))
  let M := C * (t / (n : ℝ))
  have hRadius : A + M ≤ 4 * C * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ)) := by
    have hm : t / (n : ℝ) ≤ 2 * Real.sqrt (L / (n : ℝ)) :=
      htdiv.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
    dsimp only [A, M]
    rw [← mul_add, mul_comm 4 C, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [hroot, hpow, hm]
  have hTails := h.multiplier_signedContrast_tail_of_scalar_tails (A := A) (M := M)
    (b := 2 * Real.exp (-t)) (by positivity) (fun v hv => by
      rcases h.standardizedSampleContrast_properties v hv with ⟨hZm, hZi, hZC, hZLp, hZa⟩
      exact hInput μ (standardizedSampleContrast μ X v) h.sampleSize hZm hZi hZC hZLp hZa
        (hEnvelope v hv) t ht htN)
  rw [signedContrastConfidence_probability h u] at hTails
  apply (measureReal_mono ?_).trans hTails
  intro ω hω hSmall
  apply hω
  intro centered
  apply (signedContrastError_iff_sampleContrastVariance _ _ _).mpr
  intro v
  have hv := (signedContrastError_iff_sampleContrastVariance _ _ _).mp (hSmall centered) v
  exact hv.trans (mul_le_mul_of_nonneg_right hRadius (h.sampleContrastVariance_nonneg v))

end

end ModerateDeviations
