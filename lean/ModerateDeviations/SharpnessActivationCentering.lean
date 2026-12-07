import ModerateDeviations.SharpnessActivationPatterns
import ModerateDeviations.SharpnessMultiplierCentering
import ModerateDeviations.SharpnessMultiplierProbability
import GenericChaining.GaussianMinoration

/-!
# Centering the multiplier rows in the activation example

The inactive common-sign sum controls all column means. Combined with
the exact shared sum of squares, it gives a common centering radius
for the actual sample.
-/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal Topology

noncomputable section

private def activationInactiveRow {d : ℕ} (s : ActivationRowState d) : ℝ :=
  if s.1 then 0 else activationSign (s.2 0)

/-- The common sign sum over the inactive observations. -/
def activationSampleInactiveSignSum {n d : ℕ} (s : Fin n → ActivationRowState d) : ℝ :=
  ∑ i, activationInactiveRow (s i)

private theorem activationSampleInactiveSignSum_eq_filter {n d : ℕ}
    (s : Fin n → ActivationRowState d) :
    activationSampleInactiveSignSum s =
      ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0) := by
  rw [activationSampleInactiveSignSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases h : (s i).1 <;> simp [activationInactiveRow, h]

private theorem activationInactiveRow_mean {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) :
    (∫ s : ActivationRowState d, activationInactiveRow s ∂activationRowLaw d p hp) = 0 := by
  have hSign : (∫ s : Fin (d + 1) → Bool, activationSign (s 0)
      ∂activationPatternLaw (d + 1)) = 0 := by
    change (∫ s : Fin (d + 1) → Bool, activationSign (s 0) ∂copyMeasure (d + 1)
      (PMF.uniformOfFintype Bool).toMeasure) = 0
    rw [integral_copy_eval _ _ 0 (measurable_of_finite activationSign),
      PMF.integral_eq_sum, Fintype.sum_bool]
    norm_num [activationSign, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul]
  rw [activationRowLaw, integral_prod _ Integrable.of_finite]
  have h (b : Bool) : (∫ e : Fin (d + 1) → Bool, activationInactiveRow (b, e)
      ∂activationPatternLaw (d + 1)) = 0 := by
    cases b <;> simp [activationInactiveRow, hSign]
  simp_rw [h]
  exact integral_zero _ _

/-- The inactive sign sum is centered under the actual independent sample law. -/
theorem activationSampleInactiveSignSum_mean {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) :
    (∫ s : Fin n → ActivationRowState d, activationSampleInactiveSignSum s
      ∂activationSampleLaw n d p hp) = 0 := by
  change (∫ s : Fin n → ActivationRowState d, ∑ i, activationInactiveRow (s i)
    ∂activationSampleLaw n d p hp) = 0
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have h (i : Fin n) :
      (∫ s, activationInactiveRow (s i) ∂activationSampleLaw n d p hp) = 0 :=
    (integral_copy_eval n (activationRowLaw d p hp) i
      (measurable_of_finite activationInactiveRow)).trans (activationInactiveRow_mean p hp)
  simp only [h, Finset.sum_const_zero]

/-- Each inactive summand has variance at most one and the summands are
independent under the actual sample law. -/
theorem activationSampleInactiveSignSum_variance_le {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) :
    variance (activationSampleInactiveSignSum (n := n) (d := d))
      (activationSampleLaw n d p hp) ≤ (n : ℝ) := by
  let μ := activationSampleLaw n d p hp
  let I : Fin n → (Fin n → ActivationRowState d) → ℝ := fun i s => activationInactiveRow (s i)
  have hI (i : Fin n) : MemLp (I i) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr Integrable.of_finite
  have hIndep : iIndepFun I μ :=
    (iIndepFun_copy_eval n (activationRowLaw d p hp)).comp
      (fun _ => activationInactiveRow) (fun _ => measurable_of_finite _)
  have hMean (i : Fin n) : ∫ s, I i s ∂μ = 0 :=
    (integral_copy_eval n (activationRowLaw d p hp) i
      (measurable_of_finite activationInactiveRow)).trans (activationInactiveRow_mean p hp)
  have hVar (i : Fin n) : variance (I i) μ ≤ 1 := by
    rw [variance_def' (hI i), hMean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    calc
      _ ≤ ∫ _ : Fin n → ActivationRowState d, (1 : ℝ) ∂μ := by
        apply integral_mono Integrable.of_finite (integrable_const _)
        intro s
        change activationInactiveRow (s i) ^ 2 ≤ 1
        cases h : (s i).1 <;> simp [activationInactiveRow, h, activationSign_sq]
      _ = _ := by simp
  rw [show activationSampleInactiveSignSum (n := n) (d := d) = ∑ i : Fin n, I i by
    funext s
    simp only [activationSampleInactiveSignSum, Finset.sum_apply, I]]
  change variance (∑ i : Fin n, I i) μ ≤ _
  rw [IndepFun.variance_sum (fun i _ => hI i) (fun i _ j _ hij => hIndep.indepFun hij)]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hVar i)
    _ = _ := by simp

/-- Chebyshev's inequality for the actual inactive sign sum. -/
theorem activationSampleInactiveSignSum_deviation_le {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (activationSampleLaw n d p hp).real {s | t ≤ |activationSampleInactiveSignSum s|} ≤
      (n : ℝ) / t ^ 2 := by
  let μ := activationSampleLaw n d p hp
  let I := activationSampleInactiveSignSum (n := n) (d := d)
  have hI : MemLp I 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr Integrable.of_finite
  have h := meas_ge_le_variance_div_sq hI ht
  change μ {s | t ≤ |I s - (∫ z, I z ∂μ)|} ≤ ENNReal.ofReal (variance I μ / t ^ 2) at h
  rw [show (∫ z, I z ∂μ) = 0 from activationSampleInactiveSignSum_mean p hp] at h
  simp only [sub_zero] at h
  exact (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg I μ) (sq_nonneg t)) h).trans
    (div_le_div_of_nonneg_right (activationSampleInactiveSignSum_variance_le p hp) (sq_nonneg t))

/-- The shared unscaled sum of squares of the sample columns. -/
def activationSampleCommonSqs {n d : ℕ} (a : ℝ) (s : Fin n → ActivationRowState d) : ℝ :=
  (n : ℝ) - (activationSampleCount s : ℝ) + (activationSampleCount s : ℝ) * a ^ 2

/-- One bound for the centered-versus-raw standardized row displacement. -/
def activationCenteringRadius {n d : ℕ} (a : ℝ) (s : Fin n → ActivationRowState d) : ℝ :=
  2 * (|activationSampleInactiveSignSum s| + (activationSampleCount s : ℝ) * |a|) /
    (Real.sqrt (n : ℝ) * Real.sqrt (activationSampleCommonSqs a s))

theorem activationCenteringRadius_nonneg {n d : ℕ} (a : ℝ) (s : Fin n → ActivationRowState d) :
    0 ≤ activationCenteringRadius a s := by
  unfold activationCenteringRadius
  positivity

/-- The raw standardized multiplier denominator uses the shared sample
sum of squares, scaled by the positive population normalization. -/
theorem activationSample_rawMultiplierDenominator_eq {n d : ℕ} (p : ℝ≥0∞) (a : ℝ)
    (hσ : 0 < activationSigma p a) (s : Fin n → ActivationRowState d) (j : Fin d) :
    multiplierDenominator false true (fun i => activationSampleRows p a i s) j =
      Real.sqrt (activationSampleCommonSqs a s) / activationSigma p a := by
  change Real.sqrt (∑ i, activationSampleRows p a i s j ^ 2) = _
  simp only [activationSampleRows, activationNormalizedRow, Pi.smul_apply, smul_eq_mul,
    mul_pow, ← Finset.mul_sum, activationSample_unscaled_sum_squares]
  change Real.sqrt ((activationSigma p a)⁻¹ ^ 2 * activationSampleCommonSqs a s) = _
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ.le), div_eq_mul_inv, mul_comm]

/-- The common inactive numerator plus the number of activated rows times
the amplitude bounds the absolute numerator of every column. -/
theorem activationSample_abs_unscaled_sum_le {n d : ℕ} (a : ℝ)
    (s : Fin n → ActivationRowState d) (j : Fin d) :
    |∑ i, activationUnscaledRow a (s i) j| ≤
      |activationSampleInactiveSignSum s| + (activationSampleCount s : ℝ) * |a| := by
  let S := Finset.univ.filter (fun i : Fin n => (s i).1 = true)
  have h := activation_weighted_sum (fun i : Fin n => (s i).1)
    (fun i => activationSign ((s i).2 0)) (fun i => activationSign ((s i).2 j.succ))
    (fun _ => 1) a
  simp only [one_mul] at h
  change (∑ i, activationUnscaledRow a (s i) j) =
    (∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)) +
      a * ∑ i ∈ S, activationSign ((s i).2 j.succ) at h
  rw [h, ← activationSampleInactiveSignSum_eq_filter]
  have hA (i : Fin n) : |activationSign ((s i).2 j.succ)| = 1 := by
    cases ((s i).2 j.succ) <;> norm_num [activationSign]
  have hS : |∑ i ∈ S, activationSign ((s i).2 j.succ)| ≤ (activationSampleCount s : ℝ) := by
    have h := Finset.abs_sum_le_sum_abs (fun i => activationSign ((s i).2 j.succ)) S
    simpa only [hA, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  calc
    _ ≤ |activationSampleInactiveSignSum s| + |a * ∑ i ∈ S, activationSign ((s i).2 j.succ)| :=
      abs_add _ _
    _ ≤ _ := by
      rw [abs_mul, mul_comm (activationSampleCount s : ℝ) |a|]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hS (abs_nonneg _)) _

/-- Each centered standardized multiplier row lies within the common
sample radius of the corresponding raw standardized row. -/
theorem activationSample_centered_standardized_row_distance_le {n d : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (a : ℝ) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (hQ : 0 < activationSampleCommonSqs a s) (j : Fin d) :
    let sample := fun i => activationSampleRows p a i s
    Real.sqrt (∑ i, (multiplierCoefficients true true sample j i -
      multiplierCoefficients false true sample j i) ^ 2) ≤ activationCenteringRadius a s := by
  let sample := fun i => activationSampleRows p a i s
  let A := ∑ i, activationUnscaledRow a (s i) j
  let σ := activationSigma p a
  let Q := activationSampleCommonSqs a s
  have hDen : 0 < multiplierDenominator false true sample j := by
    rw [activationSample_rawMultiplierDenominator_eq p a hσ s j]
    exact div_pos (Real.sqrt_pos.mpr hQ) hσ
  have hMean : multiplierSampleMean sample j = A / ((n : ℝ) * σ) := by
    simp only [multiplierSampleMean, sample, activationSampleRows, activationNormalizedRow,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, A, σ, div_eq_mul_inv, mul_inv_rev]
    ring
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn₀
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have h := multiplierCoefficients_centered_standardized_row_distance_le sample j hDen
  rw [hMean, abs_div, abs_of_pos (mul_pos hn₀ hσ),
    activationSample_rawMultiplierDenominator_eq p a hσ s j] at h
  refine h.trans ?_
  have hId : 2 * Real.sqrt (n : ℝ) * (|A| / ((n : ℝ) * σ)) /
      (Real.sqrt Q / σ) = 2 * |A| / (Real.sqrt (n : ℝ) * Real.sqrt Q) := by
    field_simp [hn₀.ne', hsn.ne', hsQ.ne', hσ.ne']
    rw [show 2 * Real.sqrt (n : ℝ) * |A| * σ * (Real.sqrt (n : ℝ) * Real.sqrt Q) =
      2 * |A| * (σ * Real.sqrt Q) * (Real.sqrt (n : ℝ)) ^ 2 by ring, Real.sq_sqrt hn₀.le]
    ring
  change 2 * Real.sqrt (n : ℝ) * (|A| / ((n : ℝ) * σ)) /
    (Real.sqrt Q / σ) ≤ activationCenteringRadius a s
  rw [hId]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (activationSample_abs_unscaled_sum_le a s j)
    (by norm_num)) (mul_nonneg hsn.le hsQ.le)

/-- If at most half the rows activate, the radius is bounded by the
absolute numerator envelope divided by the sample size. -/
theorem activationCenteringRadius_le_of_count_le_half {n d : ℕ} (hn : 0 < n)
    (a : ℝ) (s : Fin n → ActivationRowState d)
    (hk : 2 * (activationSampleCount s : ℝ) ≤ (n : ℝ)) :
    activationCenteringRadius a s ≤
      4 * (|activationSampleInactiveSignSum s| + (activationSampleCount s : ℝ) * |a|) /
        (n : ℝ) := by
  let Q := activationSampleCommonSqs a s
  let U := |activationSampleInactiveSignSum s| + (activationSampleCount s : ℝ) * |a|
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ : (n : ℝ) / 2 ≤ Q := by
    dsimp only [Q, activationSampleCommonSqs]
    linarith only [hk, mul_nonneg (Nat.cast_nonneg (activationSampleCount s)) (sq_nonneg a)]
  have hDen : (n : ℝ) / 2 ≤ Real.sqrt (n : ℝ) * Real.sqrt Q := by
    rw [← Real.sqrt_mul hN.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hQ), sq_nonneg (n : ℝ)]
  change 2 * U / (Real.sqrt (n : ℝ) * Real.sqrt Q) ≤ 4 * U / (n : ℝ)
  calc
    _ ≤ 2 * U / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by dsimp [U]; positivity) (by positivity) hDen
    _ = _ := by ring

/-- The centering displacement times the dimension scale vanishes in
sample probability under the count, amplitude and sample-size balances. -/
theorem activationCenteringRadius_mul_level_tendsto_of_active
    {N d : ℕ → ℕ} {p : ℕ → ℝ≥0∞} {L a : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ n, p n ≤ 1) (ha : ∀ n, 0 ≤ a n) (hL : Tendsto L atTop atTop)
    (hN : ∀ᶠ n in atTop, 0 < N n)
    (hSmall : Tendsto (fun n => L n / (N n : ℝ)) atTop (𝓝 0))
    (hLhalf : Tendsto (fun n => L n / Real.sqrt (N n : ℝ)) atTop (𝓝 0))
    (hActive : Tendsto (fun n => 8 * L n ^ 2 * a n / (N n : ℝ)) atTop (𝓝 0))
    (hC : Tendsto (fun n => (activationSampleLaw (N n) (d n) (p n) (hp n)).real
      {s | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw (N n) (d n) (p n) (hp n)).real
      {s | ε < L n * activationCenteringRadius (a n) s}) atTop (𝓝 0) := by
  let μ := fun n => activationSampleLaw (N n) (d n) (p n) (hp n)
  let C := fun n => {s : Fin (N n) → ActivationRowState (d n) |
    1 ≤ |(activationSampleCount s : ℝ) / L n - 1|}
  let E := fun n => {s : Fin (N n) → ActivationRowState (d n) |
    ε < L n * activationCenteringRadius (a n) s}
  let T := fun n => {s : Fin (N n) → ActivationRowState (d n) |
    ε * (N n : ℝ) / (8 * L n) ≤ |activationSampleInactiveSignSum s|}
  have hT : Tendsto (fun n => (μ n).real (T n)) atTop (𝓝 0) := by
    have h := (hLhalf.pow 2).const_mul (64 / ε ^ 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
    filter_upwards [hL.eventually_gt_atTop 0, hN] with n hl hn
    have hn₀ : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
    have hTn : 0 < ε * (N n : ℝ) / (8 * L n) := by positivity
    refine (activationSampleInactiveSignSum_deviation_le (p n)
      (hp n) hTn).trans_eq ?_
    change (N n : ℝ) / (ε * (N n : ℝ) / (8 * L n)) ^ 2 =
      (64 / ε ^ 2) * (L n / Real.sqrt (N n : ℝ)) ^ 2
    simp only [div_pow, Real.sq_sqrt hn₀.le]
    field_simp [hε.ne', hn₀.ne', hl.ne']
    ring
  have hsum := hC.add hT
  simp only [add_zero] at hsum
  change Tendsto (fun n => (μ n).real (E n)) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hL.eventually_gt_atTop 0, hN,
    hSmall.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hActive.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 2))]
    with n hl hn hSmallN hActiveN
  have hn₀ : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
  have hLsmall : L n < (N n : ℝ) / 4 := by
    have h := (div_lt_iff₀ hn₀).mp hSmallN
    linarith
  have hset : E n ⊆ C n ∪ T n := by
    intro s hs
    by_contra hbad
    let k := (activationSampleCount s : ℝ)
    let S := |activationSampleInactiveSignSum s|
    have hCna : s ∉ C n := fun h => hbad (Or.inl h)
    have hTna : s ∉ T n := fun h => hbad (Or.inr h)
    have hcount : k ≤ 2 * L n := by
      have hratio : |k / L n - 1| < 1 := lt_of_not_ge hCna
      have hUpper := le_trans (le_abs_self (k / L n - 1)) hratio.le
      apply (div_le_iff₀ hl).mp
      linarith
    have hhalf : 2 * k ≤ (N n : ℝ) := by linarith
    have hsign : S ≤ ε * (N n : ℝ) / (8 * L n) :=
      (show S < ε * (N n : ℝ) / (8 * L n) from lt_of_not_ge hTna).le
    have hRad := mul_le_mul_of_nonneg_left
      (activationCenteringRadius_le_of_count_le_half hn (a n) s hhalf) hl.le
    change ε < L n * activationCenteringRadius (a n) s at hs
    rw [abs_of_nonneg (ha n)] at hRad
    have hS : 4 * L n * S / (N n : ℝ) ≤ ε / 2 := by
      calc
        _ ≤ 4 * L n * (ε * (N n : ℝ) / (8 * L n)) / (N n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsign (by positivity)) hn₀.le
        _ = _ := by field_simp [hn₀.ne', hl.ne']; ring
    have hA : 4 * L n * (k * a n) / (N n : ℝ) ≤ ε / 2 := by
      calc
        _ ≤ 4 * L n * ((2 * L n) * a n) / (N n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcount (ha n)) (by positivity)) hn₀.le
        _ = 8 * L n ^ 2 * a n / (N n : ℝ) := by ring
        _ ≤ _ := hActiveN.le
    have hBound : L n * activationCenteringRadius (a n) s ≤
        4 * L n * S / (N n : ℝ) + 4 * L n * (k * a n) / (N n : ℝ) :=
      hRad.trans_eq (by change L n * (4 * (S + k * a n) / (N n : ℝ)) = _; ring)
    linarith only [hs, hBound, hS, hA]
  exact (measureReal_mono hset).trans (measureReal_union_le _ _)

/-- The centering radius bound at a scale with finite square-root balance. -/
theorem activationCenteringRadius_mul_level_tendsto_of_balance
    {N d : ℕ → ℕ} {p : ℕ → ℝ≥0∞} {L a : ℕ → ℝ} {κ ε : ℝ}
    (hp : ∀ n, p n ≤ 1) (ha : ∀ n, 0 ≤ a n) (hL : Tendsto L atTop atTop)
    (hN : ∀ᶠ n in atTop, 0 < N n)
    (hSmall : Tendsto (fun n => L n / (N n : ℝ)) atTop (𝓝 0))
    (hLhalf : Tendsto (fun n => L n / Real.sqrt (N n : ℝ)) atTop (𝓝 0))
    (hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (N n : ℝ))
      atTop (𝓝 κ))
    (hC : Tendsto (fun n => (activationSampleLaw (N n) (d n) (p n) (hp n)).real
      {s | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw (N n) (d n) (p n) (hp n)).real
      {s | ε < L n * activationCenteringRadius (a n) s}) atTop (𝓝 0) := by
  have hActive : Tendsto (fun n => 8 * L n ^ 2 * a n / (N n : ℝ)) atTop (𝓝 0) := by
    have hS := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSmall
    rw [Real.sqrt_zero] at hS
    have h := (hBalance.const_mul 8).mul hS
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0, hN] with n hl hn
    have hn₀ : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
    change (8 * (Real.sqrt (L n) * a n * L n / Real.sqrt (N n : ℝ))) *
      Real.sqrt (L n / (N n : ℝ)) = _
    rw [Real.sqrt_div hl.le, mul_assoc (8 : ℝ), div_mul_div_comm]
    rw [show Real.sqrt (N n : ℝ) * Real.sqrt (N n : ℝ) = (N n : ℝ) by
      rw [← pow_two, Real.sq_sqrt hn₀.le]]
    rw [show Real.sqrt (L n) * a n * L n * Real.sqrt (L n) =
      (Real.sqrt (L n)) ^ 2 * L n * a n by ring, Real.sq_sqrt hl.le]
    ring
  exact activationCenteringRadius_mul_level_tendsto_of_active hp ha hL hN hSmall hLhalf hActive hC hε

/-- At the finite-moment sharpness scale, the centering radius multiplied
by the logarithmic dimension scale converges to zero in probability
under the actual independent activation sample law. -/
theorem activationSharpness_centeringRadius_mul_level_tendsto
    {d : ℕ → ℕ} {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n => (activationSampleLaw n (d n) (p n)
      (activationSharpnessProbability_le_one hq n)).real
      {s | ε < L n * activationCenteringRadius (a n) s}) atTop (𝓝 0) := by
  let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
  let p := fun n => activationSharpnessProbability n q
  let a := fun n => κ * (p n).toReal ^ (-(1 / q))
  have hL : Tendsto L atTop atTop :=
    (tendsto_rpow_atTop (show 0 < activationSharpnessExponent q by
      unfold activationSharpnessExponent
      exact div_pos (by linarith) (by linarith))).comp tendsto_natCast_atTop_atTop
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg hκ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hLhalf : Tendsto (fun n => L n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hr : activationSharpnessExponent q < 1 / 2 := by
      unfold activationSharpnessExponent
      exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ) ^ (-(1 / 2 - activationSharpnessExponent q)) = _
    rw [neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hn), ← Real.sqrt_eq_rpow]
  have hSmall : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0) := by
    refine (activationSharpnessProbability_tendsto_zero hq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact activationSharpnessProbability_eq_quotient hn q
  have hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (n : ℝ))
      atTop (𝓝 κ) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (activationSharpness_threshold_balance hn hq κ).symm)
  exact activationCenteringRadius_mul_level_tendsto_of_balance
    (activationSharpnessProbability_le_one hq) ha hL (eventually_gt_atTop 0)
    hSmall hLhalf hBalance (activationSharpnessCount_relative_tendsto hq zero_lt_one) hε

private theorem abs_sub_le_of_exp_bracket {r c K δ : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (h : r / Real.exp K - δ ≤ c ∧ c ≤ Real.exp K * r + δ) :
    |c - r| ≤ (Real.exp K - 1) * r + δ := by
  have hE : 1 ≤ Real.exp K := Real.one_le_exp hK
  have hNum : 0 ≤ (Real.exp K - 1) * r := mul_nonneg (sub_nonneg.mpr hE) hr
  have hDiff : r - r / Real.exp K = (Real.exp K - 1) * r / Real.exp K := by
    field_simp [(Real.exp_pos K).ne']
    ring
  have hLoss := (hDiff.le).trans (div_le_self hNum hE)
  exact abs_le.mpr ⟨by linarith only [h.1, hLoss], by linarith only [h.2]⟩

private theorem centeringHazard_le {L b : ℝ} (hL : 1 ≤ L) (hb : 0 ≤ b) :
    Real.exp (3 / 2) * (1 + max (Real.sqrt L + b * Real.sqrt (2 * (8 * L))) 0) *
      (b * Real.sqrt (2 * (8 * L))) ≤
        Real.exp (3 / 2) * (8 * (L * b) + 16 * (L * b) ^ 2) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLs : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hX : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨hL₀, hLs⟩
  have hXs : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL₀
  rw [show 2 * (8 * L) = (16 : ℝ) * L by ring, Real.sqrt_mul (by norm_num)]
  rw [show Real.sqrt (16 : ℝ) = 4 by norm_num]
  rw [max_eq_left (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc
    _ = 4 * b * Real.sqrt L + 4 * b * L + 16 * b ^ 2 * L := by
      calc
        _ = 4 * b * Real.sqrt L + 4 * b * (Real.sqrt L) ^ 2 + 16 * b ^ 2 * (Real.sqrt L) ^ 2 := by
          ring
        _ = _ := by rw [hXs]
    _ ≤ _ := by
      have hXb := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4 * b by positivity)
      have hL₂ : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
      nlinarith only [hXb, mul_le_mul_of_nonneg_left hL₂ (sq_nonneg b)]

private theorem centering_leak_div_survival_tendsto
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (2 * (⌊Real.exp (L n)⌋₊ : ℝ) * Real.exp (-(8 * L n))) /
      normalSurvival (Real.sqrt (L n))) atTop (𝓝 0) := by
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  have hC : 0 < C := by dsimp [C]; positivity
  have h := ((Real.tendsto_exp_atBot).comp (hL.const_mul_atTop_of_neg
    (by norm_num : (-3 : ℝ) < 0))).const_mul (2 / C)
  simp only [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (by positivity)
    (normalSurvival_pos _).le) ?_ h
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have hL₀ : 0 ≤ L n := zero_le_one.trans hn
  have hx : 1 ≤ Real.sqrt (L n) :=
    Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hn)
  have hDen : C * Real.exp (-(4 * L n)) ≤ normalSurvival (Real.sqrt (L n)) := by
    calc
      _ ≤ C * Real.exp (-((Real.sqrt (L n) + 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
        have h := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (L n) + 1 by positivity)
          (show Real.sqrt (L n) + 1 ≤ 2 * Real.sqrt (L n) by linarith) 2
        rw [mul_pow, Real.sq_sqrt hL₀] at h
        linarith
      _ ≤ (gaussianReal 0 1).real (Set.Ici (Real.sqrt (L n) + 1)) :=
        GenericChaining.standardGaussian_upper_tail_exp_lower_bound (by positivity)
      _ ≤ _ := measureReal_mono (fun z hz =>
        lt_of_lt_of_le (by linarith : Real.sqrt (L n) < Real.sqrt (L n) + 1)
          (show Real.sqrt (L n) + 1 ≤ z from hz))
  calc
    _ ≤ (2 * Real.exp (L n) * Real.exp (-(8 * L n))) /
        (C * Real.exp (-(4 * L n))) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hDen
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.floor_le (Real.exp_nonneg _)) (by norm_num)) (Real.exp_nonneg _)
    _ = _ := by
      change (2 * Real.exp (L n) * Real.exp (-(8 * L n))) /
        (C * Real.exp (-(4 * L n))) = (2 / C) * Real.exp (-3 * L n)
      rw [mul_assoc, ← Real.exp_add, mul_div_mul_comm, ← Real.exp_sub]
      congr 2
      ring

set_option maxHeartbeats 600000 in
/-- A small centering displacement preserves the conditional raw
multiplier limit under the same sample law. -/
theorem activationCenteredMultiplierTail_ratio_tendsto_of_raw_at_threshold
    {N : ℕ → ℕ} {p : ℕ → ℝ≥0∞} {L a x : ℕ → ℝ} {R ε : ℝ}
    (hp : ∀ n, p n ≤ 1) (hL : Tendsto L atTop atTop)
    (hxCut : ∀ᶠ n in atTop, x n ≤ Real.sqrt (L n))
    (hN : ∀ᶠ n in atTop, 0 < N n) (hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n))
    (hSmall : Tendsto (fun n => L n / (N n : ℝ)) atTop (𝓝 0)) (hR : 0 < R)
    (hRawAll : ∀ δ > 0,
      Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
        {s | δ < |(multiplierLaw false true
          (fun i => activationSampleRows (p n) (a n) i s)).real
          (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (x n)).carrierᶜ /
            normalSurvival (x n) - R|}) atTop (𝓝 0))
    (hRadiusAll : ∀ δ > 0,
      Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
        {s | δ < L n * activationCenteringRadius (a n) s}) atTop (𝓝 0))
    (hCount : Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
      {s | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
      {s | ε < |(multiplierLaw true true
        (fun i => activationSampleRows (p n) (a n) i s)).real
        (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (x n)).carrierᶜ /
          normalSurvival (x n) - R|}) atTop (𝓝 0) := by
  let d := fun n => ⌊Real.exp (L n)⌋₊
  let Ω := fun n => Fin (N n) → ActivationRowState (d n)
  let μ := fun n => activationSampleLaw (N n) (d n) (p n) (hp n)
  let tail (centered : Bool) (n : ℕ) (s : Ω n) :=
    (multiplierLaw centered true (fun i => activationSampleRows (p n) (a n) i s)).real
      (oneSidedMaximumRectangle (d n) (x n)).carrierᶜ / normalSurvival (x n)
  let δ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  let F := fun z : ℝ => Real.exp (Real.exp (3 / 2) * (8 * z + 16 * z ^ 2))
  have hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hCont : Continuous F := by dsimp [F]; fun_prop
    have h0 : F 0 = 1 := by norm_num [F]
    rw [← h0]
    exact (hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hJ : 0 < ε / (4 * (R + 1)) := by positivity
  have hNear : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), F z < 1 + ε / (4 * (R + 1)) :=
    hF.eventually (eventually_lt_nhds (by linarith))
  have hPos : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), z ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨δR, hδR, hBound⟩ := (hPos.and hNear).exists
  have hδR₀ : 0 < δR := hδR
  have hRaw := hRawAll δ hδ
  have hRadius := hRadiusAll δR hδR₀
  have hLeak : Tendsto (fun n => 2 * (d n : ℝ) * Real.exp (-(8 * L n)) /
      normalSurvival (x n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (by positivity) (normalSurvival_pos _).le) ?_
      (centering_leak_div_survival_tendsto hL)
    filter_upwards [hxCut] with n hn
    apply div_le_div_of_nonneg_left (by positivity) (normalSurvival_pos _)
    exact measureReal_mono (fun z hz => lt_of_le_of_lt hn hz)
  have hTotal := (hRaw.add hRadius).add hCount
  simp only [add_zero] at hTotal
  change Tendsto (fun n => (μ n).real {s | ε < |tail true n s - R|}) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hTotal
  filter_upwards [hL.eventually_ge_atTop 1, hN, hσ, hxCut,
    hSmall.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hLeak.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4))]
    with n hLn hn hσn hxn hSmallN hLeakN
  let E := {s : Ω n | δ < |tail false n s - R|}
  let B := {s : Ω n | δR < L n * activationCenteringRadius (a n) s}
  let C := {s : Ω n | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|}
  have hN₀ : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
  have hL₀ : 0 < L n := zero_lt_one.trans_le hLn
  have hLsmall := (div_lt_iff₀ hN₀).mp hSmallN
  have hSub : {s : Ω n | ε < |tail true n s - R|} ⊆ (E ∪ B) ∪ C := by
    intro s hs
    by_contra hbad
    have hRawGood : |tail false n s - R| ≤ δ :=
      le_of_not_gt (fun h => hbad (Or.inl (Or.inl h)))
    have hRadiusGood : L n * activationCenteringRadius (a n) s ≤ δR :=
      le_of_not_gt (fun h => hbad (Or.inl (Or.inr h)))
    have hCountGood : |(activationSampleCount s : ℝ) / L n - 1| < 1 :=
      lt_of_not_ge (fun h => hbad (Or.inr h))
    have hk : (activationSampleCount s : ℝ) ≤ 2 * L n := by
      have h := (le_abs_self ((activationSampleCount s : ℝ) / L n - 1)).trans hCountGood.le
      apply (div_le_iff₀ hL₀).mp
      linarith only [h]
    have hQ : 0 < activationSampleCommonSqs (a n) s := by
      unfold activationSampleCommonSqs
      linarith only [hk, hLsmall, hN₀,
        mul_nonneg (Nat.cast_nonneg (activationSampleCount s)) (sq_nonneg (a n))]
    let sample := fun i => activationSampleRows (p n) (a n) i s
    let b := activationCenteringRadius (a n) s
    have hb : 0 ≤ b := activationCenteringRadius_nonneg _ _
    have hDen (j : Fin (d n)) : 0 < multiplierDenominator false true sample j := by
      rw [activationSample_rawMultiplierDenominator_eq (p n) (a n) hσn s j]
      exact div_pos (Real.sqrt_pos.mpr hQ) hσn
    have hRows (j : Fin (d n)) : (∑ i, (multiplierCoefficients true true sample j i -
        multiplierCoefficients false true sample j i) ^ 2) ≤ b ^ 2 := by
      rw [← Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (activationSample_centered_standardized_row_distance_le hn (p n) (a n) hσn s hQ j) 2
    let η := b * Real.sqrt (2 * (8 * L n))
    let K := Real.exp (3 / 2) * (1 + max (x n + η) 0) * η
    let leak := 2 * (d n : ℝ) * Real.exp (-(8 * L n)) / normalSurvival (x n)
    have hK₀ : 0 ≤ K := by dsimp [K, η]; positivity
    have hK : Real.exp K ≤ F δR := by
      apply Real.exp_le_exp.mpr
      have hHazard := centeringHazard_le hLn hb
      refine le_trans ?_ (hHazard.trans ?_)
      · unfold K η
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_left (max_le_max_right 0 (add_le_add_right hxn _)) _) (Real.exp_nonneg _))
          (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact add_le_add
        (mul_le_mul_of_nonneg_left hRadiusGood (by norm_num))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hL₀.le hb) hRadiusGood 2) (by norm_num))
    have hTail := standardizedMultiplier_maximum_centering_relative sample hb
      (show 0 ≤ 8 * L n by positivity) hDen hRows (x n)
    have hΦ := normalSurvival_pos (x n)
    have hB : tail false n s / Real.exp K - leak ≤ tail true n s ∧
        tail true n s ≤ Real.exp K * tail false n s + leak := by
      refine ⟨?_, ?_⟩
      · have h := div_le_div_of_nonneg_right hTail.1 hΦ.le
        rw [sub_div, div_right_comm] at h
        exact h
      · have h := div_le_div_of_nonneg_right hTail.2 hΦ.le
        rw [add_div, mul_div_assoc] at h
        exact h
    have hRaw₀ : 0 ≤ tail false n s := div_nonneg measureReal_nonneg hΦ.le
    have hRawBound : tail false n s ≤ R + 1 := by
      linarith only [(abs_le.mp hRawGood).2, min_le_right (ε / 4) (1 : ℝ)]
    have hRelative : |tail true n s - tail false n s| ≤ ε / 2 := by
      have hErr : (Real.exp K - 1) * tail false n s ≤ ε / 4 := by
        calc
          _ ≤ (ε / (4 * (R + 1))) * tail false n s :=
            mul_le_mul_of_nonneg_right (by linarith only [hK, hBound]) hRaw₀
          _ ≤ (ε / (4 * (R + 1))) * (R + 1) := mul_le_mul_of_nonneg_left hRawBound hJ.le
          _ = _ := by field_simp [(show 0 < R + 1 by positivity).ne']; ring
      exact (abs_sub_le_of_exp_bracket hRaw₀ hK₀ hB).trans (by linarith only [hErr, hLeakN])
    have hAbs := (abs_sub_le (tail true n s) (tail false n s) R).trans
      (add_le_add hRelative (hRawGood.trans (min_le_left _ _)))
    exact (not_lt_of_ge (hAbs.trans (by linarith only [hε]))) hs
  exact (measureReal_mono hSub).trans
    ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le E B) _))


/-- A small centering displacement at the square-root activation threshold. -/
theorem activationCenteredMultiplierTail_ratio_tendsto_of_raw
    {N : ℕ → ℕ} {p : ℕ → ℝ≥0∞} {L a : ℕ → ℝ} {R ε : ℝ}
    (hp : ∀ n, p n ≤ 1) (hL : Tendsto L atTop atTop)
    (hN : ∀ᶠ n in atTop, 0 < N n) (hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n))
    (hSmall : Tendsto (fun n => L n / (N n : ℝ)) atTop (𝓝 0)) (hR : 0 < R)
    (hRawAll : ∀ δ > 0,
      Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
        {s | δ < |(multiplierLaw false true
          (fun i => activationSampleRows (p n) (a n) i s)).real
          (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (Real.sqrt (L n))).carrierᶜ /
            normalSurvival (Real.sqrt (L n)) - R|}) atTop (𝓝 0))
    (hRadiusAll : ∀ δ > 0,
      Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
        {s | δ < L n * activationCenteringRadius (a n) s}) atTop (𝓝 0))
    (hCount : Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
      {s | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw (N n) ⌊Real.exp (L n)⌋₊ (p n) (hp n)).real
      {s | ε < |(multiplierLaw true true
        (fun i => activationSampleRows (p n) (a n) i s)).real
        (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (Real.sqrt (L n))).carrierᶜ /
          normalSurvival (Real.sqrt (L n)) - R|}) atTop (𝓝 0) :=
  activationCenteredMultiplierTail_ratio_tendsto_of_raw_at_threshold hp hL
    (Eventually.of_forall fun _ => le_rfl) hN hσ hSmall hR hRawAll hRadiusAll hCount hε

set_option maxHeartbeats 600000 in
/-- The centered standardized conditional multiplier maximum has the same
finite-moment sharpness constant as the raw standardized maximum, under
the actual independent sample law. -/
theorem activationSharpness_centeredMultiplierTail_ratio_tendsto
    {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let d := fun n => ⌊Real.exp (L n)⌋₊
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n => (activationSampleLaw n (d n) (p n)
      (activationSharpnessProbability_le_one hq n)).real
      {s | ε < |(multiplierLaw true true (fun i => activationSampleRows (p n) (a n) i s)).real
        (oneSidedMaximumRectangle (d n) (Real.sqrt (L n))).carrierᶜ /
          normalSurvival (Real.sqrt (L n)) - Real.exp (κ * Real.sqrt (2 / Real.pi))|})
      atTop (𝓝 0) := by
  let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
  let p := fun n => activationSharpnessProbability n q
  let a := fun n => κ * (p n).toReal ^ (-(1 / q))
  have hExp : 0 < activationSharpnessExponent q := by
    unfold activationSharpnessExponent
    exact div_pos (by linarith) (by linarith)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop
  have hp := activationSharpnessProbability_tendsto_zero hq
  have hSmall : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0) :=
    hp.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact activationSharpnessProbability_eq_quotient hn q)
  have hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n) := by
    filter_upwards [hp.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    apply activationSigma_pos _ (a n)
    apply lt_of_le_of_ne (activationSharpnessProbability_le_one hq n)
    intro heq
    change (p n).toReal < 1 at hn
    rw [show p n = 1 from heq, ENNReal.toReal_one] at hn
    exact (lt_irrefl _ hn)
  exact activationCenteredMultiplierTail_ratio_tendsto_of_raw
    (activationSharpnessProbability_le_one hq) hL (eventually_gt_atTop 0) hσ hSmall (Real.exp_pos _)
    (fun _ => activationSharpness_rawMultiplierTail_ratio_tendsto hq hκ)
    (fun _ => activationSharpness_centeringRadius_mul_level_tendsto hq hκ)
    (activationSharpnessCount_relative_tendsto hq zero_lt_one) hε

end

end ModerateDeviations
