import ModerateDeviations.TransitionAntipodalDerivative

/-! The first-order coefficient and the relative-error lower bound in the
nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped ENNReal Topology

noncomputable section

private theorem antipodalProbability_le_one_all (n : ℕ) {ν : ℝ} (hν : ν ≤ 1) :
    antipodalActivationProbability n ν ≤ 1 := by
  by_cases hn : 0 < n
  · exact antipodalActivationProbability_le_one hn hν
  · have h : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [h, antipodalActivationProbability]

/-- The actual self-normalized absolute maximum for the printed sample
with `n` pairs, mark probability `ν/n`, and amplitude `n^(1/q)`. -/
def antipodalPrintedSampleTail (n : ℕ) (q ν : ℝ) (hν : ν ≤ 1) (x : ℝ) : ℝ :=
  let p := antipodalActivationProbability n ν
  (activationSampleLaw n n p (antipodalProbability_le_one_all n hν)).real
    {s | x < ‖selfNormalizedSum (antipodalSampleRows p (antipodalAmplitude n q)) s‖}

/-- The exact Gaussian comparator, expressed through its checked factor. -/
def antipodalPrintedGaussianTail (n : ℕ) (q ν x : ℝ) : ℝ :=
  (rectangularGaussianLaw (antipodalGaussianFactor n
    (antipodalActivationProbability n ν) (antipodalAmplitude n q))).real {z | x < ‖z‖}

theorem antipodalPrintedGaussianTail_eq_target {n : ℕ} (hn : 2 ≤ n) (q ν : ℝ) (hν : ν ≤ 1) (x : ℝ) :
    let p := antipodalActivationProbability n ν
    let hp := antipodalProbability_le_one_all n hν
    antipodalPrintedGaussianTail n q ν x =
      (antipodalSample_observations hn ((by decide : 0 < 2).trans_le hn) p hp
        (antipodalAmplitude n q)).gaussianTarget.real {z | x < ‖z‖} := by
  dsimp only
  unfold antipodalPrintedGaussianTail
  rw [antipodalSample_gaussianTarget_eq hn ((by decide : 0 < 2).trans_le hn)]

/-- The stochastic remainder needed for the sample's first-order expansion.
The displayed coefficient is the exact centered-binomial mean absolute value. -/
def AntipodalSamplingExpansionInput (q ν : ℝ) (hν : ν ≤ 1) (x : ℕ → ℝ) : Prop :=
  Tendsto (fun n =>
    (antipodalPrintedSampleTail n q ν hν (x n) -
      antipodalGaussianBaseTailFormula n (x n) -
      antipodalGaussianBaseDensity n (x n) * antipodalShiftScale n q *
        (2 * ν * (1 - ν / (n : ℝ)) ^ n)) /
    (antipodalGaussianBaseTailFormula n (x n) * (antipodalShiftScale n q * x n))) atTop (𝓝 0)

/-- The stochastic remainder needed for the Gaussian first-order expansion.
The coefficient is the mean absolute common Gaussian displacement in units of `h`. -/
def AntipodalGaussianExpansionInput (q ν : ℝ) (x : ℕ → ℝ) : Prop :=
  Tendsto (fun n =>
    (antipodalPrintedGaussianTail n q ν (x n) -
      antipodalGaussianBaseTailFormula n (x n) -
      antipodalGaussianBaseDensity n (x n) * antipodalShiftScale n q *
        Real.sqrt (2 * antipodalCountVariance n ν / Real.pi)) /
    (antipodalGaussianBaseTailFormula n (x n) * (antipodalShiftScale n q * x n))) atTop (𝓝 0)

theorem antipodalCountVariance_tendsto (ν : ℝ) :
    Tendsto (fun n : ℕ => antipodalCountVariance n ν) atTop (𝓝 ν) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => ν / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNat
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - ν / n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  simpa only [antipodalCountVariance, sub_zero, mul_one] using h1.const_mul ν

private theorem antipodalGaussianBaseTailFormula_eventually_pos {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, 0 < antipodalGaussianBaseTailFormula n (x n) := by
  have ht : Tendsto (fun n => normalSurvival (x n)) atTop (𝓝 0) :=
    normalUpperTail_tendsto_zero.comp hx
  have h : Tendsto (fun n => 2 * normalSurvival (x n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 2
  filter_upwards [h.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hn hN
  have hPos : 0 < 2 * normalSurvival (x n) := mul_pos (by norm_num) (normalSurvival_pos _)
  unfold antipodalGaussianBaseTailFormula
  exact sub_pos.mpr (pow_lt_one₀ (by linarith) (sub_lt_self _ hPos) hN.ne')

/-- The two first-order expansions, once supplied for the actual sample
and Gaussian laws, give the exact nonzero absolute relative-error limit.
Both fixed and vanishing Gaussian levels use the same coefficient formula. -/
theorem antipodalPrinted_relative_error_limit_of_expansions
    {q ν s : ℝ} (hν : 0 < ν) (hν₀ : ν < 1 / 16) (hν₁ : ν ≤ 1) (hs : 0 ≤ s)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hScale : Tendsto (fun n => antipodalShiftScale n q * x n) atTop (𝓝 0))
    (hSample : AntipodalSamplingExpansionInput q ν hν₁ x)
    (hGaussian : AntipodalGaussianExpansionInput q ν x) :
    Tendsto (fun n =>
      |antipodalPrintedSampleTail n q ν hν₁ (x n) / antipodalPrintedGaussianTail n q ν (x n) - 1| /
        (antipodalShiftScale n q * x n)) atTop
      (𝓝 (antipodalDerivativeLimit s * (Real.sqrt (2 * ν / Real.pi) - 2 * ν * Real.exp (-ν)))) := by
  let h (n : ℕ) := antipodalShiftScale n q
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let S (n : ℕ) := antipodalPrintedSampleTail n q ν hν₁ (x n)
  let G (n : ℕ) := antipodalPrintedGaussianTail n q ν (x n)
  let D (n : ℕ) := antipodalGaussianBaseDensity n (x n)
  let a (n : ℕ) := 2 * ν * (1 - ν / (n : ℝ)) ^ n
  let b (n : ℕ) := Real.sqrt (2 * antipodalCountVariance n ν / Real.pi)
  let a₀ := 2 * ν * Real.exp (-ν)
  let b₀ := Real.sqrt (2 * ν / Real.pi)
  let K := antipodalDerivativeLimit s
  let R (n : ℕ) := h n * x n
  have hA : Tendsto a atTop (𝓝 a₀) := (antipodalZeroCount_tendsto ν).const_mul (2 * ν)
  have hB : Tendsto b atTop (𝓝 b₀) :=
    (((antipodalCountVariance_tendsto ν).const_mul 2).div_const Real.pi).sqrt
  have hD : Tendsto (fun n => D n / (x n * P n)) atTop (𝓝 K) :=
    antipodalGaussianBaseDensity_tendsto hs hx hLevel
  have hP₀ := antipodalGaussianBaseTailFormula_eventually_pos hx
  have hPos : ∀ᶠ n in atTop, 0 < h n ∧ 0 < x n ∧ 0 < P n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hx.eventually_gt_atTop 0, hP₀] with n hn hxn hpn
    exact ⟨Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _, hxn, hpn⟩
  have hFirstS : Tendsto (fun n => (S n - P n) / (P n * R n)) atTop (𝓝 (K * a₀)) := by
    have hE : Tendsto (fun n => (S n - P n - D n * h n * a n) / (P n * R n)) atTop (𝓝 0) := hSample
    have hh := hE.add (hD.mul hA)
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hPos] with n hn
    unfold R
    field_simp [hn.1.ne', hn.2.1.ne', hn.2.2.ne']
    ring
  have hFirstG : Tendsto (fun n => (G n - P n) / (P n * R n)) atTop (𝓝 (K * b₀)) := by
    have hE : Tendsto (fun n => (G n - P n - D n * h n * b n) / (P n * R n)) atTop (𝓝 0) := hGaussian
    have hh := hE.add (hD.mul hB)
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hPos] with n hn
    unfold R
    field_simp [hn.1.ne', hn.2.1.ne', hn.2.2.ne']
    ring
  have hGover : Tendsto (fun n => G n / P n) atTop (𝓝 1) := by
    have hr : Tendsto R atTop (𝓝 0) := hScale
    have hh := (hFirstG.mul hr).add_const 1
    simp only [mul_zero, zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hPos] with n hn
    unfold R
    field_simp [hn.1.ne', hn.2.1.ne', hn.2.2.ne']
    ring
  have hPosG : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [hGover.eventually_const_lt zero_lt_one, hPos] with n hn hpn
    exact (div_pos_iff_of_pos_right hpn.2.2).1 hn
  have hK : 0 < K := antipodalDerivativeLimit_pos hs
  have hSep : a₀ < b₀ := antipodalCenteredCount_limitCoefficient_lt_gaussian hν hν₀
  have hh := ((hFirstS.sub hFirstG).div hGover one_ne_zero).abs
  have hLimit : |(K * a₀ - K * b₀) / 1| = K * (b₀ - a₀) := by
    rw [div_one, show K * a₀ - K * b₀ = -(K * (b₀ - a₀)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hK.le (sub_nonneg.mpr hSep.le))]
  rw [hLimit] at hh
  refine hh.congr' ?_
  filter_upwards [hPos, hPosG] with n hn hg
  have hR : 0 < R n := mul_pos hn.1 hn.2.1
  change |((S n - P n) / (P n * R n) - (G n - P n) / (P n * R n)) / (G n / P n)| =
    |S n / G n - 1| / R n
  have hAbs : |(S n / G n - 1) / R n| = |S n / G n - 1| / R n := by
    rw [abs_div, abs_of_pos hR]
  rw [← hAbs]
  congr 1
  field_simp [hR.ne', hn.2.2.ne', hg.ne']
  ring

/-- The normalized relative-error limit in this construction is strictly
positive for either calibration regime. -/
theorem antipodalPrinted_relative_error_limit_pos {ν s : ℝ}
    (hν : 0 < ν) (hν₀ : ν < 1 / 16) (hs : 0 ≤ s) :
    0 < antipodalDerivativeLimit s * (Real.sqrt (2 * ν / Real.pi) - 2 * ν * Real.exp (-ν)) :=
  mul_pos (antipodalDerivativeLimit_pos hs)
    (sub_pos.mpr (antipodalCenteredCount_limitCoefficient_lt_gaussian hν hν₀))

end

end ModerateDeviations
