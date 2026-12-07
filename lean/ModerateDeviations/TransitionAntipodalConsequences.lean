import ModerateDeviations.TransitionAntipodalSharpness

/-! Correlation and scale consequences of the exact antipodal example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped Topology

noncomputable section

/-- The common covariance component vanishes for each fixed moment order
above two, so the exact same-pair correlation tends to minus one. -/
theorem antipodalCommonVariance_tendsto_zero {q ν : ℝ} (hq : 2 < q) (hν : 0 ≤ ν) :
    Tendsto (fun n => antipodalCommonVariance (antipodalActivationProbability n ν) (antipodalAmplitude n q))
      atTop (𝓝 0) := by
  have hq₀ : 0 < q := by linarith
  have hR : 0 < 1 / 2 - 1 / q := sub_pos.mpr ((div_lt_iff₀ hq₀).2 (by linarith))
  have hh : Tendsto (fun n => antipodalShiftScale n q) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, antipodalShiftScale, neg_sub] using
      (tendsto_rpow_neg_atTop hR).comp tendsto_natCast_atTop_atTop
  have ht := (hh.pow 2).mul (antipodalCountVariance_tendsto ν)
  norm_num at ht
  exact ht.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hn =>
    (antipodalCommonVariance_eq_shiftScale hn hν).symm)

theorem antipodalSamePairCorrelation_tendsto_neg_one {q ν : ℝ} (hq : 2 < q) (hν : 0 ≤ ν) :
    let V (n : ℕ) := antipodalCommonVariance (antipodalActivationProbability n ν) (antipodalAmplitude n q)
    Tendsto (fun n => (V n - 1) / (1 + V n)) atTop (𝓝 (-1)) := by
  intro V
  have hV : Tendsto V atTop (𝓝 0) := antipodalCommonVariance_tendsto_zero hq hν
  simpa only [sub_zero, zero_sub, add_zero, div_one] using
    (hV.sub_const 1).div (hV.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- The actual Gaussian tail vanishes in the rare calibration. -/
theorem antipodalPrintedGaussianTail_tendsto_zero {q ν : ℝ} (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 0))
    (hScale : Tendsto (fun n => antipodalShiftScale n q * x n) atTop (𝓝 0)) :
    Tendsto (fun n => antipodalPrintedGaussianTail n q ν (x n)) atTop (𝓝 0) := by
  let h (n : ℕ) := antipodalShiftScale n q
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let G (n : ℕ) := antipodalPrintedGaussianTail n q ν (x n)
  let D (n : ℕ) := antipodalGaussianBaseDensity n (x n)
  let b (n : ℕ) := Real.sqrt (2 * antipodalCountVariance n ν / Real.pi)
  let B := Real.sqrt (2 * ν / Real.pi)
  have hq : Tendsto (fun n => 2 * normalSurvival (x n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (normalUpperTail_tendsto_zero.comp hx).const_mul 2
  have hNq : Tendsto (fun n : ℕ => (n : ℝ) * (2 * normalSurvival (x n))) atTop (𝓝 0) := by
    convert hLevel using 1
    funext n
    ring
  have hP : Tendsto P atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_sub_pow_of_tail hq hNq)
    simp only [neg_zero, Real.exp_zero] at ht
    have h' : Tendsto (fun n => 1 - (1 - 2 * normalSurvival (x n)) ^ n) atTop (𝓝 ((1 : ℝ) - 1)) := ht
    simpa only [sub_self] using h'
  have hE : Tendsto (fun n => (G n - P n - D n * h n * b n) / (P n * (h n * x n))) atTop (𝓝 0) :=
    antipodalPrintedGaussian_expansion hν hν₁ (le_refl 0) hx hLevel hScale
  have hD := antipodalGaussianBaseDensity_tendsto (le_refl 0) hx hLevel
  have hB : Tendsto b atTop (𝓝 B) := (((antipodalCountVariance_tendsto ν).const_mul 2).div_const _).sqrt
  have hh := (hE.add (hD.mul hB)).mul (hP.mul hScale) |>.add hP
  simp only [mul_zero, zero_mul, zero_add, add_zero] at hh
  refine hh.congr' ?_
  obtain ⟨_, _, hp⟩ := antipodalGaussianBaseDensityEnvelope_eventually_bounded (le_refl 0) hx hLevel
  filter_upwards [hp, hx.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hxₙ hn₀
  change ((G n - P n - D n * h n * b n) / (P n * (h n * x n)) +
    D n / (x n * P n) * b n) * (P n * (h n * x n)) + P n = G n
  have hhₙ : h n ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _).ne'
  have hpn : P n ≠ 0 := hn.1.ne'
  generalize P n = Pa at hpn ⊢
  generalize h n = ha at hhₙ ⊢
  field_simp [hpn, hhₙ, hxₙ.ne']
  ring

/-- At `q = 3`, the printed scale is asymptotic to `√2` times
`n⁻¹ᐟ⁶ √(log n)`. -/
theorem antipodalPrinted_q_three_scale_ratio {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hSq : Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (antipodalShiftScale n 3 * x n) /
      ((n : ℝ) ^ (-(1 / 6) : ℝ) * Real.sqrt (Real.log (n : ℝ)))) atTop (𝓝 (Real.sqrt 2)) := by
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (hSq.const_mul 2).sqrt
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hx.eventually_gt_atTop 0, hL.eventually_gt_atTop 0]
    with n hn hx₀ hLn
  have hH : 0 < (n : ℝ) ^ (-(1 / 6) : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  change Real.sqrt (2 * (x n ^ 2 / (2 * Real.log (n : ℝ)))) = _
  rw [show 2 * (x n ^ 2 / (2 * Real.log (n : ℝ))) = x n ^ 2 / Real.log (n : ℝ) by field_simp [hLn.ne']; ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx₀.le, antipodalShiftScale,
    show (1 / 3 - 1 / 2 : ℝ) = -(1 / 6) by norm_num, mul_div_mul_left _ _ hH.ne']

end

end ModerateDeviations
