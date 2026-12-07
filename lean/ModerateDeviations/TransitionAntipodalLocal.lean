import ModerateDeviations.TransitionAntipodalDerivative

/-! Local stability of the Gaussian base maximum's density under the shifts
used in the nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped Topology

noncomputable section

theorem antipodal_standardDensity_ratio (x y : ℝ) :
    gaussianPDFReal 0 1 y / gaussianPDFReal 0 1 x = Real.exp (-(y - x) * (y + x) / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_one]
  rw [mul_div_mul_left _ _ (inv_ne_zero (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne'),
    ← Real.exp_sub]
  congr 1
  ring

/-- At a displacement small compared with the reciprocal Gaussian threshold,
the scalar density and survival function have asymptotically unchanged ratios. -/
theorem antipodal_normal_local_ratios {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hxy : Tendsto (fun n => x n * (y n - x n)) atTop (𝓝 0)) :
    Tendsto y atTop atTop ∧
    Tendsto (fun n => gaussianPDFReal 0 1 (y n) / gaussianPDFReal 0 1 (x n)) atTop (𝓝 1) ∧
    Tendsto (fun n => normalSurvival (y n) / normalSurvival (x n)) atTop (𝓝 1) := by
  have hPos := hx.eventually_gt_atTop 0
  have hGap : Tendsto (fun n => y n - x n) atTop (𝓝 0) := by
    refine (hxy.div_atTop hx).congr' ?_
    filter_upwards [hPos] with n hn
    field_simp [hn.ne']
  have hy : Tendsto y atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hx.eventually_ge_atTop (a + 1), hGap.eventually_const_lt (neg_lt_zero.mpr zero_lt_one)] with n h₁ h₂
    linarith
  have hAxis : Tendsto (fun n => y n / x n) atTop (𝓝 1) := by
    have h := (hGap.div_atTop hx).add_const 1
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hPos] with n hn
    field_simp [hn.ne']
  have hDensity : Tendsto (fun n => gaussianPDFReal 0 1 (y n) / gaussianPDFReal 0 1 (x n)) atTop (𝓝 1) := by
    have hExp : Tendsto (fun n => -(x n * (y n - x n)) * (y n / x n + 1) / 2)
        atTop (𝓝 (-(0 : ℝ) * (1 + 1) / 2)) := (hxy.neg.mul (hAxis.add_const 1)).div_const 2
    have h := Real.continuous_exp.continuousAt.tendsto.comp hExp
    simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, Function.comp_apply] at h
    refine h.congr' ?_
    filter_upwards [hPos] with n hn
    rw [antipodal_standardDensity_ratio]
    change Real.exp (-(x n * (y n - x n)) * (y n / x n + 1) / 2) = _
    apply congrArg Real.exp
    field_simp [hn.ne']
    ring
  have hInvAxis : Tendsto (fun n => x n / y n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hAxis.inv₀ one_ne_zero
  have hMillsX : Tendsto (fun n => gaussianPDFReal 0 1 (x n) / (x n * normalSurvival (x n))) atTop (𝓝 1) :=
    tendsto_normal_mills_density_ratio.comp hx
  have hMillsY : Tendsto (fun n => gaussianPDFReal 0 1 (y n) / (y n * normalSurvival (y n))) atTop (𝓝 1) :=
    tendsto_normal_mills_density_ratio.comp hy
  have h := (hDensity.mul hInvAxis).mul (hMillsX.div hMillsY one_ne_zero)
  simp only [one_mul, div_one, Function.comp_apply] at h
  refine ⟨hy, hDensity, h.congr' ?_⟩
  filter_upwards [hPos, hy.eventually_gt_atTop 0] with n hn hyn
  field_simp [(gaussianPDFReal_pos 0 1 (x n) one_ne_zero).ne',
    (gaussianPDFReal_pos 0 1 (y n) one_ne_zero).ne',
    (normalSurvival_pos (x n)).ne', (normalSurvival_pos (y n)).ne', hn.ne', hyn.ne']
  <;> ring

/-- The base maximum's density varies by a vanishing multiplicative error
along all displacements `y_n - x_n = o(1/x_n)`. -/
theorem antipodalGaussianBaseDensity_local_ratio {x y : ℕ → ℝ} {s : ℝ}
    (hx : Tendsto x atTop atTop)
    (hScale : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hxy : Tendsto (fun n => x n * (y n - x n)) atTop (𝓝 0)) :
    Tendsto (fun n => antipodalGaussianBaseDensity n (y n) / antipodalGaussianBaseDensity n (x n))
      atTop (𝓝 1) := by
  obtain ⟨hy, hPDF, hTail⟩ := antipodal_normal_local_ratios hx hxy
  have hScaleY : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (y n)) atTop (𝓝 s) := by
    have h := hScale.mul hTail
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    field_simp [(normalSurvival_pos (x n)).ne']
    ring
  have hBoth (z : ℕ → ℝ) (hz : Tendsto z atTop atTop)
      (hzL : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (z n)) atTop (𝓝 s)) :
      Tendsto (fun n => (1 - 2 * normalSurvival (z n)) ^ (n - 1)) atTop (𝓝 (Real.exp (-s))) := by
    have hq : Tendsto (fun n => 2 * normalSurvival (z n)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (normalUpperTail_tendsto_zero.comp hz).const_mul 2
    apply tendsto_one_sub_pow_of_tail hq
    have h := hzL.sub hq
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_mul, one_mul]
    ring
  have hPowers := (hBoth y hy hScaleY).div (hBoth x hx hScale) (Real.exp_ne_zero _)
  simp only [div_self (Real.exp_ne_zero _)] at hPowers
  have h := hPDF.mul hPowers
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold antipodalGaussianBaseDensity
  simp only [Pi.div_apply]
  rw [← mul_div_mul_comm, mul_assoc (2 * (n : ℝ)), mul_assoc (2 * (n : ℝ)),
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]

end

end ModerateDeviations
