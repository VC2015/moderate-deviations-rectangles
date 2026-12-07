import ModerateDeviations.HazardMaxima

/-! The hazard costs of additive and squared-threshold displacements. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The normal hazard bound extends to negative thresholds by comparison
with the density and survival at zero. -/
theorem normal_hazard_le_positivePart (b : ℝ) :
    gaussianPDFReal 0 1 b / normalSurvival b ≤ Real.exp (3 / 2) * (1 + max b 0) := by
  by_cases hb : 0 ≤ b
  · simpa only [max_eq_left hb] using normal_hazard_le_linear b hb
  · have hDensity : gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 0 := by
      unfold gaussianPDFReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      simpa using div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg b))
        (by norm_num : 0 ≤ (2 : ℝ))
    have hSurvival : normalSurvival 0 ≤ normalSurvival b := by
      unfold normalSurvival
      exact measureReal_mono (Ioi_subset_Ioi (le_of_not_ge hb)) (measure_ne_top _ _)
    calc
      _ ≤ gaussianPDFReal 0 1 0 / normalSurvival 0 :=
        div_le_div₀ (gaussianPDFReal_nonneg _ _ _) hDensity (normalSurvival_pos _) hSurvival
      _ ≤ _ := by
        simpa only [max_eq_right (le_of_not_ge hb)] using normal_hazard_le_linear 0 le_rfl

/-- An inward shift of arbitrary finite thresholds costs their positive
upper endpoint times the shift, with one universal constant. -/
theorem normalCumulativeHazard_diff_le_positivePart {x y : ℝ} (hxy : x ≤ y) :
    normalCumulativeHazard y - normalCumulativeHazard x ≤
      Real.exp (3 / 2) * (1 + max y 0) * (y - x) := by
  have hDiff : Differentiable ℝ normalCumulativeHazard :=
    fun t => (hasDerivAt_normalCumulativeHazard t).differentiableAt
  refine (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hDiff.continuous.continuousOn
    hDiff.differentiableOn ?_ x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  intro t ht
  have hty := (interior_subset ht).2
  rw [(hasDerivAt_normalCumulativeHazard t).deriv]
  exact (normal_hazard_le_positivePart t).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (max_le_max_right _ hty) _) (Real.exp_pos _).le)

/-- Removing the contribution of `r` large observations changes the
cumulative hazard by at most a constant times `r`. -/
theorem normalCumulativeHazard_square_decrement_le {t : ℝ} {r : ℕ}
    (ht : 0 ≤ t) (hr : (r : ℝ) ≤ t ^ 2) :
    normalCumulativeHazard t - normalCumulativeHazard (Real.sqrt (t ^ 2 - r)) ≤
      2 * Real.exp (3 / 2) * (r : ℝ) := by
  by_cases hr0 : r = 0
  · simp [hr0, Real.sqrt_sq ht]
  let z := Real.sqrt (t ^ 2 - r)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzt : z ≤ t := (Real.sqrt_le_iff).mpr
    ⟨ht, by linarith only [Nat.cast_nonneg (α := ℝ) r]⟩
  have hProd : (t + z) * (t - z) = (r : ℝ) := by
    nlinarith only [show z ^ 2 = t ^ 2 - r from Real.sq_sqrt (sub_nonneg.mpr hr)]
  have hDiffPos : 0 ≤ t - z := sub_nonneg.mpr hzt
  have hTprod : t * (t - z) ≤ (r : ℝ) := by
    rw [← hProd]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) hDiffPos
  have hSq : (t - z) ^ 2 ≤ (r : ℝ) := by
    simpa only [pow_two] using
      (mul_le_mul_of_nonneg_right (sub_le_self t hz) hDiffPos).trans hTprod
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr0)
  have hDiff : t - z ≤ (r : ℝ) := by
    by_contra h
    have hp : (0 : ℝ) < r := zero_lt_one.trans_le hr₁
    have hRp : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hr₁)]
    exact (not_lt_of_ge hSq) (hRp.trans_lt (pow_lt_pow_left₀ (lt_of_not_ge h) hp.le (by decide)))
  change normalCumulativeHazard t - normalCumulativeHazard z ≤ _
  have hHaz := normalCumulativeHazard_diff_le hz hzt
  calc
    _ ≤ Real.exp (3 / 2) * (1 + t) * (t - z) := hHaz
    _ = Real.exp (3 / 2) * ((t - z) + t * (t - z)) := by ring
    _ ≤ Real.exp (3 / 2) * ((r : ℝ) + r) :=
      mul_le_mul_of_nonneg_left (add_le_add hDiff hTprod) (Real.exp_nonneg _)
    _ = _ := by ring

end

end ModerateDeviations
