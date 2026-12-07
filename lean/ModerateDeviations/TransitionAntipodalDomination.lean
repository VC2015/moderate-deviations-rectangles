import ModerateDeviations.TransitionAntipodalIncrement
import ModerateDeviations.TransitionAntipodalAsymptotic

/-! Deterministic domination for averaging the Gaussian threshold shift. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped Topology

noncomputable section

private theorem antipodal_normalSurvival_two_le_one {t : ℝ} (ht : 0 ≤ t) :
    2 * normalSurvival t ≤ 1 := by
  have hAnti : StrictAnti normalSurvival := strictAnti_of_hasDerivAt_neg hasDerivAt_normalSurvival
    (fun x => neg_neg_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero))
  linarith [hAnti.antitone ht, normalSurvival_zero]

/-- The absolute Gaussian maximum's survival is the smooth base formula
at the positive part of the threshold, provided there is a coordinate. -/
theorem antipodalGaussianBaseTail_eq_formula_max {n : ℕ} (hn : 0 < n) (t : ℝ) :
    antipodalGaussianBaseTail n t = antipodalGaussianBaseTailFormula n (max 0 t) := by
  by_cases ht : 0 ≤ t
  · simpa only [max_eq_right ht] using antipodalGaussianBaseTail_eq n ht
  · have ht' : t < 0 := lt_of_not_ge ht
    have hSet : {z : Vector n | t < ‖z‖} = Set.univ := Set.eq_univ_of_forall fun z => ht'.trans_le (norm_nonneg z)
    rw [antipodalGaussianBaseTail, hSet, measureReal_univ_eq_one, max_eq_left ht'.le,
      antipodalGaussianBaseTailFormula, normalSurvival_zero,
      show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_pow hn.ne', sub_zero]

/-- A deterministic increment bound valid even for large common Gaussian
shifts. It retains the Gaussian density at the original threshold. -/
theorem antipodalGaussianBaseTailFormula_increment_bound (n : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |antipodalGaussianBaseTailFormula n y - antipodalGaussianBaseTailFormula n x| ≤
      |x - y| * ((2 * (n : ℝ) * gaussianPDFReal 0 1 x) * Real.exp (x * |x - y|)) := by
  obtain ⟨t, ht, hEq⟩ := antipodalGaussianBaseTailFormula_increment n x y
  have ht₀ : 0 ≤ t := (le_min hx hy).trans ht.1
  have ht₁ : |x - t| ≤ |x - y| := by
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy, max_eq_right hxy] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [ht.2]
    · have hyx := le_of_lt (lt_of_not_ge hxy)
      rw [min_eq_right hyx, max_eq_left hyx] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact sub_le_sub_left ht.1 _
  have hE : -(t - x) * (t + x) / 2 ≤ x * |x - y| := by
    calc
      _ = x * (x - t) - (x - t)^2 / 2 := by ring
      _ ≤ x * (x - t) := sub_le_self _ (by positivity)
      _ ≤ x * |x - t| := mul_le_mul_of_nonneg_left (le_abs_self _) hx
      _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ hx
  have hPDF : gaussianPDFReal 0 1 t ≤ gaussianPDFReal 0 1 x * Real.exp (x * |x - y|) := by
    have hPos := gaussianPDFReal_pos 0 1 x one_ne_zero
    have h := Real.exp_le_exp.mpr hE
    rw [← antipodal_standardDensity_ratio] at h
    simpa only [mul_comm] using (div_le_iff₀ hPos).1 h
  have hq₀ : 0 ≤ 1 - 2 * normalSurvival t := sub_nonneg.mpr (antipodal_normalSurvival_two_le_one ht₀)
  have hq₁ : 1 - 2 * normalSurvival t ≤ 1 := sub_le_self _ (mul_nonneg two_pos.le (normalSurvival_pos t).le)
  have hA₀ : 0 ≤ (1 - 2 * normalSurvival t) ^ (n - 1) := pow_nonneg hq₀ _
  have hA₁ : (1 - 2 * normalSurvival t) ^ (n - 1) ≤ 1 := pow_le_one₀ hq₀ hq₁
  have hD₀ : 0 ≤ antipodalGaussianBaseDensity n t := by
    unfold antipodalGaussianBaseDensity
    exact mul_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)) hA₀
  rw [hEq, abs_mul, abs_of_nonneg hD₀]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold antipodalGaussianBaseDensity
  calc
    _ ≤ 2 * (n : ℝ) * gaussianPDFReal 0 1 t :=
      mul_le_of_le_one_right (mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)) hA₁
    _ ≤ 2 * (n : ℝ) * (gaussianPDFReal 0 1 x * Real.exp (x * |x - y|)) :=
      mul_le_mul_of_nonneg_left hPDF (by positivity)
    _ = _ := by ring

/-- The envelope coefficient controlling the normalized increments is
bounded in both Gaussian calibration regimes. -/
theorem antipodalGaussianBaseDensityEnvelope_eventually_bounded {x : ℕ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s)) :
    ∃ C > 0, ∀ᶠ n in atTop, 0 < antipodalGaussianBaseTailFormula n (x n) ∧
      (2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) /
        (x n * antipodalGaussianBaseTailFormula n (x n)) ≤ C := by
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let A (n : ℕ) := (1 - 2 * normalSurvival (x n)) ^ (n - 1)
  have hq : Tendsto (fun n => 2 * normalSurvival (x n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (normalUpperTail_tendsto_zero.comp hx).const_mul 2
  have hA : Tendsto A atTop (𝓝 (Real.exp (-s))) := by
    apply tendsto_one_sub_pow_of_tail hq
    have ht := hLevel.sub hq
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_mul, one_mul]
    ring
  have hP : ∀ᶠ n in atTop, 0 < P n := by
    filter_upwards [hq.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hn hN
    have hp : 0 < 2 * normalSurvival (x n) := mul_pos two_pos (normalSurvival_pos _)
    unfold P antipodalGaussianBaseTailFormula
    exact sub_pos.mpr (pow_lt_one₀ (by linarith) (sub_lt_self _ hp) hN.ne')
  have hRatio : Tendsto (fun n : ℕ => (2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) / (x n * P n)) atTop
      (𝓝 (antipodalDerivativeLimit s / Real.exp (-s))) := by
    have ht := (antipodalGaussianBaseDensity_tendsto hs hx hLevel).div hA (Real.exp_ne_zero _)
    refine ht.congr' ?_
    filter_upwards [hA.eventually_const_lt (Real.exp_pos _), hx.eventually_gt_atTop 0, hP] with n hAn hxn hPn
    change (2 * (n : ℝ) * gaussianPDFReal 0 1 (x n) * A n / (x n * P n)) / A n = _
    field_simp [hAn.ne', hxn.ne', hPn.ne']
    ring
  let C := antipodalDerivativeLimit s / Real.exp (-s) + 1
  have hC : 0 < C := add_pos (div_pos (antipodalDerivativeLimit_pos hs) (Real.exp_pos _)) zero_lt_one
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP, hRatio.eventually_le_const (by dsimp [C]; linarith : antipodalDerivativeLimit s / Real.exp (-s) < C)] with n hn hB
  exact ⟨hn, hB⟩

end

end ModerateDeviations
