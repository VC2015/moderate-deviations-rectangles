import ModerateDeviations.TransitionAntipodalLocal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The first-order Gaussian base-tail increment, with the intermediate
threshold controlled on the entire segment between the two endpoints. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped Topology

noncomputable section

/-- A mean-value identity with the derivative evaluated at a point no farther
from the original threshold than the shifted threshold. -/
theorem antipodalGaussianBaseTailFormula_increment (n : ℕ) (x y : ℝ) :
    ∃ m ∈ Set.Icc (min x y) (max x y),
      antipodalGaussianBaseTailFormula n y - antipodalGaussianBaseTailFormula n x =
        (x - y) * antipodalGaussianBaseDensity n m := by
  let F := antipodalGaussianBaseTailFormula n
  let D := antipodalGaussianBaseDensity n
  have hCont : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_antipodalGaussianBaseTailFormula n t).continuousAt
  have hSlope (a b : ℝ) (hab : a < b) : ∃ t ∈ Set.Ioo a b, F b - F a = (a - b) * D t := by
    obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope F (fun t => -D t) hab hCont.continuousOn
      (fun t _ => hasDerivAt_antipodalGaussianBaseTailFormula n t)
    have hEq := (eq_div_iff (sub_ne_zero.mpr hab.ne')).1 hs
    exact ⟨t, ht, by linarith⟩
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨m, hm, hEq⟩ := hSlope x y h
    exact ⟨m, by rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨hm.1.le, hm.2.le⟩, hEq⟩
  · subst y
    exact ⟨x, by simp, by simp⟩
  · obtain ⟨m, hm, hEq⟩ := hSlope y x h
    refine ⟨m, by rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨hm.1.le, hm.2.le⟩, ?_⟩
    change F y - F x = (x - y) * D m
    linarith

/-- A threshold change of order `h` gives the Gaussian base-tail change
at first order on the relative scale `h * x`, for `h * x → 0`. -/
theorem antipodalGaussianBaseTailFormula_local_increment {x y h : ℕ → ℝ} {s u : ℝ}
    (hs : 0 ≤ s) (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hh : ∀ᶠ n in atTop, 0 < h n)
    (hScale : Tendsto (fun n => h n * x n) atTop (𝓝 0))
    (hShift : Tendsto (fun n => (x n - y n) / h n) atTop (𝓝 u)) :
    Tendsto (fun n => (antipodalGaussianBaseTailFormula n (y n) -
        antipodalGaussianBaseTailFormula n (x n)) /
          (antipodalGaussianBaseTailFormula n (x n) * (h n * x n))) atTop
      (𝓝 (antipodalDerivativeLimit s * u)) := by
  choose m hm hEq using fun n => antipodalGaussianBaseTailFormula_increment n (x n) (y n)
  have hDist (n : ℕ) : |m n - x n| ≤ |y n - x n| := by
    have hb := hm n
    by_cases hxyn : x n ≤ y n
    · rw [min_eq_left hxyn, max_eq_right hxyn] at hb
      rw [abs_of_nonneg (sub_nonneg.mpr hb.1), abs_of_nonneg (sub_nonneg.mpr hxyn)]
      exact sub_le_sub_right hb.2 _
    · have hyx := le_of_lt (lt_of_not_ge hxyn)
      rw [min_eq_right hyx, max_eq_left hyx] at hb
      rw [abs_of_nonpos (sub_nonpos.mpr hb.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
      exact neg_le_neg (sub_le_sub_right hb.1 _)
  have hSmall : Tendsto (fun n => x n * (y n - x n)) atTop (𝓝 0) := by
    have ht := (hScale.mul hShift).neg
    simp only [zero_mul, neg_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hh] with n hn
    field_simp [hn.ne']
    ring
  have hLocal : Tendsto (fun n => x n * (m n - x n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have ht := (tendsto_zero_iff_abs_tendsto_zero _).1 hSmall
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => abs_nonneg _) (fun n => by
      simp only [Function.comp_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (hDist n) (abs_nonneg _))
  have hD := antipodalGaussianBaseDensity_local_ratio hx hLevel hLocal
  have hBase := antipodalGaussianBaseDensity_tendsto hs hx hLevel
  have hNonzero : ∀ᶠ n in atTop, antipodalGaussianBaseDensity n (x n) ≠ 0 := by
    have hq : Tendsto (fun n => 2 * normalSurvival (x n)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (normalUpperTail_tendsto_zero.comp hx).const_mul 2
    filter_upwards [hq.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hq hN
    unfold antipodalGaussianBaseDensity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))
      (gaussianPDFReal_pos 0 1 (x n) one_ne_zero).ne') (pow_ne_zero _ (sub_pos.mpr hq).ne')
  have hp := (hD.mul hBase).mul hShift
  simp only [one_mul] at hp
  refine hp.congr' ?_
  filter_upwards [hNonzero] with n hn
  rw [hEq n]
  simp only [div_eq_mul_inv]
  rw [mul_inv_rev, mul_inv_rev, mul_inv_rev]
  calc
    _ = antipodalGaussianBaseDensity n (m n) * ((antipodalGaussianBaseDensity n (x n))⁻¹ *
        antipodalGaussianBaseDensity n (x n)) *
          ((x n - y n) * ((h n)⁻¹ * (x n)⁻¹ * (antipodalGaussianBaseTailFormula n (x n))⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hn]; ring

end

end ModerateDeviations
