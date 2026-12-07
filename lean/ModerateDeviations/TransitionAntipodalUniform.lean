import ModerateDeviations.TransitionAntipodalDomination
import ModerateDeviations.TransitionAntipodalRademacherCalibration

/-! Uniform density control over the sample's conditional threshold shifts. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion Filter
open scoped Topology

noncomputable section

/-- The local density ratio estimate holds uniformly on any interval of
radius `uₙ` with `xₙ uₙ → 0`. -/
theorem antipodalGaussianBaseDensity_uniform_ratio {x u : ℕ → ℝ} {s ε : ℝ}
    (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hu : Tendsto (fun n => x n * u n) atTop (𝓝 0)) (hu₀ : ∀ n, 0 ≤ u n) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t - x n| ≤ u n →
      |antipodalGaussianBaseDensity n t / antipodalGaussianBaseDensity n (x n) - 1| < ε := by
  classical
  let good (n : ℕ) : Prop := ∀ t : ℝ, |t - x n| ≤ u n →
      |antipodalGaussianBaseDensity n t / antipodalGaussianBaseDensity n (x n) - 1| < ε
  have hBad (n : ℕ) (hn : ¬good n) : ∃ t : ℝ, |t - x n| ≤ u n ∧
      ε ≤ |antipodalGaussianBaseDensity n t / antipodalGaussianBaseDensity n (x n) - 1| := by
    unfold good at hn
    push_neg at hn
    exact hn
  let y (n : ℕ) := if hn : ¬good n then (hBad n hn).choose else x n
  have hClose (n : ℕ) : |y n - x n| ≤ u n := by
    by_cases hn : good n
    · simpa only [y, dif_neg (not_not_intro hn), sub_self, abs_zero] using hu₀ n
    · simpa only [y, dif_pos hn] using ((hBad n hn).choose_spec).1
  have hSmall : Tendsto (fun n => x n * (y n - x n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hu' := (tendsto_zero_iff_abs_tendsto_zero _).1 hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu'
    · exact fun _ => abs_nonneg _
    · intro n
      simp only [Function.comp_apply, abs_mul, abs_of_nonneg (hu₀ n)]
      exact mul_le_mul_of_nonneg_left (hClose n) (abs_nonneg _)
  have ht := antipodalGaussianBaseDensity_local_ratio hx hLevel hSmall
  have ht' := (ht.sub_const 1).abs
  simp only [sub_self, abs_zero] at ht'
  filter_upwards [ht'.eventually_lt_const hε] with n hn
  change good n
  apply Classical.byContradiction
  intro hng
  have hContr := ((hBad n hng).choose_spec).2
  have hSelect : y n = (hBad n hng).choose := dif_pos hng
  rw [← hSelect] at hContr
  exact (not_lt_of_ge hContr) hn

/-- The uniform derivative estimate gives an explicit first-order remainder
for every threshold in the same interval. -/
theorem antipodalGaussianBaseTailFormula_uniform_increment {x u : ℕ → ℝ} {s ε : ℝ}
    (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hu : Tendsto (fun n => x n * u n) atTop (𝓝 0)) (hu₀ : ∀ n, 0 ≤ u n) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t - x n| ≤ u n →
      |antipodalGaussianBaseTailFormula n t - antipodalGaussianBaseTailFormula n (x n) -
        (x n - t) * antipodalGaussianBaseDensity n (x n)| ≤
        ε * (|x n - t| * |antipodalGaussianBaseDensity n (x n)|) := by
  have hSurv : Tendsto (fun n => 2 * normalSurvival (x n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (normalUpperTail_tendsto_zero.comp hx).const_mul 2
  filter_upwards [antipodalGaussianBaseDensity_uniform_ratio hx hLevel hu hu₀ hε,
    hSurv.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with n hUnif hqn hn
  intro t ht
  obtain ⟨r, hr, hEq⟩ := antipodalGaussianBaseTailFormula_increment n (x n) t
  have hDist : |r - x n| ≤ u n := by
    apply le_trans _ ht
    by_cases hxt : x n ≤ t
    · rw [min_eq_left hxt, max_eq_right hxt] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hxt)]
      exact sub_le_sub_right hr.2 _
    · have htx := le_of_lt (lt_of_not_ge hxt)
      rw [min_eq_right htx, max_eq_left htx] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr htx)]
      exact neg_le_neg (sub_le_sub_right hr.1 _)
  let D := antipodalGaussianBaseDensity n
  have hD : D (x n) ≠ 0 := by
    unfold D antipodalGaussianBaseDensity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
      (gaussianPDFReal_pos 0 1 (x n) one_ne_zero).ne') (pow_ne_zero _ (sub_pos.mpr hqn).ne')
  have hBound : |D r / D (x n) - 1| ≤ ε := (hUnif r hDist).le
  have hE : D r - D (x n) = D (x n) * (D r / D (x n) - 1) := by
    field_simp [hD]
  rw [hEq]
  change |(x n - t) * D r - (x n - t) * D (x n)| ≤ _
  rw [← mul_sub, hE, abs_mul, abs_mul]
  calc
    _ ≤ |x n - t| * (|D (x n)| * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

end

end ModerateDeviations
