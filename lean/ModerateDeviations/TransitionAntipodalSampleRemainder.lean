import ModerateDeviations.TransitionAntipodalUniform

/-! The sample's conditional remainder after the shifted-tail comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped ENNReal Topology

noncomputable section

private theorem antipodal_local_tail_change {n : ℕ} {x y a b e : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hy : |x - y - a| ≤ b)
    (hErr : |antipodalGaussianBaseTailFormula n y - antipodalGaussianBaseTailFormula n x -
      (x - y) * antipodalGaussianBaseDensity n x| ≤ e * (|x - y| * |antipodalGaussianBaseDensity n x|)) :
    |antipodalGaussianBaseTailFormula n y -
        (antipodalGaussianBaseTailFormula n x + antipodalGaussianBaseDensity n x * a)| ≤
      (e * (a + b) + b) * |antipodalGaussianBaseDensity n x| := by
  let D := antipodalGaussianBaseDensity n x
  let P := antipodalGaussianBaseTailFormula n x
  let f := antipodalGaussianBaseTailFormula n y
  have hd : |x - y| ≤ a + b := by
    calc
      |x - y| = |(x - y - a) + a| := by rw [sub_add_cancel]
      _ ≤ |x - y - a| + |a| := abs_add _ _
      _ ≤ a + b := by rw [abs_of_nonneg ha]; linarith
  calc
    |f - (P + D * a)| = |(f - P - (x - y) * D) + (x - y - a) * D| := by congr 1; ring
    _ ≤ |f - P - (x - y) * D| + |(x - y - a) * D| := abs_add _ _
    _ ≤ e * (|x - y| * |D|) + b * |D| := by
      rw [abs_mul]
      exact add_le_add hErr (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ ≤ e * ((a + b) * |D|) + b * |D| :=
      add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) he) _
    _ = _ := by ring

private theorem antipodal_absolute_error_of_ratio {f g e : ℝ} (hg : 0 < g)
    (h : |f / g - 1| ≤ e) : |f - g| ≤ e * g := by
  have hEq : (f / g - 1) * g = f - g := by field_simp [hg.ne']
  calc
    |f - g| = |(f / g - 1) * g| := by rw [hEq]
    _ = |f / g - 1| * g := by rw [abs_mul, abs_of_pos hg]
    _ ≤ _ := mul_le_mul_of_nonneg_right h hg.le

/-- Conditional on the indicators, scalar moderate-tail accuracy and local
Gaussian density accuracy give an explicit absolute remainder for the actual
self-normalized maximum. The denominator displacement enters linearly. -/
theorem antipodalConditionalSampleTail_remainder {n : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (hp : p ≤ 1) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x)
    (z : Fin n → Bool) {u b e : ℝ} (he : 0 ≤ e)
    (hSmall : moderateTailSmallConstant * ((1 / Real.sqrt n) * (1 + b)) ≤ 1)
    (hCalib : rademacherRelativeTailError n b ≤ 1)
    (hLocal : ∀ y : ℝ, |y - x| ≤ u →
      |antipodalGaussianBaseTailFormula n y - antipodalGaussianBaseTailFormula n x -
        (x - y) * antipodalGaussianBaseDensity n x| ≤ e * (|x - y| * |antipodalGaussianBaseDensity n x|))
    (hTail : ∀ y : ℝ, |y - x| ≤ u → 0 < antipodalGaussianBaseTailFormula n y ∧
      antipodalGaussianBaseTailFormula n y ≤ 2 * antipodalGaussianBaseTailFormula n x) :
    let k := (Finset.univ.filter fun i => z i = true).card
    let δ := (3 * (a ^ 2 / (n : ℝ))) * ((k : ℝ) + (n : ℝ) * p.toReal)
    let t := (a / Real.sqrt (n : ℝ)) * |(k : ℝ) - (n : ℝ) * p.toReal|
    δ < 1 → t + x * δ ≤ u → u < x → x + u ≤ b →
      |antipodalConditionalSampleTail (m := n) p a x z -
          (antipodalGaussianBaseTailFormula n x + antipodalGaussianBaseDensity n x * t)| ≤
        ((e * (t + x * δ) + x * δ) * |antipodalGaussianBaseDensity n x|) +
          (Real.exp 1 * rademacherRelativeTailError n b) * (2 * antipodalGaussianBaseTailFormula n x) := by
  intro k δ t hδ hRadius hu hxb
  let P := antipodalGaussianBaseTailFormula n x
  let D := antipodalGaussianBaseDensity n x
  let T := antipodalConditionalSampleTail (m := n) p a x z
  let v := x * δ
  let C := (e * (t + v) + v) * |D|
  let err := Real.exp 1 * rademacherRelativeTailError n b
  have hT : 0 ≤ t := by
    exact mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  have hv : 0 ≤ v := mul_nonneg hx hδ₀
  have hErr : 0 ≤ err := by
    have hu₀ : 0 ≤ u := (add_nonneg hT hv).trans hRadius
    have hb : 0 ≤ b := by linarith
    unfold err rademacherRelativeTailError
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg moderateTailRemainderConstant_bounds.1.le (by positivity))
  have hPoint (y : ℝ) (hY : |x - y - t| ≤ v) :
      |antipodalRademacherBaseTail n n y - (P + D * t)| ≤ C + err * (2 * P) := by
    have hClose : |y - x| ≤ t + v := by
      rw [abs_sub_comm]
      calc
        |x - y| = |(x - y - t) + t| := by rw [sub_add_cancel]
        _ ≤ |x - y - t| + |t| := abs_add _ _
        _ ≤ _ := by rw [abs_of_nonneg hT]; linarith
    have hyRadius := hClose.trans hRadius
    have hy₀ : 0 ≤ y := by linarith [(abs_le.mp hyRadius).1]
    have hy₁ : y ≤ b := by linarith [(abs_le.mp hyRadius).2]
    have hR := antipodalRademacherBaseTail_relative_le_interval hn hn hSmall hCalib hy₀ hy₁
    have hyP := hTail y hyRadius
    have hDiff := antipodal_absolute_error_of_ratio hyP.1 hR
    have hDiff' := hDiff.trans (mul_le_mul_of_nonneg_left hyP.2 hErr)
    have hLocal' := antipodal_local_tail_change hT he hY (hLocal y hyRadius)
    calc
      _ = |(antipodalRademacherBaseTail n n y - antipodalGaussianBaseTailFormula n y) +
          (antipodalGaussianBaseTailFormula n y - (P + D * t))| := by rw [sub_add_sub_cancel]
      _ ≤ |antipodalRademacherBaseTail n n y - antipodalGaussianBaseTailFormula n y| +
          |antipodalGaussianBaseTailFormula n y - (P + D * t)| := abs_add _ _
      _ ≤ _ := by
        unfold P D C err
        simpa only [add_comm] using add_le_add hDiff' hLocal'
  have hSand := antipodalConditionalSampleTail_sandwich hn hn p hp ha hx z hδ
  have hl := (abs_le.mp (hPoint (x - t + v) (by
    rw [show x - (x - t + v) - t = -v by ring, abs_neg, abs_of_nonneg hv]))).1
  have hh := (abs_le.mp (hPoint (x - t - v) (by
    rw [show x - (x - t - v) - t = v by ring, abs_of_nonneg hv]))).2
  change |T - (P + D * t)| ≤ C + err * (2 * P)
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact hl.trans (sub_le_sub_right hSand.1 _)
  · exact (sub_le_sub_right hSand.2 _).trans hh

end

end ModerateDeviations
