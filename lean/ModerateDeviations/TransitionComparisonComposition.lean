import ModerateDeviations.TransitionClippedRetained
import ModerateDeviations.TransitionRetainedComparison

/-! Ratios for combining the clipped comparison with the Gaussian change. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1

noncomputable section

/-- With no discarded observations, the Gaussian change is small in
relative units, so it can be combined with the clipped comparison. -/
theorem transition_compose_clipped_relative {e p p' η A D : ℝ}
    (hp : 0 < p) (hp' : 0 < p') (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hCov : |Real.log (p' / p)| ≤ A * η) (hClip : |e / p' - 1| ≤ D * η) :
    |e / p - 1| ≤ ((A + D) * Real.exp A) * η := by
  let u := A * η
  have hu : 0 ≤ u := mul_nonneg hA hη
  have huA : u ≤ A := by dsimp [u]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hη₁ hA
  have hP : 0 < p' / p := div_pos hp' hp
  obtain ⟨hLo, hHi⟩ := abs_le.mp hCov
  have hLower : Real.exp (-u) ≤ p' / p := by
    rw [← Real.exp_log hP]
    exact Real.exp_le_exp.mpr hLo
  have hUpper : p' / p ≤ Real.exp u := by
    rw [← Real.exp_log hP]
    exact Real.exp_le_exp.mpr hHi
  have hUpperA : p' / p ≤ Real.exp A := hUpper.trans (Real.exp_le_exp.mpr huA)
  have hExp : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    nlinarith only [h]
  have hCov' : |p' / p - 1| ≤ u * Real.exp A := by
    have hExpA : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA
    apply abs_le.mpr
    constructor
    · have h := le_mul_of_one_le_right hu hExpA
      linarith only [hLower, Real.add_one_le_exp (-u), h]
    · have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huA) hu
      linarith only [hUpper, hExp, h]
  have hRewrite : e / p - 1 = (e / p' - 1) * (p' / p) + (p' / p - 1) := by
    field_simp [hp.ne', hp'.ne']
  rw [hRewrite]
  calc
    _ ≤ |(e / p' - 1) * (p' / p)| + |p' / p - 1| := abs_add_le _ _
    _ ≤ (D * η) * Real.exp A + u * Real.exp A := by
      rw [abs_mul, abs_of_pos hP]
      exact add_le_add (mul_le_mul hClip hUpperA hP.le (mul_nonneg hD hη)) hCov'
    _ = _ := by dsimp [u]; ring

/-- A mask with positive count only needs an upper bound. A log covariance
cost of at most `A + B * r` gives the exponential count weight. -/
theorem transition_compose_clipped_upper {e p p' η A B D r : ℝ}
    (hp : 0 < p) (hp' : 0 < p') (hη₁ : η ≤ 1) (hD : 0 ≤ D)
    (hCov : |Real.log (p' / p)| ≤ A + B * r) (hClip : |e / p' - 1| ≤ D * η) :
    e ≤ ((1 + D) * Real.exp A) * p * Real.exp (B * r) := by
  have hP : 0 < p' / p := div_pos hp' hp
  have hU : p' / p ≤ Real.exp (A + B * r) := by
    rw [← Real.exp_log hP]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hCov)
  have hClip' : e ≤ (1 + D) * p' := by
    apply (div_le_iff₀ hp').mp
    have h := mul_le_mul_of_nonneg_left hη₁ hD
    linarith only [(abs_le.mp hClip).2, h]
  have hp'' : p' ≤ Real.exp (A + B * r) * p := (div_le_iff₀ hp).mp hU
  calc
    _ ≤ (1 + D) * p' := hClip'
    _ ≤ (1 + D) * (Real.exp (A + B * r) * p) := mul_le_mul_of_nonneg_left hp'' (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

end

end ModerateDeviations
