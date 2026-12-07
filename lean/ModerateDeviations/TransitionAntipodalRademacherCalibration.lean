import ModerateDeviations.TransitionAntipodalTails
import ModerateDeviations.TransitionSharedAmplitudeNoMark

/-! Relative tail transfer to the undisplaced absolute Rademacher maximum in
the nearly opposite pair example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4

noncomputable section

/-- The absolute Rademacher maximum has the same multiplicative accuracy as
the scalar Rademacher moderate-tail estimate, for any number of local pairs. -/
theorem antipodalRademacherBaseTail_relative_le {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {x : ℝ} (hx : 0 ≤ x)
    (hSmall : moderateTailSmallConstant * ((1 / Real.sqrt n) * (1 + x)) ≤ 1)
    (hErr : rademacherRelativeTailError n x ≤ 1) :
    |antipodalRademacherBaseTail n m x / antipodalGaussianBaseTailFormula m x - 1| ≤
      Real.exp 1 * rademacherRelativeTailError n x := by
  let p := familyRademacherUpperTail n x
  let z := normalSurvival x
  obtain ⟨hp, hlog⟩ := familyRademacher_log_tail hn hx hSmall
  have hz₀ : 0 < z := normalSurvival_pos x
  have hLog : |Real.log (p / z)| ≤ rademacherRelativeTailError n x := hlog
  have hRatio : |p / z - 1| ≤ Real.exp 1 * rademacherRelativeTailError n x := by
    have h := abs_exp_sub_one_le_exp_one_mul (hLog.trans hErr)
    rw [Real.exp_log (div_pos hp hz₀)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hLog (Real.exp_nonneg _))
  have hPabs : 2 * p = (familySignLaw n).real {g | x < |familyRademacherScalarSum g|} :=
    (antipodal_familyRademacher_absolute_tail n hx).symm
  have hZabs : 2 * z = (gaussianReal 0 1).real {g | x < MaximumKind.absolute.scalarScore g} :=
    (transitionScalarGaussianTail_eq .absolute hx).symm
  have h := transitionIndependentExit_relative_le hm (p := 2 * p) (z := 2 * z)
    (hPabs ▸ measureReal_nonneg) (hPabs ▸ measureReal_le_one) (mul_pos two_pos hz₀)
    (hZabs ▸ measureReal_le_one)
  rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  rw [antipodalRademacherBaseTail_eq n m hx]
  exact h.trans hRatio

/-- A single scalar error envelope controls every shifted threshold in a
nonnegative bounded interval. -/
theorem antipodalRademacherBaseTail_relative_le_interval {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {b : ℝ}
    (hSmall : moderateTailSmallConstant * ((1 / Real.sqrt n) * (1 + b)) ≤ 1)
    (hErr : rademacherRelativeTailError n b ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    |antipodalRademacherBaseTail n m x / antipodalGaussianBaseTailFormula m x - 1| ≤
      Real.exp 1 * rademacherRelativeTailError n b := by
  have hSc : moderateTailSmallConstant * ((1 / Real.sqrt n) * (1 + x)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hxb 1) (by positivity))
      moderateTailSmallConstant_bounds.1.le).trans hSmall
  have hErr' : rademacherRelativeTailError n x ≤ rademacherRelativeTailError n b := by
    unfold rademacherRelativeTailError
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (add_le_add_left hxb 1) (Real.sqrt_nonneg _))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxb _) (Nat.cast_nonneg _)))
      moderateTailRemainderConstant_bounds.1.le
  exact (antipodalRademacherBaseTail_relative_le hn hm hx hSc (hErr'.trans hErr)).trans
    (mul_le_mul_of_nonneg_left hErr' (Real.exp_nonneg _))

end

end ModerateDeviations
