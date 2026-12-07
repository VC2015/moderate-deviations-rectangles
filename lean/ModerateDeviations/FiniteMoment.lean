import Mathlib

namespace ModerateDeviations

/-- Appending observations cannot increase the squared positive part of the
self-normalized sum by more than the number appended. The sum bound on the
new observations is the usual Cauchy–Schwarz bound. This form also covers
a column whose appended entries are all zero. -/
theorem appended_selfNormalized_sq_le
    {S Q Snew Qnew r : ℝ} (hQ : 0 < Q) (hQnew : 0 ≤ Qnew) (hr : 0 ≤ r)
    (hNew : Snew ≤ Real.sqrt (r * Qnew)) :
    (max 0 (S + Snew)) ^ 2 / (Q + Qnew) ≤ (max 0 S) ^ 2 / Q + r := by
  let a := max 0 S / Real.sqrt Q
  let b := Real.sqrt r
  let c := Real.sqrt Q
  let d := Real.sqrt Qnew
  have hc : 0 < c := Real.sqrt_pos.mpr hQ
  have hac : a * c = max 0 S := (div_mul_cancel₀ _ hc.ne')
  have hbd : b * d = Real.sqrt (r * Qnew) := (Real.sqrt_mul hr Qnew).symm
  have hsum : max 0 (S + Snew) ≤ a * c + b * d := by
    rw [hac, hbd]
    exact max_le (add_nonneg (le_max_left _ _) (Real.sqrt_nonneg _))
      (add_le_add (le_max_right _ _) hNew)
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hQ hQnew)).mpr
  calc
    (max 0 (S + Snew)) ^ 2 ≤ (a * c + b * d) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hsum 2
    _ ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      nlinarith only [sq_nonneg (a * d - b * c)]
    _ = ((max 0 S) ^ 2 / Q + r) * (Q + Qnew) := by
      dsimp [a, b, c, d]
      rw [div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hQnew, Real.sq_sqrt hr]

end ModerateDeviations
