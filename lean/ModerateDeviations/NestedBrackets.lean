import Mathlib

namespace ModerateDeviations

/-- A strict population tail on the positive half-line can be paired with an
antitone tail that is flat at the nominal level. The two relative error checks
at brackets chosen without slack then hold, although the left quantile is below both.
Here the level and error tolerance are both one eighth. -/
theorem flat_tail_at_lower_bracket :
    let p := fun x : ℝ => 1 / (5 + 2*x)
    let t := fun x : ℝ => min (1/8) (p x)
    ContinuousOn p (Set.Ioi 0) ∧ StrictAntiOn p (Set.Ioi 0) ∧
    AntitoneOn t (Set.Ioi 0) ∧
    p 1 = (1/8) / (1 - 1/8) ∧ p 2 = (1/8) / (1 + 1/8) ∧
    |t 1 / p 1 - 1| ≤ 1/8 ∧ |t 2 / p 2 - 1| ≤ 1/8 ∧
    sInf {x | 0 < x ∧ t x ≤ 1/8} = 0 := by
  dsimp only
  have dec : StrictAntiOn (fun x : ℝ => 1 / (5 + 2*x)) (Set.Ioi 0) := by
    intro a ha b _ hab
    apply one_div_lt_one_div_of_lt <;> simp only [Set.mem_Ioi] at * <;> linarith
  refine ⟨continuousOn_const.div (by fun_prop) (fun x hx => ?_), dec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Set.mem_Ioi.mp hx
    positivity
  · intro a ha b hb hab
    exact min_le_min_left _ (dec.antitoneOn ha hb hab)
  · norm_num
  · norm_num
  · norm_num
    rw [abs_of_nonneg (by norm_num)]
  · norm_num
  · simp only [min_le_left, and_true]
    exact csInf_Ioi

end ModerateDeviations
