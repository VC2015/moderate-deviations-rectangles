import ModerateDeviations.Root

namespace ModerateDeviations

/-- On the probability domain the piecewise count equals the single floor
used in Lemma 2.1 of the December 6 manuscript. -/
theorem replicationCount_eq_floor {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    replicationCount p = ⌊1 / p⌋₊ := by
  by_cases h : p ≤ 1 / 2
  · rw [replicationCount, if_pos h]
  · rw [replicationCount, if_neg h]
    symm
    apply Nat.floor_eq_on_Ico
    constructor
    · simpa using (le_div_iff₀ hp).mpr (show (1 : ℝ) * p ≤ 1 by simpa)
    · rw [Nat.cast_one]
      apply (div_lt_iff₀ hp).mpr
      linarith

/-- Relative error for one exit from an additive comparison of the survival
probabilities of exactly ⌊1/p⌋ independent copies. -/
theorem root_floor {p s ε : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hε : ε ≤ 1 / 8)
    (h : |(1 - s) ^ ⌊1 / p⌋₊ - (1 - p) ^ ⌊1 / p⌋₊| ≤ ε) :
    |s / p - 1| ≤ 16 * ε := by
  apply root hp hp₁ hs hs₁ hε
  simpa only [replicationCount_eq_floor hp hp₁] using h

end ModerateDeviations
