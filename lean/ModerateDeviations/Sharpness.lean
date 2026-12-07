import Mathlib

open scoped BigOperators

namespace ModerateDeviations

/-- One observation in the Bernoulli-activation construction of Appendix C.2. -/
def activatedCoordinate (active : Bool) (common amplitude localSign : ℝ) : ℝ :=
  if active then amplitude * localSign else common

/-- All coordinates have the same square on each row, since activation turns off
the common term and both signs have unit magnitude. -/
theorem activatedCoordinate_sq (active : Bool) {common amplitude localSign : ℝ}
    (hCommon : common ^ 2 = 1) (hLocal : localSign ^ 2 = 1) :
    activatedCoordinate active common amplitude localSign ^ 2 =
      if active then amplitude ^ 2 else 1 := by
  cases active <;> simp [activatedCoordinate, mul_pow, hCommon, hLocal]

/-- The common sum of squares is exactly `n - N + N * a²`, where `N`
counts activated rows. The formula holds for every coordinate and every
realization of the signs. -/
theorem activation_sum_squares {n d : ℕ} (active : Fin n → Bool)
    (commonSign : Fin n → ℝ) (localSign : Fin n → Fin d → ℝ) (a : ℝ)
    (hCommon : ∀ i, commonSign i ^ 2 = 1) (hLocal : ∀ i j, localSign i j ^ 2 = 1)
    (j : Fin d) :
    let N := (Finset.univ.filter (fun i => active i = true)).card
    ∑ i, activatedCoordinate (active i) (commonSign i) a (localSign i j) ^ 2 =
      (n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2 := by
  dsimp
  have hrow (i : Fin n) :
      activatedCoordinate (active i) (commonSign i) a (localSign i j) ^ 2 =
        1 + (if active i = true then a ^ 2 - 1 else 0) := by
    rw [activatedCoordinate_sq (active i) (hCommon i) (hLocal i j)]
    cases active i <;> simp <;> ring
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  ring

end ModerateDeviations
