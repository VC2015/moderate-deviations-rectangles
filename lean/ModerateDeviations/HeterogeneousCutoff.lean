import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cutoff for the heterogeneous comparison

The cutoff equals one below zero and zero above one. Each of its first three
derivatives is continuous and vanishes outside the transition interval.
-/

noncomputable section

namespace ModerateDeviations

/-- A fixed smooth cutoff for the grouped score comparison. -/
def heterogeneousCutoff (x : ℝ) : ℝ :=
  1 - Real.smoothTransition x

theorem heterogeneousCutoff_contDiff : ContDiff ℝ 3 heterogeneousCutoff :=
  contDiff_const.sub Real.smoothTransition.contDiff

theorem heterogeneousCutoff_nonneg (x : ℝ) : 0 ≤ heterogeneousCutoff x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one x)

theorem heterogeneousCutoff_le_one (x : ℝ) : heterogeneousCutoff x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg x)

theorem heterogeneousCutoff_one_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    heterogeneousCutoff x = 1 := by
  simp [heterogeneousCutoff, Real.smoothTransition.zero_of_nonpos hx]

theorem heterogeneousCutoff_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    heterogeneousCutoff x = 0 := by
  simp [heterogeneousCutoff, Real.smoothTransition.one_of_one_le hx]

private theorem iteratedDeriv_succ_constant (k : ℕ) (c : ℝ) :
    iteratedDeriv (k + 1) (fun _ : ℝ => c) = fun _ => 0 := by
  induction k with
  | zero => simp [deriv_const']
  | succ k ih => rw [iteratedDeriv_succ, ih, deriv_const']

theorem heterogeneousCutoff_iteratedDeriv_succ_eq_zero (k : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : iteratedDeriv (k + 1) heterogeneousCutoff x = 0 := by
  by_cases h₀ : x < 0
  · have hconst : Set.EqOn heterogeneousCutoff (fun _ => (1 : ℝ)) (Set.Iio 0) :=
      fun _ hy => heterogeneousCutoff_one_of_nonpos (Set.mem_Iio.mp hy).le
    exact (hconst.iteratedDeriv_of_isOpen isOpen_Iio _ h₀).trans
      (congrFun (iteratedDeriv_succ_constant k 1) x)
  · have h₁ : 1 < x := by
      by_contra! h
      exact hx ⟨le_of_not_gt h₀, h⟩
    have hconst : Set.EqOn heterogeneousCutoff (fun _ => (0 : ℝ)) (Set.Ioi 1) :=
      fun _ hy => heterogeneousCutoff_zero_of_one_le (Set.mem_Ioi.mp hy).le
    exact (hconst.iteratedDeriv_of_isOpen isOpen_Ioi _ h₁).trans
      (congrFun (iteratedDeriv_succ_constant k 0) x)

private theorem heterogeneousCutoff_iteratedDeriv_succ_bound (k : ℕ) (hk : k + 1 ≤ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |iteratedDeriv (k + 1) heterogeneousCutoff x| ≤ K := by
  have hcont := (contDiff_nat_iff_iteratedDeriv.mp heterogeneousCutoff_contDiff).1 (k + 1) hk
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨K, hK⟩ := hcompact.bddAbove_image hcont.abs.continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (hK ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [heterogeneousCutoff_iteratedDeriv_succ_eq_zero k hx, abs_zero]
    exact le_max_left _ _

/-- The cutoff admits fixed global bounds for its first three derivatives. -/
theorem heterogeneousCutoff_deriv_bounds :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      (∀ x, |deriv heterogeneousCutoff x| ≤ K₁) ∧
      (∀ x, |iteratedDeriv 2 heterogeneousCutoff x| ≤ K₂) ∧
      (∀ x, |iteratedDeriv 3 heterogeneousCutoff x| ≤ K₃) := by
  obtain ⟨K₁, hK₁, h₁⟩ := heterogeneousCutoff_iteratedDeriv_succ_bound 0 (by decide)
  obtain ⟨K₂, hK₂, h₂⟩ := heterogeneousCutoff_iteratedDeriv_succ_bound 1 (by decide)
  obtain ⟨K₃, hK₃, h₃⟩ := heterogeneousCutoff_iteratedDeriv_succ_bound 2 (by decide)
  refine ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, ?_, h₂, h₃⟩
  simpa only [Nat.zero_add, iteratedDeriv_one] using h₁

end ModerateDeviations
