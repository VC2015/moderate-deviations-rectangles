import Mathlib

open scoped InnerProductSpace

namespace ModerateDeviations

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The population Gram pairs selected in Appendix B. -/
def NearlyOpposite (v : ι → E) (c₀ : ℝ) (i j : ι) : Prop :=
  i ≠ j ∧ 1 + ⟪v i, v j⟫_ℝ < c₀ / 8

theorem nearly_opposite_symmetric (v : ι → E) (c₀ : ℝ) :
    Symmetric (NearlyOpposite v c₀) := by
  intro i j h
  refine ⟨h.1.symm, ?_⟩
  change 1 + ⟪v j, v i⟫_ℝ < c₀ / 8
  simpa only [real_inner_comm (v i) (v j)] using h.2

theorem nearly_opposite_irreflexive (v : ι → E) (c₀ : ℝ) :
    Irreflexive (NearlyOpposite v c₀) := by
  intro i h
  exact h.1 rfl

/-- Each unit Gram vector has at most one nearly opposite partner under the
population one-sided correlation gap. -/
theorem nearly_opposite_partner_unique (v : ι → E) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hUnit : ∀ i, ‖v i‖ = 1)
    (hGap : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ 1 - c₀)
    {i j k : ι} (hij : NearlyOpposite v c₀ i j) (hik : NearlyOpposite v c₀ i k) :
    j = k := by
  by_contra hjk
  have hjSq : ‖v i + v j‖ ^ 2 < c₀ / 4 := by
    rw [norm_add_sq_real, hUnit i, hUnit j]
    linarith only [hij.2]
  have hkSq : ‖v i + v k‖ ^ 2 < c₀ / 4 := by
    rw [norm_add_sq_real, hUnit i, hUnit k]
    linarith only [hik.2]
  have hjkSq : 2 * c₀ ≤ ‖v j - v k‖ ^ 2 := by
    rw [norm_sub_sq_real, hUnit j, hUnit k]
    linarith only [hGap j k hjk]
  have hDifference : (v i + v j) - (v i + v k) = v j - v k := by abel
  have hTriangle : ‖v j - v k‖ ≤ ‖v i + v j‖ + ‖v i + v k‖ := by
    simpa only [hDifference] using norm_sub_le (v i + v j) (v i + v k)
  have hTriangleSq : ‖v j - v k‖ ^ 2 ≤ (‖v i + v j‖ + ‖v i + v k‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hTriangle
  have hSumSq : (‖v i + v j‖ + ‖v i + v k‖) ^ 2 ≤
      2 * (‖v i + v j‖ ^ 2 + ‖v i + v k‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖v i + v j‖ - ‖v i + v k‖)]
  linarith only [hjSq, hkSq, hjkSq, hTriangleSq, hSumSq, hc₀]

/-- Correlation minus one identifies the second unit Gram vector with the
negative of the first, including in singular covariance representations. -/
theorem unit_vector_eq_neg_of_inner_eq_neg_one {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hInner : ⟪u, v⟫_ℝ = -1) :
    v = -u := by
  have hSq : ‖v + u‖ ^ 2 = 0 := by
    rw [add_comm v u, norm_add_sq_real, hu, hv, hInner] <;> norm_num
  have hZero : v + u = 0 := by
    simpa only [sq_eq_zero_iff, norm_eq_zero] using hSq
  calc
    v = (v + u) + (-u) := by abel
    _ = -u := by rw [hZero, zero_add]

end ModerateDeviations
