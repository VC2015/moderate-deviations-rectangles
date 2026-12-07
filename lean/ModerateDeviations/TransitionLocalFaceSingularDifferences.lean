import Mathlib.Analysis.Calculus.MeanValue

/-! Finite mixed differences from derivatives on a unit segment or box. -/

noncomputable section

namespace ModerateDeviations

open Set

/-- A uniform ordinary derivative bound controls the increment on a unit segment. -/
theorem localFace_unitSegment_difference_le (f f' : ℝ → ℝ) {K : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ K) :
    |f 1 - f 0| ≤ K := by
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hK t ⟨ht.1, ht.2.le⟩)

/-- Two successive mean-value bounds control the mixed difference across a square. -/
theorem localFace_unitSquare_mixedDifference_le (f f₁ f₁₂ : ℝ → ℝ → ℝ) {K : ℝ}
    (hf : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f t b) (f₁ a b) a)
    (hf₁ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      HasDerivAt (f₁ a) (f₁₂ a b) b)
    (hK : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |f₁₂ a b| ≤ K) :
    |(f 1 1 - f 1 0) - (f 0 1 - f 0 0)| ≤ K := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine localFace_unitSegment_difference_le (fun t => f t 1 - f t 0)
    (fun t => f₁ t 1 - f₁ t 0) (fun t ht => (hf t ht 1 h1).sub (hf t ht 0 h0)) ?_
  intro t ht
  exact localFace_unitSegment_difference_le (f₁ t) (f₁₂ t) (hf₁ t ht) (hK t ht)

/-- The mixed difference across the vertices of a cube is bounded by the
uniform mixed third derivative on that cube. -/
theorem localFace_unitCube_mixedDifference_le (f f₁ f₁₂ f₁₂₃ : ℝ → ℝ → ℝ → ℝ) {K : ℝ}
    (hf : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f t b c) (f₁ a b c) a)
    (hf₁ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f₁ a t c) (f₁₂ a b c) b)
    (hf₁₂ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      HasDerivAt (f₁₂ a b) (f₁₂₃ a b c) c)
    (hK : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, |f₁₂₃ a b c| ≤ K) :
    |((f 1 1 1 - f 1 1 0) - (f 1 0 1 - f 1 0 0)) -
      ((f 0 1 1 - f 0 1 0) - (f 0 0 1 - f 0 0 0))| ≤ K := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine localFace_unitSegment_difference_le
    (fun a => (f a 1 1 - f a 1 0) - (f a 0 1 - f a 0 0))
    (fun a => (f₁ a 1 1 - f₁ a 1 0) - (f₁ a 0 1 - f₁ a 0 0))
    (fun a ha => ((hf a ha 1 h1 1 h1).sub (hf a ha 1 h1 0 h0)).sub
      ((hf a ha 0 h0 1 h1).sub (hf a ha 0 h0 0 h0))) ?_
  intro a ha
  exact localFace_unitSquare_mixedDifference_le (f₁ a) (f₁₂ a) (f₁₂₃ a)
    (hf₁ a ha) (hf₁₂ a ha) (hK a ha)

end ModerateDeviations
