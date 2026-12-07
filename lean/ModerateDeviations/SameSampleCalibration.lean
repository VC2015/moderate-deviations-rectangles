import ModerateDeviations.Quantiles

/-! Relative rejection size for a critical value computed on the same sample. -/

namespace ModerateDeviations

open MeasureTheory

noncomputable section

/-- The first positive threshold where the conditional exit probability
is at most the nominal level. -/
def positiveConditionalQuantile {Ω : Type*} (tail : Ω → ℝ → ℝ) (α : ℝ) (ω : Ω) : ℝ :=
  sInf {x | 0 < x ∧ tail ω x ≤ α}

/-- Positive deterministic brackets with slack control a sample-dependent
critical value. The sampling and conditional probabilities are compared at
the same two thresholds, and one exceptional event covers both conditional
errors. -/
theorem same_sample_relative_size_of_slack_brackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (score : Ω → ℝ)
    (tail : Ω → ℝ → ℝ) (bad : Set Ω) {α δ ε r β qMinus qPlus : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hSlack : δ < ε) (hε : ε < 1 / 4) (hr : 0 ≤ r)
    (hqMinus : 0 < qMinus) (hqPlus : 0 < qPlus) (hBad : μ.real bad ≤ β)
    (hMonotone : ∀ ω ∉ bad, AntitoneOn (tail ω) (Set.Ioi 0))
    (hConditional : ∀ ω ∉ bad,
      |tail ω qMinus / (α / (1 - ε)) - 1| ≤ δ ∧
      |tail ω qPlus / (α / (1 + ε)) - 1| ≤ δ)
    (hSamplingMinus : |μ.real {ω | qMinus < score ω} / (α / (1 - ε)) - 1| ≤ r)
    (hSamplingPlus : |μ.real {ω | qPlus < score ω} / (α / (1 + ε)) - 1| ≤ r) :
    |μ.real {ω | positiveConditionalQuantile tail α ω < score ω} / α - 1| ≤
      (4 / 3) * (r + ε) + β / α := by
  let reject : Set Ω := {ω | positiveConditionalQuantile tail α ω < score ω}
  let plus : Set Ω := {ω | qPlus < score ω}
  let minus : Set Ω := {ω | qMinus < score ω}
  have hBracket (ω : Ω) (hω : ω ∉ bad) :
      qMinus ≤ positiveConditionalQuantile tail α ω ∧
      positiveConditionalQuantile tail α ω ≤ qPlus :=
    positive_quantile_bracket_of_relative_errors_with_slack (hMonotone ω hω)
      hα hδ hSlack hε hqMinus hqPlus (hConditional ω hω).1 (hConditional ω hω).2
  have hSubsetLower : plus \ bad ⊆ reject := by
    intro ω hω
    exact (hBracket ω hω.2).2.trans_lt hω.1
  have hSubsetUpper : reject ⊆ minus ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · exact Or.inl ((hBracket ω hb).1.trans_lt hω)
  have hEvent := same_sample_event_probability_bounds μ hSubsetLower hSubsetUpper
  have hLower : μ.real plus - β ≤ μ.real reject := by
    linarith only [hEvent.1, hBad]
  have hUpper : μ.real reject ≤ μ.real minus + β := by
    linarith only [hEvent.2, hBad]
  have hε0 : 0 ≤ ε := hδ.trans hSlack.le
  have hDenMinus : 0 < 1 - ε := by linarith
  have hDenPlus : 0 < 1 + ε := by linarith
  have hMassMinus : μ.real minus ≤ (1 + r) * α / (1 - ε) := by
    rw [mul_div_assoc]
    exact (div_le_iff₀ (div_pos hα hDenMinus)).mp
      (by linarith only [(abs_le.mp hSamplingMinus).2])
  have hMassPlus : (1 - r) * α / (1 + ε) ≤ μ.real plus := by
    rw [mul_div_assoc]
    exact (le_div_iff₀ (div_pos hα hDenPlus)).mp
      (by linarith only [(abs_le.mp hSamplingPlus).1])
  exact same_sample_size_bound hα hε0 hε hr hLower hUpper hMassPlus hMassMinus

end

end ModerateDeviations
