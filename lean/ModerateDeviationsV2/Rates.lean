import ModerateDeviationsV2.BoundedBridgeRate
import ModerateDeviationsV2.FiniteEnvelopeBridgeRate
import ModerateDeviationsV2.EnvelopeRelative

namespace ModerateDeviations.V2

open RectangleCLT RectangleCLTArxivV1

/-- At comparison factor one, trimming and the bootstrap use the same cutoff. -/
theorem sharp_cutoffs (N H q : ℝ) :
    envelopeTruncationCutoff N H 1 q = (N / H) ^ (1 / q) ∧
    finiteEnvelopeBridgeCutoff N H 1 q = (N / H) ^ (1 / q) := by
  simp only [envelopeTruncationCutoff, finiteEnvelopeBridgeCutoff,
    Real.sqrt_one, mul_one, and_self]

/-- The bounded part of Theorem 3.2, with the exceptional probability separated. -/
theorem boundedBridgeRate_eq (n d : ℕ) (α : ℝ) :
    boundedBridgeRate n d α =
      let H := rectangleLogScale n d α
      H * Real.sqrt H / Real.sqrt (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  simp only [boundedBridgeRate, Real.sqrt_one, mul_one]

/-- The finite-moment part of Theorem 3.2 has the rate of Theorem 2.7. -/
theorem finiteEnvelopeBridgeRate_eq (n d : ℕ) (α q : ℝ) :
    finiteEnvelopeBridgeRate n d α q =
      finiteEnvelopeRate n (rectangleLogScale n d α) q + 1 / (n : ℝ) ^ 2 := by
  simp only [finiteEnvelopeBridgeRate, finiteEnvelopeRate, Real.one_rpow, mul_one]

end ModerateDeviations.V2
