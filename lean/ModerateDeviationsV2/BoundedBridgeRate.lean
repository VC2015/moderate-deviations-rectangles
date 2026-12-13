import ModerateDeviations.BoundedBridgeIntegral
import ModerateDeviations.Radius
import ModerateDeviations.BoundedRelative
import ModerateDeviationsV2.BoundedBridgeIntegral

namespace ModerateDeviations.V2

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The bounded-envelope scale in Theorem 3.2. -/
def boundedBridgeRate (n d : ℕ) (α : ℝ) : ℝ :=
  let H := rectangleLogScale n d α
  H * Real.sqrt H * Real.sqrt (1 : ℝ) / Real.sqrt (n : ℝ) + 1 / (n : ℝ) ^ 2

end
end ModerateDeviations.V2
