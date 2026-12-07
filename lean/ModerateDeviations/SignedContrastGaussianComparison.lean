import ModerateDeviations.IntrinsicSignedContrastUnit
import ModerateDeviations.SignedContrastLiftComparison

/-! The full intrinsic signed-contrast comparison in Equation (3.1). -/

namespace ModerateDeviations

noncomputable section

/-- A universal constant for the comparison with arbitrary marginal variances. -/
def signedContrastGaussianConstant : ℝ :=
  11 * intrinsicSignedContrastUnitConstant + 16 * gaussianLiftRectangleConstant + 16

theorem signedContrastGaussianConstant_nonneg : 0 ≤ signedContrastGaussianConstant := by
  have hMult : 0 ≤ gaussianRectangleMultiplicativeConstant := by
    unfold gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
    positivity
  unfold signedContrastGaussianConstant intrinsicSignedContrastUnitConstant
    intrinsicPairMomentConstant gaussianLiftRectangleConstant
  positivity

/-- Relative variance error on all signed contrasts gives the linear
squared-width rectangle comparison, including singular Gaussian laws. -/
theorem signedContrastGaussianInput_proved :
    SignedContrastGaussianInput signedContrastGaussianConstant := by
  have hUnit : 0 ≤ intrinsicSignedContrastUnitConstant := by
    unfold intrinsicSignedContrastUnitConstant intrinsicPairMomentConstant
    positivity
  exact @signedContrastGaussianInput_of_unitDiagonal _ hUnit (by
    intro d hd A B δ hδ hA hB h
    exact signedContrast_gaussianComparison_unit_width hd A B h hA hB hδ)

end

end ModerateDeviations
