import ModerateDeviations.SignedContrastGaussianComparison
import ModerateDeviations.SignedContrastRelative

/-! The relative Gaussian and multiplier conclusions of Equation (3.1). -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- The relative Gaussian exit comparison with the infimum contrast
discrepancy, allowing a singular reference and comparison law. -/
theorem signedContrast_gaussian_relative {d : ℕ} (hd : 0 < d)
    (population comparison : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (population * population.transpose) j j = 1)
    (hExists : ∃ δ : ℝ, 0 ≤ δ ∧ SignedContrastError (comparison * comparison.transpose)
      (population * population.transpose) δ) {α : ℝ} (hα : 0 < α) :
    let δ := sInf {r : ℝ | 0 ≤ r ∧ SignedContrastError (comparison * comparison.transpose)
      (population * population.transpose) r}
    let r := signedContrastGaussianConstant * gaussianTailSquaredWidth population α * δ
    r ≤ 1 / 8 → ∀ A : ClosedRectangle d,
      α ≤ gaussianExitProbability (gaussianLaw population) A →
      |gaussianExitProbability (gaussianLaw comparison) A /
        gaussianExitProbability (gaussianLaw population) A - 1| ≤ 16 * r := by
  obtain ⟨hδ, hContrast⟩ := signedContrastError_sInf _ _ hExists
  intro δ _ hSmall A hEligible
  exact signedContrast_relative_of_additive signedContrastGaussianConstant_nonneg
    signedContrastGaussianInput_proved hd population comparison hUnit hδ hα hContrast hSmall A hEligible

/-- Any of the four actual multiplier laws satisfies the same relative
bound whenever its realized covariance has the required contrast accuracy. -/
theorem signedContrast_multiplier_relative {n d : ℕ} (hd : 0 < d)
    (population : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (population * population.transpose) j j = 1)
    (centered standardized : Bool) (sample : Fin n → Vector d)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hContrast : SignedContrastError
      (covariance (multiplierLaw centered standardized sample) id)
      (population * population.transpose) δ) :
    let r := signedContrastGaussianConstant * gaussianTailSquaredWidth population α * δ
    r ≤ 1 / 8 → ∀ A : ClosedRectangle d,
      α ≤ gaussianExitProbability (gaussianLaw population) A →
      |gaussianExitProbability (multiplierLaw centered standardized sample) A /
        gaussianExitProbability (gaussianLaw population) A - 1| ≤ 16 * r :=
  signedContrast_multiplier_relative_of_additive signedContrastGaussianConstant_nonneg
    signedContrastGaussianInput_proved hd population hUnit centered standardized sample hδ hα hContrast

end

end ModerateDeviations
