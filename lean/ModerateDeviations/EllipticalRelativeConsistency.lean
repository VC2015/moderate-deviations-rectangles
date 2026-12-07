import ModerateDeviations.EllipticalContrastExpectation
import ModerateDeviations.SignedContrastRelativeEndpoint

/-! Relative raw multiplier accuracy from the expected contrast discrepancy. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- A finite relative concentration bound for the raw multiplier, uniform
over every rectangle whose population exit probability is at least `α`. -/
theorem Observations.rawMultiplier_relative_failure_le_expectation {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hε₂ : ε ≤ 2) :
    let Γ := gaussianTailSquaredWidth h.gaussianFactor α
    let D (ω : Ω) := sInf {δ : ℝ | 0 ≤ δ ∧ SignedContrastError
      (rawSampleSecondMomentMatrix (fun i => X i ω)) (correlation μ X) δ}
    μ.real {ω | ¬ ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
      |gaussianExitProbability (multiplierLaw false false (fun i => X i ω)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ ε} ≤
      16 * signedContrastGaussianConstant * Γ * (∫ ω, D ω ∂μ) / ε := by
  intro Γ D
  let Δ (ω : Ω) := rawSquaredContrastDiscrepancy (correlation μ X) (fun i => X i ω)
  let c := signedContrastGaussianConstant * Γ
  let F (ω : Ω) := c * Δ ω
  have hc : 0 ≤ c := mul_nonneg signedContrastGaussianConstant_nonneg (sq_nonneg _)
  have hInt : Integrable F μ := h.integrable_rawSquaredContrastDiscrepancy.const_mul c
  have hD : (∫ ω, D ω ∂μ) = ∫ ω, Δ ω ∂μ :=
    integral_congr_ae h.ae_rawSignedContrastError_sInf_eq
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hSubset : ∀ᵐ ω ∂μ, (¬ ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
      |gaussianExitProbability (multiplierLaw false false (fun i => X i ω)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ ε) → ε / 16 ≤ F ω := by
    filter_upwards [h.ae_isLeast_rawSignedContrastError] with ω hLeast
    contrapose!
    intro hSmall A hEligible
    have hError : SignedContrastError (rawSampleSecondMomentMatrix (fun i => X i ω))
        (h.gaussianFactor * h.gaussianFactor.transpose) (Δ ω) := by
      rw [h.gaussianFactor_covariance]
      exact hLeast.1.2
    have hR := signedContrast_multiplier_relative h.dimension h.gaussianFactor hUnit false false
      (fun i => X i ω) hLeast.1.1 hα hError (show F ω ≤ 1 / 8 by linarith only [hSmall, hε₂])
      A hEligible
    change |gaussianExitProbability (multiplierLaw false false (fun i => X i ω)) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * F ω at hR
    linarith only [hR, hSmall]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => mul_nonneg hc (norm_nonneg _)) : 0 ≤ᵐ[μ] F)
    hInt (ε / 16)
  calc
    _ ≤ μ.real {ω | ε / 16 ≤ F ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
    _ ≤ (∫ ω, F ω ∂μ) / (ε / 16) := (le_div_iff₀' (by positivity)).mpr hMarkov
    _ = _ := by rw [hD, integral_const_mul]; dsimp [F, c]; ring

end

end ModerateDeviations
