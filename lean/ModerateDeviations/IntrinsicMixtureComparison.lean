import ModerateDeviations.IntrinsicRetainedRates
import ModerateDeviations.MontgomerySmithPruss
import ModerateDeviations.SignedContrastGaussianComparison

/-! The intrinsic multiplier reduction with the proved mixture comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

universe u v

noncomputable section

/-- The expectation form of Equation (E.1) with a universal constant. -/
theorem integral_empiricalClassDiscrepancy_mixture_le_exists :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [MeasurableSpace E]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} [NeZero n]
        {X : Fin n → Ω → E}, (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X μ →
        ∀ (F : Fin m → E → ℝ), (∀ a, Measurable (F a)) →
          (∀ a i, Integrable (fun ω => F a (X i ω)) μ) →
          let P := equalWeightMixture (fun i => μ.map (X i))
          (∫ ω, empiricalClassDiscrepancy P F (fun i => X i ω) ∂μ) ≤
            C ^ 2 * ∫ y, empiricalClassDiscrepancy P F y ∂copyMeasure n P := by
  obtain ⟨C, hC⟩ := montgomerySmithPrussComparison.{u, v}
  exact ⟨C, hC.1, fun hX hIndep F hF hInt =>
    integral_empiricalClassDiscrepancy_mixture_le hX hIndep F hF hInt hC⟩

/-- Theorem 3.1 at its printed rate, conditional on the signed Gaussian
comparison and the retained iid width-sensitive concentration estimate. -/
theorem Observations.intrinsicMultiplier_relative_tail_of_gaussian_and_iid
    {K a C G : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hC : 0 < C) (hG : 0 ≤ G)
    (hGaussian : SignedContrastGaussianInput G) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B v : ℝ},
      IntrinsicRetainedMixtureConcentrationInput.{u} B K a C →
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      (∀ w : Fin d × Fin d, w.1 ≠ w.2 →
        0 < sampleContrastVariance (correlation μ X) w →
        ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
          K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w))) →
      1 ≤ v →
      let η := intrinsicRetainedEmpiricalRate n a (standardizedSignedContrastWidth h.gaussianFactor) v
      μ.real {ω | ¬ ∀ (α : ℝ) (A : ClosedRectangle d), 0 < α →
        α ≤ gaussianExitProbability h.gaussianTarget A →
        let w := tailAdjustedWidth h.gaussianWidth α
        w^2 * η ≤ c → ∀ centered standardized,
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤ L * (w^2 * η)} ≤ 2 * Real.exp (-v) := by
  obtain ⟨_, hMixture⟩ := montgomerySmithPrussComparison.{u, 0}
  exact Observations.intrinsicMultiplier_relative_tail_of_retainedInputs_printedRate
    hK ha hC hG hGaussian hMixture

/-- Theorem 3.1 at its printed rate, using the checked signed Gaussian and
mixture comparisons. The retained iid width-sensitive estimate is the
remaining input. -/
theorem Observations.intrinsicMultiplier_relative_tail_of_iid
    {K a C : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hC : 0 < C) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B v : ℝ},
      IntrinsicRetainedMixtureConcentrationInput.{u} B K a C →
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      (∀ w : Fin d × Fin d, w.1 ≠ w.2 →
        0 < sampleContrastVariance (correlation μ X) w →
        ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
          K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w))) →
      1 ≤ v →
      let η := intrinsicRetainedEmpiricalRate n a (standardizedSignedContrastWidth h.gaussianFactor) v
      μ.real {ω | ¬ ∀ (α : ℝ) (A : ClosedRectangle d), 0 < α →
        α ≤ gaussianExitProbability h.gaussianTarget A →
        let w := tailAdjustedWidth h.gaussianWidth α
        w^2 * η ≤ c → ∀ centered standardized,
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤ L * (w^2 * η)} ≤ 2 * Real.exp (-v) := by
  exact Observations.intrinsicMultiplier_relative_tail_of_gaussian_and_iid hK ha hC
    signedContrastGaussianConstant_nonneg signedContrastGaussianInput_proved

end

end ModerateDeviations
