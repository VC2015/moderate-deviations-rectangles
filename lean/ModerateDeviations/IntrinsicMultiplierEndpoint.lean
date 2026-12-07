import ModerateDeviations.IntrinsicMixtureComparison
import ModerateDeviations.IntrinsicRetainedConcentration

/-! The intrinsic multiplier comparison at the printed rate of Theorem 3.1. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

universe u

noncomputable section

/-- One sample event controls the relative exit errors of all four actual
multiplier laws at the stated width-dependent rate, uniformly over the
eligible closed rectangles and Gaussian tail levels. -/
theorem Observations.intrinsicMultiplier_relative_tail
    {B K a : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {v : ℝ},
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
  obtain ⟨C, hC, hIID⟩ := intrinsicRetainedMixtureConcentrationInput_proved.{u} B K a
  obtain ⟨c, L, hc, hL, hCompare⟩ :=
    Observations.intrinsicMultiplier_relative_tail_of_iid.{u} hK ha hC
  refine ⟨c, L, hc, hL, ?_⟩
  intro Ω _ μ _ n d X h v hEnvelope hContrast hv
  exact hCompare h (v := v) hIID hEnvelope hContrast hv

end

end ModerateDeviations
