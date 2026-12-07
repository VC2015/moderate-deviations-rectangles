import ModerateDeviations.OneSidedAdditive
import ModerateDeviations.SelfNormalizedRelative

/-! The bounded relative rectangle comparisons at a fixed one-sided gap. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The one-sided-gap branch of Theorem 2.2. The constants depend only on c. -/
theorem boundedOrdinary_relative_of_oneSidedGap (h : Observations μ X) {B α c : ℝ}
    (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (hα : 0 < α)
    (hSmall : oneSidedAdditiveConstant c * boundedRelativeRate n d B h.gaussianWidth α ≤ 1 / 8)
    (A : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (oneSidedAdditiveConstant c * boundedRelativeRate n d B h.gaussianWidth α) := by
  obtain ⟨hc₁, hPair⟩ := (le_oneSidedGap_iff (correlation μ X) c).mp hGap
  exact boundedOrdinary_relative_of_fixedGapAdditive h hc₁ (oneSidedAdditiveConstant_pos c).le
    hPair (fixedGapAdditiveInput_proved hc hc₁) hEnvelope A hα hTail hSmall

/-- The one-sided-gap branch of Theorem 2.3. The constants depend only on c. -/
theorem boundedSelfNormalized_relative_of_oneSidedGap (h : Observations μ X) {B α c : ℝ}
    (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (hα : 0 < α)
    (hSmall :
      let r := boundedRelativeRate n d B h.gaussianWidth α
      r ≤ 1 / 32 ∧ (oneSidedAdditiveConstant c + 65) * r ≤ 1 / 8)
    (A : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      (16 * (oneSidedAdditiveConstant c + 65)) *
        (boundedRelativeRate n d B h.gaussianWidth α + ((n : ℝ) ^ 2)⁻¹) := by
  obtain ⟨hc₁, hPair⟩ := (le_oneSidedGap_iff (correlation μ X) c).mp hGap
  exact boundedSelfNormalized_relative_of_fixedGapAdditive h hc₁
    (oneSidedAdditiveConstant_pos c).le hPair (fixedGapAdditiveInput_proved hc hc₁)
    hEnvelope A hα hTail hSmall

end

end ModerateDeviations
