import ModerateDeviations.SelfNormalizedRelative
import ModerateDeviationsV2.Comparison

namespace ModerateDeviations.V2

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The unrestricted-covariance branch of Theorem 2.2. -/
theorem boundedOrdinary_relative (h : Observations μ X)
    {B α : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : cltConstant *
      (boundedRelativeRate n d B h.gaussianWidth α) ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (cltConstant *
        (boundedRelativeRate n d B h.gaussianWidth α)) := by
  have hin := boundedOrdinary_relative_from_additive h cltConstant_pos.le
    (show (0 : ℝ) ≤ 1 from zero_le_one) hEnvelope A hα hTail
    (by simpa only [mul_one] using hSmall)
    (fun k hk => by
      simpa only [mul_one] using boundedOrdinary_additive (observations_copyArray (k := k) h hk)
        (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope))
          hEnvelope) (copyRectangle (k := k) A))
  simpa only [mul_one] using hin

def selfNormalizedComparisonConstant : ℝ := cltConstant + 65

/-- The unrestricted-covariance branch of Theorem 2.3. The two smallness
inequalities can be imposed together by a single universal threshold. -/
theorem boundedSelfNormalized_relative
    (h : Observations μ X) {B α : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let ρ := boundedRelativeRate n d B h.gaussianWidth α
      ρ ≤ 1 / 32 ∧ selfNormalizedComparisonConstant * ρ ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      (16 * selfNormalizedComparisonConstant) *
        (boundedRelativeRate n d B h.gaussianWidth α +
          ((n : ℝ) ^ 2)⁻¹) := by
  have hin := boundedSelfNormalized_relative_from_additive h cltConstant_pos.le
    (le_refl (1 : ℝ)) hEnvelope A hα hTail
    (by simpa only [mul_one, selfNormalizedComparisonConstant] using hSmall)
    (fun k hk Q => by
      simpa only [mul_one] using boundedOrdinary_additive (observations_copyArray (k := k) h hk)
        (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope))
          hEnvelope) Q)
  simpa only [mul_one, selfNormalizedComparisonConstant] using hin


end
end ModerateDeviations.V2
