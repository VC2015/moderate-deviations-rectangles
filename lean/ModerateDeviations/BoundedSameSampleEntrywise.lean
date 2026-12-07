import ModerateDeviations.MaximumCalibration
import ModerateDeviations.MultiplierEntrywiseRelative
import ModerateDeviations.SelfNormalizedRelative

/-! The finite-sample bounded arbitrary-covariance calibration. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1

noncomputable section

/-- The bounded, arbitrary-covariance case calibrates both statistics with
the centered sample multiplier, standardized for the self-normalized score.
The bound uses only the unrestricted entrywise Gaussian comparison. -/
theorem Observations.bounded_same_sample_relative_of_entrywise
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B u α ε : ℝ}
    (hu : 1 ≤ u) (hα : 0 < α) (hα₁ : α ≤ 1 / 4)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hVariance : boundedMultiplierEntrywiseRadius B n d u ≤ 1 / 2)
    (hSampleSmall :
      let ρ := boundedRelativeRate n d B h.gaussianWidth (α / 2) * Real.sqrt (dimensionLog n)
      ρ ≤ 1 / 32 ∧ selfNormalizedComparisonConstant * ρ ≤ 1 / 8)
    (hSlack :
      let β := unrestrictedGaussianComparisonConstant *
        (rectangleLogScale n d (α / 2) * Real.sqrt (4 * boundedMultiplierEntrywiseRadius B n d u))
      16 * β < ε)
    (hε : ε < 1 / 4)
    (statistic : MaximumStatistic) (kind : MaximumKind) :
    let ρ := boundedRelativeRate n d B h.gaussianWidth (α / 2) * Real.sqrt (dimensionLog n)
    let standardized := match statistic with
      | .ordinary => false
      | .selfNormalized => true
    let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
    |μ.real {ω | positiveConditionalQuantile tail α ω <
        kind.value h.dimension (statistic.vector X ω)} / α - 1| ≤
      (4 / 3) * ((16 * selfNormalizedComparisonConstant) *
        (ρ + ((n : ℝ) ^ 2)⁻¹) + ε) + 2 * Real.exp (-u) / α := by
  let ρ := boundedRelativeRate n d B h.gaussianWidth (α / 2) * Real.sqrt (dimensionLog n)
  let β := unrestrictedGaussianComparisonConstant *
    (rectangleLogScale n d (α / 2) * Real.sqrt (4 * boundedMultiplierEntrywiseRadius B n d u))
  let r := (16 * selfNormalizedComparisonConstant) * (ρ + ((n : ℝ) ^ 2)⁻¹)
  let standardized := match statistic with
    | .ordinary => false
    | .selfNormalized => true
  let bad : Set Ω := {ω | ¬ ∀ (c s : Bool) (A : ClosedRectangle d),
    α / 2 ≤ gaussianExitProbability h.gaussianTarget A →
      |gaussianExitProbability (multiplierLaw c s (fun i => X i ω)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * β}
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hHalf : 0 < α / 2 := by linarith
  have hHalfOne : α / 2 ≤ 1 := by linarith
  have hInv : (1 : ℝ) ≤ 1 / (α / 2) := (le_div_iff₀ hHalf).mpr (by simpa using hHalfOne)
  have hH : 1 ≤ rectangleLogScale n d (α / 2) :=
    (replicated_log_confidence_bounds h.sampleSize h.dimension (k := 1) Nat.one_pos hHalf hHalfOne
      (by simpa only [Nat.cast_one] using hInv)).1
  have hWidth : 0 ≤ h.gaussianWidth := gaussianMaximumMean_nonneg _
  have hρ : 0 ≤ ρ := by unfold ρ boundedRelativeRate tailAdjustedWidth; positivity
  have hβ : 0 ≤ β := by
    unfold β
    exact mul_nonneg (zero_le_one.trans one_le_unrestrictedGaussianComparisonConstant)
      (mul_nonneg (zero_le_one.trans hH) (Real.sqrt_nonneg _))
  have hBootSmall : β ≤ 1 / 8 := by
    change 16 * β < ε at hSlack
    linarith only [hSlack, hε]
  have hBad : μ.real bad ≤ 2 * Real.exp (-u) :=
    h.multiplier_relative_rectangles_all_variants_of_entrywise_bounded hB hu hL hHalf hEnvelope
      hVariance hBootSmall
  have hC : intrinsicUniversalConstant ≤ selfNormalizedComparisonConstant := by
    unfold selfNormalizedComparisonConstant
    linarith
  have hC₀ : 0 ≤ selfNormalizedComparisonConstant := intrinsicUniversalConstant_pos.le.trans hC
  have hr : 0 ≤ r := by unfold r; positivity
  have hOrdRate : intrinsicUniversalConstant * ρ ≤ selfNormalizedComparisonConstant * ρ :=
    mul_le_mul_of_nonneg_right hC hρ
  apply same_sample_maximum_relative_of_rectangle_errors h (statistic.vector X) kind true
    standardized bad hα hα₁ (by positivity : 0 ≤ 16 * β) hSlack hε hr hBad
  · intro A hTail
    cases statistic
    · have hb := boundedOrdinary_relative h hEnvelope A hHalf hTail (hOrdRate.trans hSampleSmall.2)
      change |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ r
      refine hb.trans ?_
      unfold r
      change 16 * (intrinsicUniversalConstant * ρ) ≤
        (16 * selfNormalizedComparisonConstant) * (ρ + ((n : ℝ) ^ 2)⁻¹)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hOrdRate.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC₀))
        (by norm_num)
    · exact boundedSelfNormalized_relative h hEnvelope A hHalf hTail hSampleSmall
  · intro ω hω A hTail
    exact (not_not.mp hω) true standardized A hTail

end

end ModerateDeviations
