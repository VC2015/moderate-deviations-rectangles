import ModerateDeviations.EnvelopeTrimmedRelative
import ModerateDeviations.EnvelopeOneSidedRetainedRates

/-! Restoration at the one-sided-gap balanced cutoff. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

private def gapRestorationLevel : ℝ := Real.exp (-envelopeRestorationHazardConstant / 2)

/-- Leading constant for the conditional retained comparison used in restoration. -/
def envelopeGapRetainedConstant (B q J : ℝ) : ℝ :=
  retainedEnvelopeScalarComparisonConstant B q (discardedEnvelopeCountConstant (B ^ q)) J *
    retainedEnvelopeLevelFactor gapRestorationLevel ^ 2

/-- The smallness condition for both the retained comparison and restoration. -/
def envelopeGapTrimmedSmallConstant (B q c J : ℝ) : ℝ :=
  min (retainedEnvelopeGapSmallConstant B q (discardedEnvelopeCountConstant (B ^ q)) c gapRestorationLevel J)
    (min (Real.sqrt (retainedDenominatorExponent B q / 2)) (1 / (16 * (envelopeGapRetainedConstant B q J + 3))))

private theorem gapDiscardedConstant_nonneg {B q : ℝ} (hB : 0 ≤ B) :
    0 ≤ discardedEnvelopeCountConstant (B ^ q) := by
  unfold discardedEnvelopeCountConstant
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one))
    (Real.rpow_nonneg hB q)) (by norm_num)

theorem envelopeGapTrimmedSmallConstant_pos {B q c J : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hJ : 0 ≤ J) : 0 < envelopeGapTrimmedSmallConstant B q c J := by
  have hL : 0 ≤ discardedEnvelopeCountConstant (B ^ q) := gapDiscardedConstant_nonneg hB.le
  have hC : 0 ≤ envelopeGapRetainedConstant B q J := by
    unfold envelopeGapRetainedConstant retainedEnvelopeScalarComparisonConstant
    positivity
  have hD := retainedDenominatorExponent_pos B q
  unfold envelopeGapTrimmedSmallConstant
  exact lt_min (retainedEnvelopeGapSmallConstant_pos hB hL hc (Real.exp_pos _) hJ)
    (lt_min (by positivity) (by positivity))

/-- Relative comparison for finite signed thresholds at the sharper
fixed-gap cutoff, given the bounded fixed-gap rectangle-distance supplier. -/
theorem finiteEnvelope_trimmed_relative_of_oneSidedGapInput
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q α c J : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H 1 q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ envelopeGapTrimmedSmallConstant B q c J)
    (b : Vector (d + d)) (hb : ∀ j, |b j| ≤ Real.sqrt (8 * rectangleLogScale n d α))
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b)) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H 1 q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let Q := envelopeSignedRectangle b
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      envelopeRestorationComparisonConstant B q (envelopeGapRetainedConstant B q J) * A + 98 / (n : ℝ) ^ 2 := by
  let L := discardedEnvelopeCountConstant (B ^ q)
  let D := 4 * B ^ q + 2 * L
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hL : 0 ≤ L := gapDiscardedConstant_nonneg hB₀.le
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 ≤ envelopeGapRetainedConstant B q J := by
    unfold envelopeGapRetainedConstant retainedEnvelopeScalarComparisonConstant
    positivity
  have hRet := hSmall.trans (min_le_left _ _)
  have hFinal := hSmall.trans (min_le_right _ _)
  have hRest := hRet.trans (min_le_right _ _)
  have hTh := hRest.trans (min_le_left _ _)
  have hCov := (hRest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hCovLe : c / 4 / D ≤ 1 / (2 * D) := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hD.le
    linarith only [hc₁]
  apply finiteEnvelope_trimmed_relative_of_retained h hB hq hα hα₁ le_rfl hC hMom hBudget
    (le_min hTh (le_min (hCov.trans hCovLe) hFinal)) ?_ b hb hTail
  dsimp only
  intro mask hCount Q hFloor
  exact retainedEnvelope_relative_fixedGap_paper_cutoff h hB hq hL hα hα₁ (Real.exp_pos _)
    hc hc₁ hJ hInput hGap hMom hBudget mask hCount hRet Q hFloor

end

end ModerateDeviations
