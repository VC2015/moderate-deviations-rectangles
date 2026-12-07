import ModerateDeviations.EnvelopeOneSidedRetained
import ModerateDeviations.EnvelopeRetainedRates

/-! The fixed-mask retained comparison at the cutoff without a sample logarithm. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- Sufficient cutoff smallness for conditional comparison under the fixed gap. -/
def retainedEnvelopeGapSmallConstant (B q L c c₀ J : ℝ) : ℝ :=
  retainedEnvelopeScalarSmallConstant B q L c₀ J (c / 4)

theorem retainedEnvelopeGapSmallConstant_pos {B q L c c₀ J : ℝ}
    (hB : 0 < B) (hL : 0 ≤ L) (hc : 0 < c) (hc₀ : 0 < c₀) (hJ : 0 ≤ J) :
    0 < retainedEnvelopeGapSmallConstant B q L c c₀ J :=
  retainedEnvelopeScalarSmallConstant_pos hB hL hc₀ hJ (by positivity)

/-- Corollary 2.9's conditional retained comparison at the one-sided cutoff.
The same mask may be used at every rectangle with Gaussian exit at least
`c₀ * α`. The only mask requirement is the stated discarded-count bound. -/
theorem retainedEnvelope_relative_fixedGap_paper_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q L α c₀ c J : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hL : 0 ≤ L) (hα : 0 < α) (hα₁ : α ≤ 1) (hc₀ : 0 < c₀)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool)
    (hCount : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H 1 q
      exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hScale : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H 1 q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ retainedEnvelopeGapSmallConstant B q L c c₀ J)
    (Q : ClosedRectangle d) (hTail : c₀ * α ≤ gaussianExitProbability h.gaussianTarget Q) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H 1 q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let C := retainedEnvelopeScalarComparisonConstant B q L J * retainedEnvelopeLevelFactor c₀ ^ 2
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) Q /
      gaussianExitProbability h.gaussianTarget Q - 1| ≤ 16 * (C * A + 6 / (n : ℝ) ^ 2) := by
  obtain ⟨hThreshold, hCovSmall, hβ, _, hε, hRates⟩ :=
    retainedEnvelopeCutoff_bounds h.sampleSize h.dimension hB hq hL hα hα₁ hc₀
      le_rfl hJ hScale
  have hTailβ := (mul_le_mul_of_nonneg_right (min_le_right 1 c₀) hα.le).trans hTail
  apply retainedEnvelope_relative_fixedGap_from_rates h hB hThreshold hq hL hc hc₁ hJ hInput hGap
    hMom hBudget mask hCount hCovSmall Q hβ hTailβ hε
  intro k hk hK
  simpa only [Real.sqrt_one, mul_one, retainedEnvelopeGapReplicatedError] using hRates k hk hK

end

end ModerateDeviations
