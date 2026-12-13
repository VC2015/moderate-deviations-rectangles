import ModerateDeviations.EnvelopeRetainedRates
import ModerateDeviationsV2.EnvelopeRetainedRelative

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- A constant for the conditional retained comparison, before the logarithmic
cost of changing the lower probability level. -/
def retainedEnvelopeComparisonConstant (B q L : ℝ) : ℝ :=
  8 * cltConstant + 12 * Real.exp (3 / 2 : ℝ) *
    (16 * B ^ q + 128 + 2 * Real.sqrt (2 * (5 * B ^ q + 2 * L)))

private theorem retainedEnvelopeLevelFactor_ge_one {c₀ : ℝ} (hc₀ : 0 < c₀) :
    1 ≤ retainedEnvelopeLevelFactor c₀ := by
  have hp : 0 < min 1 c₀ := lt_min zero_lt_one hc₀
  have hInv : 1 ≤ 1 / min 1 c₀ := (le_div_iff₀ hp).2 (by simp)
  exact le_add_of_nonneg_right (Real.log_nonneg hInv)

/-- A single sufficient smallness constant for the retained comparison. -/
def retainedEnvelopeSmallConstant (B q L c₀ : ℝ) : ℝ :=
  let M := retainedEnvelopeLevelFactor c₀
  let C := retainedEnvelopeComparisonConstant B q L
  min (1 / (64 * M)) (min ((2 * B) ^ (1 - q / 2))
    (min (1 / (2 * (4 * B ^ q + 2 * L))) (1 / (8 * (C * M ^ 2 + 3)))))

theorem retainedEnvelopeSmallConstant_pos {B q L c₀ : ℝ}
    (hB : 0 < B) (hL : 0 ≤ L) (hc₀ : 0 < c₀) :
    0 < retainedEnvelopeSmallConstant B q L c₀ := by
  unfold retainedEnvelopeSmallConstant
  have hM : 0 < retainedEnvelopeLevelFactor c₀ := zero_lt_one.trans_le (retainedEnvelopeLevelFactor_ge_one hc₀)
  have hI : 0 < cltConstant := cltConstant_pos
  have hC : 0 < retainedEnvelopeComparisonConstant B q L := by
    unfold retainedEnvelopeComparisonConstant
    positivity
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem retainedEnvelope_relative_paper_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q L α c₀ : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hL : 0 ≤ L) (hα : 0 < α) (hα₁ : α ≤ 1) (hc₀ : 0 < c₀)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool)
    (hCount : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q
      exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hScale : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ retainedEnvelopeSmallConstant B q L c₀)
    (Q : ClosedRectangle d) (hTail : c₀ * α ≤ gaussianExitProbability h.gaussianTarget Q) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let C := retainedEnvelopeComparisonConstant B q L * retainedEnvelopeLevelFactor c₀ ^ 2
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) Q /
      gaussianExitProbability h.gaussianTarget Q - 1| ≤ 16 * (C * A + 6 / (n : ℝ) ^ 2) := by
  have hEq : retainedEnvelopeScalarSmallConstant B q L c₀ cltConstant (1 / 2) =
      retainedEnvelopeSmallConstant B q L c₀ := by
    unfold retainedEnvelopeScalarSmallConstant retainedEnvelopeSmallConstant
      retainedEnvelopeScalarComparisonConstant retainedEnvelopeComparisonConstant
    rw [div_div, mul_comm 2]
  have hScale' := hScale
  rw [← hEq] at hScale'
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  obtain ⟨hThreshold, hCovSmall, hβ, _, hε, hRates⟩ :=
    retainedEnvelopeCutoff_bounds h.sampleSize h.dimension hB hq hL hα hα₁ hc₀
      (le_refl (1 : ℝ)) cltConstant_pos.le hScale'
  have hTailβ := (mul_le_mul_of_nonneg_right (min_le_right 1 c₀) hα.le).trans hTail
  exact retainedEnvelope_relative_from_replicatedError h hB hThreshold hq hL hMom hBudget
    mask hCount hCovSmall Q hβ hTailβ hε hRates

end
end ModerateDeviations.V2
