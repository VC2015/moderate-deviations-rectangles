import ModerateDeviations.EnvelopeTrimmedRelative
import ModerateDeviationsV2.EnvelopeRetainedRates

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private def envelopeTrimmedRetainedConstant (B q : ℝ) : ℝ :=
  retainedEnvelopeComparisonConstant B q (discardedEnvelopeCountConstant (B ^ q)) *
    retainedEnvelopeLevelFactor (Real.exp (-envelopeRestorationHazardConstant / 2)) ^ 2

/-- An explicit sufficient smallness constant for the trimmed comparison. -/
def envelopeTrimmedSmallConstant (B q : ℝ) : ℝ :=
  min (retainedEnvelopeSmallConstant B q (discardedEnvelopeCountConstant (B ^ q))
    (Real.exp (-envelopeRestorationHazardConstant / 2)))
    (min (Real.sqrt (retainedDenominatorExponent B q / 2)) (1 / (16 * (envelopeTrimmedRetainedConstant B q + 3))))

/-- The leading finite-envelope constant after restoring the discarded observations. -/
def envelopeTrimmedComparisonConstant (B q : ℝ) : ℝ :=
  let c := (1 / 8 : ℝ)
  let t := envelopeRestorationHazardConstant
  let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * B ^ q)
  16 * envelopeTrimmedRetainedConstant B q +
    (t + 4 * (Real.exp (t / 2) - 1)) * (4 * B ^ q / Real.sqrt c) +
    3 * ((Real.exp C - 1) / (1 - Real.exp (-(t / 2))))

private theorem discardedEnvelopeCountConstant_nonneg {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ discardedEnvelopeCountConstant K := by
  unfold discardedEnvelopeCountConstant
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)) hK) (by norm_num)

private theorem envelopeTrimmedRetainedConstant_nonneg {B q : ℝ} (hB : 0 ≤ B) :
    0 ≤ envelopeTrimmedRetainedConstant B q := by
  have hI := cltConstant_pos
  have hL := discardedEnvelopeCountConstant_nonneg (Real.rpow_nonneg hB q)
  unfold envelopeTrimmedRetainedConstant retainedEnvelopeComparisonConstant
  positivity

theorem envelopeTrimmedSmallConstant_pos {B q : ℝ} (hB : 0 < B) :
    0 < envelopeTrimmedSmallConstant B q := by
  have hC := envelopeTrimmedRetainedConstant_nonneg (q := q) hB.le
  have hD := retainedDenominatorExponent_pos B q
  unfold envelopeTrimmedSmallConstant
  exact lt_min (retainedEnvelopeSmallConstant_pos hB
    (discardedEnvelopeCountConstant_nonneg (Real.rpow_nonneg hB.le q)) (Real.exp_pos _))
    (lt_min (by positivity) (by positivity))

theorem finiteEnvelope_trimmed_relative
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q α : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ envelopeTrimmedSmallConstant B q)
    (b : Vector (d + d)) (hb : ∀ j, |b j| ≤ Real.sqrt (8 * rectangleLogScale n d α))
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b)) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let Q := envelopeSignedRectangle b
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      envelopeTrimmedComparisonConstant B q * A + 98 / (n : ℝ) ^ 2 := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hC := envelopeTrimmedRetainedConstant_nonneg (q := q) hB₀.le
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hE := le_refl (1 : ℝ)
  have hL := discardedEnvelopeCountConstant_nonneg (Real.rpow_nonneg hB₀.le q)
  have hRet := hSmall.trans (min_le_left _ _)
  have hFinal := hSmall.trans (min_le_right _ _)
  have hRest := hRet.trans (min_le_right _ _)
  have hTh := hRest.trans (min_le_left _ _)
  have hCov := (hRest.trans (min_le_right _ _)).trans (min_le_left _ _)
  apply finiteEnvelope_trimmed_relative_of_retained h hB hq hα hα₁ hE hC hMom hBudget
    (le_min hTh (le_min hCov hFinal)) ?_ b hb hTail
  dsimp only
  intro mask hCount Q hFloor
  exact retainedEnvelope_relative_paper_cutoff h hB hq hL hα hα₁ (Real.exp_pos _) hMom hBudget
    mask hCount hRet Q hFloor

end
end ModerateDeviations.V2
