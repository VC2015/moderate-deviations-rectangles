import ModerateDeviations.EnvelopeRetainedRelative
import ModerateDeviations.EnvelopeOneSidedGap
import RectangleCLTArxivV1.GaussianMaximumCap

/-! Retained ordinary and self-normalized comparisons with a fixed one-sided gap. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1

noncomputable section

universe u

variable {n d : ℕ}

/-- The bounded fixed-gap comparison on the pinned class of measurable
rectangles, including the shifted rectangles used in coupling. -/
def FixedGapRectangleDistanceInput (c C : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {Y : Fin n → Ω → Vector d} (h : Observations μ Y) {B : ℝ},
    (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B) →
    (∀ j l, j ≠ l → correlation μ Y j l ≤ 1 - c) →
    rectangleDistance μ (ordinarySum Y) h.gaussianFactor ≤
      C * (B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ))

/-- The fixed-gap bounded comparison controls the ordinary sum of the actual
copied standardized retained variables at its dimension-only rate. -/
theorem retainedEnvelope_copy_ordinary_rectangleDistance
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    {T c δ J : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hc₁ : c ≤ 1) (hδ : δ ≤ c / 4)
    (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (mask : Fin n → Bool) (R : Matrix (Fin d) (Fin d) ℝ)
    (hDiag : ∀ j, R j j = 1) (hGap : ∀ j k, j ≠ k → R j k ≤ 1 - c)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ δ)
    (hObs : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask))
    {r : ℕ} (hr : 0 < r) :
    rectangleDistance (copyMeasure r (conditionalGoodProductLaw laws T))
      (ordinarySum (copyArray (k := r) (standardizedRetainedEnvelope laws T mask)))
      (observations_copyArray hObs hr).gaussianFactor ≤
      J * ((4 * T) * (2 * Real.sqrt (dimensionLog (r * d))) * dimensionLog (r * d) / Real.sqrt (n : ℝ)) := by
  let hRep := observations_copyArray hObs hr
  have hGood₁ := hGood.trans (show δ ≤ 1 / 2 by linarith only [hδ, hc₁])
  have hBound := standardizedRetainedEnvelope_boundedIndependent laws mask hT R hDiag hGood₁
  have hEnv := ae_norm_copyArray_le (k := r) hBound.delta_nonneg hBound.bounded
  have hGap' := standardizedRetainedEnvelope_copy_offDiagonal_le laws hT hc hc₁ hδ mask R hDiag hGap hGood hObs r
  have hCap : hRep.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog (r * d)) := by
    simpa only [Observations.gaussianWidth, one_mul] using
      gaussianMaximumMean_le_of_diagonal_le hRep.dimension hRep.gaussianFactor zero_le_one
        (fun j => by rw [hRep.gaussianFactor_covariance, hRep.correlation_diagonal j])
  have hT₀ : 0 ≤ 4 * T := by positivity
  have hLog : 0 ≤ dimensionLog (r * d) := zero_le_one.trans (log_exp_mul_nat_ge_one hRep.dimension)
  exact (hInput hRep hEnv hGap').trans (by gcongr)

/-- The sharper copied error that uses the half-gap of the retained covariance. -/
def retainedEnvelopeGapReplicatedError (n d k : ℕ) (B T q L J : ℝ) : ℝ :=
  let Λ := dimensionLog (k * d)
  let E := J *
    ((4 * T) * (2 * Real.sqrt Λ) * Λ / Real.sqrt (n : ℝ))
  retainedEnvelopeReplicatedErrorWith n d k B T q L E

/-- Additive comparison on copies of the actual retained statistic under a
fixed original one-sided gap, with no sample logarithm in the ordinary term. -/
theorem retainedEnvelope_replicated_additive_fixedGap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L c J : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ c / 4) (hk : 0 < k)
    (hRadius : empiricalSecondMomentRadius (4 * T) n
      (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2)
    (A : Rect (k * d)) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    rectangleError (copyMeasure k (conditionalGoodProductLaw laws T))
      (selfNormalizedSum (copyArray (k := k) (rawRetainedEnvelope mask)))
      (gaussianBlockFactor k h.gaussianFactor) A ≤ retainedEnvelopeGapReplicatedError n d k B T q L J := by
  apply retainedEnvelope_replicated_additive_of_ordinaryError h hB hT hq hL hMom hBudget
    mask hCount (hSmall.trans (by linarith only [hc₁])) hk hRadius ?_ A
  dsimp only
  intro hRet _
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hT₀ : 0 < T := by linarith
  have hContract (i : Fin n) : ConditionalTruncationMomentHypotheses (laws i) B T q :=
    conditionalTruncationMomentHypotheses_marginal μ X h.measurable hB hT hq hMom hBudget h.centered i
  have hCov : originalAverageCovariance laws = correlation μ X := originalAverageCovariance_marginals h
  have hDiag (j : Fin d) : originalAverageCovariance laws j j = 1 := by
    rw [hCov, h.correlation_diagonal]
  have hGap' (j l : Fin d) (hjl : j ≠ l) : originalAverageCovariance laws j l ≤ 1 - c := by
    rw [hCov]
    exact hGap j l hjl
  have hGood := (conditionalEnvelope_covarianceBound laws mask hContract hn hT₀ hCount).trans hSmall
  exact retainedEnvelope_copy_ordinary_rectangleDistance laws hT₀.le hc hc₁ le_rfl hJ hInput mask
    (originalAverageCovariance laws) hDiag hGap' hGood hRet hk

/-- The one-sided copied rate implies a relative bound for the actual retained
statistic. The same retained mask is used by every copy. -/
theorem retainedEnvelope_relative_fixedGap_from_rates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L c J α ε : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ c / 4)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hε : ε ≤ 1 / 8)
    (hRates : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ 1 / α →
      empiricalSecondMomentRadius (4 * T) n
        (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
          retainedEnvelopeGapReplicatedError n d k B T q L J ≤ ε) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
  apply retainedEnvelope_relative_from_copy_error h mask A hα hTail hε
  dsimp only
  intro k hk hK
  have hR := hRates k hk hK
  exact (retainedEnvelope_replicated_additive_fixedGap h hB hT hq hL hc hc₁ hJ hInput hGap hMom hBudget
    mask hCount hSmall hk hR.1 (copyRectangle (k := k) A).toRect).trans hR.2

end

end ModerateDeviations
