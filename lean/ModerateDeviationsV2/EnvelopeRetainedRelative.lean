import ModerateDeviations.EnvelopeRetainedRelative
import ModerateDeviationsV2.Comparison

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

variable {n d k : ℕ}

def retainedEnvelopeReplicatedError (n d k : ℕ) (B T q L : ℝ) : ℝ :=
  let Λ := dimensionLog (k * d)
  let E := cltConstant * ((4 * T * (2 * Real.sqrt Λ) * Λ / Real.sqrt (n : ℝ)) *
    Real.sqrt ((1 : ℝ)))
  retainedEnvelopeReplicatedErrorWith n d k B T q L E

/-- The bounded CLT is applied only after the retained law is copied. The
envelope moment budget is used on the original observations, for the single mask. -/
theorem retainedEnvelope_replicated_additive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2) (hk : 0 < k)
    (hRadius : empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2)
    (A : Rect (k * d)) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    rectangleError (copyMeasure k (conditionalGoodProductLaw laws T))
      (selfNormalizedSum (copyArray (k := k) (rawRetainedEnvelope mask)))
      (gaussianBlockFactor k h.gaussianFactor) A ≤ retainedEnvelopeReplicatedError n d k B T q L := by
  apply retainedEnvelope_replicated_additive_of_ordinaryError h hB hT hq hL hMom hBudget
    mask hCount hSmall hk hRadius ?_ A
  dsimp only
  intro hRet hEnv
  letI (i : Fin n) : IsProbabilityMeasure (μ.map (X i)) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let hRep := observations_copyArray hRet hk
  let Λ := dimensionLog (k * d)
  have hT₀ : 0 ≤ 4 * T := by linarith only [hB, hT]
  have hw : hRep.gaussianWidth ≤ 2 * Real.sqrt Λ := by
    simpa only [Observations.gaussianWidth, one_mul] using
      gaussianMaximumMean_le_of_diagonal_le hRep.dimension hRep.gaussianFactor zero_le_one
        (fun j => by rw [hRep.gaussianFactor_covariance, hRep.correlation_diagonal j])
  have hΛ : 0 ≤ Λ := zero_le_one.trans (log_exp_mul_nat_ge_one hRep.dimension)
  have hConstant : 0 ≤ cltConstant := cltConstant_pos.le
  simp only [Real.sqrt_one, mul_one]
  exact (boundedOrdinary_rectangleDistance hRep hEnv).trans (by gcongr)

/-- The copy comparison for the actual uncentered retained statistic reduces
the relative error to a bound on the displayed rates. The mask stays fixed. -/
theorem retainedEnvelope_relative_from_replicatedError
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L α ε : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hε : ε ≤ 1 / 8)
    (hRates : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ 1 / α →
      empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
        retainedEnvelopeReplicatedError n d k B T q L ≤ ε) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
  apply retainedEnvelope_relative_from_copy_error h mask A hα hTail hε
  dsimp only
  intro k hk hK
  have hR := hRates k hk hK
  exact (retainedEnvelope_replicated_additive h hB hT hq hL hMom hBudget mask hCount hSmall
    hk hR.1 (copyRectangle (k := k) A).toRect).trans hR.2

end
end ModerateDeviations.V2
