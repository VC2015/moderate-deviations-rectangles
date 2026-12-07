import ModerateDeviations.BridgeSignArray
import ModerateDeviations.RelativeExit

/-! The bounded bootstrap bridge after swapping the Gaussian and signed draws. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The bounded signed-array approximation on `m` copies. -/
def boundedBridgePopulationRate (n d m : ℕ) (B g : ℝ) : ℝ :=
  intrinsicUniversalConstant *
    ((B * (g + Real.sqrt (2 * Real.log (m : ℝ))) * dimensionLog (m * d) /
        Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n))

/-- For bounded observations the unconditional population comparison in the
bridge is supplied by the actual signed-array rectangle CLT. The remaining
estimate compares the Gaussian multiplier draws with the shared signed draws. -/
theorem multiplierBridge_relative_of_bounded_signed_replacement
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (centered standardized : Bool) (A : ClosedRectangle d)
    {ε delta : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hp : 0 < gaussianExitProbability h.gaussianTarget A)
    (hSwap : ∀ m : ℕ,
      m = replicationCount (gaussianExitProbability h.gaussianTarget A) ∨
        m = 2 * replicationCount (gaussianExitProbability h.gaussianTarget A) →
      (∫ ω, |(1 - multiplierConditionalExit centered standardized X A.carrier ω) ^ m -
        ((copyMeasure n rademacherLaw).real
          (multiplierDraw false false (fun i => X i ω) ⁻¹' A.carrier)) ^ m| ∂μ) ≤ delta) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let populationError := max (boundedBridgePopulationRate n d k B h.gaussianWidth)
      (boundedBridgePopulationRate n d (2 * k) B h.gaussianWidth)
    μ.real {ω | ε < |multiplierConditionalExit centered standardized X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      768 * (delta + populationError) / ε ^ 2 := by
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let P := max (boundedBridgePopulationRate n d k B h.gaussianWidth)
    (boundedBridgePopulationRate n d (2 * k) B h.gaussianWidth)
  have hp' : p = h.gaussianTarget.real A.carrierᶜ := rfl
  have hk : 0 < k := replicationCount_pos hp (show p ≤ 1 from measureReal_le_one)
  change μ.real {ω | ε < |multiplierConditionalExit centered standardized X A.carrier ω /
    p - 1|} ≤ 768 * (delta + P) / ε ^ 2
  simp only [hp'] at hSwap ⊢
  apply multiplierBridge_relative_of_rademacher_comparisons μ centered standardized X X
    h.measurable h.measurable h.gaussianTarget A.measurableSet_carrier (by rwa [← hp'])
    hε hε₁ hSwap
  intro m hm
  have hm' : m = k ∨ m = 2 * k := by simpa only [k, hp'] using hm
  have hmPos : 0 < m := by
    rcases hm' with hFirst | hSecond
    · rwa [hFirst]
    · rw [hSecond]
      exact Nat.mul_pos (by decide) hk
  have hProduct := copy_survival_probability m h.gaussianTarget
    (f := id) measurable_id A.measurableSet_carrier
  change (copyMeasure m h.gaussianTarget).real {z | ∀ r, z r ∈ A.carrier} =
    (1 - p) ^ m at hProduct
  rw [hProduct]
  apply (sharedRademacherNoExitProbability_additive_of_bounded hmPos h hBound A).trans
  change boundedBridgePopulationRate n d m B h.gaussianWidth ≤ P
  rcases hm' with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

end

end ModerateDeviations
