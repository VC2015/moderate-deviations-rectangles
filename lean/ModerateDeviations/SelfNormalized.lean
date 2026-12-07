import ModerateDeviations.Additive
import ModerateDeviations.Boundary
import ModerateDeviations.GaussianCopyLaw
import ModerateDeviations.Quantiles
import ModerateDeviations.RelativeExit

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

/-- The confidence parameter giving a joint exception of at most 4/n². -/
def denominatorLogLevel (n d : ℕ) : ℝ := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)

/-- Uniform perturbation on the joint Bernstein event. -/
def denominatorShift (B : ℝ) (n d : ℕ) : ℝ :=
  2 * ordinarySumRadius B n (denominatorLogLevel n d) *
    empiricalSecondMomentRadius B n (denominatorLogLevel n d)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The two rectangle inclusions and the Gaussian shell cost from Theorem 2.3.
Only the shifted copies of the target rectangle require an additive comparison. -/
theorem boundedSelfNormalized_additive_of_shiftedRect
    (h : Observations μ X) {B δ : ℝ}
    (hB : 0 ≤ B) (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hRadius : empiricalSecondMomentRadius B n (denominatorLogLevel n d) ≤ 1 / 2)
    (A : ClosedRectangle d)
    (hAdditive : ∀ t : ℝ, rectangleError μ (ordinarySum X) h.gaussianFactor (A.shiftedRect t) ≤ δ) :
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      δ + 2 * denominatorShift B n d * h.gaussianWidth + 4 / (n : ℝ) ^ 2 := by
  let u := denominatorLogLevel n d
  let q := ordinarySumRadius B n u
  let r := empiricalSecondMomentRadius B n u
  let η := denominatorShift B n d
  let bad : Set Ω := {ω | (∃ j, q < |ordinarySum X ω j|) ∨
    (∃ j, r < |empiricalSecondMoment X ω j - 1|)}
  let lower := (A.shiftedRect (-η)).carrier
  let upper := (A.shiftedRect η).carrier
  let accept := selfNormalizedSum X ⁻¹' A.carrier
  have hU : 0 ≤ u := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.sampleSize)
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from h.dimension)
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn)) (Real.log_nonneg hd)
  have hη : 0 ≤ η := by
    change 0 ≤ 2 * q * r
    have hq : 0 ≤ q := by
      dsimp [q, ordinarySumRadius]
      positivity
    have hr : 0 ≤ r := by
      dsimp [r, empiricalSecondMomentRadius]
      positivity
    positivity
  have hSide (ω : Ω) (hω : ω ∉ bad) :
      (∀ j, |ordinarySum X ω j| ≤ q) ∧ (∀ j, |empiricalSecondMoment X ω j - 1| ≤ r) := by
    exact ⟨fun j => le_of_not_gt (fun hj => hω (Or.inl ⟨j, hj⟩)),
      fun j => le_of_not_gt (fun hj => hω (Or.inr ⟨j, hj⟩))⟩
  have hLower : ordinarySum X ⁻¹' lower \ bad ⊆ accept := by
    intro ω hω
    have hSide' := hSide ω hω.2
    exact (selfNormalizedSum_rectangle_sandwich X ω A hSide'.1 hSide'.2 hRadius).1 hω.1
  have hUpper : accept ⊆ ordinarySum X ⁻¹' upper ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · have hSide' := hSide ω hb
      exact Or.inl ((selfNormalizedSum_rectangle_sandwich X ω A hSide'.1 hSide'.2 hRadius).2 hω)
  have hAccept := same_sample_event_probability_bounds μ hLower hUpper
  have hBad : μ.real bad ≤ 4 / (n : ℝ) ^ 2 :=
    h.ordinarySum_empiricalSecondMoment_log_tail hB hEnvelope
  have hAddLower := hAdditive (-η)
  have hAddUpper := hAdditive η
  change |μ.real (ordinarySum X ⁻¹' lower) - h.gaussianTarget.real lower| ≤ δ at hAddLower
  change |μ.real (ordinarySum X ⁻¹' upper) - h.gaussianTarget.real upper| ≤ δ at hAddUpper
  have hGLower : h.gaussianTarget.real lower ≤ h.gaussianTarget.real A.carrier :=
    measureReal_mono (fun z hz =>
      A.mem_of_mem_contracted (fun j => by simpa using hη) hz)
  have hGUpper : h.gaussianTarget.real A.carrier ≤ h.gaussianTarget.real upper :=
    measureReal_mono (fun z hz =>
      A.mem_expanded_of_mem (fun j => by simpa using hη) hz)
  have hShell : h.gaussianTarget.real upper - h.gaussianTarget.real lower ≤
      2 * η * h.gaussianWidth := gaussianRectangleShift_probability_sub_le h A hη
  rw [exitProbability_eq_one_sub μ _ h.measurable_selfNormalizedSum A,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id, Set.preimage_id,
    sub_sub_sub_cancel_left, abs_sub_comm]
  change |μ.real accept - h.gaussianTarget.real A.carrier| ≤
    δ + 2 * η * h.gaussianWidth + 4 / (n : ℝ) ^ 2
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hAccept.1, (abs_le.mp hAddLower).1, hGUpper, hShell, hBad]
  · linarith only [hAccept.2, (abs_le.mp hAddUpper).2, hGLower, hShell, hBad]

/-- Apply the sandwich with a uniform additive rectangle discrepancy. -/
theorem boundedSelfNormalized_additive_of_rectangleDistance
    (h : Observations μ X) {B δ : ℝ}
    (hB : 0 ≤ B) (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hRadius : empiricalSecondMomentRadius B n (denominatorLogLevel n d) ≤ 1 / 2)
    (hAdditive : rectangleDistance μ (ordinarySum X) h.gaussianFactor ≤ δ)
    (A : ClosedRectangle d) :
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      δ + 2 * denominatorShift B n d * h.gaussianWidth + 4 / (n : ℝ) ^ 2 :=
  boundedSelfNormalized_additive_of_shiftedRect h hB hEnvelope hRadius A fun t =>
    (rectangleError_le_rectangleDistance μ _ _ (A.shiftedRect t)).trans hAdditive

/-- A comparison on extended-real closed rectangles suffices for every shift,
including a contraction that leaves no points. -/
theorem shiftedRect_error_le_of_closedRectangle (h : Observations μ X) {δ : ℝ}
    (hAdditive : ∀ Q : ClosedRectangle d,
      |exitProbability μ (ordinarySum X) Q - gaussianExitProbability h.gaussianTarget Q| ≤ δ)
    (A : ClosedRectangle d) (t : ℝ) :
    rectangleError μ (ordinarySum X) h.gaussianFactor (A.shiftedRect t) ≤ δ := by
  obtain ⟨Q, hQ⟩ := A.exists_carrier_eq_shiftedRect h.dimension t
  have hErr := hAdditive Q
  rw [exitProbability_eq_one_sub μ _ h.measurable_ordinarySum Q,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id, Set.preimage_id,
    sub_sub_sub_cancel_left, abs_sub_comm, hQ] at hErr
  exact hErr

/-- The unrestricted additive self-normalized comparison with explicit
Bernstein radii, width and failure probability. -/
theorem boundedSelfNormalized_additive (h : Observations μ X)
    {B : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hRadius : empiricalSecondMomentRadius B n (denominatorLogLevel n d) ≤ 1 / 2)
    (A : ClosedRectangle d) :
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      intrinsicUniversalConstant *
        ((B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) *
          Real.sqrt (dimensionLog n)) +
        2 * denominatorShift B n d * h.gaussianWidth + 4 / (n : ℝ) ^ 2 :=
  boundedSelfNormalized_additive_of_rectangleDistance h
    (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)) hEnvelope hRadius
    (boundedOrdinary_rectangleDistance h hEnvelope) A

/-- Relativization on the actual replicated array for self-normalized sums.
The remaining numerical step in the paper bounds the replicated radii
using the common tail-level log scale and the Gaussian width. -/
theorem boundedSelfNormalized_relative_of_copy_shiftedRect
    (h : Observations μ X) {B δ ε : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hp : 0 < gaussianExitProbability h.gaussianTarget A) (hSmall : ε ≤ 1 / 8)
    (hInputs :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      ∀ hk : 0 < k,
        let hRep := observations_copyArray (k := k) h hk
        empiricalSecondMomentRadius B n (denominatorLogLevel n (k * d)) ≤ 1 / 2 ∧
        (∀ t : ℝ, rectangleError (copyMeasure k μ) (ordinarySum (copyArray (k := k) X))
          hRep.gaussianFactor ((copyRectangle (k := k) A).shiftedRect t) ≤ δ) ∧
        δ + 2 * denominatorShift B n (k * d) * hRep.gaussianWidth + 4 / (n : ℝ) ^ 2 ≤ ε) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * ε := by
  let p := gaussianExitProbability h.gaussianTarget A
  let s := exitProbability μ (selfNormalizedSum X) A
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hs₁ : s ≤ 1 := by
    simpa only [s, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := μ) (Set.subset_univ (selfNormalizedSum X ⁻¹' A.carrier)ᶜ))
  let k := replicationCount p
  have hk : 0 < k := replicationCount_pos hp hp₁
  let hRep := observations_copyArray (k := k) h hk
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  obtain ⟨hRadius, hAdditive, hError⟩ := hInputs hk
  have hCopies := (boundedSelfNormalized_additive_of_shiftedRect hRep hB
    (ae_norm_copyArray_le (k := k) hB hEnvelope) hRadius (copyRectangle (k := k) A) hAdditive).trans hError
  rw [exitProbability_eq_one_sub _ _ hRep.measurable_selfNormalizedSum,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id,
    Set.preimage_id, selfNormalizedSum_copyArray_survival (k := k) h,
    gaussianTarget_copyArray_survival (k := k) h hk, sub_sub_sub_cancel_left,
    abs_sub_comm] at hCopies
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hCopies

/-- The replicated comparison using a uniform additive rectangle discrepancy. -/
theorem boundedSelfNormalized_relative_of_copy_rectangleDistance
    (h : Observations μ X) {B δ ε : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hp : 0 < gaussianExitProbability h.gaussianTarget A) (hSmall : ε ≤ 1 / 8)
    (hInputs :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      ∀ hk : 0 < k,
        let hRep := observations_copyArray (k := k) h hk
        empiricalSecondMomentRadius B n (denominatorLogLevel n (k * d)) ≤ 1 / 2 ∧
        rectangleDistance (copyMeasure k μ) (ordinarySum (copyArray (k := k) X))
          hRep.gaussianFactor ≤ δ ∧
        δ + 2 * denominatorShift B n (k * d) * hRep.gaussianWidth + 4 / (n : ℝ) ^ 2 ≤ ε) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * ε := by
  apply boundedSelfNormalized_relative_of_copy_shiftedRect h (δ := δ) hEnvelope A hp hSmall
  dsimp only
  intro hk
  obtain ⟨hRadius, hAdditive, hError⟩ := hInputs hk
  exact ⟨hRadius, fun t => (rectangleError_le_rectangleDistance _ _ _
    ((copyRectangle A).shiftedRect t)).trans hAdditive, hError⟩

end

end ModerateDeviations
