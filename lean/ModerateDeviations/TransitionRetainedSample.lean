import ModerateDeviations.TransitionModel
import ModerateDeviations.TransitionRestorationGeometry
import ModerateDeviations.EnvelopeRestorationRare

/-! The actual conditional sample exit and its retained-sample upper bound. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set
open scoped BigOperators

noncomputable section

/-- In the conditional draw, an exit through a face with threshold squared
above the discard count also occurs in the retained draw after lowering. -/
theorem transitionRetained_signedValue_exceeds {n d : ℕ} (hn : 0 < n)
    (mask : Fin n → Bool) (bad good : Fin n → Vector d)
    (f : TransitionFace d) {b : ℝ} (hb : 0 ≤ b) (hCount : exceptionalCount mask < b ^ 2)
    (hExit : b < transitionSignedValue f
      (selfNormalizedSum (fun i g => selectConditionalArrays mask (bad, g) i) good)) :
    Real.sqrt (b ^ 2 - exceptionalCount mask) <
      transitionSignedValue f (selfNormalizedSum (rawRetainedEnvelope mask) good) := by
  let j := f.1
  let sign : ℝ := if f.2 then 1 else -1
  let U := rawRetainedEnvelope (d := d) mask
  let V := maskedExceptionalArray mask bad
  let W (i : Fin n) (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g) i
  have hSign : |sign| = 1 := by cases h : f.2 <;> simp [sign, h]
  have hValue (y : Vector d) : transitionSignedValue f y = sign * y j := by
    cases h : f.2 <;> simp [transitionSignedValue, sign, j, h]
  have hRows (i : Fin n) : W i good j = U i good j + V i j := by
    cases h : mask i <;> simp [W, U, V, selectConditionalArrays, rawRetainedEnvelope, maskedExceptionalArray, h]
  have hSq (i : Fin n) : W i good j ^ 2 = U i good j ^ 2 + V i j ^ 2 := by
    cases h : mask i <;> simp [W, U, V, selectConditionalArrays, rawRetainedEnvelope, maskedExceptionalArray, h]
  let S := ∑ i, sign * U i good j
  let Snew := ∑ i, sign * V i j
  let Q := ∑ i, U i good j ^ 2
  let Qnew := ∑ i, V i j ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQnew : 0 ≤ Qnew := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS (h : Q = 0) : S = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : U i good j ^ 2 ≤ Q :=
      Finset.single_le_sum (fun i _ => sq_nonneg (U i good j)) (Finset.mem_univ i)
    have hiZero : U i good j ^ 2 = 0 := le_antisymm (hi.trans_eq h) (sq_nonneg _)
    rw [pow_eq_zero hiZero, mul_zero]
  have hN : 0 ≤ exceptionalCount mask := by
    unfold exceptionalCount
    exact Finset.sum_nonneg fun i _ => by cases mask i <;> simp
  have hFull : transitionSignedValue f (selfNormalizedSum W good) =
      (S + Snew) / Real.sqrt (Q + Qnew) := by
    rw [hValue, signed_selfNormalizedSum_eq hn W good j sign]
    simp only [hSq]
    simp only [hRows, mul_add, Finset.sum_add_distrib, S, Snew, Q, Qnew]
  change b < transitionSignedValue f (selfNormalizedSum W good) at hExit
  rw [hFull] at hExit
  rw [hValue, signed_selfNormalizedSum_eq hn U good j sign]
  exact retained_signed_score_exceeds_lowered_threshold hQ hS hQnew hN
    (maskedExceptionalArray_signed_sum_le mask bad j sign hSign) hb hCount hExit

/-- The retained sample under the actual conditional good product law
upper bounds a moderate-count conditional exit of the full sample. -/
theorem transition_conditional_full_exit_le_retained {n d : ℕ} (hn : 0 < n)
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)] (T : ℝ)
    (mask : Fin n → Bool) (bad : Fin n → Vector d)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (hb : ∀ f ∈ I, 0 ≤ b f) (hCount : ∀ f ∈ I, exceptionalCount mask < b f ^ 2) :
    let Y := selfNormalizedSum (fun (i : Fin n) (x : Fin n → Vector d) => x i)
    (conditionalTruncationKernel laws T (mask, bad)).real (Y ⁻¹' (transitionRectangle I b).carrier)ᶜ ≤
      exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask))
        (transitionRectangle I (fun f => Real.sqrt (b f ^ 2 - exceptionalCount mask))) := by
  intro Y
  let reconstruct (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g)
  have hReconstruct : Measurable reconstruct :=
    (measurable_selectConditionalArrays mask).comp measurable_prodMk_left
  have hY : Measurable Y := by
    have hIdentity : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) =
        fun i (x : Fin n → Vector d) => x i := by
      funext i x
      simp [rawRetainedEnvelope]
    simpa only [hIdentity] using measurable_selfNormalizedSum_rawRetainedEnvelope
      (d := d) (fun _ => false : Fin n → Bool)
  have hBox : MeasurableSet (Y ⁻¹' (transitionRectangle I b).carrier)ᶜ :=
    ((transitionRectangle I b).measurableSet_carrier.preimage hY).compl
  rw [conditionalTruncationKernel_apply, Measure.real, Measure.map_apply hReconstruct hBox]
  change (conditionalGoodProductLaw laws T).real
    (reconstruct ⁻¹' (Y ⁻¹' (transitionRectangle I b).carrier)ᶜ) ≤ _
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro g hg
  change reconstruct g ∈ (Y ⁻¹' (transitionRectangle I b).carrier)ᶜ at hg
  rw [preimage_compl_transitionRectangle] at hg
  obtain ⟨f, hf, hExit⟩ := hg
  change g ∈ ((selfNormalizedSum (rawRetainedEnvelope mask)) ⁻¹'
      (transitionRectangle I (fun f => Real.sqrt (b f ^ 2 - exceptionalCount mask))).carrier)ᶜ
  rw [preimage_compl_transitionRectangle]
  exact ⟨f, hf, transitionRetained_signedValue_exceeds hn mask bad g f (hb f hf) (hCount f hf) hExit⟩

theorem transitionMask_eq_false_of_zero_count {n : ℕ}
    {mask : Fin n → Bool} (hCount : exceptionalCount mask = 0) (i : Fin n) :
    mask i = false := by
  by_contra hi
  have hTrue : mask i = true := Bool.eq_true_of_not_eq_false hi
  have hs : (if mask i then (1 : ℝ) else 0) ≤ exceptionalCount mask := by
    unfold exceptionalCount
    exact Finset.single_le_sum (f := fun j => if mask j then (1 : ℝ) else 0)
      (fun j _ => by cases h : mask j <;> simp [h]) (Finset.mem_univ i)
  simp [hTrue, hCount] at hs
  norm_num at hs

/-- When the discard count is zero, the reconstruction is exactly the
conditional good product law. -/
theorem transition_conditionalTruncationKernel_eq_good_of_zero_count {n d : ℕ}
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)] (T : ℝ)
    (mask : Fin n → Bool) (bad : Fin n → Vector d) (hCount : exceptionalCount mask = 0) :
    conditionalTruncationKernel laws T (mask, bad) = conditionalGoodProductLaw laws T := by
  rw [conditionalTruncationKernel_apply]
  have hh : (fun g : Fin n → Vector d => selectConditionalArrays mask (bad, g)) = id := by
    funext g i
    simp [selectConditionalArrays, transitionMask_eq_false_of_zero_count hCount]
  rw [hh, Measure.map_id]

end

end ModerateDeviations
