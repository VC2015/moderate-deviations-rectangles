import ModerateDeviations.TransitionRestoration
import ModerateDeviations.TransitionRestorationGaussian
import ModerateDeviations.TransitionRestorationScale
import ModerateDeviations.TransitionRetainedSample

/-! From the conditional retained comparisons to the full transition exit. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4

noncomputable section

/-- It suffices to compare the actual retained sample on each possible mask.
A two-sided estimate is needed for the all-retained mask. The other masks
below the count cutoff only require an upper estimate. -/
theorem transition_rectangle_relative_of_retained_comparisons
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hn : 0 < n) {Y : Fin n → Ω → Vector d}
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (F * F.transpose) j j = 1)
    {x c T budget ε K s : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hBudget : budget ≤ 1) (hMean : (∑ i, μ.real {ω | T < ‖Y i ω‖}) ≤ budget)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (hI : I.Nonempty) (hb : TransitionNearbyThresholds c x I b) :
    let laws := fun i => μ.map (Y i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hY i).aemeasurable
    let Q := transitionRectangle I b
    let p := gaussianExitProbability (gaussianLaw F) Q
    let L := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
    let t := max (s + 6 * Real.exp (3 / 2)) (L / (c / 2048))
    (∀ mask : Fin n → Bool, exceptionalCount mask = 0 →
      |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) Q / p - 1| ≤ ε) →
    (∀ mask : Fin n → Bool, 0 < exceptionalCount mask → exceptionalCount mask ≤ (c / 2048) * x ^ 2 →
      let Q' := transitionRectangle I (fun f => Real.sqrt (b f ^ 2 - exceptionalCount mask))
      exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) Q' ≤
        K * gaussianExitProbability (gaussianLaw F) Q' * Real.exp (s * exceptionalCount mask)) →
    |exitProbability μ (selfNormalizedSum Y) Q / p - 1| ≤
      ε + (K + 1) * (transitionDiscardWeightConstant t * budget) := by
  intro laws Q p L t hZero hFew
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hY i).aemeasurable
  let cutoff := (c / 2048) * x ^ 2
  let sample (i : Fin n) (z : Fin n → Vector d) := z i
  let E := (selfNormalizedSum sample ⁻¹' Q.carrier)ᶜ
  let mask (ω : Ω) := observedTruncationMask T (fun i => Y i ω)
  let bad (ω : Ω) := observedExceptionalArray T (fun i => Y i ω)
  let G (ω : Ω) := envelopeRestorationKernelProbability laws T E (mask ω, bad ω)
  have hCut : 0 ≤ cutoff := by dsimp [cutoff]; positivity
  have ht : 0 ≤ t := (by positivity : 0 ≤ s + 6 * Real.exp (3 / 2)).trans (le_max_left _ _)
  have hB (f : TransitionFace d) (hf : f ∈ I) : b f ≤ 2 * x := by
    have hUp : b f - x ≤ (c / 1024) * x := (abs_le.mp (hb f hf)).2
    have hcx := mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx)
    nlinarith only [hUp, hcx, hx]
  have hpFloor : Real.exp (-(t * cutoff)) ≤ p := by
    have htc := mul_le_mul_of_nonneg_right (le_max_right (s + 6 * Real.exp (3 / 2))
      (L / (c / 2048))) hCut
    have hEq : L / (c / 2048) * cutoff = L * x ^ 2 := by
      dsimp [cutoff]
      field_simp [hc.ne']
      ring
    change L / (c / 2048) * cutoff ≤ t * cutoff at htc
    rw [hEq] at htc
    exact (Real.exp_le_exp.mpr (neg_le_neg htc)).trans
      (transitionRectangle_gaussianExit_exp_floor F hUnit hI hx hB)
  have hE : MeasurableSet E := by
    apply MeasurableSet.compl
    apply Q.measurableSet_carrier.preimage
    have hSample : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) = sample := by
      funext i z
      simp [sample, rawRetainedEnvelope]
    rw [← hSample]
    exact measurable_selfNormalizedSum_rawRetainedEnvelope _
  have hRows : Measurable (fun ω i => Y i ω) := measurable_pi_lambda _ hY
  have hG : Measurable G :=
    (measurable_envelopeRestorationKernelProbability laws T hE).comp
      (((measurable_observedTruncationMask T).prodMk (measurable_observedExceptionalArray T)).comp hRows)
  have hG01 (ω : Ω) : 0 ≤ G ω ∧ G ω ≤ 1 := by
    dsimp [G, envelopeRestorationKernelProbability]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hInt : exitProbability μ (selfNormalizedSum Y) Q = ∫ ω, G ω ∂μ :=
    selfNormalized_exit_eq_integral_independent_restorationKernel hY hInd T Q
  rw [hInt]
  refine transition_relative_of_discard_count_brackets hY hInd ht hCut hBudget hMean
    ((Real.exp_pos _).trans_le hpFloor) hpFloor hε hK hG hG01 ?_ ?_
  · intro ω hN
    change exceptionalCount (mask ω) = 0 at hN
    have hSample : rawRetainedEnvelope (mask ω) = sample := by
      funext i z
      simp [sample, rawRetainedEnvelope, transitionMask_eq_false_of_zero_count hN]
    simpa only [hSample, exitProbability, G, envelopeRestorationKernelProbability,
      transition_conditionalTruncationKernel_eq_good_of_zero_count laws T (mask ω) (bad ω) hN, E] using
      hZero (mask ω) hN
  · intro ω hN hNc
    change 0 < exceptionalCount (mask ω) at hN
    change exceptionalCount (mask ω) ≤ cutoff at hNc
    let r := exceptionalCount (mask ω)
    let Q' := transitionRectangle I (fun f => Real.sqrt (b f ^ 2 - r))
    have hLocal (f : TransitionFace d) (hf : f ∈ I) := transition_lowered_threshold_bounds hc₁
      (zero_lt_one.trans_le hx) (hb f hf) hN.le hNc
    have hDrop := transition_conditional_full_exit_le_retained hn laws T (mask ω) (bad ω) I b
      (fun f hf => (hLocal f hf).1.le) (fun f hf => (hLocal f hf).2.1)
    have hP' := transitionRectangle_gaussianExit_lowered_threshold_le F hUnit hc₁ hx hb hN.le hNc
    calc
      G ω ≤ exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope (mask ω))) Q' := hDrop
      _ ≤ K * gaussianExitProbability (gaussianLaw F) Q' * Real.exp (s * r) := hFew (mask ω) hN hNc
      _ ≤ K * (Real.exp ((6 * Real.exp (3 / 2)) * r) * p) * Real.exp (s * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP' hK) (Real.exp_nonneg _)
      _ = K * p * Real.exp ((s + 6 * Real.exp (3 / 2)) * r) := by
        rw [add_mul, Real.exp_add]
        ring
      _ ≤ K * p * Real.exp (t * r) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hN.le))
        (mul_nonneg hK ((Real.exp_pos _).trans_le hpFloor).le)

end

end ModerateDeviations
