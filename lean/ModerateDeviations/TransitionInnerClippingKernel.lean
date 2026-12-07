import ModerateDeviations.TransitionInnerClippingLaw
import ModerateDeviations.TransitionInnerClippingRetained
import ModerateDeviations.TransitionClippedAverage
import ModerateDeviations.EnvelopeCentering

/-! The actual conditional exit kernel for the inner clipping. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Set

noncomputable section

variable {n d : ℕ} (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]

/-- The probability of an event after keeping the discarded rows in `y`
and replacing the retained rows by draws from their conditional laws. -/
def transitionInnerKernelProbability (h : ℝ) (E : Set (Fin n → Vector d))
    (mask : Fin n → Bool) (y : Fin n → Vector d) : ℝ :=
  (transitionInnerSelectedProduct P h (fun _ => false)).real
    {g | selectConditionalArrays mask (y, g) ∈ E}

theorem measurable_transitionInnerKernelProbability (h : ℝ) {E : Set (Fin n → Vector d)}
    (hE : MeasurableSet E) :
    Measurable (fun z : (Fin n → Bool) × (Fin n → Vector d) =>
      transitionInnerKernelProbability P h E z.1 z.2) := by
  have hM (mask : Fin n → Bool) : Measurable (transitionInnerKernelProbability P h E mask) :=
    (measurable_measure_prodMk_left (ν := transitionInnerSelectedProduct P h (fun _ => false))
      (hE.preimage (measurable_selectConditionalArrays mask))).ennreal_toReal
  have hm : Measurable (fun z : (Fin n → Vector d) × (Fin n → Bool) =>
      transitionInnerKernelProbability P h E z.2 z.1) := measurable_from_prod_countable hM
  exact hm.comp measurable_swap

/-- Averaging the inner kernel over the actual observed rows recovers their
event probability, with forced discards covered by the product mixture. -/
theorem integral_transitionInnerKernelProbability (h : ℝ) {E : Set (Fin n → Vector d)}
    (hE : MeasurableSet E) :
    (∫ y, transitionInnerKernelProbability P h E (transitionInnerObservedMask P h y) y ∂Measure.pi P) =
      (Measure.pi P).real E := by
  let F (z : (Fin n → Bool) × (Fin n → Vector d)) := E.indicator (fun _ => (1 : ℝ)) z.2
  let G (z : (Fin n → Bool) × (Fin n → Vector d)) := transitionInnerKernelProbability P h E z.1 z.2
  have hF : Measurable F := (measurable_const.indicator hE).comp measurable_snd
  have hG : Measurable G := measurable_transitionInnerKernelProbability P h hE
  have hF₁ (z : (Fin n → Bool) × (Fin n → Vector d)) : |F z| ≤ 1 := by
    by_cases he : z.2 ∈ E <;> simp [F, he]
  have hG₁ (z : (Fin n → Bool) × (Fin n → Vector d)) : |G z| ≤ 1 := by
    unfold G transitionInnerKernelProbability
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hIF := integral_product_transitionInnerMask P h F hF 1 hF₁
  have hIG := integral_product_transitionInnerMask P h G hG 1 hG₁
  have hTerm (mask : Fin n → Bool) (b g : Fin n → Vector d) :
      G (mask, selectConditionalArrays mask (b, g)) =
        ∫ g', F (mask, selectConditionalArrays mask (b, g'))
          ∂transitionInnerSelectedProduct P h (fun _ => false) := by
    have hSelect (g' : Fin n → Vector d) :
        selectConditionalArrays mask (selectConditionalArrays mask (b, g), g') =
          selectConditionalArrays mask (b, g') := by
      funext i
      cases hm : mask i <;> simp [selectConditionalArrays, hm]
    dsimp [F, G, transitionInnerKernelProbability]
    simp_rw [hSelect]
    let S := {g' | selectConditionalArrays mask (b, g') ∈ E}
    have hS : MeasurableSet S := hE.preimage
      ((measurable_selectConditionalArrays mask).comp measurable_prodMk_left)
    have hInd (g' : Fin n → Vector d) : E.indicator (fun _ => (1 : ℝ))
        (selectConditionalArrays mask (b, g')) = S.indicator (fun _ => 1) g' := by
      by_cases he : selectConditionalArrays mask (b, g') ∈ E <;> simp [S, he]
    simp_rw [hInd, integral_indicator_const _ hS, smul_eq_mul, mul_one]
    rfl
  simp_rw [hTerm, integral_const, measureReal_univ_eq_one, one_smul] at hIG
  change (∫ y, G (transitionInnerObservedMask P h y, y) ∂Measure.pi P) = _
  rw [hIG, ← hIF]
  exact (integral_indicator_const _ hE).trans (mul_one _)

/-- The observed mask has positive weight almost surely, including forced
discards and per-row retention events of probability zero or one. -/
theorem transitionInnerObservedMask_weight_ne_zero_ae (h : ℝ) :
    ∀ᵐ y ∂Measure.pi P, transitionInnerMaskWeight P h (transitionInnerObservedMask P h y) ≠ 0 := by
  let S := {y | transitionInnerMaskWeight P h (transitionInnerObservedMask P h y) = 0}
  have hS : MeasurableSet S := (measurableSet_singleton (0 : ENNReal)).preimage
    ((measurable_of_countable (transitionInnerMaskWeight P h)).comp (measurable_transitionInnerObservedMask P h))
  refine ae_iff.mpr ?_
  change Measure.pi P {y | ¬transitionInnerMaskWeight P h (transitionInnerObservedMask P h y) ≠ 0} = 0
  simp only [not_not]
  change Measure.pi P S = 0
  rw [productLaw_eq_transitionInnerMaskMixture P h, Measure.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro mask _
  by_cases hZero : transitionInnerMaskWeight P h mask = 0
  · simp [hZero]
  · have hMask : ∀ᵐ y ∂transitionInnerSelectedProduct P h mask, transitionInnerObservedMask P h y = mask := by
      filter_upwards [transitionInnerSelectedProduct_ae_mask P h mask hZero] with y hy
      funext i
      have hi := hy i
      cases hm : mask i <;> simp_all [transitionInnerObservedMask, transitionInnerMaskSet]
    have hAE : ∀ᵐ y ∂transitionInnerSelectedProduct P h mask, y ∉ S := by
      filter_upwards [hMask] with y hy
      simpa only [S, Set.mem_setOf_eq, hy] using hZero
    have hNull : transitionInnerSelectedProduct P h mask S = 0 := by simpa using ae_iff.mp hAE
    rw [Measure.smul_apply, hNull, smul_zero]

/-- On a positive observed mask, the kernel may use the ordinary good
product law used by the bounded conditional comparison. -/
theorem transitionInnerKernelProbability_eq_goodLaw (h : ℝ) {E : Set (Fin n → Vector d)}
    (hE : MeasurableSet E) (mask : Fin n → Bool) (hw : transitionInnerMaskWeight P h mask ≠ 0)
    (bad : Fin n → Vector d) :
    transitionInnerKernelProbability P h E mask bad =
      (conditionalGoodProductLaw P h).real {g | selectConditionalArrays mask (bad, g) ∈ E} := by
  let s (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g)
  have hs : Measurable s := (measurable_selectConditionalArrays mask).comp measurable_prodMk_left
  change (transitionInnerSelectedProduct P h (fun _ => false)).real (s ⁻¹' E) =
    (conditionalGoodProductLaw P h).real (s ⁻¹' E)
  rw [← map_measureReal_apply hs hE, ← map_measureReal_apply hs hE,
    transitionInner_fixed_bad_map_eq P h mask hw bad]

/-- The inner clipped kernel refers to the self-normalized sum on the
original independent sample space. -/
theorem transitionInner_selfNormalized_exit_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    (hP : P = fun i => μ.map (Y i)) (h : ℝ) (Q : ClosedRectangle d) :
    let E := (selfNormalizedSum (fun (i : Fin n) (x : Fin n → Vector d) => x i) ⁻¹' Q.carrier)ᶜ
    exitProbability μ (selfNormalizedSum Y) Q =
      ∫ ω, transitionInnerKernelProbability P h E
        (transitionInnerObservedMask P h (fun i => Y i ω)) (fun i => Y i ω) ∂μ := by
  intro E
  let rows (ω : Ω) (i : Fin n) := Y i ω
  have hRows : Measurable rows := measurable_pi_lambda _ hY
  have hMap : μ.map rows = Measure.pi P := by
    rw [hP]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).mp hInd
  have hE : MeasurableSet E := by
    have hId : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) =
        (fun (i : Fin n) (x : Fin n → Vector d) => x i) := by
      funext i x
      simp [rawRetainedEnvelope]
    dsimp only [E]
    rw [← hId]
    exact (Q.measurableSet_carrier.preimage (measurable_selfNormalizedSum_rawRetainedEnvelope _)).compl
  let tag (y : Fin n → Vector d) := (transitionInnerObservedMask P h y, y)
  have hTag : Measurable tag := (measurable_transitionInnerObservedMask P h).prodMk measurable_id
  let G := (fun z : (Fin n → Bool) × (Fin n → Vector d) =>
    transitionInnerKernelProbability P h E z.1 z.2) ∘ tag
  have hG : Measurable G := (measurable_transitionInnerKernelProbability P h hE).comp hTag
  have hSample : selfNormalizedSum Y = selfNormalizedSum (fun i (x : Fin n → Vector d) => x i) ∘ rows := by
    funext ω j
    simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, empiricalSecondMoment, Function.comp_apply, rows]
  change exitProbability μ (selfNormalizedSum Y) Q = ∫ ω, G (rows ω) ∂μ
  calc
    _ = μ.real (rows ⁻¹' E) := by rw [exitProbability, hSample]; rfl
    _ = (Measure.pi P).real E := by rw [← hMap, map_measureReal_apply hRows hE]
    _ = ∫ y, G y ∂Measure.pi P := (integral_transitionInnerKernelProbability P h hE).symm
    _ = _ := by rw [← hMap, integral_map hRows.aemeasurable hG.aestronglyMeasurable]

end

end ModerateDeviations
