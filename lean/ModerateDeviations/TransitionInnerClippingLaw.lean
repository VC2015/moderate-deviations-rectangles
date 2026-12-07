import ModerateDeviations.TransitionInnerClipping
import RectangleCLTCompanion.SplitV4.ConditionalTruncationKernel

/-! Product law for the forced-discard mask and the independent retained rows. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
open Classical

noncomputable section

variable {n d : ℕ} (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]

/-- An inner mask uses the rowwise retention set, which may be empty. -/
def transitionInnerMaskSet (h : ℝ) (i : Fin n) (bad : Bool) : Set (Vector d) :=
  if bad then (transitionInnerRetainedSet (P i) h)ᶜ else transitionInnerRetainedSet (P i) h

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem measurableSet_transitionInnerMaskSet (h : ℝ) (i : Fin n) (bad : Bool) :
    MeasurableSet (transitionInnerMaskSet P h i bad) := by
  unfold transitionInnerMaskSet
  split_ifs
  · exact (measurableSet_transitionInnerRetainedSet (P i) h).compl
  · exact measurableSet_transitionInnerRetainedSet (P i) h

def transitionInnerMaskWeight (h : ℝ) (mask : Fin n → Bool) : ℝ≥0∞ :=
  ∏ i, P i (transitionInnerMaskSet P h i (mask i))

def transitionInnerSelectedProduct (h : ℝ) (mask : Fin n → Bool) :
    Measure (Fin n → Vector d) :=
  Measure.pi fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i))

instance transitionInnerSelectedProduct_isProbability (h : ℝ) (mask : Fin n → Bool) :
    IsProbabilityMeasure (transitionInnerSelectedProduct P h mask) := by
  unfold transitionInnerSelectedProduct
  infer_instance

/-- The observed clipped product law is the actual mixture over forced-discard
patterns, including zero-mass patterns. -/
theorem productLaw_eq_transitionInnerMaskMixture (h : ℝ) :
    Measure.pi P =
      ∑ mask : Fin n → Bool, transitionInnerMaskWeight P h mask •
        transitionInnerSelectedProduct P h mask := by
  apply Measure.pi_eq
  intro S hS
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, transitionInnerSelectedProduct, Measure.pi_pi,
    transitionInnerMaskWeight]
  calc
    _ = ∑ mask : Fin n → Bool, ∏ i, P i (transitionInnerMaskSet P h i (mask i)) *
        conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i)) (S i) := by
      simp only [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, P i (transitionInnerMaskSet P h i b) *
        conditionalVectorLaw (P i) (transitionInnerMaskSet P h i b) (S i) :=
      (Fintype.prod_sum fun (i : Fin n) (b : Bool) =>
        P i (transitionInnerMaskSet P h i b) *
          conditionalVectorLaw (P i) (transitionInnerMaskSet P h i b) (S i)).symm
    _ = ∏ i, P i (S i) := by
      apply Finset.prod_congr rfl
      intro i _
      have hm := congrArg (fun ν : Measure (Vector d) => ν (S i))
        (conditional_good_bad_mixture (P i) (transitionInnerRetainedSet (P i) h)
          (measurableSet_transitionInnerRetainedSet (P i) h))
      simpa [transitionInnerMaskSet, Measure.add_apply, Measure.smul_apply,
        smul_eq_mul, add_comm] using hm

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- A positive-probability retained row uses the same good law as the original
cutoff. In particular its cutoff event had probability at least one half. -/
theorem transitionInner_retained_law_of_weight_ne_zero (h : ℝ) (mask : Fin n → Bool)
    (hw : transitionInnerMaskWeight P h mask ≠ 0) (i : Fin n) (hi : mask i = false) :
    (1 / 2 : ℝ) ≤ (P i).real (goodTruncationSet h) ∧
    conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i)) =
      goodConditionalLaw (P i) h := by
  have hp : P i (transitionInnerMaskSet P h i (mask i)) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
  rw [hi, transitionInnerMaskSet, if_neg Bool.false_ne_true] at hp
  have hr : (1 / 2 : ℝ) ≤ (P i).real (goodTruncationSet h) := by
    by_contra hn
    exact hp (by simp only [transitionInnerRetainedSet, if_neg hn, measure_empty])
  refine ⟨hr, ?_⟩
  simp only [hi, transitionInnerMaskSet, Bool.false_eq_true, if_false,
    transitionInnerRetainedSet, if_pos hr, goodConditionalLaw]

/-- On a positive-probability pattern, conditioning on the mask itself
produces rows supported on the prescribed good or bad set. -/
theorem transitionInnerSelectedProduct_ae_mask (h : ℝ) (mask : Fin n → Bool)
    (hw : transitionInnerMaskWeight P h mask ≠ 0) :
    ∀ᵐ x ∂transitionInnerSelectedProduct P h mask,
      ∀ i, x i ∈ transitionInnerMaskSet P h i (mask i) := by
  apply ae_all_iff.mpr
  intro i
  have hp : P i (transitionInnerMaskSet P h i (mask i)) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
  have hRow : ∀ᵐ x ∂conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i)),
      x ∈ transitionInnerMaskSet P h i (mask i) := by
    rw [conditionalVectorLaw_eq_cond _ _ hp]
    exact ProbabilityTheory.ae_cond_mem (measurableSet_transitionInnerMaskSet P h i (mask i))
  exact ae_iff.mpr (Measure.pi_eval_preimage_null
    (fun j => conditionalVectorLaw (P j) (transitionInnerMaskSet P h j (mask j))) (ae_iff.mp hRow))

/-- The bad and retained draws can be sampled independently before selecting
one row from each pair. -/
theorem transitionInner_select_law (h : ℝ) (mask : Fin n → Bool) :
    ((transitionInnerSelectedProduct P h (fun _ => true)).prod
      (transitionInnerSelectedProduct P h (fun _ => false))).map
      (selectConditionalArrays mask) = transitionInnerSelectedProduct P h mask := by
  let νb := fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i true)
  let νg := fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i false)
  have hs := measurePreserving_arrowProdEquivProdArrow (Vector d) (Vector d) (Fin n) νb νg
  have hrow (i : Fin n) : MeasurePreserving
      (fun z : Vector d × Vector d => if mask i then z.1 else z.2)
      ((νb i).prod (νg i)) (conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i))) := by
    by_cases hi : mask i = true
    · refine ⟨by simpa only [hi, if_true] using
        (measurable_fst : Measurable (Prod.fst : Vector d × Vector d → Vector d)), ?_⟩
      simp only [hi, if_true, Measure.map_fst_prod, measure_univ, one_smul, νb]
    · have hi' := Bool.eq_false_iff.mpr hi
      refine ⟨by simpa only [hi', Bool.false_eq_true, if_false] using
        (measurable_snd : Measurable (Prod.snd : Vector d × Vector d → Vector d)), ?_⟩
      simp only [hi', Bool.false_eq_true, if_false, Measure.map_snd_prod, measure_univ, one_smul, νg]
  have hp := measurePreserving_pi (fun i => (νb i).prod (νg i))
    (fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i))) hrow
  change ((Measure.pi νb).prod (Measure.pi νg)).map (selectConditionalArrays mask) = _
  rw [← hs.map_eq, Measure.map_map (measurable_selectConditionalArrays mask) hs.measurable]
  convert hp.map_eq using 1

theorem transitionInnerSelectedProduct_map_eval (h : ℝ) (mask : Fin n → Bool) (i : Fin n) :
    (transitionInnerSelectedProduct P h mask).map (fun x => x i) =
      conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i)) := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  have he : (fun x : Fin n → Vector d => x i) ⁻¹' S =
      Set.pi Set.univ (fun k => if k = i then S else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx k
      by_cases hk : k = i
      · subst k; simpa using hx
      · simp [hk]
    · intro hx
      simpa using hx i
  rw [he, transitionInnerSelectedProduct, Measure.pi_pi]
  simp [apply_ite, measure_univ]

theorem transitionInnerSelectedProduct_independent (h : ℝ) (mask : Fin n → Bool) :
    iIndepFun (fun i (x : Fin n → Vector d) => x i) (transitionInnerSelectedProduct P h mask) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply i).aemeasurable)).mpr
  change (transitionInnerSelectedProduct P h mask).map id = _
  simp only [Measure.map_id, transitionInnerSelectedProduct_map_eval]
  rfl


/-- The inner mask observed from the original array. -/
def transitionInnerObservedMask (h : ℝ) (x : Fin n → Vector d) : Fin n → Bool :=
  fun i => if x i ∈ transitionInnerRetainedSet (P i) h then false else true

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem measurable_transitionInnerObservedMask (h : ℝ) :
    Measurable (transitionInnerObservedMask P h) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_const.piecewise
    ((measurableSet_transitionInnerRetainedSet (P i) h).preimage (measurable_pi_apply i))
    measurable_const

theorem transitionInner_selection_observes_mask (h : ℝ) (mask : Fin n → Bool)
    (hw : transitionInnerMaskWeight P h mask ≠ 0) :
    ∀ᵐ z ∂(transitionInnerSelectedProduct P h (fun _ => true)).prod
      (transitionInnerSelectedProduct P h (fun _ => false)),
      transitionInnerObservedMask P h (selectConditionalArrays mask z) = mask := by
  have hMap : ∀ᵐ x ∂((transitionInnerSelectedProduct P h (fun _ => true)).prod
      (transitionInnerSelectedProduct P h (fun _ => false))).map (selectConditionalArrays mask),
      ∀ i, x i ∈ transitionInnerMaskSet P h i (mask i) := by
    rw [transitionInner_select_law]
    exact transitionInnerSelectedProduct_ae_mask P h mask hw
  filter_upwards [ae_of_ae_map (measurable_selectConditionalArrays mask).aemeasurable hMap]
    with z hz
  funext i
  by_cases hi : mask i = true
  · have hx : (selectConditionalArrays mask z) i ∉ transitionInnerRetainedSet (P i) h := by
      simpa only [transitionInnerMaskSet, hi, if_true, Set.mem_compl_iff] using hz i
    simp only [transitionInnerObservedMask, if_neg hx, hi]
  · have hi' := Bool.eq_false_iff.mpr hi
    have hx : (selectConditionalArrays mask z) i ∈ transitionInnerRetainedSet (P i) h := by
      simpa only [transitionInnerMaskSet, hi', Bool.false_eq_true, if_false] using hz i
    simp only [transitionInnerObservedMask, if_pos hx, hi']

/-- Integrating bounded measurable tests of the original rows and their
observed mask is the mixture with independent discarded and retained draws. -/
theorem integral_product_transitionInnerMask
    (h : ℝ) (f : (Fin n → Bool) × (Fin n → Vector d) → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ z, |f z| ≤ B) :
    (∫ x, f (transitionInnerObservedMask P h x, x) ∂Measure.pi P) =
      ∑ mask : Fin n → Bool, (transitionInnerMaskWeight P h mask).toReal *
        ∫ b, ∫ g, f (mask, selectConditionalArrays mask (b, g))
          ∂transitionInnerSelectedProduct P h (fun _ => false)
          ∂transitionInnerSelectedProduct P h (fun _ => true) := by
  let f₀ := fun x => f (transitionInnerObservedMask P h x, x)
  have h₀ : Measurable f₀ :=
    hf.comp ((measurable_transitionInnerObservedMask P h).prodMk measurable_id)
  have hi (mask : Fin n → Bool) : Integrable f₀ (transitionInnerSelectedProduct P h mask) :=
    (integrable_const B).mono' h₀.aestronglyMeasurable (ae_of_all _ fun x => hB _)
  have hW (mask : Fin n → Bool) : transitionInnerMaskWeight P h mask ≠ ∞ :=
    ENNReal.prod_ne_top (fun i _ => measure_ne_top (P i) _)
  change (∫ x, f₀ x ∂Measure.pi P) = _
  rw [productLaw_eq_transitionInnerMaskMixture P h, integral_finset_sum_measure
    (fun mask _ => (hi mask).smul_measure (hW mask))]
  apply Finset.sum_congr rfl
  intro mask _
  rw [integral_smul_measure]
  simp only [smul_eq_mul]
  by_cases hw : transitionInnerMaskWeight P h mask = 0
  · simp [hw]
  · congr 1
    rw [← transitionInner_select_law P h mask,
      integral_map (measurable_selectConditionalArrays mask).aemeasurable h₀.aestronglyMeasurable]
    have hEq : ∫ z, f₀ (selectConditionalArrays mask z)
        ∂(transitionInnerSelectedProduct P h (fun _ => true)).prod
          (transitionInnerSelectedProduct P h (fun _ => false)) =
        ∫ z, f (mask, selectConditionalArrays mask z)
        ∂(transitionInnerSelectedProduct P h (fun _ => true)).prod
          (transitionInnerSelectedProduct P h (fun _ => false)) := by
      apply integral_congr_ae
      filter_upwards [transitionInner_selection_observes_mask P h mask hw] with z hz
      simp only [f₀, hz]
    rw [hEq]
    apply integral_prod
    exact (integrable_const B).mono'
      (hf.comp (measurable_const.prodMk (measurable_selectConditionalArrays mask))).aestronglyMeasurable
      (ae_of_all _ fun _ => hB _)

end

end ModerateDeviations
