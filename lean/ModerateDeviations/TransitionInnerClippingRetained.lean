import ModerateDeviations.TransitionInnerClippingLaw
import ModerateDeviations.TransitionModel
import ModerateDeviations.TransitionOrdinaryRelative
import RectangleCLT.BoundedIndependentScaling

/-! Centering and standardization of the actual conditional sum on a fixed
inner clipping pattern. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4 RectangleCLT.Companion
open scoped BigOperators
open Classical

noncomputable section

variable {n d : ℕ} (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]

/-- On a positive-probability pattern the unrestricted good array may be
used for fresh draws, because every retained row uses the original good law. -/
theorem transitionInner_select_original_good_law (h : ℝ) (mask : Fin n → Bool)
    (hw : transitionInnerMaskWeight P h mask ≠ 0) :
    ((transitionInnerSelectedProduct P h (fun _ => true)).prod (conditionalGoodProductLaw P h)).map
      (selectConditionalArrays mask) = transitionInnerSelectedProduct P h mask := by
  let νb := fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i true)
  let νg := fun i => goodConditionalLaw (P i) h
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
      have hR := (transitionInner_retained_law_of_weight_ne_zero P h mask hw i hi').2
      rw [hi'] at hR
      exact hR.symm
  have hp := measurePreserving_pi (fun i => (νb i).prod (νg i))
    (fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i (mask i))) hrow
  change ((Measure.pi νb).prod (Measure.pi νg)).map (selectConditionalArrays mask) = _
  rw [← hs.map_eq, Measure.map_map (measurable_selectConditionalArrays mask) hs.measurable]
  convert hp.map_eq using 1

/-- For every fixed discarded array the two fresh-draw constructions yield
exactly the same reconstructed conditional sample law. -/
theorem transitionInner_fixed_bad_map_eq (h : ℝ) (mask : Fin n → Bool)
    (hw : transitionInnerMaskWeight P h mask ≠ 0) (bad : Fin n → Vector d) :
    (transitionInnerSelectedProduct P h (fun _ => false)).map
        (fun g => selectConditionalArrays mask (bad, g)) =
      (conditionalGoodProductLaw P h).map (fun g => selectConditionalArrays mask (bad, g)) := by
  let U := fun i => conditionalVectorLaw (P i) (transitionInnerMaskSet P h i false)
  let V := fun i => goodConditionalLaw (P i) h
  let F := fun i (y : Vector d) => if mask i then bad i else y
  have hF (i : Fin n) : Measurable (F i) := by
    unfold F
    split_ifs
    · exact measurable_const
    · exact measurable_id
  letI (i : Fin n) : IsProbabilityMeasure ((U i).map (F i)) :=
    isProbabilityMeasure_map (hF i).aemeasurable
  letI (i : Fin n) : IsProbabilityMeasure ((V i).map (F i)) :=
    isProbabilityMeasure_map (hF i).aemeasurable
  have hU := measurePreserving_pi U (fun i => (U i).map (F i))
    (fun i => ⟨hF i, rfl⟩)
  have hV := measurePreserving_pi V (fun i => (V i).map (F i))
    (fun i => ⟨hF i, rfl⟩)
  change (Measure.pi U).map (fun g i => F i (g i)) =
    (Measure.pi V).map (fun g i => F i (g i))
  rw [hU.map_eq, hV.map_eq]
  congr 1
  funext i
  by_cases hi : mask i = true
  · simp only [F, hi, if_true, Measure.map_const, measure_univ, one_smul]
  · have hf := Bool.eq_false_iff.mpr hi
    have hR := (transitionInner_retained_law_of_weight_ne_zero P h mask hw i hf).2
    rw [hf] at hR
    exact congrArg (fun μ => μ.map (F i)) hR

/-- The exact fixed-data conditional mean of the numerator sum. -/
def transitionInnerMaskShift (h : ℝ) (mask : Fin n → Bool) (bad : Fin n → Vector d) : Vector d :=
  ∑ i, if mask i then bad i else conditionalGoodMean (P i) h

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem transitionInner_selected_sum (h : ℝ) (mask : Fin n → Bool) (bad good : Fin n → Vector d) :
    (∑ i, selectConditionalArrays mask (bad, good) i) =
      transitionInnerMaskShift P h mask bad + sumVector (conditionalRetainedSummand P h mask) good := by
  rw [transitionInnerMaskShift, sumVector, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : mask i = true
  · simp [hm, selectConditionalArrays, conditionalRetainedSummand]
  · simp [hm, selectConditionalArrays, conditionalRetainedSummand, add_sub_cancel]

/-- The raw (unnormalized) covariance of the conditionally centered sum. -/
def transitionInnerMaskCovariance (h : ℝ) (mask : Fin n → Bool) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∑ i, if mask i then 0 else covariance (goodConditionalLaw (P i) h) id j k

theorem transitionInnerMaskCovariance_eq (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool) :
    covariance (conditionalGoodProductLaw P h) (sumVector (conditionalRetainedSummand P h mask)) =
      transitionInnerMaskCovariance P h mask := by
  ext j k
  exact conditionalRetained_covariance_sum P hh mask j k

/-- The rescaled observations have ordinary sum equal to the standardized
conditional sum, using the paper's outer-sample convention for normalization. -/
def transitionInnerStandardizedRows (h : ℝ) (mask : Fin n → Bool)
    (i : Fin n) (g : Fin n → Vector d) : Vector d :=
  Real.sqrt (n : ℝ) • diagonalScale
    (fun j => (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹)
    (conditionalRetainedSummand P h mask i g)

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem transitionInnerStandardizedRows_ordinarySum (h : ℝ) (mask : Fin n → Bool) (hn : 2 ≤ n) :
    ordinarySum (transitionInnerStandardizedRows P h mask) =
      fun g => diagonalScale
        (fun j => (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹)
        (sumVector (conditionalRetainedSummand P h mask) g) := by
  funext g j
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [ordinarySum, normalizedObservationSum, transitionInnerStandardizedRows,
    sumVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonalScale]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hnR).ne', one_mul]

theorem transitionInnerStandardizedRows_bounded (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool)
    (hDiag : ∀ j, (1 / 4 : ℝ) ≤ transitionInnerMaskCovariance P h mask j j) :
    BoundedIndependentHypotheses (conditionalGoodProductLaw P h)
      (transitionInnerStandardizedRows P h mask) (Real.sqrt (n : ℝ) * (4 * h)) := by
  have hs (j : Fin d) : (1 / 2 : ℝ) ≤ Real.sqrt (transitionInnerMaskCovariance P h mask j j) := by
    simpa only [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] using
      Real.sqrt_le_sqrt (hDiag j)
  have hB := boundedIndependent_standardize
    (conditionalRetained_boundedIndependent P hh mask) _ hs
  rw [← show (2 : ℝ) * (2 * h) = 4 * h by ring]
  exact hB.smul_of_nonneg (Real.sqrt (n : ℝ)) (Real.sqrt_nonneg _)

/-- The exact correlation after standardizing the conditional sum. -/
theorem transitionInnerStandardizedRows_correlation (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool)
    (hn : 2 ≤ n) (j k : Fin d) :
    correlation (conditionalGoodProductLaw P h) (transitionInnerStandardizedRows P h mask) j k =
      (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹ *
      (Real.sqrt (transitionInnerMaskCovariance P h mask k k))⁻¹ *
        transitionInnerMaskCovariance P h mask j k := by
  unfold correlation
  rw [transitionInnerStandardizedRows_ordinarySum P h mask hn,
    covariance_diagonalScale, transitionInnerMaskCovariance_eq P h hh mask]

/-- The retained conditional comparison can use the ordinary-sum theorem on
the actual standardized conditional observations. -/
theorem transitionInnerStandardizedRows_observations (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool)
    (hn : 2 ≤ n) (hd : 0 < d)
    (hDiag : ∀ j, (1 / 4 : ℝ) ≤ transitionInnerMaskCovariance P h mask j j) :
    Observations (conditionalGoodProductLaw P h) (transitionInnerStandardizedRows P h mask) := by
  let Y := transitionInnerStandardizedRows P h mask
  let ν := conditionalGoodProductLaw P h
  let B := Real.sqrt (n : ℝ) * (4 * h)
  have hBound := transitionInnerStandardizedRows_bounded P h hh mask hDiag
  have hLp (i : Fin n) (j : Fin d) : MemLp (fun g => Y i g j) 2 ν := by
    have hm : Measurable (fun g => Y i g j) := (measurable_pi_apply j).comp (hBound.measurable i)
    have hae : ∀ᵐ g ∂ν, |Y i g j| ≤ B := hBound.abs_coordinate_le i j
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
      (integrable_and_sq_of_ae_bound _ hm B hBound.delta_nonneg hae).2
  refine ⟨hn, hd, hBound.measurable, hBound.independent, hBound.centered, hLp, ?_⟩
  intro j
  have hCv := normalizedSummands_covariance_diagonal hBound.independent hLp hBound.centered j
  rw [sumVector_normalizedSummands] at hCv
  change correlation ν Y j j = _ at hCv
  have hQ : 0 < transitionInnerMaskCovariance P h mask j j :=
    (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hDiag j)
  have hS : 0 < Real.sqrt (transitionInnerMaskCovariance P h mask j j) := Real.sqrt_pos.mpr hQ
  have hUnit : correlation ν Y j j = 1 := by
    change correlation (conditionalGoodProductLaw P h) (transitionInnerStandardizedRows P h mask) j j = 1
    rw [transitionInnerStandardizedRows_correlation P h hh mask hn,
      ← Real.sq_sqrt hQ.le]
    field_simp [hS.ne']
  exact hCv.symm.trans hUnit


/-- Moving and scaling each signed face preserves the exact exit event. -/
def transitionInnerStandardizedThreshold (h : ℝ) (mask : Fin n → Bool)
    (shift : Vector d) (b : TransitionFace d → ℝ) (f : TransitionFace d) : ℝ :=
  (b f - transitionSignedValue f shift) /
    Real.sqrt (transitionInnerMaskCovariance P h mask f.1 f.1)

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem transitionInner_mem_standardized (h : ℝ) (mask : Fin n → Bool)
    (hDiag : ∀ j, (1 / 4 : ℝ) ≤ transitionInnerMaskCovariance P h mask j j)
    (shift y : Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    shift + y ∈ (transitionRectangle I b).carrier ↔
      diagonalScale (fun j => (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹) y ∈
        (transitionRectangle I (transitionInnerStandardizedThreshold P h mask shift b)).carrier := by
  rw [mem_transitionRectangle, mem_transitionRectangle]
  have hf (f : TransitionFace d) : transitionSignedValue f (shift + y) ≤ b f ↔
      transitionSignedValue f (diagonalScale
        (fun j => (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹) y) ≤
        transitionInnerStandardizedThreshold P h mask shift b f := by
    let s := Real.sqrt (transitionInnerMaskCovariance P h mask f.1 f.1)
    have hs : 0 < s := Real.sqrt_pos.mpr
      ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hDiag f.1))
    have hEq : transitionSignedValue f (diagonalScale
        (fun j => (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹) y) =
        (transitionSignedValue f y) / s := by
      simp only [transitionSignedValue_eq_sign_mul, diagonalScale, div_eq_mul_inv, s]
      ring
    rw [hEq]
    change _ ↔ (transitionSignedValue f y) / s ≤ (b f - transitionSignedValue f shift) / s
    rw [div_le_div_iff_of_pos_right hs]
    simp only [transitionSignedValue_eq_sign_mul, Pi.add_apply]
    rw [mul_add, le_sub_iff_add_le, add_comm]
  exact ⟨fun hx f h => (hf f).1 (hx f h), fun hx f h => (hf f).2 (hx f h)⟩

omit [∀ i, IsProbabilityMeasure (P i)] in
theorem transitionInner_selected_ordinary_exit (h : ℝ) (mask : Fin n → Bool)
    (hn : 2 ≤ n) (hDiag : ∀ j, (1 / 4 : ℝ) ≤ transitionInnerMaskCovariance P h mask j j)
    (bad : Fin n → Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    exitProbability (conditionalGoodProductLaw P h)
        (fun g => ∑ i, selectConditionalArrays mask (bad, g) i) (transitionRectangle I b) =
      exitProbability (conditionalGoodProductLaw P h)
        (ordinarySum (transitionInnerStandardizedRows P h mask))
        (transitionRectangle I (transitionInnerStandardizedThreshold P h mask
          (transitionInnerMaskShift P h mask bad) b)) := by
  unfold exitProbability
  congr 1
  ext g
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  rw [transitionInner_selected_sum P h mask,
    transitionInnerStandardizedRows_ordinarySum P h mask hn]
  exact not_congr (transitionInner_mem_standardized P h mask hDiag _ _ I b)

/-- The Gaussian used by the standardized ordinary comparison is the positive
coordinate rescaling of the conditional Gaussian for the raw sum. -/
theorem transitionInnerStandardizedRows_gaussianTarget (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool)
    (hn : 2 ≤ n)
    (hObs : Observations (conditionalGoodProductLaw P h) (transitionInnerStandardizedRows P h mask))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = transitionInnerMaskCovariance P h mask) :
    hObs.gaussianTarget = gaussianLaw (scaledFactor
      (fun j => (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹) A) := by
  unfold Observations.gaussianTarget
  apply gaussianLaw_eq_of_factor_covariance
  rw [hObs.gaussianFactor_covariance]
  ext j k
  rw [scaledFactor_gram, hA, transitionInnerStandardizedRows_correlation P h hh mask hn]

theorem transitionInner_gaussian_exit_standardized (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool)
    (hn : 2 ≤ n) (hDiag : ∀ j, (1 / 4 : ℝ) ≤ transitionInnerMaskCovariance P h mask j j)
    (hObs : Observations (conditionalGoodProductLaw P h) (transitionInnerStandardizedRows P h mask))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = transitionInnerMaskCovariance P h mask)
    (shift : Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    exitProbability (gaussianLaw A) (fun y => shift + y) (transitionRectangle I b) =
      gaussianExitProbability hObs.gaussianTarget
        (transitionRectangle I (transitionInnerStandardizedThreshold P h mask shift b)) := by
  rw [transitionInnerStandardizedRows_gaussianTarget P h hh mask hn hObs A hA,
    ← gaussianLaw_map_diagonalScale]
  simp only [gaussianExitProbability, exitProbability, Set.preimage_id]
  rw [map_measureReal_apply (measurable_diagonalScale _)
    (transitionRectangle I (transitionInnerStandardizedThreshold P h mask shift b)).measurableSet_carrier.compl]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  exact not_congr (transitionInner_mem_standardized P h mask hDiag shift y I b)


/-- The shifted ordinary conditional sum has the required relative
approximation at the actual conditional Gaussian covariance. -/
theorem transitionInner_conditionalOrdinary_relative
    (h : ℝ) (hh : 0 ≤ h) (mask : Fin n → Bool) (hn : 2 ≤ n) (hd : 0 < d)
    (hDiag : ∀ j, (1 / 4 : ℝ) ≤ transitionInnerMaskCovariance P h mask j j)
    {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hx : 1 ≤ x) (hDim : a * dimensionLog d ≤ x ^ 2)
    (hGap : ∀ j k, j ≠ k →
      (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹ *
      (Real.sqrt (transitionInnerMaskCovariance P h mask k k))⁻¹ *
        transitionInnerMaskCovariance P h mask j k ≤ 1 - c)
    (bad : Fin n → Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (hI : I.Nonempty)
    (hb : ∀ f ∈ I, transitionInnerStandardizedThreshold P h mask
      (transitionInnerMaskShift P h mask bad) b f ≤ 2 * x)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = transitionInnerMaskCovariance P h mask) :
    let L := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
    let S := 1 / a + L
    let C := oneSidedAdditiveConstant c * (4 * S * Real.sqrt S)
    C * (4 * h) * (1 + x) ^ 3 ≤ 1 / 8 →
    |exitProbability (conditionalGoodProductLaw P h)
        (fun g => ∑ i, selectConditionalArrays mask (bad, g) i) (transitionRectangle I b) /
      exitProbability (gaussianLaw A)
        (fun y => transitionInnerMaskShift P h mask bad + y) (transitionRectangle I b) - 1| ≤
      16 * (C * (4 * h) * (1 + x) ^ 3) := by
  intro L S C hSmall
  let shift := transitionInnerMaskShift P h mask bad
  let b₀ := transitionInnerStandardizedThreshold P h mask shift b
  let hObs := transitionInnerStandardizedRows_observations P h hh mask hn hd hDiag
  rw [transitionInner_selected_ordinary_exit P h mask hn hDiag bad I b,
    transitionInner_gaussian_exit_standardized P h hh mask hn hDiag hObs A hA shift I b]
  have hCor (j k : Fin d) (hjk : j ≠ k) :
      correlation (conditionalGoodProductLaw P h) (transitionInnerStandardizedRows P h mask)
        j k ≤ 1 - c := by
    rw [transitionInnerStandardizedRows_correlation P h hh mask hn]
    exact hGap j k hjk
  have hRel := transition_boundedOrdinary_relative hObs ha hc hc₁ hx hDim hCor
    (transitionInnerStandardizedRows_bounded P h hh mask hDiag).bounded I b₀ hI hb
  have hnR : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hRate : (Real.sqrt (n : ℝ) * (4 * h)) / Real.sqrt (n : ℝ) = 4 * h := by
    field_simp [hnR.ne']
  simpa only [hRate] using hRel (by simpa only [hRate] using hSmall)

end

end ModerateDeviations
