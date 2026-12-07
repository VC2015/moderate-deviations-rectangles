import ModerateDeviations.TransitionInnerClipping
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Logic.Equiv.Fin.Basic

/-! The centered joint increments for the mean and denominator perturbations. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators
open Classical

noncomputable section

/-- The first block is the row itself and the second is its scaled
coordinatewise square. -/
def transitionInnerRawJoint {d : ℕ} (z : ℝ) (y : Vector d) : Vector (d + d) :=
  fun l => Sum.elim (fun j => y j) (fun j => z * y j ^ 2) (finSumFinEquiv.symm l)

theorem measurable_transitionInnerRawJoint {d : ℕ} (z : ℝ) :
    Measurable (transitionInnerRawJoint (d := d) z) := by
  apply measurable_pi_lambda
  intro l
  cases h : finSumFinEquiv.symm l with
  | inl j => simpa only [transitionInnerRawJoint, h, Sum.elim_inl] using
      (measurable_pi_apply j : Measurable (fun y : Vector d => y j))
  | inr j => simpa only [transitionInnerRawJoint, h, Sum.elim_inr] using
      ((measurable_pi_apply j : Measurable (fun y : Vector d => y j)).pow_const 2).const_mul z

private theorem norm_transitionInnerRawJoint_le {d : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (y : Vector d) (hy : z * ‖y‖ ≤ 1) :
    ‖transitionInnerRawJoint z y‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
  intro l
  cases h : finSumFinEquiv.symm l with
  | inl j =>
      simp only [transitionInnerRawJoint, h, Sum.elim_inl]
      exact norm_le_pi_norm y j
  | inr j =>
      simp only [transitionInnerRawJoint, h, Sum.elim_inr, norm_mul, norm_pow,
        Real.norm_of_nonneg hz]
      calc
        z * ‖y j‖ ^ 2 ≤ z * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y j) 2) hz
        _ = (z * ‖y‖) * ‖y‖ := by ring
        _ ≤ ‖y‖ := by simpa using mul_le_mul_of_nonneg_right hy (norm_nonneg y)

variable {d : ℕ} (P : Measure (Vector d)) [IsProbabilityMeasure P]

/-- On a retained row integrate the augmented row against its good law. On a
discarded row the augmented row is known. -/
def transitionInnerJoint (h z : ℝ) (y : Vector d) : Vector (d + d) :=
  if y ∈ transitionInnerRetainedSet P h then
    ∫ t, transitionInnerRawJoint z t ∂goodConditionalLaw P h
  else transitionInnerRawJoint z y

omit [IsProbabilityMeasure P] in
theorem measurable_transitionInnerJoint (h z : ℝ) : Measurable (transitionInnerJoint P h z) :=
  measurable_const.piecewise (measurableSet_transitionInnerRetainedSet P h)
    (measurable_transitionInnerRawJoint z)

private theorem joint_norm_cube_mean {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ω → E} (hf : Integrable f μ)
    (hf₃ : Integrable (fun y => ‖f y‖ ^ 3) μ) :
    ‖∫ y, f y ∂μ‖ ^ 3 ≤ ∫ y, ‖f y‖ ^ 3 ∂μ := by
  have h := (convexOn_pow (𝕜 := ℝ) 3).map_integral_le
    (continuous_pow 3).continuousOn isClosed_Ici
    (ae_of_all μ fun y => show ‖f y‖ ∈ Ici (0 : ℝ) from norm_nonneg _) hf.norm hf₃
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 3).trans h

theorem transitionInnerJoint_apply {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hz : 0 ≤ z) (hzv : z * v ≤ 1) (y : Vector d) (l : Fin (d + d)) :
    transitionInnerJoint P h z y l =
      Sum.elim (transitionInnerD P h y) (fun j => z * transitionInnerV P h y j)
        (finSumFinEquiv.symm l) := by
  have hG := goodConditionalLaw_ae_norm_le P hh
  have hRaw : Integrable (transitionInnerRawJoint z) (goodConditionalLaw P h) := by
    apply (integrable_const v).mono' (measurable_transitionInnerRawJoint z).aestronglyMeasurable
    filter_upwards [hG] with t ht
    exact (norm_transitionInnerRawJoint_le hz t ((mul_le_mul_of_nonneg_left
      (ht.trans hhv) hz).trans hzv)).trans (ht.trans hhv)
  have hEval : (∫ t, transitionInnerRawJoint z t ∂goodConditionalLaw P h) l =
      ∫ t, transitionInnerRawJoint z t l ∂goodConditionalLaw P h :=
    (ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) l) hRaw).symm
  by_cases hy : y ∈ transitionInnerRetainedSet P h
  · rw [transitionInnerJoint, if_pos hy, hEval]
    cases hL : finSumFinEquiv.symm l with
    | inl j => simp only [transitionInnerRawJoint, hL, Sum.elim_inl,
        transitionInnerD, transitionInnerConditional, if_pos hy]
    | inr j => simp only [transitionInnerRawJoint, hL, Sum.elim_inr,
        transitionInnerV, transitionInnerConditional, if_pos hy, integral_const_mul]
  · rw [transitionInnerJoint, if_neg hy]
    cases hL : finSumFinEquiv.symm l with
    | inl j => simp only [transitionInnerRawJoint, hL, Sum.elim_inl,
        transitionInnerD, transitionInnerConditional, if_neg hy]
    | inr j => simp only [transitionInnerRawJoint, hL, Sum.elim_inr,
        transitionInnerV, transitionInnerConditional, if_neg hy]

/-- The joint conditional vector has the original envelope and cubic budget. -/
theorem transitionInnerJoint_moments {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hz : 0 ≤ z) (hzv : z * v ≤ 1) (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) :
    (∀ᵐ y ∂P, ‖transitionInnerJoint P h z y‖ ≤ v) ∧
    (∫ y, ‖transitionInnerJoint P h z y‖ ^ 3 ∂P) ≤ ∫ y, ‖y‖ ^ 3 ∂P := by
  let Q := goodConditionalLaw P h
  let A := transitionInnerRawJoint (d := d) z
  let J := transitionInnerJoint P h z
  let f := fun y : Vector d => ‖y‖ ^ 3
  have hv : 0 ≤ v := hh.trans hhv
  have hRawNorm (y : Vector d) (hy : ‖y‖ ≤ v) : ‖A y‖ ≤ ‖y‖ :=
    norm_transitionInnerRawJoint_le hz y ((mul_le_mul_of_nonneg_left hy hz).trans hzv)
  have hGood : ∀ᵐ y ∂Q, ‖y‖ ≤ v := (goodConditionalLaw_ae_norm_le P hh).mono
    fun _ hy => hy.trans hhv
  have hGi : Integrable A Q := (integrable_const v).mono'
    (measurable_transitionInnerRawJoint z).aestronglyMeasurable
    (hGood.mono fun y hy => (hRawNorm y hy).trans hy)
  have hGM : ‖∫ y, A y ∂Q‖ ≤ v := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_ae hGi.norm (integrable_const v)
      (hGood.mono fun y hy => (hRawNorm y hy).trans hy)
  have hJ : ∀ᵐ y ∂P, ‖J y‖ ≤ v := by
    filter_upwards [hBound] with y hy
    by_cases hs : y ∈ transitionInnerRetainedSet P h
    · simpa only [J, transitionInnerJoint, if_pos hs] using hGM
    · simpa only [J, transitionInnerJoint, if_neg hs] using (hRawNorm y hy).trans hy
  refine ⟨hJ, ?_⟩
  have hF {μ : Measure (Vector d)} [IsProbabilityMeasure μ]
      (hb : ∀ᵐ y ∂μ, ‖y‖ ≤ v) : Integrable f μ := by
    refine (integrable_const (v ^ 3)).mono' (measurable_norm.pow_const 3).aestronglyMeasurable ?_
    exact hb.mono fun y hy => by
      rw [Real.norm_of_nonneg (show 0 ≤ f y from pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 3
  have hA₃ : Integrable (fun y => ‖A y‖ ^ 3) Q := by
    refine (hF hGood).mono' ((measurable_transitionInnerRawJoint z).norm.pow_const 3).aestronglyMeasurable
      (hGood.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hRawNorm y hy) 3
  have hRet : ‖∫ y, A y ∂Q‖ ^ 3 ≤ ∫ y, f y ∂Q :=
    (joint_norm_cube_mean hGi hA₃).trans
      (integral_mono_ae hA₃ (hF hGood)
        (hGood.mono fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hRawNorm y hy) 3))
  have hJi : Integrable (fun y => ‖J y‖ ^ 3) P := by
    refine (integrable_const (v ^ 3)).mono'
      ((measurable_transitionInnerJoint P h z).norm.pow_const 3).aestronglyMeasurable ?_
    exact hJ.mono fun y hy => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 3
  have hCF : Integrable (transitionInnerConditional P h f) P := by
    exact Integrable.piecewise (measurableSet_transitionInnerRetainedSet P h)
      (integrable_const _).integrableOn (hF hBound).integrableOn
  calc
    _ ≤ ∫ y, transitionInnerConditional P h f y ∂P := by
      apply integral_mono_ae hJi hCF
      filter_upwards [hBound] with y hy
      by_cases hs : y ∈ transitionInnerRetainedSet P h
      · simpa only [J, transitionInnerJoint, transitionInnerConditional, if_pos hs] using hRet
      · simpa only [J, transitionInnerJoint, transitionInnerConditional, if_neg hs] using
          pow_le_pow_left₀ (norm_nonneg _) (hRawNorm y hy) 3
    _ = _ := integral_transitionInnerConditional P h (hF hBound)

/-- Centering the augmented row doubles its envelope and multiplies the
aggregate cubic budget by at most eight. -/
theorem transitionInnerJoint_centered_moments {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hz : 0 ≤ z) (hzv : z * v ≤ 1) (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) :
    let J := transitionInnerJoint P h z
    let m := ∫ y, J y ∂P
    (∀ᵐ y ∂P, ‖J y - m‖ ≤ 2 * v) ∧
    (∫ y, ‖J y - m‖ ^ 3 ∂P) ≤ 8 * ∫ y, ‖y‖ ^ 3 ∂P := by
  let J := transitionInnerJoint P h z
  let m := ∫ y, J y ∂P
  have hMom := transitionInnerJoint_moments P hh hhv hz hzv hBound
  have hJ : ∀ᵐ y ∂P, ‖J y‖ ≤ v := hMom.1
  have hJM := measurable_transitionInnerJoint P h z
  have hJi : Integrable J P := (integrable_const v).mono' hJM.aestronglyMeasurable hJ
  have hm : ‖m‖ ≤ v := by
    exact (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono_ae hJi.norm (integrable_const v) hJ)
  have hB : ∀ᵐ y ∂P, ‖J y - m‖ ≤ 2 * v := hJ.mono fun y hy =>
    (norm_sub_le _ _).trans (by linarith only [hm, hy])
  refine ⟨hB, ?_⟩
  have hJ₃ : Integrable (fun y => ‖J y‖ ^ 3) P := by
    apply (integrable_const (v ^ 3)).mono' (hJM.norm.pow_const 3).aestronglyMeasurable
    exact hJ.mono fun y hy => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 3
  have hm₃ := joint_norm_cube_mean hJi hJ₃
  have hCI : Integrable (fun y => ‖J y - m‖ ^ 3) P := by
    apply (integrable_const ((2 * v) ^ 3)).mono'
      ((hJM.sub_const m).norm.pow_const 3).aestronglyMeasurable
    exact hB.mono fun y hy => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 3
  have hDom (y : Vector d) : ‖J y - m‖ ^ 3 ≤ 4 * (‖J y‖ ^ 3 + ‖m‖ ^ 3) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (J y) m) 3).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg (‖J y‖ - ‖m‖)) (norm_nonneg (J y)),
      mul_nonneg (sq_nonneg (‖J y‖ - ‖m‖)) (norm_nonneg m)]
  calc
    _ ≤ ∫ y, 4 * (‖J y‖ ^ 3 + ‖m‖ ^ 3) ∂P :=
      integral_mono hCI ((hJ₃.add (integrable_const _)).const_mul 4) hDom
    _ = 4 * ((∫ y, ‖J y‖ ^ 3 ∂P) + ‖m‖ ^ 3) := by
      rw [integral_const_mul, integral_add hJ₃ (integrable_const _)]
      simp
    _ ≤ _ := by linarith only [hm₃, hMom.2]


/-- The centered joint increments on the original clipped sample space. -/
def transitionInnerCenteredJointRows {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Y : Fin n → Ω → Vector d) (h z : ℝ)
    (i : Fin n) (ω : Ω) : Vector (d + d) :=
  transitionInnerJoint (μ.map (Y i)) h z (Y i ω) -
    ∫ y, transitionInnerJoint (μ.map (Y i)) h z y ∂μ.map (Y i)

/-- The actual independent centered increments meet the row boundedness and
aggregate third envelope moment used by multiplicative replacement. -/
theorem transitionInnerCenteredJointRows_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v z β : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z * v ≤ 1)
    (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hThird : (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β) :
    BoundedIndependentHypotheses μ (transitionInnerCenteredJointRows μ Y h z) (2 * v) ∧
    (∑ i, ∫ y, ‖transitionInnerCenteredJointRows μ Y h z i y‖ ^ 3 ∂μ) ≤ 8 * β := by
  let P := fun i => μ.map (Y i)
  let J := fun i => transitionInnerJoint (P i) h z
  let F := fun i y => J i y - ∫ t, J i t ∂P i
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (hBound i)
  have hMom (i : Fin n) := transitionInnerJoint_centered_moments (P i) hh hhv hz hzv (hPB i)
  have hJM (i : Fin n) : Measurable (J i) := measurable_transitionInnerJoint (P i) h z
  have hFM (i : Fin n) : Measurable (F i) := (hJM i).sub_const _
  have hB (i : Fin n) : ∀ᵐ ω ∂μ, ‖F i (Y i ω)‖ ≤ 2 * v :=
    (ae_map_iff (hY i).aemeasurable
      (measurableSet_le (hFM i).norm measurable_const)).1 (hMom i).1
  have hCenter (i : Fin n) (j : Fin (d + d)) : (∫ y, F i (Y i y) j ∂μ) = 0 := by
    have hBoundJ := (transitionInnerJoint_moments (P i) hh hhv hz hzv (hPB i)).1
    have hJi : Integrable (J i) (P i) := (integrable_const v).mono'
      (hJM i).aestronglyMeasurable hBoundJ
    let L : Vector (d + d) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hEval := L.integral_comp_comm hJi
    change (∫ y, J i y j ∂P i) = (∫ y, J i y ∂P i) j at hEval
    have hMap : (∫ y, F i y j ∂P i) = ∫ y, F i (Y i y) j ∂μ :=
      integral_map (hY i).aemeasurable
        ((measurable_pi_apply j).comp (hFM i)).aestronglyMeasurable
    rw [← hMap]
    change (∫ y, J i y j - (∫ t, J i t ∂P i) j ∂P i) = 0
    have hiJ : Integrable (fun y => J i y j) (P i) := L.integrable_comp hJi
    rw [integral_sub hiJ (integrable_const _), hEval]
    simp
  refine ⟨⟨fun i => (hFM i).comp (hY i), hInd.comp F hFM, hCenter, hB,
    mul_nonneg (by norm_num) (hh.trans hhv)⟩, ?_⟩
  calc
    _ ≤ ∑ i, 8 * (∫ y, ‖Y i y‖ ^ 3 ∂μ) := by
      apply Finset.sum_le_sum
      intro i _
      have hCub := (hMom i).2
      rw [integral_map (hY i).aemeasurable ((hFM i).norm.pow_const 3).aestronglyMeasurable,
        integral_map (hY i).aemeasurable (measurable_norm.pow_const 3).aestronglyMeasurable]
        at hCub
      exact hCub
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hThird (by norm_num)


/-- The conditional joint averaging preserves the means of the original
coordinate and its square. -/
theorem integral_transitionInnerJoint_apply {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hz : 0 ≤ z) (hzv : z * v ≤ 1) (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j : Fin d) :
    (∫ y, transitionInnerJoint P h z y ∂P) (Fin.castAdd d j) = (∫ y, y j ∂P) ∧
    (∫ y, transitionInnerJoint P h z y ∂P) (Fin.natAdd d j) = z * (∫ y, y j ^ 2 ∂P) := by
  let J := transitionInnerJoint P h z
  have hB := (transitionInnerJoint_moments P hh hhv hz hzv hBound).1
  have hi : Integrable J P := (integrable_const v).mono'
    (measurable_transitionInnerJoint P h z).aestronglyMeasurable hB
  have hCoord (l : Fin (d + d)) : (∫ y, J y ∂P) l = ∫ y, J y l ∂P :=
    (ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) l) hi).symm
  constructor
  · rw [hCoord]
    simp only [J, transitionInnerJoint_apply P hh hhv hz hzv, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl]
    apply integral_transitionInnerConditional P h
    apply (integrable_const v).mono' (measurable_pi_apply j).aestronglyMeasurable
    exact hBound.mono fun y hy => (norm_le_pi_norm y j).trans hy
  · rw [hCoord]
    simp only [J, transitionInnerJoint_apply P hh hhv hz hzv, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr, integral_const_mul]
    rw [(transitionInnerV_moments P hBound j).1]

/-- The two coordinates of the actual sum of centered increments are the
centered translation and scaled denominator shift. -/
theorem transitionInnerCenteredJointRows_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z * v ≤ 1)
    (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hSecond : ∀ j, (∑ i, ∫ y, Y i y j ^ 2 ∂μ) = 1) (ω : Ω) (j : Fin d) :
    let P := fun i => μ.map (Y i)
    let W := sumVector (transitionInnerCenteredJointRows μ Y h z) ω
    W (Fin.castAdd d j) = (∑ i, transitionInnerD (P i) h (Y i ω) j) -
        ∑ i, ∫ y, Y i y j ∂μ ∧
    W (Fin.natAdd d j) = z * ((∑ i, transitionInnerV (P i) h (Y i ω) j) - 1) := by
  let P := fun i => μ.map (Y i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (hBound i)
  have hCoord (i : Fin n) := integral_transitionInnerJoint_apply (P i) hh hhv hz hzv (hPB i) j
  constructor
  · simp only [sumVector, Finset.sum_apply, transitionInnerCenteredJointRows, Pi.sub_apply,
      transitionInnerJoint_apply _ hh hhv hz hzv, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl,
      Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (hCoord i).1.trans
      (integral_map (hY i).aemeasurable (measurable_pi_apply j).aestronglyMeasurable)
  · calc
      _ = ∑ i, z * (transitionInnerV (P i) h (Y i ω) j - ∫ y, Y i y j ^ 2 ∂μ) := by
        simp only [sumVector, Finset.sum_apply, transitionInnerCenteredJointRows, Pi.sub_apply,
          transitionInnerJoint_apply _ hh hhv hz hzv, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
        apply Finset.sum_congr rfl
        intro i _
        have hMap : (∫ y, y j ^ 2 ∂P i) = ∫ y, Y i y j ^ 2 ∂μ :=
          integral_map (hY i).aemeasurable ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable
        rw [(hCoord i).2, hMap, mul_sub]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hSecond j]

end

end ModerateDeviations
