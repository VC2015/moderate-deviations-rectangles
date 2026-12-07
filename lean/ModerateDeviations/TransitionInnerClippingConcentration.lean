import ModerateDeviations.TransitionInnerClipping
import ModerateDeviations.TransitionInnerClippingLaw
import RectangleCLTArxivV1.BernsteinMixedTail

/-! Bernstein concentration for the actual inner clipping row quantities. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators NNReal

noncomputable section

private theorem transitionInner_centered_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hInd : iIndepFun Z μ) {b s u : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hu : 0 < u)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, |Z i ω| ≤ b)
    (hVar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ s) :
    μ.real {ω | 2 * Real.sqrt u * Real.sqrt s + 4 * b * u <
      |(∑ i, Z i ω) - ∑ i, ∫ y, Z i y ∂μ|} ≤ 2 * Real.exp (-u) := by
  let m : Fin n → ℝ := fun i => ∫ ω, Z i ω ∂μ
  let Y : Fin n → Ω → ℝ := fun i ω => Z i ω - m i
  have hYi (i : Fin n) := integrable_and_sq_of_ae_bound (Z i) (hZ i) b hb (hBound i)
  have hMean (i : Fin n) : |m i| ≤ b := by
    apply abs_integral_le_integral_abs.trans
    simpa using integral_mono_ae (hYi i).1.abs (integrable_const b) (hBound i)
  have hZm (i : Fin n) : Measurable (Y i) := (hZ i).sub_const _
  have hYMean (i : Fin n) : (∫ ω, Y i ω ∂μ) = 0 := by
    change (∫ ω, Z i ω - m i ∂μ) = 0
    rw [integral_sub (hYi i).1 (integrable_const (m i))]
    simp [m]
  have hYBound (i : Fin n) : ∀ᵐ ω ∂μ, |Y i ω| ≤ 2 * b := by
    filter_upwards [hBound i] with ω hω
    have hTriangle := abs_add_le (Z i ω) (-(m i))
    rw [← sub_eq_add_neg, abs_neg] at hTriangle
    exact hTriangle.trans (by linarith only [hω, hMean i])
  have hV (i : Fin n) : (∫ ω, Y i ω ^ 2 ∂μ) ≤ ∫ ω, Z i ω ^ 2 ∂μ := by
    rw [← variance_eq_integral (hZ i).aemeasurable,
      variance_def' ((memLp_two_iff_integrable_sq (hZ i).aestronglyMeasurable).mpr (hYi i).2)]
    exact sub_le_self _ (sq_nonneg _)
  have hIndY : iIndepFun Y μ :=
    hInd.comp (fun i y => y - m i) (fun _ => measurable_id.sub_const _)
  let σ : ℝ≥0 := ⟨Real.sqrt s, Real.sqrt_nonneg _⟩
  have hS : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ (σ : ℝ) ^ 2 := by
    rw [show (σ : ℝ) ^ 2 = s from Real.sq_sqrt hs]
    exact (Finset.sum_le_sum fun i _ => hV i).trans hVar
  have hBern := bounded_sum_abs_tail_of_bound Y hZm hIndY hYMean (2 * b)
    (mul_nonneg (by norm_num) hb) σ hYBound hS hu
  simp only [Y, Finset.sum_sub_distrib] at hBern
  convert hBern using 2
  ext ω
  simp only [Set.mem_setOf_eq]
  have hRadius : 2 * Real.sqrt u * Real.sqrt s + 4 * b * u =
      Real.sqrt u * (2 * (σ : ℝ)) + u * (2 * (2 * b)) := by
    change _ = Real.sqrt u * (2 * Real.sqrt s) + u * (2 * (2 * b))
    ring
  rw [hRadius]


/-- The three Bernstein estimates apply to the same measurable functions of
the original independent clipped rows. The mean of V can be replaced by one
when the original aggregate second moments are standardized. -/
theorem transitionInner_coordinate_tails
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    (hInd : iIndepFun Y μ) {h v β M u : ℝ} (hh : 0 < h) (hhv : h ≤ v)
    (hβ : 0 ≤ β) (hM : 0 ≤ M) (hu : 0 < u)
    (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hThird : (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β)
    (hMean : ∀ j, (∑ i, (∫ y, Y i y j ∂μ) ^ 2) ≤ M)
    (hSecond : ∀ j, (∑ i, ∫ y, Y i y j ^ 2 ∂μ) = 1) (j k : Fin d) :
    let P := fun i => μ.map (Y i)
    let D := fun i ω => transitionInnerD (P i) h (Y i ω) j
    let V := fun i ω => transitionInnerV (P i) h (Y i ω) j
    let Q := fun i ω => transitionInnerQ (P i) h (Y i ω) j k
    μ.real {ω | 2 * Real.sqrt u * Real.sqrt (4 * M + 10 * β / h) + 4 * v * u <
      |(∑ i, D i ω) - ∑ i, ∫ y, Y i y j ∂μ|} ≤ 2 * Real.exp (-u) ∧
    μ.real {ω | 2 * Real.sqrt u * Real.sqrt (v * β) + 4 * v ^ 2 * u <
      |(∑ i, V i ω) - 1|} ≤ 2 * Real.exp (-u) ∧
    μ.real {ω | 2 * Real.sqrt u * Real.sqrt (4 * h * β) + 4 * (2 * h ^ 2) * u <
      |(∑ i, Q i ω) - ∑ i, ∫ y, Q i y ∂μ|} ≤ 2 * Real.exp (-u) := by
  let P := fun i => μ.map (Y i)
  let D := fun i ω => transitionInnerD (P i) h (Y i ω) j
  let V := fun i ω => transitionInnerV (P i) h (Y i ω) j
  let Q := fun i ω => transitionInnerQ (P i) h (Y i ω) j k
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hv : 0 ≤ v := hh.le.trans hhv
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (hBound i)
  have hMap (i : Fin n) (f : Vector d → ℝ) (hf : Measurable f) :
      (∫ y, f y ∂P i) = ∫ y, f (Y i y) ∂μ :=
    integral_map (hY i).aemeasurable hf.aestronglyMeasurable
  have hDmeas (i : Fin n) : Measurable (fun y => transitionInnerD (P i) h y j) :=
    (measurable_pi_apply j).comp (measurable_transitionInnerD (P i) h)
  have hVmeas (i : Fin n) : Measurable (fun y => transitionInnerV (P i) h y j) :=
    (measurable_pi_apply j).comp (measurable_transitionInnerV (P i) h)
  have hQmeas (i : Fin n) : Measurable (fun y => transitionInnerQ (P i) h y j k) :=
    measurable_transitionInnerQ_apply (P i) h j k
  have hDb (i : Fin n) : ∀ᵐ ω ∂μ, |D i ω| ≤ v := by
    refine (ae_map_iff (hY i).aemeasurable
      (measurableSet_le (hDmeas i).abs measurable_const)).1 ?_
    exact (transitionInnerD_ae_norm_le (P i) hh.le hhv (hPB i)).mono fun y hy =>
      (norm_le_pi_norm (transitionInnerD (P i) h y) j).trans hy
  have hVb (i : Fin n) : ∀ᵐ ω ∂μ, |V i ω| ≤ v ^ 2 :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le (hVmeas i).abs measurable_const)).1
      (transitionInnerV_ae_abs_le (P i) hh.le hhv (hPB i) j)
  have hDi (i : Fin n) : (∫ y, D i y ∂μ) = ∫ y, Y i y j ∂μ := by
    rw [← hMap i _ (hDmeas i), ← hMap i _ (measurable_pi_apply j)]
    apply integral_transitionInnerConditional (P i) h
    exact (integrable_and_sq_of_ae_bound _ (measurable_pi_apply j) v hv
      ((hPB i).mono fun y hy => (norm_le_pi_norm y j).trans hy)).1
  have hVi (i : Fin n) : (∫ y, V i y ∂μ) = ∫ y, Y i y j ^ 2 ∂μ := by
    rw [← hMap i _ (hVmeas i), ← hMap i _ ((measurable_pi_apply j).pow_const 2)]
    exact (transitionInnerV_moments (P i) (hPB i) j).1
  have hDs (i : Fin n) : (∫ y, D i y ^ 2 ∂μ) ≤
      4 * (∫ y, Y i y j ∂μ) ^ 2 + 10 * (∫ y, ‖Y i y‖ ^ 3 ∂μ) / h := by
    rw [← hMap i _ ((hDmeas i).pow_const 2), ← hMap i _ (measurable_pi_apply j),
      ← hMap i _ (measurable_norm.pow_const 3)]
    exact transitionInnerD_integral_sq_le (P i) hh (hPB i) j
  have hVs (i : Fin n) : (∫ y, V i y ^ 2 ∂μ) ≤ v * ∫ y, ‖Y i y‖ ^ 3 ∂μ := by
    rw [← hMap i _ ((hVmeas i).pow_const 2), ← hMap i _ (measurable_norm.pow_const 3)]
    exact (transitionInnerV_moments (P i) (hPB i) j).2
  have hQs (i : Fin n) : (∫ y, Q i y ^ 2 ∂μ) ≤ 4 * h * ∫ y, ‖Y i y‖ ^ 3 ∂μ := by
    rw [← hMap i _ ((hQmeas i).pow_const 2), ← hMap i _ (measurable_norm.pow_const 3)]
    exact transitionInnerQ_integral_sq_le (P i) hh.le (hPB i) j k
  have hDsum : (∑ i, ∫ y, D i y ^ 2 ∂μ) ≤ 4 * M + 10 * β / h := calc
    _ ≤ ∑ i, (4 * (∫ y, Y i y j ∂μ) ^ 2 + 10 * (∫ y, ‖Y i y‖ ^ 3 ∂μ) / h) :=
      Finset.sum_le_sum fun i _ => hDs i
    _ = 4 * (∑ i, (∫ y, Y i y j ∂μ) ^ 2) + 10 * (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) / h := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hMean j) (by norm_num))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hThird (by norm_num)) hh.le)
  have hVsum : (∑ i, ∫ y, V i y ^ 2 ∂μ) ≤ v * β := calc
    _ ≤ ∑ i, v * ∫ y, ‖Y i y‖ ^ 3 ∂μ := Finset.sum_le_sum fun i _ => hVs i
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hThird hv
  have hQsum : (∑ i, ∫ y, Q i y ^ 2 ∂μ) ≤ 4 * h * β := calc
    _ ≤ ∑ i, 4 * h * ∫ y, ‖Y i y‖ ^ 3 ∂μ := Finset.sum_le_sum fun i _ => hQs i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hThird (by positivity)
  have hDtail := transitionInner_centered_tail D
    (fun i => (hDmeas i).comp (hY i)) (hInd.comp _ hDmeas)
    hv (by positivity) hu hDb hDsum
  have hVtail := transitionInner_centered_tail V
    (fun i => (hVmeas i).comp (hY i)) (hInd.comp _ hVmeas)
    (sq_nonneg v) (by positivity) hu hVb hVsum
  have hQtail := transitionInner_centered_tail Q
    (fun i => (hQmeas i).comp (hY i)) (hInd.comp _ hQmeas)
    (by positivity) (by positivity) hu
    (fun i => ae_of_all _ fun y => transitionInnerQ_abs_le (P i) hh.le (Y i y) j k) hQsum
  simp only [hDi] at hDtail
  simp only [hVi, hSecond j] at hVtail
  exact ⟨hDtail, hVtail, hQtail⟩


/-- The conditional second moment sum retains the observed discarded squares. -/
def transitionInnerConditionalSquareSum {n d : ℕ} (P : Fin n → Measure (Vector d))
    (h : ℝ) (mask : Fin n → Bool) (bad : Fin n → Vector d) (j : Fin d) : ℝ :=
  ∑ i, if mask i then bad i j ^ 2 else ∫ y, y j ^ 2 ∂goodConditionalLaw (P i) h

/-- Conditional Bernstein bound at every positive-probability pattern and
every fixed array of discarded rows. -/
theorem transitionInner_conditional_denominator_coordinate_tail
    {n d : ℕ} (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    {h v u : ℝ} (hh : 0 ≤ h) (hu : 0 < u)
    (hBound : ∀ i, ∀ᵐ y ∂P i, ‖y‖ ≤ v)
    (hSecond : ∀ j, (∑ i, ∫ y, y j ^ 2 ∂P i) = 1)
    (mask : Fin n → Bool) (hw : transitionInnerMaskWeight P h mask ≠ 0)
    (bad : Fin n → Vector d) (j : Fin d) :
    (transitionInnerSelectedProduct P h (fun _ => false)).real
      {g | 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u <
        |(∑ i, (selectConditionalArrays mask (bad, g)) i j ^ 2) -
          transitionInnerConditionalSquareSum P h mask bad j|} ≤ 2 * Real.exp (-u) := by
  let ν := transitionInnerSelectedProduct P h (fun _ => false)
  let F : Fin n → Vector d → ℝ := fun i x => if mask i then 0 else x j ^ 2
  let Z : Fin n → (Fin n → Vector d) → ℝ := fun i g => F i (g i)
  have hFm (i : Fin n) : Measurable (F i) := by
    unfold F
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply j).pow_const 2
  have hZm (i : Fin n) : Measurable (Z i) := (hFm i).comp (measurable_pi_apply i)
  have hInd : iIndepFun Z ν :=
    (transitionInnerSelectedProduct_independent P h _).comp F hFm
  have hMap (i : Fin n) (f : Vector d → ℝ) (hf : Measurable f) (hm : mask i = false) :
      (∫ g, f (g i) ∂ν) = ∫ y, f y ∂goodConditionalLaw (P i) h := by
    have hE := transitionInnerSelectedProduct_map_eval P h (fun _ => false) i
    have hR := (transitionInner_retained_law_of_weight_ne_zero P h mask hw i hm).2
    rw [hm] at hR
    rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
    exact congrArg (fun m => ∫ y, f y ∂m) (hE.trans hR)
  have hGood (i : Fin n) (hm : mask i = false) : ∀ᵐ g ∂ν, ‖g i‖ ≤ h := by
    have hE := transitionInnerSelectedProduct_map_eval P h (fun _ => false) i
    have hR := (transitionInner_retained_law_of_weight_ne_zero P h mask hw i hm).2
    rw [hm] at hR
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((hE.trans hR).symm ▸ goodConditionalLaw_ae_norm_le (P i) hh)
  have hAbs (i : Fin n) : ∀ᵐ g ∂ν, |Z i g| ≤ h ^ 2 := by
    by_cases hm : mask i = true
    · exact ae_of_all _ fun g => by simp [Z, F, hm, sq_nonneg]
    · have hm' := Bool.eq_false_iff.mpr hm
      filter_upwards [hGood i hm'] with g hg
      simp only [Z, F, hm', Bool.false_eq_true, if_false]
      rw [abs_of_nonneg (sq_nonneg (g i j)), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm _ j).trans hg) 2
  have hM (i : Fin n) : (∫ g, Z i g ∂ν) =
      if mask i then 0 else ∫ y, y j ^ 2 ∂goodConditionalLaw (P i) h := by
    by_cases hm : mask i = true
    · simp [Z, F, hm]
    · have hm' := Bool.eq_false_iff.mpr hm
      simp only [Z, F, hm', Bool.false_eq_true, if_false]
      exact hMap i _ ((measurable_pi_apply j).pow_const 2) hm'
  have hVs (i : Fin n) : (∫ g, Z i g ^ 2 ∂ν) ≤ 2 * h ^ 2 * ∫ y, y j ^ 2 ∂P i := by
    have hN : ∀ g, 0 ≤ Z i g := fun g => by simp [Z, F]; split_ifs <;> positivity
    have hi := integrable_and_sq_of_ae_bound _ (hZm i) _ (sq_nonneg h) (hAbs i)
    have hMom := integral_mono_ae hi.2 (hi.1.const_mul (h ^ 2))
      ((hAbs i).mono fun g hg => by
        rw [abs_of_nonneg (hN g)] at hg
        exact (mul_le_mul_of_nonneg_right hg (hN g)).trans_eq' (pow_two (Z i g)))
    rw [integral_const_mul, hM i] at hMom
    have hConditional : (if mask i then 0 else ∫ y, y j ^ 2 ∂goodConditionalLaw (P i) h) ≤
        2 * ∫ y, y j ^ 2 ∂P i := by
      by_cases hm : mask i = true
      · rw [if_pos hm]
        exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
      · have hm' := Bool.eq_false_iff.mpr hm
        rw [hm', if_neg Bool.false_ne_true]
        exact transitionInner_good_second_le (P i) (hBound i)
          (transitionInner_retained_law_of_weight_ne_zero P h mask hw i hm').1 j
    calc
      _ ≤ h ^ 2 * (2 * ∫ y, y j ^ 2 ∂P i) :=
        hMom.trans (mul_le_mul_of_nonneg_left hConditional (sq_nonneg h))
      _ = _ := by ring
  have hVar : (∑ i, ∫ g, Z i g ^ 2 ∂ν) ≤ 2 * h ^ 2 := calc
    _ ≤ ∑ i, 2 * h ^ 2 * ∫ y, y j ^ 2 ∂P i := Finset.sum_le_sum fun i _ => hVs i
    _ = _ := by rw [← Finset.mul_sum, hSecond j, mul_one]
  have hTail := transitionInner_centered_tail Z hZm hInd (sq_nonneg h)
    (mul_nonneg (by norm_num) (sq_nonneg h)) hu hAbs hVar
  convert hTail using 2
  ext g
  have hDiff : (∑ i, (selectConditionalArrays mask (bad, g)) i j ^ 2) -
      transitionInnerConditionalSquareSum P h mask bad j =
      (∑ i, Z i g) - ∑ i, ∫ y, Z i y ∂ν := by
    unfold transitionInnerConditionalSquareSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hM i]
    by_cases hm : mask i = true
    · simp [Z, F, selectConditionalArrays, hm]
    · have hm' := Bool.eq_false_iff.mpr hm
      simp [Z, F, selectConditionalArrays, hm']
  simp [hDiff]

end

end ModerateDeviations
