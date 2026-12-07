import ModerateDeviations.TransitionInnerClippingJointCovariance

/-! Aggregate covariance decomposition for the inner clipping argument. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

private theorem covariance_sum_of_independent_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {v : ℝ} (hv : 0 ≤ v) (hB : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v) (j k : Fin d) :
    covariance μ (sumVector Y) j k = ∑ i, covariance μ (Y i) j k := by
  let m := fun i => ∫ y, Y i y ∂μ
  let C := fun i y => Y i y - m i
  have hI (i : Fin n) : Integrable (Y i) μ :=
    (integrable_const v).mono' (hY i).aestronglyMeasurable (hB i)
  have hm (i : Fin n) : ‖m i‖ ≤ v := (norm_integral_le_integral_norm _).trans (by
    simpa using integral_mono_ae (hI i).norm (integrable_const v) (hB i))
  have hCoord (i : Fin n) (l : Fin d) :
      (∫ y, Y i y l ∂μ) = m i l :=
    ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l) (hI i)
  have hCi (i : Fin n) (l : Fin d) : (∫ y, C i y l ∂μ) = 0 := by
    have hi : Integrable (fun y => Y i y l) μ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).integrable_comp (hI i)
    change (∫ y, Y i y l - m i l ∂μ) = 0
    rw [integral_sub hi (integrable_const _), hCoord]
    simp
  have hC : BoundedIndependentHypotheses μ C (2 * v) := by
    refine ⟨fun i => (hY i).sub_const _, ?_, hCi, ?_, by positivity⟩
    · exact hInd.comp (fun i (y : Vector d) => y - m i) (fun _ => measurable_id.sub_const _)
    · intro i
      filter_upwards [hB i] with y hy
      exact (norm_sub_le _ _).trans (by linarith only [hm i, hy])
  have hVar (F : Ω → Vector d) (hF : Measurable F) (b : ℝ) (hb : 0 ≤ b)
      (hbF : ∀ᵐ x ∂μ, ‖F x‖ ≤ b) (a : Vector d) :
      covariance μ (fun y => F y - a) = covariance μ F := by
    have hFm (l : Fin d) := (measurable_pi_apply l).comp hF
    apply covariance_sub_const
    · intro l
      exact (integrable_const b).mono' (hFm l).aestronglyMeasurable (hbF.mono fun y hy =>
        (norm_le_pi_norm (F y) l).trans hy)
    · intro l a
      apply (integrable_const (b ^ 2)).mono' ((hFm l).mul (hFm a)).aestronglyMeasurable
      exact hbF.mono fun y hy => by
        rw [norm_mul, pow_two]
        exact mul_le_mul ((norm_le_pi_norm (F y) l).trans hy)
          ((norm_le_pi_norm (F y) a).trans hy) (norm_nonneg _) hb
  have hSumB : ∀ᵐ y ∂μ, ‖sumVector Y y‖ ≤ (n : ℝ) * v := by
    filter_upwards [ae_all_iff.mpr hB] with y hy
    exact (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hy i)
  have hSumM : Measurable (sumVector Y) := by
    unfold sumVector
    exact Finset.measurable_sum _ fun i _ => hY i
  have he : sumVector C = fun y => sumVector Y y - ∑ i, m i := by
    funext y
    simp only [C, sumVector, Finset.sum_sub_distrib]
  rw [← hVar _ hSumM _ (by positivity) hSumB (∑ i, m i), ← he, hC.covariance_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hVar _ (hY i) _ hv (hB i) (m i)]
  change (∫ y, C i y j * C i y k ∂μ) = covariance μ (C i) j k
  simp [covariance, hCi]

/-- The baseline matrix is the sum of the expectations of the observed
conditional covariance matrices. -/
def transitionInnerBaselineCovariance
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (μ : Measure Ω)
    (Y : Fin n → Ω → Vector d) (h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∑ i, ∫ y, transitionInnerQ (μ.map (Y i)) h (Y i y) j k ∂μ

/-- The actual vector of conditional numerator shifts on the original space. -/
def transitionInnerShiftRows {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Y : Fin n → Ω → Vector d) (h : ℝ) (i : Fin n) (y : Ω) : Vector d :=
  transitionInnerD (μ.map (Y i)) h (Y i y)

/-- Total covariance for the actual independent clipped array. -/
theorem transitionInnerBaselineCovariance_add_shift_covariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v) (j k : Fin d) :
    transitionInnerBaselineCovariance μ Y h j k +
      covariance μ (sumVector (transitionInnerShiftRows μ Y h)) j k =
      covariance μ (sumVector Y) j k := by
  let P := fun i => μ.map (Y i)
  let D := transitionInnerShiftRows μ Y h
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (hBound i)
  have hDm (i : Fin n) : Measurable (D i) :=
    (measurable_transitionInnerD (P i) h).comp (hY i)
  have hDi : iIndepFun D μ :=
    hInd.comp (fun i => transitionInnerD (P i) h) (fun i => measurable_transitionInnerD _ _)
  have hDB (i : Fin n) : ∀ᵐ y ∂μ, ‖D i y‖ ≤ v :=
    ae_of_ae_map (hY i).aemeasurable (transitionInnerD_ae_norm_le (P i) hh hhv (hPB i))
  rw [covariance_sum_of_independent_bounded D hDm hDi (hh.trans hhv) hDB,
    covariance_sum_of_independent_bounded Y hY hInd (hh.trans hhv) hBound]
  change (∑ i, ∫ y, transitionInnerQ (P i) h (Y i y) j k ∂μ) +
    (∑ i, covariance μ (D i) j k) = ∑ i, covariance μ (Y i) j k
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hCovD := covariance_map_of_measurable μ (Y i) (hY i)
    (transitionInnerD (P i) h) (measurable_transitionInnerD (P i) h)
  have hCovY := covariance_map_of_measurable μ (Y i) (hY i) id measurable_id
  have hCQ : (∫ y, transitionInnerQ (P i) h y j k ∂P i) =
      ∫ y, transitionInnerQ (P i) h (Y i y) j k ∂μ :=
    integral_map (hY i).aemeasurable
      (measurable_transitionInnerQ_apply (P i) h j k).aestronglyMeasurable
  rw [← hCQ, ← show covariance (P i) (transitionInnerD (P i) h) j k =
    covariance μ (D i) j k from congrArg (fun A => A j k) hCovD,
    ← show covariance (P i) id j k = covariance μ (Y i) j k from congrArg (fun A => A j k) hCovY]
  exact transitionInner_covariance_decomposition (P i) hh hhv (hPB i) j k


/-- The entrywise covariance budget for the sum of the actual conditional
translation increments. -/
theorem transitionInnerShift_covariance_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v β M : ℝ} (hh : 0 < h) (hhv : h ≤ v) (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hThird : (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β)
    (hMean : ∀ j, (∑ i, (∫ y, Y i y j ∂μ) ^ 2) ≤ M) (j k : Fin d) :
    |covariance μ (sumVector (transitionInnerShiftRows μ Y h)) j k| ≤
      8 * M + 20 * β / h := by
  let P := fun i => μ.map (Y i)
  let D := transitionInnerShiftRows μ Y h
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (hBound i)
  have hDm (i : Fin n) : Measurable (D i) :=
    (measurable_transitionInnerD (P i) h).comp (hY i)
  have hDi : iIndepFun D μ :=
    hInd.comp (fun i => transitionInnerD (P i) h) (fun i => measurable_transitionInnerD _ _)
  have hDB (i : Fin n) : ∀ᵐ y ∂μ, ‖D i y‖ ≤ v :=
    ae_of_ae_map (hY i).aemeasurable (transitionInnerD_ae_norm_le (P i) hh.le hhv (hPB i))
  rw [covariance_sum_of_independent_bounded D hDm hDi (hh.le.trans hhv) hDB]
  let A := fun i => transitionInnerD (P i) h
  let b := fun i l => (∫ y, Y i y l ∂μ) ^ 2
  let t := fun i => ∫ y, ‖Y i y‖ ^ 3 ∂μ
  have hB (i : Fin n) (l : Fin d) : (∫ y, A i y l ^ 2 ∂P i) ≤ 4 * b i l + 10 * t i / h := by
    have hM : (∫ y, y l ∂P i) = ∫ y, Y i y l ∂μ :=
      integral_map (hY i).aemeasurable (measurable_pi_apply l).aestronglyMeasurable
    have hT : (∫ y, ‖y‖ ^ 3 ∂P i) = t i :=
      integral_map (hY i).aemeasurable (measurable_norm.pow_const 3).aestronglyMeasurable
    rw [← hT]
    change _ ≤ 4 * (∫ y, Y i y l ∂μ) ^ 2 + _
    rw [← hM]
    exact transitionInnerD_integral_sq_le (P i) hh (hPB i) l
  have hRow (i : Fin n) : |covariance μ (D i) j k| ≤
      4 * b i j + 4 * b i k + 20 * t i / h := by
    have hMu := covariance_map_of_measurable μ (Y i) (hY i)
      (A i) (measurable_transitionInnerD (P i) h)
    rw [← show covariance (P i) (A i) j k = covariance μ (D i) j k from
      congrArg (fun Q => Q j k) hMu]
    have hM (l : Fin d) : Measurable (fun y => A i y l) :=
      (measurable_pi_apply l).comp (measurable_transitionInnerD _ _)
    have hi (l : Fin d) : Integrable (fun y => A i y l ^ 2) (P i) := by
      apply (integrable_const (v ^ 2)).mono' ((hM l).pow_const 2).aestronglyMeasurable
      exact (transitionInnerD_ae_norm_le (P i) hh.le hhv (hPB i)).mono fun y hy => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (A i y) l).trans hy) 2
    have hC := transitionInner_covariance_abs_le_second_moments (P i) (hM j) (hM k) (hi j) (hi k)
    change |covariance (P i) (A i) j k| ≤ _ at hC
    have hBj := hB i j
    have hBk := hB i k
    rw [mul_div_assoc] at hBj hBk ⊢
    exact hC.trans (by linarith only [hBj, hBk])
  calc
    _ ≤ ∑ i, |covariance μ (D i) j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (4 * b i j + 4 * b i k + 20 * t i / h) := Finset.sum_le_sum fun i _ => hRow i
    _ = 4 * (∑ i, b i j) + 4 * (∑ i, b i k) + 20 * (∑ i, t i) / h := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      have hJ := mul_le_mul_of_nonneg_left (hMean j) (by norm_num : (0 : ℝ) ≤ 4)
      have hK := mul_le_mul_of_nonneg_left (hMean k) (by norm_num : (0 : ℝ) ≤ 4)
      have hT := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hThird (by norm_num : (0 : ℝ) ≤ 20)) hh.le
      change 4 * (∑ i, b i j) + 4 * (∑ i, b i k) + 20 * (∑ i, t i) / h ≤ _
      change 4 * (∑ i, b i j) ≤ 4 * M at hJ
      change 4 * (∑ i, b i k) ≤ 4 * M at hK
      change 20 * (∑ i, t i) / h ≤ 20 * β / h at hT
      linarith only [hJ, hK, hT]

/-- Moving from the raw second moment to the covariance of the ordinary sum
costs the sum of the products of the original row means. -/
theorem transitionInner_raw_covariance_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {v M : ℝ} (hv : 0 ≤ v) (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hMean : ∀ j, (∑ i, (∫ y, Y i y j ∂μ) ^ 2) ≤ M) (j k : Fin d) :
    |covariance μ (sumVector Y) j k - (∑ i, ∫ y, Y i y j * Y i y k ∂μ)| ≤ M := by
  let m := fun i l => ∫ y, Y i y l ∂μ
  have hEq : covariance μ (sumVector Y) j k - (∑ i, ∫ y, Y i y j * Y i y k ∂μ) =
      -(∑ i, m i j * m i k) := by
    rw [covariance_sum_of_independent_bounded Y hY hInd hv hBound]
    simp only [covariance, Finset.sum_sub_distrib, m]
    ring
  rw [hEq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (m i j ^ 2 + m i k ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      nlinarith only [sq_nonneg (|m i j| - |m i k|), sq_abs (m i j), sq_abs (m i k)]
    _ = ((∑ i, m i j ^ 2) + ∑ i, m i k ^ 2) / 2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [show (∑ i, m i j ^ 2) ≤ M from hMean j,
        show (∑ i, m i k ^ 2) ≤ M from hMean k]

/-- The baseline conditional covariance is close to the actual raw aggregate
second moment with no dimension factor. -/
theorem transitionInnerBaselineCovariance_raw_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v β M : ℝ} (hh : 0 < h) (hhv : h ≤ v) (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hThird : (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β)
    (hMean : ∀ j, (∑ i, (∫ y, Y i y j ∂μ) ^ 2) ≤ M) (j k : Fin d) :
    |transitionInnerBaselineCovariance μ Y h j k - (∑ i, ∫ y, Y i y j * Y i y k ∂μ)| ≤
      9 * M + 20 * β / h := by
  have hId := transitionInnerBaselineCovariance_add_shift_covariance Y hY hInd hh.le hhv hBound j k
  have hW := transitionInner_raw_covariance_abs_sub_le Y hY hInd (hh.le.trans hhv) hBound hMean j k
  have hD := transitionInnerShift_covariance_abs_le Y hY hInd hh hhv hBound hThird hMean j k
  let R := ∑ i, ∫ y, Y i y j * Y i y k ∂μ
  let W := covariance μ (sumVector Y) j k
  let D := covariance μ (sumVector (transitionInnerShiftRows μ Y h)) j k
  change transitionInnerBaselineCovariance μ Y h j k + D = W at hId
  rw [show transitionInnerBaselineCovariance μ Y h j k - R = (W - R) + (-D) by linarith only [hId]]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [hW, hD])


end

end ModerateDeviations
