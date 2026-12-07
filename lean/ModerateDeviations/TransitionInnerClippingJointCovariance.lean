import ModerateDeviations.TransitionInnerClippingJoint
import RectangleCLT.IndependentCovariance

/-! Covariance budgets for the two perturbation blocks in Appendix D.3. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open Classical

noncomputable section

variable {d : ℕ} (P : Measure (Vector d)) [IsProbabilityMeasure P]

private theorem inner_integrable_envelope_pow {v : ℝ} (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v)
    (k : ℕ) : Integrable (fun y => ‖y‖ ^ k) P := by
  apply (integrable_const (v ^ k)).mono' (measurable_norm.pow_const k).aestronglyMeasurable
  exact hBound.mono fun y hy => by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hy k

private theorem inner_raw_mean_product_le {v : ℝ} (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) :
    (∫ y, ‖y‖ ∂P) * (∫ y, ‖y‖ ^ 2 ∂P) ≤ ∫ y, ‖y‖ ^ 3 ∂P := by
  let m₂ := ∫ y, ‖y‖ ^ 2 ∂P
  let m₃ := ∫ y, ‖y‖ ^ 3 ∂P
  have hi₁ : Integrable (fun y => ‖y‖) P := by
    simpa only [pow_one] using inner_integrable_envelope_pow P hBound 1
  have hi₂ := inner_integrable_envelope_pow P hBound 2
  have hi₃ := inner_integrable_envelope_pow P hBound 3
  have hPt (s : ℝ) (hs : 0 ≤ s) : (3 * s) * m₂ ≤ s ^ 3 + 2 * m₃ := by
    have hI := integral_mono (hi₂.const_mul (3 * s))
      ((integrable_const (s ^ 3)).add (hi₃.const_mul 2)) fun y =>
        show 3 * s * ‖y‖ ^ 2 ≤ s ^ 3 + 2 * ‖y‖ ^ 3 by
          nlinarith only [mul_nonneg (sq_nonneg (s - ‖y‖))
            (show 0 ≤ s + 2 * ‖y‖ by positivity)]
    change (∫ y, (3 * s) * ‖y‖ ^ 2 ∂P) ≤ ∫ y, s ^ 3 + 2 * ‖y‖ ^ 3 ∂P at hI
    rw [integral_const_mul, integral_add (integrable_const _) (hi₃.const_mul 2),
      integral_const_mul] at hI
    simpa using hI
  have hI := integral_mono (hi₁.const_mul (3 * m₂))
    (hi₃.add (integrable_const (2 * m₃))) fun y =>
      show 3 * m₂ * ‖y‖ ≤ ‖y‖ ^ 3 + 2 * m₃ by
        simpa only [mul_right_comm 3 m₂] using hPt ‖y‖ (norm_nonneg _)
  change (∫ y, (3 * m₂) * ‖y‖ ∂P) ≤ ∫ y, ‖y‖ ^ 3 + 2 * m₃ ∂P at hI
  rw [integral_const_mul, integral_add hi₃ (integrable_const _)] at hI
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hI
  change (∫ y, ‖y‖ ∂P) * m₂ ≤ m₃
  nlinarith only [hI]

private theorem inner_raw_coordinate_mean_product_le {v : ℝ} (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v)
    (j k : Fin d) :
    |(∫ y, y j ∂P) * (∫ y, y k ^ 2 ∂P)| ≤ ∫ y, ‖y‖ ^ 3 ∂P := by
  have hi (j : Fin d) (k : ℕ) : Integrable (fun y => y j ^ k) P := by
    apply (inner_integrable_envelope_pow P hBound k).mono'
      ((measurable_pi_apply j).pow_const k).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y j) k
  have hj : |∫ y, y j ∂P| ≤ ∫ y, ‖y‖ ∂P := by
    apply abs_integral_le_integral_abs.trans
    have hf : Integrable (fun y => |y j|) P := by simpa only [pow_one] using (hi j 1).abs
    have hn : Integrable (fun y => ‖y‖) P := by
      simpa only [pow_one] using inner_integrable_envelope_pow P hBound 1
    exact integral_mono hf hn (fun y => norm_le_pi_norm y j)
  have hk : (∫ y, y k ^ 2 ∂P) ≤ ∫ y, ‖y‖ ^ 2 ∂P := by
    refine integral_mono (hi k 2) (inner_integrable_envelope_pow P hBound 2) fun y => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y k) 2
  have hk₀ : 0 ≤ ∫ y, y k ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  rw [abs_mul, abs_of_nonneg hk₀]
  exact (mul_le_mul hj hk hk₀ (integral_nonneg fun _ => norm_nonneg _)).trans
    (inner_raw_mean_product_le P hBound)

private theorem inner_DV_abs_integral_le {h v : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j k : Fin d) :
    |∫ y, transitionInnerD P h y j * transitionInnerV P h y k ∂P| ≤ ∫ y, ‖y‖ ^ 3 ∂P := by
  let D := fun y => transitionInnerD P h y j
  let V := fun y => transitionInnerV P h y k
  let f := fun y : Vector d => ‖y‖ ^ 3
  have hD (y : Vector d) : ‖D y‖ ≤ ‖transitionInnerD P h y‖ :=
    norm_le_pi_norm (transitionInnerD P h y) j
  have hiDV : Integrable (fun y => D y * V y) P := by
    apply (integrable_const (v * v ^ 2)).mono'
      (((measurable_pi_apply j).comp (measurable_transitionInnerD P h)).mul
      ((measurable_pi_apply k).comp (measurable_transitionInnerV P h))).aestronglyMeasurable
    filter_upwards [transitionInnerD_ae_norm_le P hh hhv hBound,
      transitionInnerV_ae_abs_le P hh hhv hBound k] with y hy hy'
    rw [norm_mul]
    exact mul_le_mul ((hD y).trans hy) hy' (norm_nonneg _) (hh.trans hhv)
  have hf := inner_integrable_envelope_pow P hBound 3
  have hCF : Integrable (transitionInnerConditional P h f) P :=
    Integrable.piecewise (measurableSet_transitionInnerRetainedSet P h)
      (integrable_const _).integrableOn hf.integrableOn
  have hBnd (y : Vector d) : |D y * V y| ≤ transitionInnerConditional P h f y := by
    by_cases hy : y ∈ transitionInnerRetainedSet P h
    · simp only [D, V, transitionInnerD, transitionInnerV, transitionInnerConditional, if_pos hy]
      exact inner_raw_coordinate_mean_product_le (goodConditionalLaw P h)
        (goodConditionalLaw_ae_norm_le P hh) j k
    · simp only [D, V, transitionInnerD, transitionInnerV, transitionInnerConditional,
        if_neg hy, abs_mul, abs_of_nonneg (sq_nonneg (y k)), f]
      calc
        _ ≤ ‖y‖ * ‖y‖ ^ 2 := mul_le_mul (norm_le_pi_norm y j) (by
          rw [← sq_abs (y k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y k) 2)
          (sq_nonneg _) (norm_nonneg _)
        _ = _ := by ring
  calc
    _ ≤ ∫ y, |D y * V y| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ y, transitionInnerConditional P h f y ∂P := integral_mono hiDV.abs hCF hBnd
    _ = _ := integral_transitionInnerConditional P h hf

theorem transitionInner_covariance_abs_le_second_moments {f g : Vector d → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf₂ : Integrable (fun y => f y ^ 2) P)
    (hg₂ : Integrable (fun y => g y ^ 2) P) :
    |(∫ y, f y * g y ∂P) - (∫ y, f y ∂P) * (∫ y, g y ∂P)| ≤
      (∫ y, f y ^ 2 ∂P) + ∫ y, g y ^ 2 ∂P := by
  have hPt (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hi : Integrable (fun y => f y * g y) P :=
    ((hf₂.add hg₂).div_const 2).mono' (hf.mul hg).aestronglyMeasurable
      (ae_of_all _ fun y => hPt (f y) (g y))
  have hFV : (∫ y, f y ∂P) ^ 2 ≤ ∫ y, f y ^ 2 ∂P := by
    have h := variance_nonneg f P
    rw [variance_def' ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf₂)] at h
    exact sub_nonneg.mp h
  have hGV : (∫ y, g y ∂P) ^ 2 ≤ ∫ y, g y ^ 2 ∂P := by
    have h := variance_nonneg g P
    rw [variance_def' ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg₂)] at h
    exact sub_nonneg.mp h
  have hA : |∫ y, f y * g y ∂P| ≤ ((∫ y, f y ^ 2 ∂P) + ∫ y, g y ^ 2 ∂P) / 2 := by
    apply abs_integral_le_integral_abs.trans
    rw [← integral_add hf₂ hg₂, ← integral_div]
    exact integral_mono hi.abs ((hf₂.add hg₂).div_const 2) (fun y => hPt (f y) (g y))
  have hB := hPt (∫ y, f y ∂P) (∫ y, g y ∂P)
  have hAbs := abs_add_le (∫ y, f y * g y ∂P) (-((∫ y, f y ∂P) * (∫ y, g y ∂P)))
  rw [← sub_eq_add_neg, abs_neg] at hAbs
  exact hAbs.trans (by linarith only [hA, hB, hFV, hGV])

/-- The off-diagonal augmented block costs a third envelope moment; the
denominator-only block has the additional factor of the outer cutoff. -/
theorem transitionInnerJoint_covariance_blocks {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hz : 0 ≤ z) (hzv : z * v ≤ 1) (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j k : Fin d) :
    |covariance P (transitionInnerJoint P h z) (Fin.castAdd d j) (Fin.natAdd d k)| ≤
      2 * z * ∫ y, ‖y‖ ^ 3 ∂P ∧
    |covariance P (transitionInnerJoint P h z) (Fin.natAdd d j) (Fin.natAdd d k)| ≤
      2 * z ^ 2 * v * ∫ y, ‖y‖ ^ 3 ∂P := by
  let D := fun i (y : Vector d) => transitionInnerD P h y i
  let V := fun i (y : Vector d) => transitionInnerV P h y i
  have hOrig : Integrable (fun y => y j) P := by
    apply (integrable_const v).mono' (measurable_pi_apply j).aestronglyMeasurable
    exact hBound.mono fun y hy => (norm_le_pi_norm y j).trans hy
  have hDmean : (∫ y, D j y ∂P) = ∫ y, y j ∂P :=
    integral_transitionInnerConditional P h hOrig
  have hVm (i : Fin d) : Measurable (V i) :=
    (measurable_pi_apply i).comp (measurable_transitionInnerV P h)
  have hV₂ (i : Fin d) : Integrable (fun y => V i y ^ 2) P := by
    apply (integrable_const ((v ^ 2) ^ 2)).mono' ((hVm i).pow_const 2).aestronglyMeasurable
    exact (transitionInnerV_ae_abs_le P hh hhv hBound i).mono fun y hy => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  constructor
  · simp only [covariance, transitionInnerJoint_apply P hh hhv hz hzv,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inl, Sum.elim_inr]
    change |(∫ y, D j y * (z * V k y) ∂P) - (∫ y, D j y ∂P) * (∫ y, z * V k y ∂P)| ≤ _
    simp_rw [show ∀ y, D j y * (z * V k y) = z * (D j y * V k y) by intro y; ring,
      integral_const_mul]
    change |z * (∫ y, D j y * V k y ∂P) - (∫ y, D j y ∂P) * (z * ∫ y, V k y ∂P)| ≤ _
    rw [show ∀ a b c : ℝ, z * a - b * (z * c) = z * (a - b * c) by intros; ring,
      abs_mul, abs_of_nonneg hz]
    have hA := inner_DV_abs_integral_le P hh hhv hBound j k
    have hB : |(∫ y, D j y ∂P) * (∫ y, V k y ∂P)| ≤ ∫ y, ‖y‖ ^ 3 ∂P := by
      rw [hDmean, (transitionInnerV_moments P hBound k).1]
      exact inner_raw_coordinate_mean_product_le P hBound j k
    have hTriangle := abs_add_le (∫ y, D j y * V k y ∂P)
      (-((∫ y, D j y ∂P) * (∫ y, V k y ∂P)))
    rw [← sub_eq_add_neg, abs_neg] at hTriangle
    calc
      _ ≤ z * (2 * ∫ y, ‖y‖ ^ 3 ∂P) :=
        mul_le_mul_of_nonneg_left (hTriangle.trans (by linarith only [hA, hB])) hz
      _ = _ := by ring
  · simp only [covariance, transitionInnerJoint_apply P hh hhv hz hzv,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
    change |(∫ y, (z * V j y) * (z * V k y) ∂P) -
      (∫ y, z * V j y ∂P) * (∫ y, z * V k y ∂P)| ≤ _
    simp_rw [show ∀ y, (z * V j y) * (z * V k y) = z ^ 2 * (V j y * V k y) by intro y; ring,
      integral_const_mul]
    change |z ^ 2 * (∫ y, V j y * V k y ∂P) -
      (z * ∫ y, V j y ∂P) * (z * ∫ y, V k y ∂P)| ≤ _
    rw [show ∀ a b c : ℝ, z ^ 2 * a - (z * b) * (z * c) = z ^ 2 * (a - b * c) by intros; ring,
      abs_mul, abs_of_nonneg (sq_nonneg z)]
    have hCovBound := transitionInner_covariance_abs_le_second_moments P (hVm j) (hVm k) (hV₂ j) (hV₂ k)
    have hj : (∫ y, V j y ^ 2 ∂P) ≤ v * ∫ y, ‖y‖ ^ 3 ∂P :=
      (transitionInnerV_moments P (h := h) hBound j).2
    have hk : (∫ y, V k y ^ 2 ∂P) ≤ v * ∫ y, ‖y‖ ^ 3 ∂P :=
      (transitionInnerV_moments P (h := h) hBound k).2
    calc
      _ ≤ z ^ 2 * (2 * (v * ∫ y, ‖y‖ ^ 3 ∂P)) :=
        mul_le_mul_of_nonneg_left (hCovBound.trans (by linarith only [hj, hk])) (sq_nonneg z)
      _ = _ := by ring


/-- The covariance used by the Gaussian replacement is the sum of the actual
unconditional row covariances of the joint conditional means. -/
theorem transitionInnerCenteredJointRows_covariance_sum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v z β : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z * v ≤ 1)
    (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hThird : (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β) (j k : Fin (d + d)) :
    covariance μ (sumVector (transitionInnerCenteredJointRows μ Y h z)) j k =
      ∑ i, covariance (μ.map (Y i)) (transitionInnerJoint (μ.map (Y i)) h z) j k := by
  let P := fun i => μ.map (Y i)
  let J := fun i => transitionInnerJoint (P i) h z
  let m := fun i => ∫ y, J i y ∂P i
  let F := fun i y => J i y - m i
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hZ := (transitionInnerCenteredJointRows_bounds Y hY hInd hh hhv hz hzv hBound hThird).1
  rw [hZ.covariance_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hPB : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
      (hBound i)
  have hJb := (transitionInnerJoint_moments (P i) hh hhv hz hzv hPB).1
  have hJM : Measurable (J i) := measurable_transitionInnerJoint _ _ _
  have hFM : Measurable (F i) := hJM.sub_const _
  have hCoord (l : Fin (d + d)) : Measurable (fun y => J i y l) :=
    (measurable_pi_apply l).comp hJM
  have hI (l : Fin (d + d)) : Integrable (fun y => J i y l) (P i) :=
    (integrable_const v).mono' (hCoord l).aestronglyMeasurable (hJb.mono fun y hy =>
      (norm_le_pi_norm (J i y) l).trans hy)
  have hPair (l a : Fin (d + d)) : Integrable (fun y => J i y l * J i y a) (P i) := by
    apply (integrable_const (v ^ 2)).mono' ((hCoord l).mul (hCoord a)).aestronglyMeasurable
    exact hJb.mono fun y hy => by
      rw [norm_mul, pow_two]
      exact mul_le_mul ((norm_le_pi_norm (J i y) l).trans hy)
        ((norm_le_pi_norm (J i y) a).trans hy) (norm_nonneg _) (hh.trans hhv)
  have hTrans (l : Fin (d + d)) : (∫ y, F i y l ∂P i) = 0 := by
    have hMap : (∫ y, F i y l ∂P i) = ∫ y, F i (Y i y) l ∂μ :=
      integral_map (hY i).aemeasurable ((measurable_pi_apply l).comp hFM).aestronglyMeasurable
    exact hMap.trans (hZ.centered i l)
  have hMap : (∫ y, F i y j * F i y k ∂P i) = ∫ y, F i (Y i y) j * F i (Y i y) k ∂μ :=
    integral_map (hY i).aemeasurable
      (((measurable_pi_apply j).comp hFM).mul ((measurable_pi_apply k).comp hFM)).aestronglyMeasurable
  have hCov : covariance (P i) (F i) = covariance (P i) (J i) :=
    covariance_sub_const hI hPair (m i)
  change (∫ y, F i (Y i y) j * F i (Y i y) k ∂μ) = covariance (P i) (J i) j k
  rw [← hMap, ← hCov]
  simp [covariance, hTrans]

/-- The actual replacement covariance has both removed blocks at the
dimension-free scales in the manuscript. -/
theorem transitionInnerCenteredJointRows_covariance_blocks
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v z β : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z * v ≤ 1)
    (hBound : ∀ i, ∀ᵐ y ∂μ, ‖Y i y‖ ≤ v)
    (hThird : (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β) (j k : Fin d) :
    let C := covariance μ (sumVector (transitionInnerCenteredJointRows μ Y h z))
    |C (Fin.castAdd d j) (Fin.natAdd d k)| ≤ 2 * z * β ∧
    |C (Fin.natAdd d j) (Fin.natAdd d k)| ≤ 2 * z ^ 2 * v * β := by
  let P := fun i => μ.map (Y i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  have hR (i : Fin n) :
      |covariance (P i) (transitionInnerJoint (P i) h z) (Fin.castAdd d j) (Fin.natAdd d k)| ≤
        2 * z * (∫ y, ‖Y i y‖ ^ 3 ∂μ) ∧
      |covariance (P i) (transitionInnerJoint (P i) h z) (Fin.natAdd d j) (Fin.natAdd d k)| ≤
        2 * z ^ 2 * v * (∫ y, ‖Y i y‖ ^ 3 ∂μ) := by
    have hPB : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
      (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
        (hBound i)
    have hMap : (∫ y, ‖y‖ ^ 3 ∂P i) = ∫ y, ‖Y i y‖ ^ 3 ∂μ :=
      integral_map (hY i).aemeasurable (measurable_norm.pow_const 3).aestronglyMeasurable
    rw [← hMap]
    exact transitionInnerJoint_covariance_blocks (P i) hh hhv hz hzv hPB j k
  have hSum l a :=
    transitionInnerCenteredJointRows_covariance_sum Y hY hInd hh hhv hz hzv hBound hThird l a
  dsimp only
  constructor
  · rw [hSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (hR i).1).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hThird (by positivity)
  · rw [hSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (hR i).2).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hThird (mul_nonneg (by positivity) (hh.trans hhv))

end

end ModerateDeviations
