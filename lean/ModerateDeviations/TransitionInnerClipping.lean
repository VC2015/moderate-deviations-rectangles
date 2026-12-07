import ModerateDeviations.EnvelopeTruncation
import Mathlib.Analysis.Convex.Integral

/-! The rowwise conditional quantities and moment bounds for inner clipping. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal
open Classical

noncomputable section

variable {d : ℕ} (P : Measure (Vector d)) [IsProbabilityMeasure P]

/-- If the good event has probability less than one half, reveal the whole row. -/
def transitionInnerRetainedSet (h : ℝ) : Set (Vector d) :=
  if (1 / 2 : ℝ) ≤ P.real (goodTruncationSet h) then goodTruncationSet h else ∅

omit [IsProbabilityMeasure P] in
theorem measurableSet_transitionInnerRetainedSet (h : ℝ) :
    MeasurableSet (transitionInnerRetainedSet P h) := by
  unfold transitionInnerRetainedSet
  split_ifs
  · exact measurableSet_goodTruncationSet _
  · exact MeasurableSet.empty

/-- The retained branch reveals only its membership. On the discarded branch
the conditional mean is the observed test itself. -/
def transitionInnerConditional (h : ℝ) (f : Vector d → ℝ) (y : Vector d) : ℝ :=
  if y ∈ transitionInnerRetainedSet P h then ∫ x, f x ∂goodConditionalLaw P h else f y

omit [IsProbabilityMeasure P] in
theorem measurable_transitionInnerConditional (h : ℝ) {f : Vector d → ℝ}
    (hf : Measurable f) : Measurable (transitionInnerConditional P h f) :=
  measurable_const.piecewise (measurableSet_transitionInnerRetainedSet P h) hf

/-- The conditional mean vector after exposing the discarded row. -/
def transitionInnerD (h : ℝ) (y : Vector d) : Vector d :=
  fun j => transitionInnerConditional P h (fun x => x j) y

/-- The conditional second moments of the coordinates. -/
def transitionInnerV (h : ℝ) (y : Vector d) : Vector d :=
  fun j => transitionInnerConditional P h (fun x => x j ^ 2) y

/-- The conditional covariance is the retained-law covariance or zero. -/
def transitionInnerQ (h : ℝ) (y : Vector d) : Matrix (Fin d) (Fin d) ℝ :=
  if y ∈ transitionInnerRetainedSet P h then covariance (goodConditionalLaw P h) id else 0

omit [IsProbabilityMeasure P] in
theorem measurable_transitionInnerD (h : ℝ) : Measurable (transitionInnerD P h) :=
  measurable_pi_lambda _ fun j =>
    measurable_transitionInnerConditional P h (measurable_pi_apply j)

omit [IsProbabilityMeasure P] in
theorem measurable_transitionInnerV (h : ℝ) : Measurable (transitionInnerV P h) :=
  measurable_pi_lambda _ fun j =>
    measurable_transitionInnerConditional P h ((measurable_pi_apply j).pow_const 2)

omit [IsProbabilityMeasure P] in
theorem measurable_transitionInnerQ_apply (h : ℝ) (j k : Fin d) :
    Measurable (fun y => transitionInnerQ P h y j k) := by
  have hEq : (fun y => transitionInnerQ P h y j k) = (transitionInnerRetainedSet P h).piecewise
      (fun _ => covariance (goodConditionalLaw P h) id j k) (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ transitionInnerRetainedSet P h <;>
      simp [transitionInnerQ, hy]
  rw [hEq]
  exact measurable_const.piecewise (measurableSet_transitionInnerRetainedSet P h) measurable_const

private theorem integral_inner_set_mul (S : Set (Vector d)) (f : Vector d → ℝ) :
    P.real S * (∫ x, f x ∂conditionalVectorLaw P S) = ∫ x in S, f x ∂P := by
  rw [← mass_smul_conditionalVectorLaw P S, integral_smul_measure]
  rfl

theorem integral_transitionInnerConditional (h : ℝ) {f : Vector d → ℝ}
    (hf : Integrable f P) :
    (∫ y, transitionInnerConditional P h f y ∂P) = ∫ y, f y ∂P := by
  rw [show transitionInnerConditional P h f =
      (transitionInnerRetainedSet P h).piecewise
        (fun _ => ∫ x, f x ∂goodConditionalLaw P h) f by rfl,
    integral_piecewise (measurableSet_transitionInnerRetainedSet P h)
      (integrable_const _).integrableOn hf.integrableOn,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  by_cases hr : (1 / 2 : ℝ) ≤ P.real (goodTruncationSet h)
  · rw [transitionInnerRetainedSet, if_pos hr, goodConditionalLaw,
      integral_inner_set_mul P (goodTruncationSet h) f,
      integral_add_compl (measurableSet_goodTruncationSet h) hf]
  · rw [transitionInnerRetainedSet, if_neg hr]
    simp

private theorem integrable_inner_norm_pow {v : ℝ}
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (k : ℕ) : Integrable (fun y => ‖y‖ ^ k) P := by
  apply (integrable_const (v ^ k)).mono' (measurable_norm.pow_const k).aestronglyMeasurable
  filter_upwards [hBound] with y hy
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy k

/-- A forced discard below the threshold costs at most the mass of the
ordinary discarded second envelope moment. -/
theorem transitionInner_discarded_second_le {h v : ℝ} (hh : 0 < h)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) :
    (∫ y in (transitionInnerRetainedSet P h)ᶜ, ‖y‖ ^ 2 ∂P) ≤
      2 * (∫ y, ‖y‖ ^ 3 ∂P) / h := by
  let S : Set (Vector d) := goodTruncationSet h
  have hS : MeasurableSet S := measurableSet_goodTruncationSet h
  have hI₂ := integrable_inner_norm_pow P hBound 2
  have hI₃ := integrable_inner_norm_pow P hBound 3
  rw [mul_div_assoc]
  have hTail : (∫ y in Sᶜ, ‖y‖ ^ 2 ∂P) ≤ (∫ y, ‖y‖ ^ 3 ∂P) / h := by
    rw [← integral_indicator hS.compl, ← integral_div]
    refine integral_mono (hI₂.indicator hS.compl) (hI₃.div_const h) fun y => ?_
    by_cases hy : y ∈ Sᶜ
    · rw [Set.indicator_of_mem hy]
      have hhy : h < ‖y‖ := lt_of_not_ge hy
      apply (le_div_iff₀ hh).2
      nlinarith only [mul_le_mul_of_nonneg_left hhy.le (sq_nonneg ‖y‖)]
    · rw [Set.indicator_of_not_mem hy]
      exact div_nonneg (pow_nonneg (norm_nonneg _) _) hh.le
  have hTail₀ : 0 ≤ ∫ y in Sᶜ, ‖y‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  by_cases hp : (1 / 2 : ℝ) ≤ P.real S
  · change (∫ y in (if (1 / 2 : ℝ) ≤ P.real S then S else ∅)ᶜ, ‖y‖ ^ 2 ∂P) ≤ _
    rw [if_pos hp]
    linarith only [hTail, hTail₀]
  · change (∫ y in (if (1 / 2 : ℝ) ≤ P.real S then S else ∅)ᶜ, ‖y‖ ^ 2 ∂P) ≤ _
    rw [if_neg hp, compl_empty, Measure.restrict_univ, ← integral_add_compl hS hI₂]
    have hMass := measureReal_add_measureReal_compl (μ := P) hS
    rw [measureReal_univ_eq_one] at hMass
    have hOrder : P.real S ≤ P.real Sᶜ := by linarith only [hMass, lt_of_not_ge hp]
    have hLow : (∫ y in S, ‖y‖ ^ 2 ∂P) ≤ h ^ 2 * P.real S := by
      refine (setIntegral_mono_on hI₂.integrableOn (integrable_const (h ^ 2)).integrableOn hS
        (fun y hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)).trans_eq ?_
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
    have hHigh : h ^ 2 * P.real Sᶜ ≤ ∫ y in Sᶜ, ‖y‖ ^ 2 ∂P := by
      rw [mul_comm, ← smul_eq_mul, ← measureReal_restrict_apply_univ, ← integral_const]
      exact setIntegral_mono_on (integrable_const (h ^ 2)).integrableOn hI₂.integrableOn
        hS.compl fun y hy =>
          pow_le_pow_left₀ hh.le (lt_of_not_ge (show ¬ ‖y‖ ≤ h from hy)).le 2
    have hhOrder := mul_le_mul_of_nonneg_left hOrder (sq_nonneg h)
    linarith only [hLow, hHigh, hhOrder, hTail]

private theorem integrable_inner_coordinate_pow (j : Fin d) {v : ℝ}
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (k : ℕ) : Integrable (fun y => y j ^ k) P := by
  apply (integrable_inner_norm_pow P hBound k).mono'
    ((measurable_pi_apply j).pow_const k).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y j) k

theorem transitionInner_good_second_le {h v : ℝ}
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v)
    (hr : (1 / 2 : ℝ) ≤ P.real (goodTruncationSet h)) (j : Fin d) :
    (∫ y, y j ^ 2 ∂goodConditionalLaw P h) ≤ 2 * ∫ y, y j ^ 2 ∂P := by
  let e := ∫ y, y j ^ 2 ∂goodConditionalLaw P h
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hi := integrable_inner_coordinate_pow P j hBound 2
  have hSet : P.real (goodTruncationSet h) * e ≤ ∫ y, y j ^ 2 ∂P := calc
    _ = ∫ y in goodTruncationSet h, y j ^ 2 ∂P := integral_inner_set_mul P _ _
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all P fun _ => sq_nonneg _)
  linarith only [hSet, mul_le_mul_of_nonneg_right hr he]

private theorem transitionInnerConditional_const_integral (h : ℝ)
    (a : ℝ) (f : Vector d → ℝ) (hf : Integrable f P) :
    (∫ y, (if y ∈ transitionInnerRetainedSet P h then a else f y) ∂P) =
      P.real (transitionInnerRetainedSet P h) * a +
      ∫ y in (transitionInnerRetainedSet P h)ᶜ, f y ∂P := by
  rw [show (fun y => if y ∈ transitionInnerRetainedSet P h then a else f y) =
      (transitionInnerRetainedSet P h).piecewise (fun _ => a) f by rfl,
    integral_piecewise (measurableSet_transitionInnerRetainedSet P h)
      (integrable_const _).integrableOn hf.integrableOn,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

private theorem setIntegral_sq_le_probability_mul (S : Set (Vector d))
    {f : Vector d → ℝ} (hf : Measurable f)
    (hf₂ : Integrable (fun y => f y ^ 2) P) :
    (∫ y in S, f y ∂P) ^ 2 ≤ P.real S * ∫ y in S, f y ^ 2 ∂P := by
  by_cases hS : P S = 0
  · simp [Measure.restrict_eq_zero.mpr hS, measureReal_def, hS]
  · let Q := conditionalVectorLaw P S
    have hi₂ : Integrable (fun y => f y ^ 2) Q := by
      change Integrable (fun y => f y ^ 2) (conditionalVectorLaw P S)
      rw [conditionalVectorLaw_eq_cond _ _ hS, ProbabilityTheory.cond]
      exact hf₂.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hS)
    have hLp : MemLp f 2 Q :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi₂
    have hVar := variance_nonneg f Q
    rw [variance_def' hLp] at hVar
    rw [← integral_inner_set_mul P S f, ← integral_inner_set_mul P S (fun y => f y ^ 2)]
    rw [mul_pow, ← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hVar) (sq_nonneg _)

/-- The conditional means have small second moment. -/
theorem transitionInnerD_integral_sq_le {h v : ℝ} (hh : 0 < h)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j : Fin d) :
    (∫ y, transitionInnerD P h y j ^ 2 ∂P) ≤
      4 * (∫ y, y j ∂P) ^ 2 + 10 * (∫ y, ‖y‖ ^ 3 ∂P) / h := by
  let S : Set (Vector d) := goodTruncationSet h
  let U : Set (Vector d) := transitionInnerRetainedSet P h
  let G := ∫ y, y j ∂goodConditionalLaw P h
  have hi := integrable_inner_coordinate_pow P j hBound 2
  have hMean : Integrable (fun y => y j) P := by
    simpa only [pow_one] using integrable_inner_coordinate_pow P j hBound 1
  have hEnv := integrable_inner_norm_pow P hBound 2
  have hBad : (∫ y in Uᶜ, y j ^ 2 ∂P) ≤ ∫ y in Uᶜ, ‖y‖ ^ 2 ∂P := by
    refine integral_mono hi.integrableOn hEnv.integrableOn fun y => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y j) 2
  have hB₀ : 0 ≤ ∫ y in Uᶜ, ‖y‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hB := transitionInner_discarded_second_le P hh hBound
  have hSplit : (∫ y, transitionInnerD P h y j ^ 2 ∂P) =
      P.real U * G ^ 2 + ∫ y in Uᶜ, y j ^ 2 ∂P := by
    have hEq : (fun y => transitionInnerD P h y j ^ 2) =
        fun y => if y ∈ U then G ^ 2 else y j ^ 2 := by
      funext y
      by_cases hy : y ∈ U
      · rw [if_pos hy]
        exact congrArg (· ^ 2) (if_pos hy)
      · rw [if_neg hy]
        exact congrArg (· ^ 2) (if_neg hy)
    rw [hEq, transitionInnerConditional_const_integral P h _ _ hi]
  rw [hSplit, mul_div_assoc]
  by_cases hp : (1 / 2 : ℝ) ≤ P.real S
  · have hUS : U = S := if_pos hp
    have hId : P.real U * G = ∫ y in U, y j ∂P := by
      simpa only [hUS, G, goodConditionalLaw, S] using
        integral_inner_set_mul P S (fun y => y j)
    have hTotal := integral_add_compl (measurableSet_transitionInnerRetainedSet P h) hMean
    have hSqSum : (P.real U * G) ^ 2 ≤
        2 * (∫ y, y j ∂P) ^ 2 + 2 * (∫ y in Uᶜ, y j ∂P) ^ 2 := by
      rw [hId, show (∫ y in U, y j ∂P) =
        (∫ y, y j ∂P) - ∫ y in Uᶜ, y j ∂P from eq_sub_of_add_eq hTotal]
      nlinarith only [sq_nonneg ((∫ y, y j ∂P) + ∫ y in Uᶜ, y j ∂P)]
    have hTailSq : (∫ y in Uᶜ, y j ∂P) ^ 2 ≤ ∫ y in Uᶜ, ‖y‖ ^ 2 ∂P := by
      have hmass : P.real Uᶜ ≤ 1 := measureReal_le_one
      refine (setIntegral_sq_le_probability_mul P Uᶜ (measurable_pi_apply j) hi).trans ?_
      exact (mul_le_mul_of_nonneg_right hmass (integral_nonneg fun _ => sq_nonneg _)).trans
        (by simpa only [one_mul] using hBad)
    have hTerm : P.real U * G ^ 2 ≤ 2 * (P.real U * G) ^ 2 := by
      have hP : 1 / 2 ≤ P.real U := by rwa [hUS]
      have hGn : 0 ≤ P.real U * G ^ 2 := mul_nonneg measureReal_nonneg (sq_nonneg _)
      nlinarith only [mul_nonneg (show 0 ≤ 2 * P.real U - 1 by linarith) hGn]
    change (∫ y in Uᶜ, ‖y‖ ^ 2 ∂P) ≤ 2 * (∫ y, ‖y‖ ^ 3 ∂P) / h at hB
    rw [mul_div_assoc] at hB
    linarith only [hBad, hTerm, hSqSum, hTailSq, hB]
  · have hU : U = ∅ := if_neg hp
    have hMean₀ : 0 ≤ (∫ y, y j ∂P) ^ 2 := sq_nonneg _
    have hP : P.real U = 0 := by rw [hU, measureReal_empty]
    change (∫ y in Uᶜ, ‖y‖ ^ 2 ∂P) ≤ 2 * (∫ y, ‖y‖ ^ 3 ∂P) / h at hB
    rw [mul_div_assoc] at hB
    rw [hP, zero_mul, zero_add]
    linarith only [hBad, hB, hB₀, hMean₀]


theorem transitionInnerD_ae_norm_le {h v : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) :
    ∀ᵐ y ∂P, ‖transitionInnerD P h y‖ ≤ v := by
  filter_upwards [hBound] with y hy
  by_cases hr : y ∈ transitionInnerRetainedSet P h
  · have hD : transitionInnerD P h y = conditionalGoodMean P h := by
      funext j
      exact if_pos hr
    rw [hD]
    exact (norm_conditionalGoodMean_le P hh).trans hhv
  · have hD : transitionInnerD P h y = y := by
      funext j
      exact if_neg hr
    rwa [hD]

omit [IsProbabilityMeasure P] in
theorem transitionInnerQ_add_D_mul (h : ℝ) (y : Vector d) (j k : Fin d) :
    transitionInnerQ P h y j k + transitionInnerD P h y j * transitionInnerD P h y k =
      transitionInnerConditional P h (fun x => x j * x k) y := by
  by_cases hy : y ∈ transitionInnerRetainedSet P h
  · simp [transitionInnerQ, transitionInnerD, transitionInnerConditional, hy, covariance]
  · simp [transitionInnerQ, transitionInnerD, transitionInnerConditional, hy]

theorem transitionInner_covariance_decomposition {h v : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j k : Fin d) :
    (∫ y, transitionInnerQ P h y j k ∂P) + covariance P (transitionInnerD P h) j k =
      covariance P id j k := by
  let f := fun y : Vector d => y j * y k
  let q := fun y => transitionInnerQ P h y j k
  let b := fun y => transitionInnerD P h y j * transitionInnerD P h y k
  have hP : Integrable f P := by
    apply (integrable_inner_norm_pow P hBound 2).mono'
      ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [norm_mul, pow_two]
      exact mul_le_mul (norm_le_pi_norm y j) (norm_le_pi_norm y k) (norm_nonneg _) (norm_nonneg _)
  have hB : Integrable b P := by
    apply (integrable_const (v ^ 2)).mono'
    · exact (((measurable_pi_apply j).comp (measurable_transitionInnerD P h)).mul
        ((measurable_pi_apply k).comp (measurable_transitionInnerD P h))).aestronglyMeasurable
    filter_upwards [transitionInnerD_ae_norm_le P hh hhv hBound] with y hy
    rw [norm_mul, pow_two]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans hy) ((norm_le_pi_norm _ k).trans hy)
      (norm_nonneg _) (hh.trans hhv)
  have hQ : Integrable q P := by
    have hEq : q = (transitionInnerRetainedSet P h).indicator
        (fun _ => covariance (goodConditionalLaw P h) id j k) := by
      funext y
      by_cases hy : y ∈ transitionInnerRetainedSet P h <;>
        simp [q, transitionInnerQ, hy]
    rw [hEq]
    exact (integrable_const _).indicator (measurableSet_transitionInnerRetainedSet P h)
  have hEq : (∫ y, q y ∂P) + ∫ y, b y ∂P = ∫ y, f y ∂P := by
    rw [← integral_add hQ hB]
    simp_rw [q, b, transitionInnerQ_add_D_mul]
    exact integral_transitionInnerConditional P h hP
  have hCoord (l : Fin d) : (∫ y, transitionInnerD P h y l ∂P) = ∫ y, y l ∂P := by
    apply integral_transitionInnerConditional P h
    simpa only [pow_one] using integrable_inner_coordinate_pow P l hBound 1
  simp only [covariance, id_eq, hCoord]
  change (∫ y, q y ∂P) + ((∫ y, b y ∂P) - (∫ y, y j ∂P) * (∫ y, y k ∂P)) =
    (∫ y, f y ∂P) - (∫ y, y j ∂P) * (∫ y, y k ∂P)
  rw [← add_sub_assoc, hEq]

/-- Each adjusted coordinate square has its original mean and a fourth-moment
bound on its second moment. -/
theorem transitionInnerV_moments {h v : ℝ} (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j : Fin d) :
    ((∫ y, transitionInnerV P h y j ∂P) = ∫ y, y j ^ 2 ∂P) ∧
    (∫ y, transitionInnerV P h y j ^ 2 ∂P) ≤ v * ∫ y, ‖y‖ ^ 3 ∂P := by
  let S : Set (Vector d) := goodTruncationSet h
  let U : Set (Vector d) := transitionInnerRetainedSet P h
  let G := ∫ y, y j ^ 2 ∂goodConditionalLaw P h
  have hi₂ := integrable_inner_coordinate_pow P j hBound 2
  have hi₄ := integrable_inner_coordinate_pow P j hBound 4
  refine ⟨integral_transitionInnerConditional P h hi₂, ?_⟩
  have hSplit : (∫ y, transitionInnerV P h y j ^ 2 ∂P) =
      P.real U * G ^ 2 + ∫ y in Uᶜ, y j ^ 4 ∂P := by
    have hEq : (fun y => transitionInnerV P h y j ^ 2) =
        fun y => if y ∈ U then G ^ 2 else y j ^ 4 := by
      funext y
      by_cases hy : y ∈ U
      · rw [if_pos hy]
        exact congrArg (· ^ 2) (if_pos hy)
      · rw [if_neg hy]
        change (if y ∈ U then G else y j ^ 2) ^ 2 = _
        rw [if_neg hy]
        ring
    rw [hEq, transitionInnerConditional_const_integral P h _ _ hi₄]
  rw [hSplit]
  have hFirst : P.real U * G ^ 2 ≤ ∫ y in U, y j ^ 4 ∂P := by
    by_cases hp : (1 / 2 : ℝ) ≤ P.real S
    · have hUS : U = S := if_pos hp
      rw [hUS]
      have hId : P.real S * G = ∫ y in S, y j ^ 2 ∂P :=
        integral_inner_set_mul P S _
      have h := setIntegral_sq_le_probability_mul P S
        ((measurable_pi_apply j).pow_const 2)
        (show Integrable (fun y => (y j ^ 2) ^ 2) P by
          convert hi₄ using 1
          funext y
          ring)
      simp_rw [show ∀ y : Vector d, (y j ^ 2) ^ 2 = y j ^ 4 by intro y; ring] at h
      rw [← hId, mul_pow, pow_two (P.real S), mul_assoc] at h
      exact le_of_mul_le_mul_left h ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hp)
    · have hU : U = ∅ := if_neg hp
      rw [hU]
      simp
  have hTotal := integral_add_compl (measurableSet_transitionInnerRetainedSet P h) hi₄
  calc
    _ ≤ ∫ y, y j ^ 4 ∂P := (add_le_add_right hFirst _).trans_eq hTotal
    _ ≤ ∫ y, v * ‖y‖ ^ 3 ∂P := by
      apply integral_mono_ae hi₄ ((integrable_inner_norm_pow P hBound 3).const_mul v)
      filter_upwards [hBound] with y hy
      calc
        y j ^ 4 = |y j| ^ 4 := by
          calc
            _ = (y j ^ 2) ^ 2 := by ring
            _ = (|y j| ^ 2) ^ 2 := by rw [sq_abs]
            _ = _ := by ring
        _ ≤ ‖y‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y j) 4
        _ = ‖y‖ * ‖y‖ ^ 3 := by ring
        _ ≤ v * ‖y‖ ^ 3 := mul_le_mul_of_nonneg_right hy (pow_nonneg (norm_nonneg _) _)
    _ = _ := integral_const_mul _ _

theorem transitionInnerV_ae_abs_le {h v : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j : Fin d) :
    ∀ᵐ y ∂P, |transitionInnerV P h y j| ≤ v ^ 2 := by
  let Q := goodConditionalLaw P h
  have hQBound : ∀ᵐ y ∂Q, ‖y‖ ≤ v := (goodConditionalLaw_ae_norm_le P hh).mono
    fun _ hy => hy.trans hhv
  have hG : |∫ y, y j ^ 2 ∂Q| ≤ v ^ 2 := by
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hi := integral_mono_ae (integrable_inner_coordinate_pow Q j hQBound 2)
      (integrable_const (v ^ 2)) (hQBound.mono fun y hy => by
        change y j ^ 2 ≤ v ^ 2
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y j).trans hy) 2)
    simpa using hi
  filter_upwards [hBound] with y hy
  by_cases hr : y ∈ transitionInnerRetainedSet P h
  · exact (congrArg abs (if_pos hr)).le.trans hG
  · change |if y ∈ transitionInnerRetainedSet P h then
      ∫ x, x j ^ 2 ∂Q else y j ^ 2| ≤ v ^ 2
    rw [if_neg hr, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y j).trans hy) 2

private theorem transitionInner_goodCov_abs_le {h : ℝ} (hh : 0 ≤ h) (j k : Fin d) :
    |covariance (goodConditionalLaw P h) id j k| ≤
      2 * ∫ y, ‖y‖ ^ 2 ∂goodConditionalLaw P h := by
  let Q := goodConditionalLaw P h
  let e := ∫ y, ‖y‖ ^ 2 ∂Q
  let m := fun l : Fin d => ∫ y, y l ∂Q
  have hhBound : ∀ᵐ y ∂Q, ‖y‖ ≤ h := goodConditionalLaw_ae_norm_le P hh
  have hN := integrable_inner_norm_pow Q hhBound 2
  have hSq (l : Fin d) : m l ^ 2 ≤ e := by
    have hi := integrable_inner_coordinate_pow Q l hhBound 2
    have hV := variance_nonneg (fun y : Vector d => y l) Q
    rw [variance_def' ((memLp_two_iff_integrable_sq
      (measurable_pi_apply l).aestronglyMeasurable).mpr hi)] at hV
    refine (sub_nonneg.mp hV).trans (integral_mono hi hN fun y => ?_)
    change y l ^ 2 ≤ ‖y‖ ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y l) 2
  have hprod : |m j * m k| ≤ e := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|m j| - |m k|), sq_abs (m j), sq_abs (m k), hSq j, hSq k]
  have hPoint (y : Vector d) : |y j * y k| ≤ ‖y‖ ^ 2 := by
    rw [← Real.norm_eq_abs, norm_mul, pow_two]
    exact mul_le_mul (norm_le_pi_norm y j) (norm_le_pi_norm y k) (norm_nonneg _) (norm_nonneg _)
  have hRaw : |∫ y, y j * y k ∂Q| ≤ e :=
    abs_integral_le_integral_abs.trans
      (integral_mono (integrable_goodConditional_coordinate_pair P hh j k).abs hN hPoint)
  change |(∫ y, y j * y k ∂Q) - m j * m k| ≤ 2 * e
  have hTriangle := abs_add_le (∫ y, y j * y k ∂Q) (-(m j * m k))
  rw [← sub_eq_add_neg, abs_neg] at hTriangle
  exact hTriangle.trans (by linarith only [hRaw, hprod])

theorem transitionInnerQ_abs_le {h : ℝ} (hh : 0 ≤ h) (y : Vector d) (j k : Fin d) :
    |transitionInnerQ P h y j k| ≤ 2 * h ^ 2 := by
  by_cases hr : y ∈ transitionInnerRetainedSet P h
  · rw [transitionInnerQ, if_pos hr]
    refine (transitionInner_goodCov_abs_le P hh j k).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hb := goodConditionalLaw_ae_norm_le P hh
    have hI := integral_mono_ae (integrable_inner_norm_pow (goodConditionalLaw P h) hb 2)
      (integrable_const (h ^ 2)) (hb.mono fun y hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)
    simpa using hI
  · simp [transitionInnerQ, hr, sq_nonneg]

/-- The random retained covariance is supported on the retained branch. Its
entrywise second moment therefore contains the inner cutoff as a factor. -/
theorem transitionInnerQ_integral_sq_le {h v : ℝ} (hh : 0 ≤ h)
    (hBound : ∀ᵐ y ∂P, ‖y‖ ≤ v) (j k : Fin d) :
    (∫ y, transitionInnerQ P h y j k ^ 2 ∂P) ≤ 4 * h * ∫ y, ‖y‖ ^ 3 ∂P := by
  let S : Set (Vector d) := goodTruncationSet h
  let U : Set (Vector d) := transitionInnerRetainedSet P h
  let Q := goodConditionalLaw P h
  let v₁ := ∫ y, ‖y‖ ^ 2 ∂Q
  let b := covariance Q id j k
  have hSplit : (∫ y, transitionInnerQ P h y j k ^ 2 ∂P) = P.real U * b ^ 2 := by
    have hEq : (fun y => transitionInnerQ P h y j k ^ 2) =
        fun y => if y ∈ U then b ^ 2 else 0 := by
      funext y
      by_cases hy : y ∈ U <;> simp [transitionInnerQ, U, Q, b, hy]
    rw [hEq, transitionInnerConditional_const_integral P h _ _ (integrable_const (0 : ℝ))]
    simp [U]
  rw [hSplit]
  by_cases hp : (1 / 2 : ℝ) ≤ P.real S
  · have hUS : U = S := if_pos hp
    rw [hUS]
    have h₃ := integrable_inner_norm_pow P hBound 3
    have hCB : |b| ≤ 2 * v₁ := transitionInner_goodCov_abs_le P hh j k
    have hQsq : b ^ 2 ≤ 4 * v₁ ^ 2 := by
      rw [← sq_abs b]
      exact (pow_le_pow_left₀ (abs_nonneg _) hCB 2).trans_eq (by ring)
    have hId : P.real S * v₁ = ∫ y in S, ‖y‖ ^ 2 ∂P :=
      integral_inner_set_mul P S _
    have hSq₄ := setIntegral_sq_le_probability_mul P S (measurable_norm.pow_const 2)
      (show Integrable (fun y => (‖y‖ ^ 2) ^ 2) P by
        convert integrable_inner_norm_pow P hBound 4 using 1
        funext y
        ring)
    simp_rw [show ∀ y : Vector d, (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ 4 by intro y; ring] at hSq₄
    rw [← hId, mul_pow, pow_two (P.real S), mul_assoc] at hSq₄
    have hSq₄' := le_of_mul_le_mul_left hSq₄ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hp)
    have hM : (∫ y in S, ‖y‖ ^ 4 ∂P) ≤ h * ∫ y, ‖y‖ ^ 3 ∂P := by
      rw [← integral_indicator (measurableSet_goodTruncationSet h), ← integral_const_mul]
      refine integral_mono ((integrable_inner_norm_pow P hBound 4).indicator
        (measurableSet_goodTruncationSet h)) (h₃.const_mul h) fun y => ?_
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, pow_succ']
        exact mul_le_mul_of_nonneg_right hy (pow_nonneg (norm_nonneg _) _)
      · rw [Set.indicator_of_not_mem hy]
        exact mul_nonneg hh (pow_nonneg (norm_nonneg _) _)
    have hFin := mul_le_mul_of_nonneg_left hQsq (measureReal_nonneg (μ := P) (s := S))
    linarith only [hFin, hSq₄', hM]
  · have hU : U = ∅ := if_neg hp
    rw [hU, measureReal_empty, zero_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => pow_nonneg (norm_nonneg y) _)

end

end ModerateDeviations
