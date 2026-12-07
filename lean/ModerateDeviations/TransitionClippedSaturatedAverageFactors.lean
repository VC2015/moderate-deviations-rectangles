import ModerateDeviations.TransitionClippedSaturatedAverage
import ModerateDeviations.TransitionInnerClippingFactors
import RectangleCLTCompanion.SplitV4.LargeIncrementBudgets
import Mathlib.Data.Real.StarOrdered

/-! The actual Gram matrices used in the averaged clipped comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- The leading block of the centered joint covariance is exactly the
covariance of the original conditional numerator shift. -/
theorem transitionInnerCenteredJointRows_meanCovariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z*v ≤ 1)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hSecond : ∀ j, (∑ i, ∫ ω, Y i ω j^2 ∂μ) = 1) (j k : Fin d) :
    covariance μ (sumVector (transitionInnerCenteredJointRows μ Y h z))
        (Fin.castAdd d j) (Fin.castAdd d k) =
      covariance μ (sumVector (transitionInnerShiftRows μ Y h)) j k := by
  let P := fun i => μ.map (Y i)
  let D := transitionInnerShiftRows μ Y h
  let T := sumVector D
  let m (j : Fin d) := ∑ i, ∫ ω, Y i ω j ∂μ
  letI (i : Fin n) : IsProbabilityMeasure (P i) := isProbabilityMeasure_map (hY i).aemeasurable
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2 (hBound i)
  have hD (i : Fin n) : ∀ᵐ ω ∂μ, ‖D i ω‖ ≤ v :=
    ae_of_ae_map (hY i).aemeasurable (transitionInnerD_ae_norm_le (P i) hh hhv (hPB i))
  have hT : Measurable T := Finset.measurable_sum _ (fun i _ =>
    (measurable_transitionInnerD (P i) h).comp (hY i))
  have hTb : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ n*v := by
    filter_upwards [ae_all_iff.mpr hD] with ω hω
    exact (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hω i)
  have hV : 0 ≤ n*v := mul_nonneg (Nat.cast_nonneg n) (hh.trans hhv)
  have hTm (l : Fin d) := (measurable_pi_apply l).comp hT
  have hI (l : Fin d) : Integrable (fun ω => T ω l) μ :=
    (integrable_const ((n : ℝ)*v)).mono' (hTm l).aestronglyMeasurable
      (hTb.mono fun ω hω => (norm_le_pi_norm (T ω) l).trans hω)
  have hJ (l a : Fin d) : Integrable (fun ω => T ω l * T ω a) μ := by
    apply (integrable_const (((n : ℝ)*v)^2)).mono' ((hTm l).mul (hTm a)).aestronglyMeasurable
    refine hTb.mono fun ω hω => ?_
    rw [norm_mul, pow_two]
    exact mul_le_mul ((norm_le_pi_norm (T ω) l).trans hω)
      ((norm_le_pi_norm (T ω) a).trans hω) (norm_nonneg _) hV
  have hCenter (l : Fin d) (ω : Ω) :
      sumVector (transitionInnerCenteredJointRows μ Y h z) ω (Fin.castAdd d l) = (T ω - m) l := by
    have h := (transitionInnerCenteredJointRows_sum Y hY hh hhv hz hzv hBound hSecond ω l).1
    simpa only [T, D, m, Pi.sub_apply, sumVector, Finset.sum_apply, transitionInnerShiftRows] using h
  have hTrans := covariance_sub_const hI hJ m
  change _ = covariance μ T j k
  rw [← hTrans]
  simp only [covariance, hCenter]

/-- Choose the joint factor, its retained-mean factor, and the factor for
the final independent sum. Any change to the baseline covariance is
exactly the change in the restored hard-exit covariance. -/
theorem transitionClippedSaturated_factors
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v z β : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z*v ≤ 1)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hThird : (∑ i, ∫ ω, ‖Y i ω‖^3 ∂μ) ≤ β)
    (hSecond : ∀ j, (∑ i, ∫ ω, Y i ω j^2 ∂μ) = 1)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (J : Matrix (Fin (d+d)) (Fin (d+d)) ℝ) (D W : Matrix (Fin d) (Fin d) ℝ),
      J * J.transpose = covariance μ (sumVector (transitionInnerCenteredJointRows μ Y h z)) ∧
      (∀ j k, (D * D.transpose) j k = (J * J.transpose) (Fin.castAdd d j) (Fin.castAdd d k)) ∧
      D * D.transpose = covariance μ (sumVector (transitionInnerShiftRows μ Y h)) ∧
      W * W.transpose = D * D.transpose + A * A.transpose ∧
      W * W.transpose - covariance μ (sumVector Y) =
        A * A.transpose - transitionInnerBaselineCovariance μ Y h := by
  have hRows := (transitionInnerCenteredJointRows_bounds Y hY hInd hh hhv hz hzv hBound hThird).1
  obtain ⟨J,hJ⟩ := gaussian_factor_exists_of_boundedIndependent hRows
  obtain ⟨D,hD⟩ := exists_transitionClippedGaussianMeanFactor_of_joint J
  have hD' : D * D.transpose = covariance μ (sumVector (transitionInnerShiftRows μ Y h)) := by
    ext j k
    rw [hD,hJ]
    exact transitionInnerCenteredJointRows_meanCovariance Y hY hh hhv hz hzv hBound hSecond j k
  have hDP : (D * D.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose D
  have hAP : (A * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
  obtain ⟨W,hW⟩ := gaussianComparison_factor_exists (hDP.add hAP)
  refine ⟨J,D,W,hJ,hD,hD',hW,?_⟩
  ext j k
  have h := transitionInnerBaselineCovariance_add_shift_covariance Y hY hInd hh hhv hBound j k
  rw [hW, hD']
  simp only [Matrix.add_apply, Matrix.sub_apply]
  linarith only [h]

/-- Clipped row means of total size at most `β/v²` change the sum's
covariance from its raw second moment by at most `β/v`. -/
theorem transitionClipped_raw_covariance_max_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {v β : ℝ} (hv : 0 < v) (hβ : 0 ≤ β) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hMean : (∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖) ≤ β/v^2) :
    matrixMaxEntryNorm (covariance μ (sumVector Y) - transitionRawSecondMoment μ Y) ≤ β/v := by
  let m (i : Fin n) (j : Fin d) := ∫ ω, Y i ω j ∂μ
  have hCap (i : Fin n) (j : Fin d) : |m i j| ≤ v := by
    have hInt : Integrable (fun ω => Y i ω j) μ :=
      (integrable_const v).mono' ((measurable_pi_apply j).comp (hY i)).aestronglyMeasurable
        ((hBound i).mono fun ω hω => (norm_le_pi_norm (Y i ω) j).trans hω)
    have h := integral_mono_ae hInt.abs (integrable_const v)
      ((hBound i).mono fun ω hω => (norm_le_pi_norm (Y i ω) j).trans hω)
    refine abs_integral_le_integral_abs.trans ?_
    simpa using h
  have hSq (j : Fin d) : (∑ i, (m i j)^2) ≤ β/v := by
    calc
      _ ≤ ∑ i, v*‖m i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs, pow_two]
        exact mul_le_mul (hCap i j) (norm_le_pi_norm (m i) j) (abs_nonneg _) hv.le
      _ = v*(∑ i, ‖m i‖) := (Finset.mul_sum _ _ _).symm
      _ ≤ v*(β/v^2) := mul_le_mul_of_nonneg_left hMean hv.le
      _ = _ := by field_simp [hv.ne']; ring
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hβ hv.le)).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hβ hv.le)).mpr
  intro k
  exact transitionInner_raw_covariance_abs_sub_le Y hY hInd hv.le hBound hSq j k

/-- The restored hard Gaussian covariance differs from the raw target only
by the baseline perturbation and the clipped row means. -/
theorem transitionClipped_restored_covariance_max_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {h v β : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hv : 0 < v) (hβ : 0 ≤ β)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hMean : (∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖) ≤ β/v^2)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    let Q := A * A.transpose + covariance μ (sumVector (transitionInnerShiftRows μ Y h))
    matrixMaxEntryNorm (Q - transitionRawSecondMoment μ Y) ≤
      matrixMaxEntryNorm (A * A.transpose - transitionInnerBaselineCovariance μ Y h) + β/v := by
  intro Q
  let C := covariance μ (sumVector Y)
  have hDiff : Q - C = A * A.transpose - transitionInnerBaselineCovariance μ Y h := by
    ext j k
    have hCov := transitionInnerBaselineCovariance_add_shift_covariance Y hY hInd hh hhv hBound j k
    simp only [Q, C, Matrix.add_apply, Matrix.sub_apply]
    linarith only [hCov]
  refine (matrixMaxEntryNorm_sub_le Q C (transitionRawSecondMoment μ Y)).trans ?_
  rw [hDiff]
  exact add_le_add_left (transitionClipped_raw_covariance_max_le Y hY hInd hv hβ hBound hMean) _

end

end ModerateDeviations
