import ModerateDeviations.TransitionBandCovarianceShift
import ModerateDeviations.TransitionLocalFaceDerivatives
import RectangleCLTArxivV1.SupplementalHLocalBoundary

/-! Spatial derivatives of a Gaussian rectangle with signed faces. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Topology

noncomputable section

/-- If the averaged test is a translated Gaussian exit, its expected
coordinate Hessian contracts the actual threshold Hessian by the linear
map from spatial shifts to face shifts. -/
theorem transition_expected_coordinateHessian_of_shifted_face_exit {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {d m n : ℕ}
    {F : Vector d → ℝ} (hF : ContDiff ℝ 2 F) {L H : ℝ} (hF₁ : ∀ x, ‖F x‖ ≤ 1)
    (hG : ∀ (x : Vector d) (j : Fin d), ‖fderiv ℝ F x (Pi.single j 1)‖ ≤ L)
    (hH : ∀ (x : Vector d) (j k : Fin d),
      ‖iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)‖ ≤ H)
    (W : Ω → Vector d) (hW : Measurable W) (u : Fin m → Vector (n + 1))
    (hu : ∀ j, vectorNormSq (u j) = 1) (b : Vector m) (hb : ∀ j, 0 < b j)
    (hReg : ∀ (b' : Vector m), (∀ j, 0 < b' j) → ∀ j, ResidualThresholdRegularity u b' j)
    (T : Vector d →L[ℝ] Vector m)
    (hId : ∀ x, (∫ z, F (x + W z) ∂μ) = gaussianFaceExit u (b - T x))
    (j k : Fin d) :
    (∫ z, iteratedFDeriv ℝ 2 F (W z) (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1) ∂μ) =
      -(∑ a, ∑ l, (T (Pi.single j 1) a * T (Pi.single k 1) l) * gaussianThresholdMixed u b a l) := by
  let e (i : Fin d) : Vector d := Pi.single i 1
  let g (x : Vector d) : ℝ := ∫ z, fderiv ℝ F (x + W z) (e j) ∂μ
  have hShift (x : Vector d) (hbx : ∀ a, 0 < (b - T x) a) :
      g x = ∑ a, T (e j) a * gaussianThresholdFirst u (b - T x) a := by
    have hA := transition_integral_shift_hasDerivAt μ (hF.of_le (by norm_num)) hF₁ hG W hW j x 0
    have hEq : (fun r : ℝ => ∫ z, F (x + r • e j + W z) ∂μ) =
        (fun r : ℝ => gaussianFaceExit u (b - T (x + r • e j))) := funext (fun r => hId (x + r • e j))
    change HasDerivAt (fun r : ℝ => ∫ z, F (x + r • e j + W z) ∂μ) _ 0 at hA
    rw [hEq] at hA
    have hLine : HasDerivAt (fun r : ℝ => b - T (x + r • e j)) (-T (e j)) 0 := by
      have hEq' : (fun r : ℝ => b - T (x + r • e j)) =
          fun r : ℝ => (b - T x) - r • T (e j) := by
        funext r
        simp [map_add, map_smul, sub_sub]
      rw [hEq']
      simpa only [one_smul, zero_sub] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (T (e j))).const_sub (b - T x)
    have hLocal := localFace_thresholdRegularity_of_residual (hReg _ hbx)
    have hCDF := (hasFDerivAt_gaussianThresholdCDF_of_slack u (b - T x) hu hLocal).comp_hasDerivAt_of_eq
      0 hLine (by simp)
    have hExit := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hCDF
    simp only [Function.comp_apply, ← gaussianFaceExit_eq_one_sub_CDF, zero_sub, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.neg_apply,
      mul_neg, ← Finset.sum_neg_distrib, neg_neg] at hExit
    have h := hA.unique hExit
    simpa only [g, zero_smul, add_zero, mul_comm] using h
  let c (r : ℝ) := b - T (r • e k)
  have hCont : Continuous c := by
    unfold c
    exact continuous_const.sub (T.continuous.comp (continuous_id.smul continuous_const))
  have hc0 : c 0 = b := by simp [c]
  have hNear : ∀ᶠ r : ℝ in 𝓝 0, ∀ a, 0 < c r a := by
    rw [Filter.eventually_all]
    intro a
    apply ((isOpen_Ioi.preimage ((continuous_apply a).comp hCont)).mem_nhds _)
    rw [Set.mem_preimage, Set.mem_Ioi, Function.comp_apply, hc0]
    exact hb a
  have hLoc : ∀ᶠ r : ℝ in 𝓝 0, g (r • e k) =
      ∑ a, T (e j) a * gaussianThresholdFirst u (c r) a := by
    filter_upwards [hNear] with r hr
    exact hShift _ hr
  have hLine : HasDerivAt c (-T (e k)) 0 := by
    unfold c
    simp_rw [map_smul]
    simpa only [one_smul, zero_sub] using ((hasDerivAt_id (0 : ℝ)).smul_const (T (e k))).const_sub b
  have hR (a : Fin m) : HasDerivAt (fun r => gaussianThresholdFirst u (c r) a)
      (-(∑ l, T (e k) l * gaussianThresholdMixed u b a l)) 0 := by
    have hLocal := localFace_thresholdRegularity_of_residual (hReg b hb)
    have h := (hasFDerivAt_localFace_first u b a (hu a) hLocal (hReg b hb a)).comp_hasDerivAt_of_eq
      0 hLine hc0.symm
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_comm,
      ← gaussianThresholdMixed_eq_localFaceHessianEntry u b a _ (hu a) hLocal (hReg b hb a)] using h
  have hSum := HasDerivAt.sum (u := Finset.univ) (fun a _ => (hR a).const_mul (T (e j) a))
  have hSum' := hSum.congr_of_eventuallyEq hLoc
  have hA := transition_integral_shift_gradient_hasDerivAt μ hF hG hH W hW j k 0 0
  simp only [zero_add, zero_smul] at hA
  change HasDerivAt (fun r => g (r • e k)) _ 0 at hA
  refine (hA.unique hSum').trans ?_
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, e]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro l _
  ring

end

end ModerateDeviations
