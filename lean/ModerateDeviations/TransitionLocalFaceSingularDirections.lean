import ModerateDeviations.TransitionLocalFaceComplete

/-! Contractions of the threshold derivative tensors along affine rays. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

private def localFaceRidgeSlopeLinear {m r : ℕ} (u : Fin m → Vector r) (b : Vector m)
    (j l : Fin m) : Vector m →ₗ[ℝ] ℝ :=
  let e := thresholdPairBisector u j l
  let f := thresholdPairDifference u j l
  let A : Vector m →ₗ[ℝ] ℝ :=
    ‖projectionEuclideanVector (u j) + projectionEuclideanVector (u l)‖⁻¹ •
      ((LinearMap.proj j : Vector m →ₗ[ℝ] ℝ) + (LinearMap.proj l : Vector m →ₗ[ℝ] ℝ))
  let D : Vector m →ₗ[ℝ] ℝ :=
    ‖projectionEuclideanVector (u j) - projectionEuclideanVector (u l)‖⁻¹ •
      ((LinearMap.proj j : Vector m →ₗ[ℝ] ℝ) - (LinearMap.proj l : Vector m →ₗ[ℝ] ℝ))
  (-hardGaussianRidgeDensity u b j l) •
    (thresholdPairFirstLevel u b j l • A + thresholdPairSecondLevel u b j l • D) +
    ∑ k, localFaceTripleDensity u b j l k •
      ((LinearMap.proj k : Vector m →ₗ[ℝ] ℝ) - faceDot (u k) e • A - faceDot (u k) f • D)

private theorem localFaceRidgeSlopeLinear_apply {m r : ℕ} (u : Fin m → Vector r) (b w : Vector m)
    (j l : Fin m) :
    localFaceRidgeSlopeLinear u b j l w = localFaceResidualDensitySlope u b w j l := by
  unfold localFaceRidgeSlopeLinear localFaceResidualDensitySlope
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul, thresholdPairFirstLevel, thresholdPairSecondLevel, div_eq_mul_inv]
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun k _ => by ring)

private def localFaceHessianSlopeLinear {m r : ℕ} (u : Fin m → Vector r) (b : Vector m)
    (j l : Fin m) : Vector m →ₗ[ℝ] ℝ :=
  if j = l then
    (-gaussianThresholdFirst u b j) • (LinearMap.proj j : Vector m →ₗ[ℝ] ℝ) -
      b j • (∑ k, localFaceHessianEntry u b j k • (LinearMap.proj k : Vector m →ₗ[ℝ] ℝ)) -
      ∑ k, faceDot (u k) (u j) • localFaceRidgeSlopeLinear u b j k
  else localFaceRidgeSlopeLinear u b j l

private theorem localFaceHessianSlopeLinear_apply {m r : ℕ}
    (u : Fin m → Vector r) (b w : Vector m) (j l : Fin m) :
    localFaceHessianSlopeLinear u b j l w =
      if j = l then
        -w j * gaussianThresholdFirst u b j - b j * (∑ k, localFaceHessianEntry u b j k * w k) -
          ∑ k, faceDot (u k) (u j) * localFaceResidualDensitySlope u b w j k
      else localFaceResidualDensitySlope u b w j l := by
  by_cases h : j = l
  · simp only [localFaceHessianSlopeLinear, h, if_true, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, LinearMap.sum_apply, localFaceRidgeSlopeLinear_apply]
    ring
  · simp [localFaceHessianSlopeLinear, h, localFaceRidgeSlopeLinear_apply]

/-- The derivative of each Hessian entry in a general direction is the
contraction of the actual third coordinate derivatives with that direction. -/
theorem localFace_hasDerivAt_hessian_ray {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m) (j l : Fin m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hr : ∀ j, ResidualThresholdRegularity u b j)
    (hp : LocalFacePairResidualRegularity u b) :
    HasDerivAt (fun t : ℝ => gaussianThresholdMixed u (b + t • w) j l)
      (∑ k, localFaceThirdDerivative u b j l k * w k) 0 := by
  let L := localFaceHessianSlopeLinear u b j l
  have h := hasDerivAt_localFace_mixed_add u b w j l hu hr hp
  rw [← localFaceHessianSlopeLinear_apply] at h
  have hBasis (k : Fin m) : L (Pi.single k 1) = localFaceThirdDerivative u b j l k := by
    rw [show L (Pi.single k 1) = _ from localFaceHessianSlopeLinear_apply u b (Pi.single k 1) j l,
      localFaceThirdDerivative, (hasDerivAt_localFace_third u b j l k hu hr hp).deriv]
  have hDecomp : (∑ k, w k • (Pi.single k 1 : Vector m)) = w := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp [eq_comm]
  have hExpand : L w = ∑ k, localFaceThirdDerivative u b j l k * w k := by
    conv_lhs => rw [← hDecomp]
    simp only [map_sum, map_smul, hBasis, smul_eq_mul, mul_comm]
  exact hExpand ▸ h

/-- The derivative of each first threshold derivative along an affine ray
is the contraction of the true Hessian with the ray direction. -/
theorem localFace_hasDerivAt_first_ray {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m) (j : Fin m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hr : ∀ j, ResidualThresholdRegularity u b j) :
    HasDerivAt (fun t : ℝ => gaussianThresholdFirst u (b + t • w) j)
      (∑ k, gaussianThresholdMixed u b j k * w k) 0 := by
  have hPath : HasDerivAt (fun t : ℝ => b + t • w) w 0 :=
    by simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add b)
  have hLocal := localFace_thresholdRegularity_of_residual hr
  have h := (hasFDerivAt_localFace_first u b j (hu j) hLocal (hr j)).comp_hasDerivAt_of_eq
    0 hPath (by simp)
  simpa only [Function.comp_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, gaussianThresholdMixed_eq_localFaceHessianEntry u b j _
      (hu j) hLocal (hr j)] using h

/-- The first derivative of the exit probability is the negative CDF-gradient
contraction along the chosen affine ray. -/
theorem localFace_hasDerivAt_exit_ray {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hr : ∀ j, ResidualThresholdRegularity u b j) :
    HasDerivAt (fun t : ℝ => gaussianFaceExit u (b + t • w))
      (-(∑ j, gaussianThresholdFirst u b j * w j)) 0 := by
  have hPath : HasDerivAt (fun t : ℝ => b + t • w) w 0 :=
    by simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add b)
  let hLocal := localFace_thresholdRegularity_of_residual hr
  have hF : HasFDerivAt (gaussianThresholdCDF u)
      (∑ j, gaussianThresholdFirst u b j • (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ)) b := by
    apply hasFDerivAt_of_local_continuous_coordinate_derivatives
      (gaussianThresholdCDF u) (fun c j => gaussianThresholdFirst u c j)
      b {c | LocalThresholdRegularity u c} (localThresholdRegularity_isOpen u) hLocal
    · intro c hc j
      have hd := hasDerivAt_gaussianThresholdCDF_update_of_slack u c j (hu j) (c j)
        (fun l hl => hc j l (Finset.mem_erase.mp hl).1)
      rwa [← gaussianThresholdFirst_eq_section_of_slack u c j (hu j) (hc j)] at hd
    · intro j
      exact continuousAt_gaussianThresholdFirst_of_slack u b j (hu j) (hLocal j)
  have h := hF.comp_hasDerivAt_of_eq 0 hPath (by simp)
  simpa only [gaussianFaceExit_eq_one_sub_CDF, Function.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using h.const_sub 1

end ModerateDeviations
