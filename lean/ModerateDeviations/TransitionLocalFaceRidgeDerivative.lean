import ModerateDeviations.TransitionLocalFaceDerivatives
import RectangleCLTArxivV1.SupplementalHRidgeRegularity

/-! Differentiation of genuine pair sections, with their residual Jacobian. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

/-- Local regularity of the hard event restricted to one ridge. -/
def LocalFaceRidgeRegularity {m r : ℕ} (u : Fin m → Vector r)
    (b : Vector m) (j l : Fin m) : Prop :=
  let e := thresholdPairBisector u j l
  let f := thresholdPairDifference u j l
  LocalFiniteThresholdRegularity ((Finset.univ.erase j).erase l)
    (hardPairResidualNormals u e f)
    (hardPairResidualLevels u b e f (thresholdPairFirstLevel u b j l) (thresholdPairSecondLevel u b j l))

/-- Only nonparallel pairs need ridge regularity in the third derivative. -/
def LocalFacePairResidualRegularity {m r : ℕ} (u : Fin m → Vector r) (b : Vector m) : Prop :=
  ∀ j l, projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0 →
    projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0 →
    LocalFaceRidgeRegularity u b j l

/-- The third-boundary density obtained by fixing the first two faces,
including the first pair's inverse Gram Jacobian. -/
def localFaceTripleDensity {m r : ℕ} (u : Fin m → Vector r)
    (b : Vector m) (j l k : Fin m) : ℝ :=
  hardGaussianPairThirdBoundaryDensity ((Finset.univ.erase j).erase l) u b
    (thresholdPairBisector u j l) (thresholdPairDifference u j l)
    (thresholdPairFirstLevel u b j l) (thresholdPairSecondLevel u b j l) k /
      Real.sqrt (1 - faceDot (u j) (u l) ^ 2)

/-- Three terms give the derivative of the two-face density: the
marginal Gaussian derivative and each shifted inactive threshold. -/
theorem hasDerivAt_localFace_ridge_add {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m) (j l : Fin m)
    (hu : vectorNormSq (u j) = 1) (hv : vectorNormSq (u l) = 1)
    (hreg : LocalFaceRidgeRegularity u b j l) :
    let e := thresholdPairBisector u j l
    let f := thresholdPairDifference u j l
    let a := thresholdPairFirstLevel u b j l
    let d := thresholdPairSecondLevel u b j l
    let A := thresholdPairFirstLevel u w j l
    let D := thresholdPairSecondLevel u w j l
    HasDerivAt (fun t : ℝ => hardGaussianRidgeDensity u (b + t • w) j l)
      (-(a * A + d * D) * hardGaussianRidgeDensity u b j l +
        ∑ k, (w k - A * faceDot (u k) e - D * faceDot (u k) f) *
          localFaceTripleDensity u b j l k) 0 := by
  intro e f a d A D
  let J := Real.sqrt (1 - faceDot (u j) (u l) ^ 2)
  let S := (Finset.univ.erase j).erase l
  let v := hardPairResidualNormals u e f
  let level (t : ℝ) : Vector m := hardPairResidualLevels u (b + t • w) e f (a + t * A) (d + t * D)
  let W : Vector m := fun k => w k - A * faceDot (u k) e - D * faceDot (u k) f
  have hOrtho : faceDot e f = 0 := thresholdPair_frame_orthogonal u j l hu hv
  have hA (t : ℝ) : thresholdPairFirstLevel u (b + t • w) j l = a + t * A := by
    dsimp [a, A, thresholdPairFirstLevel]
    ring
  have hD (t : ℝ) : thresholdPairSecondLevel u (b + t • w) j l = d + t * D := by
    dsimp [d, D, thresholdPairSecondLevel]
    ring
  have hlev (t : ℝ) (k : Fin m) : level t k = level 0 k + t * W k := by
    simp only [level, hardPairResidualLevels, Pi.add_apply, Pi.smul_apply, smul_eq_mul, W, zero_mul, add_zero]
    ring
  have hLevel : HasDerivAt level W 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    rw [show (fun t => level t k) = (fun t => level 0 k + t * W k) from funext (fun t => hlev t k)]
    simpa using (hasDerivAt_const 0 (level 0 k)).add ((hasDerivAt_id 0).mul_const (W k))
  have hreg' : LocalFiniteThresholdRegularity S v (level 0) := by
    simpa only [level, zero_smul, add_zero, zero_mul] using hreg
  have hCDF := (hasFDerivAt_gaussianFiniteThresholdCDF_of_slack S v (level 0) hreg').comp_hasDerivAt 0 hLevel
  have ha : HasDerivAt (fun t : ℝ => a + t * A) A 0 := by
    simpa using (hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const A)
  have hd : HasDerivAt (fun t : ℝ => d + t * D) D 0 := by
    simpa using (hasDerivAt_const 0 d).add ((hasDerivAt_id 0).mul_const D)
  have hPdfA := (hasDerivAt_standardRealGaussian_density a).comp_of_eq 0 ha (by simp)
  have hPdfD := (hasDerivAt_standardRealGaussian_density d).comp_of_eq 0 hd (by simp)
  have hPdf := (hPdfA.mul hPdfD).div_const J
  have hValue (t : ℝ) : hardGaussianRidgeDensity u (b + t • w) j l =
      (gaussianPDFReal 0 1 (a + t * A) * gaussianPDFReal 0 1 (d + t * D) / J) *
        gaussianFiniteThresholdCDF S v (level t) := by
    rw [hardGaussianRidgeDensity, hA, hD]
    congr 1
    rw [← hardGaussianPairSectionProbability_eq_residual_CDF S _ _ _ _ _ _ hOrtho]
    unfold hardGaussianPairSectionProbability
    let gmap := gaussianPairSectionPoint e f (a + t * A) (d + t * D)
    let P := gmap ⁻¹' gaussianFiniteThresholdEvent S u (b + t • w)
    have hP : MeasurableSet P :=
      (measurableSet_gaussianFiniteThresholdEvent _ _ _).preimage (measurable_gaussianPairSectionPoint _ _ _ _)
    rw [show (fun g => (gaussianFiniteThresholdEvent S u (b + t • w)).indicator (fun _ => (1 : ℝ))
        (gmap g)) = P.indicator (fun _ => 1) by rfl,
      integral_indicator_const _ hP, smul_eq_mul, mul_one]
    apply congrArg (fun Q : Set (Vector (n + 1)) => (standardGaussian (n + 1)).real Q)
    ext g
    simp only [P, preimage, mem_setOf_eq, gaussianFiniteThresholdEvent, S, Finset.mem_erase,
      Finset.mem_univ, and_true, and_imp, gmap, gaussianPairBase, hA, hD]
    tauto
  have hBase : hardGaussianRidgeDensity u b j l =
      (gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 d / J) * gaussianFiniteThresholdCDF S v (level 0) := by
    simpa only [zero_smul, add_zero, zero_mul] using hValue 0
  have hThird (k : Fin m) : localFaceTripleDensity u b j l k =
      (gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 d / J) *
        gaussianFiniteThresholdFirst S v (level 0) k := by
    simp only [localFaceTripleDensity, hardGaussianPairThirdBoundaryDensity, level, zero_smul,
      add_zero, zero_mul]
    dsimp only [a, d, e, f, J, S, v]
    ring
  rw [show (fun t : ℝ => hardGaussianRidgeDensity u (b + t • w) j l) =
      (fun t => (gaussianPDFReal 0 1 (a + t * A) * gaussianPDFReal 0 1 (d + t * D) / J) *
        gaussianFiniteThresholdCDF S v (level t)) from funext hValue]
  have hdTotal := hPdf.mul hCDF
  convert hdTotal using 1
  simp only [Function.comp_apply, zero_mul, add_zero, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hBase]
  simp_rw [hThird]
  have hSum : (∑ k, (w k - A * faceDot (u k) e - D * faceDot (u k) f) *
      ((gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 d / J) *
        gaussianFiniteThresholdFirst S v (level 0) k)) =
      (gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 d / J) *
        (∑ k, gaussianFiniteThresholdFirst S v (level 0) k * W k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [W]
    ring
  rw [hSum]
  ring

/-- The infinitesimal change in a genuine off-diagonal second derivative. -/
def localFaceResidualDensitySlope {m r : ℕ} (u : Fin m → Vector r)
    (b w : Vector m) (j l : Fin m) : ℝ :=
  let e := thresholdPairBisector u j l
  let f := thresholdPairDifference u j l
  let a := thresholdPairFirstLevel u b j l
  let d := thresholdPairSecondLevel u b j l
  let A := thresholdPairFirstLevel u w j l
  let D := thresholdPairSecondLevel u w j l
  (-(a * A + d * D) * hardGaussianRidgeDensity u b j l +
    ∑ k, (w k - A * faceDot (u k) e - D * faceDot (u k) f) * localFaceTripleDensity u b j l k)

/-- The full first-residual regularity requirement is open in the actual
threshold coordinates. -/
theorem localFace_residualRegularity_isOpen {m r : ℕ} (u : Fin m → Vector r) :
    IsOpen {b | ∀ j, ResidualThresholdRegularity u b j} := by
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro j
  apply (localFiniteThresholdRegularity_isOpen _ _).preimage
  change Continuous (fun b : Vector m => fun l : Fin m => b l - b j * faceDot (u l) (u j))
  fun_prop

/-- Every residual density, including an opposite or repeated pair,
has the exact directional derivative in the original threshold vector. -/
theorem hasDerivAt_localFace_residualDensity_add {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m) (j l : Fin m)
    (hu : ∀ j, vectorNormSq (u j) = 1)
    (hreg : ∀ j, ResidualThresholdRegularity u b j)
    (hPair : LocalFacePairResidualRegularity u b) :
    HasDerivAt (fun t : ℝ => hardFacetResidualDensity u (b + t • w) j l)
      (localFaceResidualDensitySlope u b w j l) 0 := by
  classical
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, ResidualThresholdRegularity u (b + t • w) j := by
    have hC : Continuous (fun t : ℝ => b + t • w) := by fun_prop
    have h := (localFace_residualRegularity_isOpen u).mem_nhds hreg
    have hAt : Tendsto (fun t : ℝ => b + t • w) (𝓝 0) (𝓝 b) := by
      simpa only [zero_smul, add_zero] using (hC.continuousAt (x := (0 : ℝ))).tendsto
    exact hAt.eventually h
  by_cases hp : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0
  · by_cases hm : projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0
    · have hjl : j ≠ l := fun h => hm (by simp [h])
      refine (hasDerivAt_localFace_ridge_add u b w j l (hu j) (hu l) (hPair j l hp hm)).congr_of_eventuallyEq ?_
      filter_upwards [hn] with t ht
      exact hardFacetResidualDensity_eq_ridgeDensity u (b + t • w) j l hjl (hu j) (hu l) hp hm (ht j)
    · have hZero := (gaussianNormalProjection_pair_zero_of_parallel_unit u j l (hu j) (hu l)
        (Or.inr (not_not.mp hm))).1
      have hc : faceDot (u j) (u l) = 1 := by
        have hEq : u j = u l := by
          ext k
          exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z k) (sub_eq_zero.mp (not_not.mp hm))
        rw [← hEq]
        simpa only [faceDot, vectorNormSq, pow_two] using hu j
      have hSlope : localFaceResidualDensitySlope u b w j l = 0 := by
        simp [localFaceResidualDensitySlope, hardGaussianRidgeDensity, localFaceTripleDensity, hc]
      rw [hSlope]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hn] with t ht
      by_cases hjl : j = l
      · subst l
        unfold hardFacetResidualDensity
        rw [gaussianFiniteThresholdFirst_outside _ _ _ _ (by simp), mul_zero]
      · have hs := ((ht j l (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ _⟩)).1).resolve_left
          (not_not.mpr hZero)
        exact hardFacetResidualDensity_zero_of_parallel_slack u _ j l hjl hZero hs
  · have hZero := (gaussianNormalProjection_pair_zero_of_parallel_unit u j l (hu j) (hu l)
      (Or.inl (not_not.mp hp))).1
    have hc : faceDot (u j) (u l) = -1 := by
      have hEq : u l = -u j := by
        ext k
        have hk := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z k) (not_not.mp hp)
        change u j k + u l k = 0 at hk
        change u l k = -u j k
        linarith
      rw [hEq, show (-u j) = (-1 : ℝ) • u j by simp, threshold_faceDot_smul_right]
      have hSelf : faceDot (u j) (u j) = 1 := by simpa only [faceDot, vectorNormSq, pow_two] using hu j
      rw [hSelf, mul_one]
    have hSlope : localFaceResidualDensitySlope u b w j l = 0 := by
      simp [localFaceResidualDensitySlope, hardGaussianRidgeDensity, localFaceTripleDensity, hc]
    rw [hSlope]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with t ht
    by_cases hjl : j = l
    · subst l
      unfold hardFacetResidualDensity
      rw [gaussianFiniteThresholdFirst_outside _ _ _ _ (by simp), mul_zero]
    · have hs := ((ht j l (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ _⟩)).1).resolve_left
        (not_not.mpr hZero)
      exact hardFacetResidualDensity_zero_of_parallel_slack u _ j l hjl hZero hs

/-- The complete third derivative formula, expressed by differentiating
each Hessian entry in a prescribed threshold direction. -/
theorem hasDerivAt_localFace_mixed_add {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m) (j l : Fin m)
    (hu : ∀ j, vectorNormSq (u j) = 1)
    (hreg : ∀ j, ResidualThresholdRegularity u b j)
    (hPair : LocalFacePairResidualRegularity u b) :
    HasDerivAt (fun t : ℝ => gaussianThresholdMixed u (b + t • w) j l)
      (if j = l then
        -w j * gaussianThresholdFirst u b j - b j * (∑ k, localFaceHessianEntry u b j k * w k) -
          ∑ k, faceDot (u k) (u j) * localFaceResidualDensitySlope u b w j k
      else localFaceResidualDensitySlope u b w j l) 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, ResidualThresholdRegularity u (b + t • w) j := by
    have hC : Continuous (fun t : ℝ => b + t • w) := by fun_prop
    have h := (localFace_residualRegularity_isOpen u).mem_nhds hreg
    have hAt : Tendsto (fun t : ℝ => b + t • w) (𝓝 0) (𝓝 b) := by
      simpa only [zero_smul, add_zero] using (hC.continuousAt (x := (0 : ℝ))).tendsto
    exact hAt.eventually h
  by_cases hjl : j = l
  · subst l
    rw [if_pos rfl]
    have hW : HasDerivAt (fun t : ℝ => b + t • w) w 0 := by
      apply hasDerivAt_pi.mpr
      intro k
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, one_mul] using
        (hasDerivAt_const 0 (b k)).add ((hasDerivAt_id (0 : ℝ)).mul_const (w k))
    have hFirst := (hasFDerivAt_localFace_first u b j (hu j)
      (localFace_thresholdRegularity_of_residual hreg) (hreg j)).comp_hasDerivAt_of_eq 0 hW (by simp)
    have hCoord : HasDerivAt (fun t : ℝ => (b + t • w) j) (w j) 0 :=
      hasDerivAt_pi.mp hW j
    have hSum := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
      (hasDerivAt_localFace_residualDensity_add u b w j k hu hreg hPair).const_mul (faceDot (u k) (u j)))
    have hMix := (hCoord.neg.mul hFirst).sub hSum
    have hMix' : HasDerivAt (fun t : ℝ => localFaceHessianEntry u (b + t • w) j j)
        (-w j * gaussianThresholdFirst u b j - b j * (∑ k, localFaceHessianEntry u b j k * w k) -
          ∑ k, faceDot (u k) (u j) * localFaceResidualDensitySlope u b w j k) 0 := by
      convert hMix using 1
      · funext t
        simp only [localFaceHessianEntry, if_true, Function.comp_apply]
      · simp only [Function.comp_apply, zero_smul, add_zero, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring
    refine hMix'.congr_of_eventuallyEq ?_
    filter_upwards [hn] with t hT
    exact gaussianThresholdMixed_eq_localFaceHessianEntry u _ j j (hu j)
      (localFace_thresholdRegularity_of_residual hT) (hT j)
  · rw [if_neg hjl]
    refine (hasDerivAt_localFace_residualDensity_add u b w j l hu hreg hPair).congr_of_eventuallyEq ?_
    filter_upwards [hn] with t hT
    rw [gaussianThresholdMixed_eq_localFaceHessianEntry u _ j l (hu j)
      (localFace_thresholdRegularity_of_residual hT) (hT j), localFaceHessianEntry, if_neg hjl]

/-- The directional formula gives an actual third coordinate derivative
with repetitions allowed. -/
theorem hasDerivAt_localFace_third {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l k : Fin m)
    (hu : ∀ j, vectorNormSq (u j) = 1)
    (hreg : ∀ j, ResidualThresholdRegularity u b j)
    (hPair : LocalFacePairResidualRegularity u b) :
    let w : Vector m := Pi.single k 1
    HasDerivAt (fun t : ℝ => gaussianThresholdMixed u (Function.update b k t) j l)
      (if j = l then
        -w j * gaussianThresholdFirst u b j - b j * (∑ p, localFaceHessianEntry u b j p * w p) -
          ∑ p, faceDot (u p) (u j) * localFaceResidualDensitySlope u b w j p
      else localFaceResidualDensitySlope u b w j l) (b k) := by
  intro w
  have hInner : HasDerivAt (fun t : ℝ => t - b k) 1 (b k) := (hasDerivAt_id (b k)).sub_const _
  have h := (hasDerivAt_localFace_mixed_add u b w j l hu hreg hPair).comp_of_eq (b k) hInner (sub_self _).symm
  convert h using 1
  · funext t
    change gaussianThresholdMixed u (Function.update b k t) j l =
      gaussianThresholdMixed u (b + (t - b k) • w) j l
    congr 1
    funext p
    by_cases hp : p = k
    · subst p
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, w, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    · simp only [Function.update_of_ne hp, Pi.add_apply, Pi.smul_apply, w, Pi.single_eq_of_ne hp,
        smul_eq_mul, mul_zero, add_zero]
  · ring

end

end ModerateDeviations
