import ModerateDeviations.HazardFaces
import RectangleCLTArxivV1.SupplementalHActualFacetRegularity
import RectangleCLTArxivV1.SupplementalHResidualPairMass

/-! Genuine Gaussian threshold derivatives near a positive signed rectangle. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

/-- A positive signed rectangle has strict interior and each face has
a witness whenever the underlying unsigned factor is onto. -/
theorem localFace_coordinate_witnesses {d m r : ℕ}
    (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ) (b : Vector m)
    (honto : Function.Surjective (fun z : Vector r => fun j => faceDot (U j) z))
    (hs : ∀ j, |s j| = 1) (hi : Function.Injective (fun j => (i j, s j)))
    (hb : ∀ j, 0 < b j) :
    let u := fun j => s j • U (i j)
    HasStrictFacetInterior u b ∧ HasIrredundantFacetWitnesses u b := by
  intro u
  constructor
  · exact ⟨0, fun j => by simpa only [faceDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using hb j⟩
  · intro j
    let y : Vector d := fun k => if k = i j then s j * (b j + 1) else 0
    obtain ⟨z, hz⟩ := honto y
    have he (k : Fin m) : faceDot (u k) z = s k * y (i k) := by
      rw [show u k = s k • U (i k) from rfl, threshold_faceDot_smul_left]
      exact congrArg (fun x : ℝ => s k * x) (congrFun hz (i k))
    have hsq : s j * s j = 1 := by
      rw [← pow_two, ← sq_abs, hs, one_pow]
    refine ⟨z, ?_, ?_⟩
    · intro k hkj
      rw [he]
      by_cases hcoord : i k = i j
      · have hsign : s k = -s j := by
          rcases abs_eq_abs.mp ((hs k).trans (hs j).symm) with h | h
          · exact False.elim (hkj (hi (Prod.ext hcoord h)))
          · exact h
        rw [show y (i k) = s j * (b j + 1) by simp only [y, if_pos hcoord],
          hsign, ← mul_assoc, neg_mul, hsq, neg_one_mul]
        linarith only [hb j, hb k]
      · rw [show y (i k) = 0 by simp only [y, if_neg hcoord], mul_zero]
        exact (hb k).le
    · rw [he, show y (i j) = s j * (b j + 1) by simp only [y, if_pos rfl], ← mul_assoc, hsq, one_mul]
      linarith

/-- Regularity of all one-normal sections follows from the regularity
of the corresponding residual threshold families. -/
theorem localFace_thresholdRegularity_of_residual {m r : ℕ} {u : Fin m → Vector r}
    {b : Vector m} (hreg : ∀ j, ResidualThresholdRegularity u b j) :
    LocalThresholdRegularity u b :=
  fun j l hlj => (hreg j l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ _⟩)).1

/-- The coefficients of the derivative of a genuine Gaussian facet density. -/
def localFaceHessianEntry {m r : ℕ} (u : Fin m → Vector r)
    (b : Vector m) (j l : Fin m) : ℝ :=
  if j = l then
    -b j * gaussianThresholdFirst u b j -
      ∑ k, faceDot (u k) (u j) * hardFacetResidualDensity u b j k
  else hardFacetResidualDensity u b j l

/-- A first threshold derivative is differentiable in all threshold
directions at a locally regular signed rectangle. -/
theorem hasFDerivAt_localFace_first {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j : Fin m)
    (hu : vectorNormSq (u j) = 1) (hlocal : LocalThresholdRegularity u b)
    (hreg : ResidualThresholdRegularity u b j) :
    HasFDerivAt (fun c => gaussianThresholdFirst u c j)
      (∑ l, localFaceHessianEntry u b j l •
        (ContinuousLinearMap.proj l : Vector m →L[ℝ] ℝ)) b := by
  let s := Finset.univ.erase j
  let v := gaussianThresholdResidualNormals u j
  let ρ : Vector m := fun k => faceDot (u k) (u j)
  let T : Vector m →L[ℝ] Vector m :=
    ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj k - ρ k • ContinuousLinearMap.proj j)
  have hT (c : Vector m) (k : Fin m) : T c k = c k - c j * ρ k := by
    simp [T, mul_comm]
  have hTb : T b = gaussianThresholdResidualLevels u b j := by
    funext k
    exact hT b k
  have hreg' : LocalFiniteThresholdRegularity s v (T b) := by rwa [hTb]
  have hCdf := (hasFDerivAt_gaussianFiniteThresholdCDF_of_slack s v (T b) hreg').comp b T.hasFDerivAt
  have hPdf := (hasDerivAt_standardRealGaussian_density (b j)).hasFDerivAt.comp b
    (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ).hasFDerivAt
  have hDer := hPdf.mul hCdf
  have hn : ∀ᶠ c in 𝓝 b, LocalThresholdRegularity u c :=
    (localThresholdRegularity_isOpen u).mem_nhds hlocal
  have hEq : (fun c => gaussianPDFReal 0 1 (c j) * gaussianFiniteThresholdCDF s v (T c)) =ᶠ[𝓝 b]
      fun c => gaussianThresholdFirst u c j := by
    filter_upwards [hn] with c hc
    rw [gaussianThresholdFirst_eq_section_of_slack u c j hu (hc j)]
    congr 1
    apply congrArg (gaussianFiniteThresholdCDF s v)
    funext k
    exact hT c k
  have hDer' := hDer.congr_of_eventuallyEq hEq.symm
  convert hDer' using 1
  ext w
  have hDj : hardFacetResidualDensity u b j j = 0 := by
    unfold hardFacetResidualDensity
    rw [gaussianFiniteThresholdFirst_outside _ _ _ _ (by simp), mul_zero]
  have hVal : gaussianPDFReal 0 1 (b j) * gaussianFiniteThresholdCDF s v (T b) =
      gaussianThresholdFirst u b j := by
    rw [gaussianThresholdFirst_eq_section_of_slack u b j hu (hlocal j), hTb]
    rfl
  have hD (k : Fin m) :
      gaussianPDFReal 0 1 (b j) * gaussianFiniteThresholdFirst s v (T b) k =
        hardFacetResidualDensity u b j k := by
    rw [hTb]
    rfl
  have hEntry (l : Fin m) :
      localFaceHessianEntry u b j l * w l =
        hardFacetResidualDensity u b j l * w l +
          (if l = j then
            (-b j * gaussianThresholdFirst u b j -
              ∑ k, faceDot (u k) (u j) * hardFacetResidualDensity u b j k) * w j else 0) := by
    by_cases h : l = j
    · subst l
      simp [localFaceHessianEntry, hDj]
    · simp [localFaceHessianEntry, h, Ne.symm h]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
  rw [Finset.sum_congr rfl (fun l _ => hEntry l), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- Collect the marginal density and residual Jacobians.
  simp only [Function.comp_apply, ContinuousLinearMap.proj_apply]
  have hSum : gaussianPDFReal 0 1 (b j) *
      (∑ k, gaussianFiniteThresholdFirst s v (T b) k * T w k) =
        (∑ k, hardFacetResidualDensity u b j k * w k) -
          (∑ k, faceDot (u k) (u j) * hardFacetResidualDensity u b j k) * w j := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hT, ← mul_assoc, hD]
    dsimp only [ρ]
    ring
  rw [hSum, ← hVal]
  ring

/-- The mixed entry is the actual second coordinate derivative,
including the repeated threshold derivative. -/
theorem hasDerivAt_localFace_second {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l : Fin m)
    (hu : vectorNormSq (u j) = 1) (hlocal : LocalThresholdRegularity u b)
    (hreg : ResidualThresholdRegularity u b j) :
    HasDerivAt (fun t => gaussianThresholdFirst u (Function.update b l t) j)
      (localFaceHessianEntry u b j l) (b l) := by
  let e : Vector m := fun k => if k = l then 1 else 0
  have hp : HasDerivAt (fun t => Function.update b l t) e (b l) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases h : k = l
    · subst k
      simpa [e, Function.update_self] using hasDerivAt_id (b l)
    · simpa [e, h, Function.update_of_ne h] using hasDerivAt_const (b l) (b k)
  have h := (hasFDerivAt_localFace_first u b j hu hlocal hreg).comp_hasDerivAt_of_eq
    (b l) hp (by simp)
  simpa [ContinuousLinearMap.sum_apply, e, mul_ite, smul_eq_mul] using h

theorem gaussianThresholdMixed_eq_localFaceHessianEntry {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l : Fin m)
    (hu : vectorNormSq (u j) = 1) (hlocal : LocalThresholdRegularity u b)
    (hreg : ResidualThresholdRegularity u b j) :
    gaussianThresholdMixed u b j l = localFaceHessianEntry u b j l :=
  (hasDerivAt_localFace_second u b j l hu hlocal hreg).deriv

end

end ModerateDeviations
