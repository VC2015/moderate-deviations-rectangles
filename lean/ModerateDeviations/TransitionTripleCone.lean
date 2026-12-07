import RectangleCLTArxivV1.SupplementalHTripleTransportModelFamily
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A Gaussian mass lower bound on the positive three-normal cone. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Metric Matrix RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4
open scoped BigOperators InnerProductSpace Matrix

private abbrev TripleSpace := EuclideanSpace ℝ (Fin 3)

private theorem transitionTriple_cone_volume_parallelepiped (e : Basis (Fin 3) ℝ TripleSpace)
    {s : ℝ} (hs : 0 ≤ s) :
    let D := parallelepiped (fun i => s • e i)
    volume.real (D \ {0}) = s ^ 3 *
      |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => e i)| := by
  let o := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := parallelepiped (fun i => s • e i)
  have hD : D \ ({0} : Set TripleSpace) =ᵐ[volume] D := by
    have hzero : ∀ᵐ y : TripleSpace ∂volume, y ≠ 0 := by simp [ae_iff]
    filter_upwards [hzero] with y hy
    apply propext
    change (y ∈ D ∧ y ∉ ({0} : Set TripleSpace)) ↔ y ∈ D
    simp [hy]
  change volume.real (D \ {0}) = s ^ 3 * |o.toBasis.det fun i => e i|
  rw [Measure.real, measure_congr hD, ← o.addHaar_eq_volume, Measure.addHaar_parallelepiped,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  have hScale := o.toBasis.det.toMultilinearMap.map_smul_univ (fun _ => s) (fun i => e i)
  change o.toBasis.det (fun i => s • e i) = _ at hScale
  rw [hScale]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hs _)]
  rfl

/-- A constant-radius, positive coefficient cube gives a direct lower bound
for the rank-three Gaussian cone integral. The squared norm of the section
point can be arbitrary. Only its inner products with the original unit
normals enter the Gaussian density ratio. -/
theorem transitionTriple_cone_gaussian_fiber_lower
    (e : Basis (Fin 3) ℝ TripleSpace) (he : ∀ i, ‖e i‖ = 1)
    (Z : TripleSpace) {R : ℝ} (hR : 1 ≤ R) (hb : ∀ i, ⟪Z, e i⟫_ℝ ≤ R) :
    Real.exp (-1) * (1 / (16 * R)) ^ 3 *
        |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => e i)| *
        tripleEuclideanDensity Z ≤
      ∫ y in (trihedralGeneratedCone e ∩ ball 0 (1 / (4 * R))) \ {0},
        tripleEuclideanDensity (Z + y) := by
  let s := 1 / (16 * R)
  let D := parallelepiped (fun i => s • e i)
  let E := (trihedralGeneratedCone e ∩ ball 0 (1 / (4 * R))) \ ({0} : Set TripleSpace)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s * R = 1 / 16 := by dsimp [s]; field_simp; ring
  have hCompact : IsCompact D := by
    unfold D parallelepiped
    exact isCompact_Icc.image (continuous_finset_sum _ (fun i _ => (continuous_apply i).smul continuous_const))
  have hK (y : TripleSpace) (hy : y ∈ D) :
      y ∈ trihedralGeneratedCone e ∧ ‖y‖ ≤ 3 * s ∧ ⟪Z, y⟫_ℝ ≤ 3 / 16 := by
    obtain ⟨a, ha, hay⟩ := (mem_parallelepiped_iff _ _).mp hy
    have ha₀ (i : Fin 3) : 0 ≤ a i := ha.1 i
    have ha₁ (i : Fin 3) : a i ≤ 1 := ha.2 i
    have hCoe : y = ∑ i, (a i * s) • e i := by simpa only [smul_smul] using hay
    refine ⟨⟨fun i => a i * s, fun i => mul_nonneg (ha₀ i) hs.le, hCoe⟩, ?_, ?_⟩
    · rw [hCoe]
      calc
        _ ≤ ∑ i : Fin 3, ‖(a i * s) • e i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 3, s := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, he i, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha₀ i) hs.le)]
          simpa only [one_mul] using (mul_le_mul_of_nonneg_right (ha₁ i) hs.le)
        _ = _ := by simp [nsmul_eq_mul]
    · rw [hCoe, inner_sum]
      calc
        _ ≤ ∑ _i : Fin 3, s * R := Finset.sum_le_sum fun i _ => by
          rw [real_inner_smul_right]
          have h := mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (ha₀ i) hs.le)
          refine h.trans ?_
          rw [mul_assoc]
          simpa only [one_mul] using (mul_le_mul_of_nonneg_right (ha₁ i) (mul_nonneg hs.le hR₀.le))
        _ = _ := by simp [hsR, nsmul_eq_mul]; norm_num
  have hsBall : 3 * s < 1 / (4 * R) := by
    dsimp only [s]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity : 0 < 16 * R) (by positivity : 0 < 4 * R)]
    linarith only [hR₀]
  have hSub : D \ ({0} : Set TripleSpace) ⊆ E := by
    intro y hy
    exact ⟨⟨(hK y hy.1).1, mem_ball_zero_iff.mpr ((hK y hy.1).2.1.trans_lt hsBall)⟩, hy.2⟩
  have hsSmall : 3 * s ≤ 1 / 4 := hsBall.le.trans
    ((div_le_iff₀ (show 0 < 4 * R by positivity)).mpr (by linarith only [hR]))
  have hDensity (y : TripleSpace) (hy : y ∈ D \ ({0} : Set TripleSpace)) :
      Real.exp (-1) * tripleEuclideanDensity Z ≤ tripleEuclideanDensity (Z + y) := by
    have hSmall := (hK y hy.1).2.1.trans hsSmall
    have hSq := pow_le_pow_left₀ (norm_nonneg y) hSmall 2
    have hInner := (hK y hy.1).2.2
    have hNorm : ‖Z + y‖ ^ 2 = ‖Z‖ ^ 2 + 2 * ⟪Z, y⟫_ℝ + ‖y‖ ^ 2 :=
      norm_add_sq_real _ _
    unfold tripleEuclideanDensity RectangleCLT.Companion.SignedSurface.gaussianKernel
    rw [mul_left_comm, ← Real.exp_add, hNorm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith only [hSq, hInner])
  have hDM : MeasurableSet (D \ {0}) := hCompact.measurableSet.diff (measurableSet_singleton _)
  have hFinite : volume (D \ ({0} : Set TripleSpace)) ≠ ⊤ :=
    ne_of_lt ((measure_mono diff_subset).trans_lt hCompact.measure_lt_top)
  have hInt : IntegrableOn (fun y => tripleEuclideanDensity (Z + y)) (D \ {0}) := by
    exact ((continuous_tripleEuclideanDensity.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      hCompact).mono_set diff_subset
  have hIntE : IntegrableOn (fun y => tripleEuclideanDensity (Z + y)) E := by
    have hCont := continuous_tripleEuclideanDensity.comp (continuous_const.add continuous_id :
      Continuous (fun y : TripleSpace => Z + y))
    refine (hCont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : TripleSpace) (1 / (4 * R)))).mono_set ?_
    intro y hy
    exact ball_subset_closedBall hy.1.2
  have hCst := setIntegral_mono_on (integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr hFinite))) hInt hDM hDensity
  rw [setIntegral_const, smul_eq_mul, transitionTriple_cone_volume_parallelepiped e hs.le] at hCst
  calc
    _ = (s ^ 3 * |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => e i)|) *
        (Real.exp (-1) * tripleEuclideanDensity Z) := by dsimp only [s]; ring
    _ ≤ ∫ y in D \ {0}, tripleEuclideanDensity (Z + y) := by
      simpa only [D] using hCst
    _ ≤ _ := setIntegral_mono_set hIntE (ae_of_all _ (fun y => tripleEuclideanDensity_nonneg _))
      hSub.eventuallyLE

/-- A constant-radius outward tube pays for the exact strict rank-three
Gaussian face section with its normal cube Jacobian. -/
theorem transitionTriple_section_mass_le_outwardTube {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (F : Fin 3 → Fin m)
    (hi : LinearIndependent ℝ (fun i => u (F i)))
    (hu : ∀ i, vectorNormSq (u (F i)) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hb : ∀ i, b (F i) ≤ R) :
    let e := tripleIncidenceTransportBasis u F hi hu
    let L := tripleIncidenceTransportIsometry u F hi hu
    let Z := tripleIncidenceTransportPoint u b F
    let s := Finset.univ \ tripleFaceActive (tripleIncidenceTransportTuple u F hi)
    let A := {g | ∀ k ∈ s, faceDot (u k) (tripleTransportSection L Z g) < b k}
    (Real.exp (-1) * (1 / (16 * R)) ^ 3 *
      |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => e i)| *
      tripleEuclideanDensity Z) * (standardGaussian (n + 1)).real A ≤
      (standardGaussian (n + 1)).real
        (tripleIncidenceTransportEvent u b F hi hu (fun _ => R)) := by
  intro e L Z s A
  let C := trihedralGeneratedCone e
  let D := (C ∩ ball 0 (1 / (4 * R))) \ ({0} : Set TripleSpace)
  let E := tripleIncidenceTransportEvent u b F hi hu (fun _ => R)
  let f := E.indicator (fun _ => (1 : ℝ))
  let w := Real.exp (-1) * (1 / (16 * R)) ^ 3 *
    |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => e i)| *
    tripleEuclideanDensity Z
  let μ := standardGaussian (n + 1)
  have hC := tripleIncidenceTransport_cone_measurableSet u F hi hu
  have hD : MeasurableSet D := (hC.inter measurableSet_ball).diff (measurableSet_singleton _)
  have hE : MeasurableSet E := tripleIncidenceTransportEvent_measurableSet u b F hi hu _ continuous_const
  have hF : Measurable f := measurable_const.indicator hE
  have hf : Integrable f μ := (integrable_const _).indicator hE
  have hf₀ (g : Vector (n + 1)) : 0 ≤ f g := indicator_nonneg (fun _ _ => zero_le_one) g
  have hProd := (tripleTransportSection_measurePreserving L).integrable_comp hF.aestronglyMeasurable |>.mpr hf
  have hA : MeasurableSet A := by
    have hSec : Measurable (tripleTransportSection L Z) :=
      (measurable_tripleTransportSection L).comp (measurable_const.prodMk measurable_id)
    unfold A
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      measurableSet_lt ((measurable_thresholdDot _).comp hSec) measurable_const))
  have hSupport (i : Fin 3) : ⟪Z, e i⟫_ℝ ≤ R := by
    have h := tripleIncidenceTransport_supporting_levels u b F hi hu i
    change ⟪tripleIncidenceOriginalNormals u F i, L Z⟫_ℝ = _ at h
    rw [← tripleIncidenceTransportIsometry_basis u F hi hu i] at h
    change ⟪L (e i), L Z⟫_ℝ = _ at h
    rw [LinearIsometry.inner_map_map, real_inner_comm] at h
    exact h.trans_le (hb i)
  have hLower := transitionTriple_cone_gaussian_fiber_lower e
    (tripleIncidenceTransportBasis_norm u F hi hu) Z hR hSupport
  have hPoint : ∀ᵐ g ∂μ, A.indicator (fun _ => w) g ≤
      ∫ z, f (tripleTransportSection L z g) ∂tripleEuclideanGaussian := by
    filter_upwards [hProd.prod_left_ae] with g hg
    by_cases hgA : g ∈ A
    · rw [indicator_of_mem hgA]
      refine hLower.trans ?_
      simpa only [one_mul] using
        tripleEuclideanGaussian_integral_dominates_translated_fiber
          (fun z => f (tripleTransportSection L z g)) (fun _ => (1 : ℝ))
          (hF.comp ((measurable_tripleTransportSection L).comp (measurable_id.prodMk measurable_const)))
          hg (fun _ => hf₀ _) Z D hD (fun y hy => by
            have hMem := (tripleConeEvent_section L Z y (fun _ => R) u b s C g).mpr ⟨hgA, hy⟩
            exact indicator_of_mem (show tripleTransportSection L (Z + y) g ∈ E from hMem) _)
    · rw [indicator_of_not_mem hgA]
      exact integral_nonneg (fun _ => hf₀ _)
  have hBound := integral_mono_ae ((integrable_const w).indicator hA)
    hProd.integral_prod_right hPoint
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm, ← integral_prod_symm _ hProd] at hBound
  refine hBound.trans_eq ?_
  simp only [Function.comp_apply]
  rw [integral_tripleTransportSection L f hF, show f = E.indicator (fun _ => (1 : ℝ)) from rfl,
    integral_indicator_const _ hE, smul_eq_mul, mul_one]

end ModerateDeviations
