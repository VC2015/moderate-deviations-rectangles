import ModerateDeviations.EllipticalContrastExpectation
import RectangleCLT.GaussianNormalMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Polar factorization of the finite standard Gaussian measure. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set Metric
open scoped ENNReal BigOperators

noncomputable section

private theorem map_withDensity_comp_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {e : α → β} (he : MeasurableEmbedding e) (f : β → ℝ≥0∞) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [he.map_apply, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (he.measurable hs), ← lintegral_indicator hs, he.lintegral_map]
  rfl

/-- The density of the Euclidean standard Gaussian depends only on the radius. -/
def ellipticalGaussianRadialDensity (m : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹)^m * Real.exp (-(r^2)/2))

theorem measurable_ellipticalGaussianRadialDensity (m : ℕ) :
    Measurable (ellipticalGaussianRadialDensity m) := by
  unfold ellipticalGaussianRadialDensity
  fun_prop

private theorem gaussian_product_pdf_eq_radial {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ENNReal.ofReal (standardGaussianDensity m ((WithLp.equiv 2 (Fin m → ℝ)) x)) =
      ellipticalGaussianRadialDensity m ‖x‖ := by
  rw [ellipticalGaussianRadialDensity, PiLp.norm_sq_eq_of_L2]
  simp only [standardGaussianDensity, WithLp.equiv_pi_apply, Real.norm_eq_abs, sq_abs,
    gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Product standard Gaussian transported to the Euclidean space has a radial density. -/
theorem standardGaussian_map_euclidean_eq_radial (m : ℕ) :
    (standardGaussian m).map (WithLp.equiv 2 (Fin m → ℝ)).symm =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity
        (fun x => ellipticalGaussianRadialDensity m ‖x‖) := by
  let e := EuclideanSpace.measurableEquiv (Fin m)
  have he := (EuclideanSpace.volume_preserving_measurableEquiv (Fin m)).symm e
  rw [standardGaussian_eq_withDensity]
  change ((volume : Measure (Fin m → ℝ)).withDensity _).map e.symm = _
  rw [show (fun x => ENNReal.ofReal (standardGaussianDensity m x)) =
      (fun x : EuclideanSpace ℝ (Fin m) => ellipticalGaussianRadialDensity m ‖x‖) ∘ e.symm from
    funext fun x => (by simpa only [Function.comp_apply, e.apply_symm_apply] using
      gaussian_product_pdf_eq_radial (e.symm x))]
  rw [map_withDensity_comp_embedding volume e.symm.measurableEmbedding, he.map_eq]

private abbrev EllipticalEuclidean (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev EllipticalSphere (m : ℕ) := sphere (0 : EllipticalEuclidean m) 1
private abbrev PositiveRadius := Ioi (0 : ℝ)

private def gaussianSphereMeasure (m : ℕ) : Measure (EllipticalSphere m) :=
  (volume : Measure (EllipticalEuclidean m)).toSphere

private def gaussianPositiveRadialMeasure (m : ℕ) : Measure PositiveRadius :=
  (Measure.volumeIoiPow (Module.finrank ℝ (EllipticalEuclidean m) - 1)).withDensity
    (fun r => ellipticalGaussianRadialDensity m r.val)

private theorem gaussian_polar_reconstruct (m : ℕ) (hm : 0 < m) :
    ((gaussianSphereMeasure m).prod (gaussianPositiveRadialMeasure m)).map
      (fun z : EllipticalSphere m × PositiveRadius => z.2.val • z.1.val) =
      (standardGaussian m).map (WithLp.equiv 2 (Fin m → ℝ)).symm := by
  let X := EllipticalEuclidean m
  let vol : Measure X := volume
  let f : X → ℝ≥0∞ := fun x => ellipticalGaussianRadialDensity m ‖x‖
  let c : ({(0 : X)}ᶜ : Set X) → X := Subtype.val
  let e := homeomorphUnitSphereProd X
  let g : EllipticalSphere m × PositiveRadius → ℝ≥0∞ := fun z => ellipticalGaussianRadialDensity m z.2.val
  have hc : MeasurableEmbedding c := MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have he : MeasurableEmbedding e := e.measurableEmbedding
  have hpolar := vol.measurePreserving_homeomorphUnitSphereProd
  have hcomp : f ∘ c = g ∘ e := rfl
  have hraw : ((vol.comap c).withDensity (f ∘ c)).map c = vol.withDensity f := by
    rw [map_withDensity_comp_embedding _ hc, hc.map_comap, Subtype.range_coe]
    haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    haveI : Nontrivial X := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin m)))
    rw [restrict_compl_singleton]
  have hmap : ((vol.comap c).withDensity (f ∘ c)).map e =
      (gaussianSphereMeasure m).prod (gaussianPositiveRadialMeasure m) := by
    rw [hcomp, map_withDensity_comp_embedding _ he, hpolar.map_eq]
    symm
    exact prod_withDensity_right ((measurable_ellipticalGaussianRadialDensity m).comp measurable_subtype_coe)
  rw [standardGaussian_map_euclidean_eq_radial, ← hraw, ← hmap]
  change (((vol.comap c).withDensity (f ∘ c)).map e).map (c ∘ e.symm) = _
  rw [Measure.map_map (hc.measurable.comp e.symm.measurable) he.measurable]
  congr 1
  funext x
  exact congrArg c (e.symm_apply_apply x)

private theorem gaussianSphereMeasure_mass_ne_zero {m : ℕ} (hm : 0 < m) :
    gaussianSphereMeasure m univ ≠ 0 := by
  unfold gaussianSphereMeasure
  rw [Measure.toSphere_apply_univ,
    show Module.finrank ℝ (EllipticalEuclidean m) = m by simp [EllipticalEuclidean]]
  exact mul_ne_zero (by exact_mod_cast hm.ne')
    (measure_ball_pos (volume : Measure (EllipticalEuclidean m)) 0 zero_lt_one).ne'

private theorem gaussian_polar_normalized (m : ℕ) (hm : 0 < m) :
    let σ := gaussianSphereMeasure m
    let ρ := gaussianPositiveRadialMeasure m
    IsProbabilityMeasure ((σ univ)⁻¹ • σ) ∧
      IsProbabilityMeasure ((σ univ) • ρ) ∧
      ((σ univ)⁻¹ • σ).prod ((σ univ) • ρ) = σ.prod ρ := by
  let σ := gaussianSphereMeasure m
  let ρ := gaussianPositiveRadialMeasure m
  let α := σ univ
  haveI : IsFiniteMeasure σ := inferInstanceAs (IsFiniteMeasure
    ((volume : Measure (EllipticalEuclidean m)).toSphere))
  haveI : SigmaFinite (gaussianPositiveRadialMeasure m) := by
    unfold gaussianPositiveRadialMeasure
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  have hα₀ : α ≠ 0 := gaussianSphereMeasure_mass_ne_zero hm
  have hαt : α ≠ ∞ := measure_ne_top _ _
  have hmass : α * ρ univ = 1 := by
    have h := congrArg (fun μ : Measure (EllipticalEuclidean m) => μ univ)
      (gaussian_polar_reconstruct m hm)
    have hMeas : Measurable (fun z : EllipticalSphere m × PositiveRadius => z.2.val • z.1.val) := by
      fun_prop
    change ((σ.prod ρ).map _ ) univ = ((standardGaussian m).map _ ) univ at h
    rw [Measure.map_apply hMeas MeasurableSet.univ,
      Measure.map_apply (show Measurable (WithLp.equiv 2 (Fin m → ℝ)).symm from
        (EuclideanSpace.measurableEquiv (Fin m)).symm.measurable) MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ (μ := standardGaussian m),
      ← univ_prod_univ, Measure.prod_prod] at h
    exact h
  haveI : IsProbabilityMeasure (α⁻¹ • σ) := ⟨ENNReal.inv_mul_cancel hα₀ hαt⟩
  haveI : IsProbabilityMeasure (α • ρ) := ⟨hmass⟩
  refine ⟨inferInstance, inferInstance, ?_⟩
  refine Measure.prod_eq (fun s t _ _ => ?_)
  rw [Measure.prod_prod, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  change σ s * ρ t = (α⁻¹ * σ s) * (α * ρ t)
  calc
    _ = (α⁻¹ * α) * (σ s * ρ t) := by rw [ENNReal.inv_mul_cancel hα₀ hαt, one_mul]
    _ = _ := by ac_rfl

/-- The positive Gaussian radius, pushed from the polar radial measure to the real line. -/
def ellipticalGaussianRadiusLaw (m : ℕ) : Measure ℝ :=
  (((gaussianSphereMeasure m) univ) • gaussianPositiveRadialMeasure m).map
    (Subtype.val : PositiveRadius → ℝ)

theorem ellipticalGaussianRadiusLaw_isProbability {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (ellipticalGaussianRadiusLaw m) := by
  haveI := (gaussian_polar_normalized m hm).2.1
  exact isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem ellipticalUnitSphereLaw_isProbability {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (ellipticalUnitSphereLaw m) := by
  let σ := gaussianSphereMeasure m
  let θ : EllipticalSphere m → Vector m := fun x =>
    (WithLp.equiv 2 (Vector m)) x.val
  have hθ : Measurable θ := (EuclideanSpace.measurableEquiv (Fin m)).measurable.comp measurable_subtype_coe
  haveI := (gaussian_polar_normalized m hm).1
  change IsProbabilityMeasure ((σ univ)⁻¹ • σ.map θ)
  rw [← Measure.map_smul]
  exact isProbabilityMeasure_map hθ.aemeasurable

/-- The standard Gaussian is reconstructed from an independent positive radius and the
uniform angular law defined from Lebesgue surface measure. -/
theorem standardGaussian_eq_elliptical_polar {m : ℕ} (hm : 0 < m) :
    ((ellipticalGaussianRadiusLaw m).prod (ellipticalUnitSphereLaw m)).map
      (fun z : ℝ × Vector m => z.1 • z.2) = standardGaussian m := by
  let σ := gaussianSphereMeasure m
  let ρ := gaussianPositiveRadialMeasure m
  let ρ₁ := (σ univ) • ρ
  let σ₁ := (σ univ)⁻¹ • σ
  let θ : EllipticalSphere m → Vector m := fun x => (WithLp.equiv 2 (Vector m)) x.val
  let r : PositiveRadius → ℝ := Subtype.val
  let e := EuclideanSpace.measurableEquiv (Fin m)
  have ht : Measurable θ := e.measurable.comp measurable_subtype_coe
  have hr : Measurable r := measurable_subtype_coe
  have hsprob : IsProbabilityMeasure σ₁ := (gaussian_polar_normalized m hm).1
  have hrprob : IsProbabilityMeasure ρ₁ := (gaussian_polar_normalized m hm).2.1
  letI : IsFiniteMeasure σ₁ := ⟨hsprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure ρ₁ := ⟨hrprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  letI : SigmaFinite σ₁ := IsFiniteMeasure.toSigmaFinite σ₁
  letI : SigmaFinite ρ₁ := IsFiniteMeasure.toSigmaFinite ρ₁
  have hp : σ₁.prod ρ₁ = σ.prod ρ := (gaussian_polar_normalized m hm).2.2
  have hswap := Measure.prod_swap (μ := σ₁) (ν := ρ₁)
  have hpull : (ellipticalUnitSphereLaw m) = σ₁.map θ := by
    change (σ univ)⁻¹ • σ.map θ = _
    exact (Measure.map_smul _ _ _).symm
  rw [hpull]
  change ((ρ₁.map r).prod (σ₁.map θ)).map (fun z : ℝ × Vector m => z.1 • z.2) = _
  rw [Measure.map_prod_map _ _ hr ht, Measure.map_map (by fun_prop) (hr.prodMap ht),
    ← hswap, Measure.map_map ((by fun_prop : Measurable (fun z : ℝ × Vector m => z.1 • z.2)).comp
      (hr.prodMap ht)) measurable_swap, hp]
  have hcomp : ((fun z : ℝ × Vector m => z.1 • z.2) ∘ Prod.map r θ) ∘ Prod.swap =
      (e : EllipticalEuclidean m → Vector m) ∘ (fun z : EllipticalSphere m × PositiveRadius => z.2.val • z.1.val) := by
    funext z
    change z.2.val • (WithLp.equiv 2 (Vector m)) z.1.val =
      (WithLp.equiv 2 (Vector m)) (z.2.val • z.1.val)
    exact (WithLp.equiv_smul _ _ _).symm
  rw [hcomp, ← Measure.map_map e.measurable (by fun_prop), gaussian_polar_reconstruct m hm]
  change ((standardGaussian m).map e.symm).map e = _
  rw [e.map_map_symm]

/-- The radial factor is the law of the Euclidean norm of a standard Gaussian. -/
theorem ellipticalGaussianRadiusLaw_eq_map_norm {m : ℕ} (hm : 0 < m) :
    ellipticalGaussianRadiusLaw m = (standardGaussian m).map
      (fun x => ‖(WithLp.equiv 2 (Vector m)).symm x‖) := by
  let σ := gaussianSphereMeasure m
  let ρ := gaussianPositiveRadialMeasure m
  let e := (EuclideanSpace.measurableEquiv (Fin m)).symm
  let h : (EllipticalSphere m × PositiveRadius) → EllipticalEuclidean m := fun z => z.2.val • z.1.val
  let r : PositiveRadius → ℝ := Subtype.val
  have hh : Measurable h := by fun_prop
  have hr : Measurable r := measurable_subtype_coe
  haveI : SigmaFinite (gaussianPositiveRadialMeasure m) := by
    unfold gaussianPositiveRadialMeasure
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  change _ = (standardGaussian m).map (norm ∘ e)
  rw [← Measure.map_map measurable_norm e.measurable]
  change _ = ((standardGaussian m).map (WithLp.equiv 2 (Vector m)).symm).map norm
  rw [← gaussian_polar_reconstruct m hm, Measure.map_map measurable_norm hh]
  have hnorm : norm ∘ h = r ∘ Prod.snd := by
    funext z
    show ‖z.2.val • z.1.val‖ = z.2.val
    have hθ : ‖z.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.1.property
    simp only [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < z.2.val from z.2.property)]
  rw [hnorm, ← Measure.map_map hr measurable_snd, Measure.map_snd_prod]
  rfl

/-- The second moment of the independent Gaussian radius equals the dimension. -/
theorem ellipticalGaussianRadiusLaw_secondMoment {m : ℕ} (hm : 0 < m) :
    Integrable (fun r : ℝ => r^2) (ellipticalGaussianRadiusLaw m) ∧
      (∫ r : ℝ, r^2 ∂ellipticalGaussianRadiusLaw m) = (m : ℝ) := by
  let e := (EuclideanSpace.measurableEquiv (Fin m)).symm
  let f : Vector m → ℝ := fun x => ‖e x‖
  have hf : Measurable f := measurable_norm.comp e.measurable
  have hpow (x : Vector m) : f x ^ 2 = ∑ j, x j ^ 2 := by
    change ‖(WithLp.equiv 2 (Vector m)).symm x‖ ^ 2 = _
    simp only [PiLp.norm_sq_eq_of_L2, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
  have hmeas : Measurable (fun r : ℝ => r ^ 2) := measurable_id.pow_const _
  rw [ellipticalGaussianRadiusLaw_eq_map_norm hm]
  change Integrable (fun r : ℝ => r ^ 2) ((standardGaussian m).map f) ∧
    (∫ r : ℝ, r ^ 2 ∂(standardGaussian m).map f) = (m : ℝ)
  rw [integrable_map_measure hmeas.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hmeas.aestronglyMeasurable]
  change Integrable (fun x => f x ^ 2) (standardGaussian m) ∧
    (∫ x, f x ^ 2 ∂standardGaussian m) = (m : ℝ)
  simp_rw [hpow]
  have hi (j : Fin m) := standardGaussian_integrable_coordinate_pow m j 2
  refine ⟨integrable_finset_sum _ (fun j _ => hi j), ?_⟩
  rw [integral_finset_sum _ (fun j _ => hi j)]
  simp only [standardGaussian_integral_coordinate_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- A uniform direction has Euclidean norm one almost surely. -/
theorem ellipticalUnitSphereLaw_ae_norm (m : ℕ) :
    ∀ᵐ θ ∂ellipticalUnitSphereLaw m, ‖(WithLp.equiv 2 (Vector m)).symm θ‖ = 1 := by
  let σ := gaussianSphereMeasure m
  let e := EuclideanSpace.measurableEquiv (Fin m)
  let θ : EllipticalSphere m → Vector m := fun x => e x.val
  have ht : Measurable θ := e.measurable.comp measurable_subtype_coe
  change ∀ᵐ y ∂((σ univ)⁻¹ • σ.map θ), ‖e.symm y‖ = 1
  rw [← Measure.map_smul]
  apply (ae_map_iff ht.aemeasurable (measurableSet_eq_fun (measurable_norm.comp e.symm.measurable)
    measurable_const)).mpr
  exact ae_of_all _ (fun x => by
    change ‖e.symm (e x.val)‖ = 1
    rw [e.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp x.property)

/-- The uniform angular law has second-moment matrix `m⁻¹ I`. -/
theorem ellipticalUnitSphereLaw_coordinate_moment {m : ℕ} (hm : 0 < m) (j k : Fin m) :
    Integrable (fun θ : Vector m => θ j * θ k) (ellipticalUnitSphereLaw m) ∧
      (∫ θ : Vector m, θ j * θ k ∂ellipticalUnitSphereLaw m) =
        if j = k then (m : ℝ)⁻¹ else 0 := by
  let Q := ellipticalUnitSphereLaw m
  let R := ellipticalGaussianRadiusLaw m
  let f : Vector m → ℝ := fun θ => θ j * θ k
  haveI : IsProbabilityMeasure Q := ellipticalUnitSphereLaw_isProbability hm
  haveI : IsProbabilityMeasure R := ellipticalGaussianRadiusLaw_isProbability hm
  have hf : Measurable f := (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hInt : Integrable f Q := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [ellipticalUnitSphereLaw_ae_norm m] with θ hθ
    have hcoord (l : Fin m) : ‖θ l‖ ≤ 1 := by
      simpa only [WithLp.equiv_symm_pi_apply, hθ] using
        PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) ((WithLp.equiv 2 (Vector m)).symm θ) l
    change ‖θ j * θ k‖ ≤ 1
    rw [norm_mul, ← mul_one (1 : ℝ)]
    exact mul_le_mul (hcoord j) (hcoord k) (norm_nonneg _) zero_le_one
  refine ⟨hInt, ?_⟩
  have h := standardGaussian_integral_coordinate_product m j k
  change (∫ x, f x ∂standardGaussian m) = _ at h
  have hScale : Measurable (fun z : ℝ × Vector m => z.1 • z.2) := by fun_prop
  rw [← standardGaussian_eq_elliptical_polar hm, integral_map hScale.aemeasurable hf.aestronglyMeasurable] at h
  have hForm (z : ℝ × Vector m) : f (z.1 • z.2) = z.1 ^ 2 * f z.2 := by
    simp only [f, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hForm] at h
  rw [integral_prod_mul (fun r : ℝ => r ^ 2) f, (ellipticalGaussianRadiusLaw_secondMoment hm).2] at h
  have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  change (∫ θ, f θ ∂Q) = _
  by_cases he : j = k
  · rw [if_pos he] at h ⊢
    calc
      _ = (m : ℝ)⁻¹ * ((m : ℝ) * ∫ θ, f θ ∂Q) := by
        rw [← mul_assoc, inv_mul_cancel₀ hm₀, one_mul]
      _ = _ := by rw [h, mul_one]
  · rw [if_neg he] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left hm₀

end

end ModerateDeviations
