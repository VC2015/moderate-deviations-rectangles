import RectangleCLT.GaussianMoments
import Mathlib.Probability.Kernel.Basic

/-! Gaussian multipliers conditional on a fixed sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

def multiplierSampleMean {n d : ℕ} (sample : Fin n → Vector d) (j : Fin d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, sample i j

def multiplierResidual {n d : ℕ} (centered : Bool) (sample : Fin n → Vector d)
    (i : Fin n) (j : Fin d) : ℝ :=
  if centered then sample i j - multiplierSampleMean sample j else sample i j

def multiplierDenominator {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (j : Fin d) : ℝ :=
  if standardized then Real.sqrt (∑ i, multiplierResidual centered sample i j ^ 2)
  else Real.sqrt (n : ℝ)

/-- The raw and centered multipliers, each with and without standardization.
Real division implements the zero-denominator convention. -/
def multiplierCoefficients {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) : Matrix (Fin d) (Fin n) ℝ :=
  fun j i => multiplierResidual centered sample i j /
    multiplierDenominator centered standardized sample j

def multiplierDraw {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (e : Vector n) : Vector d :=
  (multiplierCoefficients centered standardized sample).mulVec e

theorem multiplierDraw_apply {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (e : Vector n) (j : Fin d) :
    multiplierDraw centered standardized sample e j =
      (∑ i, e i * multiplierResidual centered sample i j) /
        multiplierDenominator centered standardized sample j := by
  simp only [multiplierDraw, Matrix.mulVec, dotProduct, multiplierCoefficients, div_eq_mul_inv,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem multiplierDraw_eq_zero_of_denominator_eq_zero {n d : ℕ}
    (centered standardized : Bool) (sample : Fin n → Vector d) (e : Vector n) (j : Fin d)
    (h : multiplierDenominator centered standardized sample j = 0) :
    multiplierDraw centered standardized sample e j = 0 := by
  rw [multiplierDraw_apply, h, div_zero]

theorem measurable_multiplierDraw_fixed {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) :
    Measurable (multiplierDraw centered standardized sample) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

theorem measurable_multiplierCoefficient {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    (hX : ∀ i, Measurable (X i)) (j : Fin d) (i : Fin n) :
    Measurable (fun ω => multiplierCoefficients centered standardized (fun k => X k ω) j i) := by
  have hmean : Measurable (fun ω => multiplierSampleMean (fun k => X k ω) j) := by
    unfold multiplierSampleMean
    exact measurable_const.mul
      (Finset.measurable_sum _ (fun k _ => (measurable_pi_apply j).comp (hX k)))
  have hres (k : Fin n) :
      Measurable (fun ω => multiplierResidual centered (fun l => X l ω) k j) := by
    cases centered
    · simpa [multiplierResidual] using (measurable_pi_apply j).comp (hX k)
    · simpa [multiplierResidual] using ((measurable_pi_apply j).comp (hX k)).sub hmean
  unfold multiplierCoefficients
  refine (hres i).div ?_
  cases standardized
  · simpa [multiplierDenominator] using
      (measurable_const : Measurable (fun _ : Ω => Real.sqrt (n : ℝ)))
  · simpa [multiplierDenominator] using Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ (fun k _ => (hres k).pow_const 2))

theorem measurable_multiplierDraw {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun s : Ω × Vector n => multiplierDraw centered standardized
      (fun i => X i s.1) s.2) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  change Measurable (fun s : Ω × Vector n => ∑ i,
    multiplierCoefficients centered standardized (fun k => X k s.1) j i * s.2 i)
  exact Finset.measurable_sum _ (fun i _ =>
    ((measurable_multiplierCoefficient centered standardized X hX j i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd))

/-- Conditional law from fresh independent standard-normal multipliers and the fixed data. -/
def multiplierLaw {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) : Measure (Vector d) :=
  (standardGaussian n).map (multiplierDraw centered standardized sample)

instance {n d : ℕ} (centered standardized : Bool) (sample : Fin n → Vector d) :
    IsProbabilityMeasure (multiplierLaw centered standardized sample) :=
  isProbabilityMeasure_map
    (measurable_multiplierDraw_fixed centered standardized sample).aemeasurable

private theorem integral_rectangularMulVec_coordinate {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    (∫ e : Vector n, A.mulVec e j ∂standardGaussian n) = 0 := by
  change (∫ e : Vector n, ∑ i, A j i * e i ∂standardGaussian n) = 0
  rw [integral_finset_sum Finset.univ
    (fun i _ => (standardGaussian_integrable_coordinate n i).const_mul (A j i))]
  simp only [integral_const_mul, standardGaussian_integral_coordinate, mul_zero,
    Finset.sum_const_zero]

/-- The public Gaussian moment computation also applies to rectangular factors. -/
private theorem integral_rectangularMulVec_product {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) (j k : Fin d) :
    (∫ e : Vector n, A.mulVec e j * A.mulVec e k ∂standardGaussian n) =
      (A * A.transpose) j k := by
  classical
  have hprod (e : Vector n) : A.mulVec e j * A.mulVec e k =
      ∑ r, ∑ s, (A j r * A k s) * (e r * e s) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hint (r s : Fin n) : Integrable
      (fun e : Vector n => (A j r * A k s) * (e r * e s)) (standardGaussian n) :=
    (standardGaussian_integrable_coordinate_product n r s).const_mul _
  calc
    _ = ∫ e : Vector n, ∑ r, ∑ s, (A j r * A k s) * (e r * e s)
        ∂standardGaussian n := integral_congr_ae (ae_of_all _ hprod)
    _ = ∑ r, ∑ s, ∫ e : Vector n, (A j r * A k s) * (e r * e s)
        ∂standardGaussian n := by
      rw [integral_finset_sum Finset.univ
        (fun r _ => integrable_finset_sum Finset.univ (fun s _ => hint r s))]
      apply Finset.sum_congr rfl
      intro r _
      exact integral_finset_sum Finset.univ (fun s _ => hint r s)
    _ = ∑ r, A j r * A k r := by
      simp_rw [integral_const_mul, standardGaussian_integral_coordinate_product]
      simp
    _ = _ := by simp only [Matrix.mul_apply, Matrix.transpose_apply]

theorem multiplierLaw_centered {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (j : Fin d) :
    (∫ z, z j ∂multiplierLaw centered standardized sample) = 0 := by
  unfold multiplierLaw
  rw [integral_map (measurable_multiplierDraw_fixed centered standardized sample).aemeasurable
    (measurable_pi_apply j).aestronglyMeasurable]
  exact integral_rectangularMulVec_coordinate
    (multiplierCoefficients centered standardized sample) j

private theorem multiplierLaw_integral_product {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (j k : Fin d) :
    (∫ z, z j * z k ∂multiplierLaw centered standardized sample) =
      (multiplierCoefficients centered standardized sample *
        (multiplierCoefficients centered standardized sample).transpose) j k := by
  unfold multiplierLaw
  rw [integral_map (measurable_multiplierDraw_fixed centered standardized sample).aemeasurable
    ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable]
  exact integral_rectangularMulVec_product
    (multiplierCoefficients centered standardized sample) j k

theorem multiplierLaw_covariance {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) :
    covariance (multiplierLaw centered standardized sample) id =
      multiplierCoefficients centered standardized sample *
        (multiplierCoefficients centered standardized sample).transpose := by
  ext j k
  simp only [covariance, id_eq, multiplierLaw_integral_product, multiplierLaw_centered,
    zero_mul, sub_zero]

/-- The sample-dependent multiplier law as a measurable probability kernel. -/
def multiplierKernel {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    (hX : ∀ i, Measurable (X i)) : Kernel Ω (Vector d) where
  toFun ω := multiplierLaw centered standardized (fun i => X i ω)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp_rw [multiplierLaw, Measure.map_apply (measurable_multiplierDraw_fixed
      centered standardized _) hs]
    exact measurable_measure_prodMk_left ((measurable_multiplierDraw
      centered standardized X hX) hs)

instance {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    (hX : ∀ i, Measurable (X i)) :
    IsMarkovKernel (multiplierKernel centered standardized X hX) where
  isProbabilityMeasure ω := by
    change IsProbabilityMeasure (multiplierLaw centered standardized (fun i => X i ω))
    infer_instance

/-- Integrating the multiplier kernel over a sample event gives its joint
probability with the multiplier event under the independent product law. -/
theorem multiplierKernel_joint_probability {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    (hX : ∀ i, Measurable (X i)) (μ : Measure Ω) {S : Set Ω} (hS : MeasurableSet S)
    {T : Set (Vector d)} (hT : MeasurableSet T) :
    (μ.prod (standardGaussian n)) {u : Ω × Vector n |
      u.1 ∈ S ∧ multiplierDraw centered standardized (fun i => X i u.1) u.2 ∈ T} =
      ∫⁻ ω in S, multiplierKernel centered standardized X hX ω T ∂μ := by
  let event : Set (Ω × Vector n) := {u |
    u.1 ∈ S ∧ multiplierDraw centered standardized (fun i => X i u.1) u.2 ∈ T}
  have hEvent : MeasurableSet event :=
    (hS.preimage measurable_fst).inter
      (hT.preimage (measurable_multiplierDraw centered standardized X hX))
  change (μ.prod (standardGaussian n)) event = _
  rw [Measure.prod_apply hEvent, ← lintegral_indicator hS]
  apply lintegral_congr
  intro ω
  by_cases hω : ω ∈ S
  · have hSection : Prod.mk ω ⁻¹' event =
        multiplierDraw centered standardized (fun i => X i ω) ⁻¹' T := by
      ext e
      simp [event, hω]
    rw [hSection, Set.indicator_of_mem hω]
    change _ = (multiplierLaw centered standardized (fun i => X i ω)) T
    exact (Measure.map_apply
      (measurable_multiplierDraw_fixed centered standardized (fun i => X i ω)) hT).symm
  · have hSection : Prod.mk ω ⁻¹' event = ∅ := by
      ext e
      simp [event, hω]
    simp [hSection, Set.indicator, hω]

/-- Replicating multipliers keeps one fixed sample in all blocks. -/
def multiplierReplicateLaw {n d : ℕ} (m : ℕ) (centered standardized : Bool)
    (sample : Fin n → Vector d) : Measure (Fin m → Vector d) :=
  (Measure.pi (fun _ : Fin m => standardGaussian n)).map
    (fun e : Fin m → Vector n => fun r => multiplierDraw centered standardized sample (e r))

theorem multiplierReplicateLaw_eq_pi {n d : ℕ} (m : ℕ) (centered standardized : Bool)
    (sample : Fin n → Vector d) :
    multiplierReplicateLaw m centered standardized sample =
      Measure.pi (fun _ : Fin m => multiplierLaw centered standardized sample) := by
  exact (measurePreserving_pi (fun _ : Fin m => standardGaussian n)
    (fun _ : Fin m => multiplierLaw centered standardized sample)
    (fun _ => ⟨measurable_multiplierDraw_fixed centered standardized sample, rfl⟩)).map_eq

end

end ModerateDeviations
