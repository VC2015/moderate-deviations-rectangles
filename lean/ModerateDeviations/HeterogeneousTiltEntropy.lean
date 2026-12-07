import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An entropy increment for a bounded normalized tilt

The identity applies to the heat weights of consecutive Gaussian transitions
and expresses their relative entropy increment using only the function
`x log x` and the normalization constant.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory InformationTheory
open scoped ENNReal

/-- Tilt a reference measure by a nonnegative weight normalized by its
integral. -/
def normalizedWeightTilt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (h : Ω → ℝ) :
    Measure Ω :=
  ν.withDensity fun x => ENNReal.ofReal (h x / ∫ y, h y ∂ν)

private theorem integrable_continuous_comp_of_Icc {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {h : Ω → ℝ} (hh : Measurable h)
    {a b : ℝ} (hRange : ∀ x, h x ∈ Set.Icc a b) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ (h x)) ν := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (α := ℝ) (a := a) (b := b)).bddAbove_image hφ.abs.continuousOn
  exact (integrable_const B).mono' (hφ.measurable.comp hh).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hB ⟨h x, hRange x, rfl⟩)

/-- A nonnegative integrable weight of positive mean defines a probability
law after normalization. -/
theorem normalizedWeightTilt_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {h : Ω → ℝ} (hInt : Integrable h ν) (h₀ : ∀ᵐ x ∂ν, 0 ≤ h x)
    (hp : 0 < ∫ x, h x ∂ν) :
    IsProbabilityMeasure (normalizedWeightTilt ν h) := by
  let p := ∫ x, h x ∂ν
  have hgInt : Integrable (fun x => h x / p) ν := hInt.div_const _
  have hg₀ : 0 ≤ᵐ[ν] fun x => h x / p := h₀.mono fun _ hx => div_nonneg hx hp.le
  have hMean : (∫ x, h x / p ∂ν) = 1 := by rw [integral_div]; exact div_self hp.ne'
  constructor
  rw [normalizedWeightTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hgInt hg₀, hMean, ENNReal.ofReal_one]

/-- A measurable weight in `[0,1]` with positive mass defines a probability law. -/
theorem normalizedWeightTilt_isProbabilityMeasure_of_Icc {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : Measurable h)
    (hRange : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < ∫ x, h x ∂ν) :
    IsProbabilityMeasure (normalizedWeightTilt ν h) :=
  normalizedWeightTilt_isProbabilityMeasure ν
    (integrable_continuous_comp_of_Icc ν hh hRange continuous_id)
    (ae_of_all _ fun x => (hRange x).1) hp

/-- The bounded tilt has finite relative entropy. After multiplication by its
normalizing mass, the entropy is the difference between the mean of
`h log h` and the same function at the mean of `h`. -/
theorem normalizedWeightTilt_entropy_increment {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (h : Ω → ℝ) (hh : Measurable h)
    (hRange : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < ∫ x, h x ∂ν) :
    let p := ∫ x, h x ∂ν
    klDiv (normalizedWeightTilt ν h) ν ≠ ⊤ ∧
      p * (klDiv (normalizedWeightTilt ν h) ν).toReal =
        (∫ x, h x * Real.log (h x) ∂ν) - p * Real.log p := by
  let p := ∫ x, h x ∂ν
  let g : Ω → ℝ := fun x => h x / p
  let Q := normalizedWeightTilt ν h
  have hInt : Integrable h ν := integrable_continuous_comp_of_Icc ν hh hRange continuous_id
  haveI : IsProbabilityMeasure Q := normalizedWeightTilt_isProbabilityMeasure_of_Icc ν hh hRange hp
  have hg : Measurable g := hh.div_const _
  have hgRange (x : Ω) : g x ∈ Set.Icc 0 (1 / p) :=
    ⟨div_nonneg (hRange x).1 hp.le, div_le_div_of_nonneg_right (hRange x).2 hp.le⟩
  have hgIntKL : Integrable (fun x => klFun (g x)) ν :=
    integrable_continuous_comp_of_Icc ν hg hgRange continuous_klFun
  have hAC : Q ≪ ν := withDensity_absolutelyContinuous _ _
  have hRn : Q.rnDeriv ν =ᵐ[ν] fun x => ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity ν hg.ennreal_ofReal
  have hKLae : (fun x => klFun ((Q.rnDeriv ν x).toReal)) =ᵐ[ν] fun x => klFun (g x) := by
    filter_upwards [hRn] with x hx
    rw [hx, ENNReal.toReal_ofReal (hgRange x).1]
  have hLLR : Integrable (llr Q ν) Q :=
    (integrable_klFun_rnDeriv_iff hAC).mp (hgIntKL.congr hKLae.symm)
  have hLogInt : Integrable (fun x => h x * Real.log (h x)) ν :=
    integrable_continuous_comp_of_Icc ν hh hRange Real.continuous_mul_log
  have hLP : Integrable (fun x => Real.log p * h x) ν := hInt.const_mul _
  have hSub : Integrable (fun x => h x * Real.log (h x) - Real.log p * h x) ν := hLogInt.sub hLP
  have hAdd : Integrable (fun x => h x * Real.log (h x) - Real.log p * h x + p) ν :=
    hSub.add (integrable_const p)
  have hPoint (x : Ω) :
      p * klFun (g x) = h x * Real.log (h x) - Real.log p * h x + p - h x := by
    by_cases hz : h x = 0
    · simp [g, hz, klFun_zero]
    · dsimp only [g]
      rw [klFun_apply, Real.log_div hz hp.ne']
      field_simp [hp.ne']; ring
  change klDiv Q ν ≠ ⊤ ∧ p * (klDiv Q ν).toReal = _
  refine ⟨klDiv_ne_top_iff.mpr ⟨hAC, hLLR⟩, ?_⟩
  calc
    _ = ∫ x, p * klFun (g x) ∂ν := by
      rw [toReal_klDiv_eq_integral_klFun hAC, integral_congr_ae hKLae, integral_const_mul]
    _ = ∫ x, h x * Real.log (h x) - Real.log p * h x + p - h x ∂ν :=
      integral_congr_ae (ae_of_all _ hPoint)
    _ = _ := by
      rw [integral_sub hAdd hInt, integral_add hSub (integrable_const p),
        integral_sub hLogInt hLP, integral_const_mul, integral_const]
      simp only [measureReal_univ_eq_one, one_smul]
      change (∫ x, h x * Real.log (h x) ∂ν) - Real.log p * p + p - p = _
      ring

/-- Integrating the bounded-tilt entropy increment over an independent
state gives the product-space integral of `g log g` minus the state-space
integral of `p log p`, where `p` averages the weight over the noise. -/
theorem normalizedWeightTilt_integrated_entropy_increment
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X × Y → ℝ) (hg : Measurable g) (hRange : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ᵐ x ∂μ, 0 < ∫ y, g (x, y) ∂ν) :
    let p := fun x => ∫ y, g (x, y) ∂ν
    let weighted := fun x => p x * (klDiv (normalizedWeightTilt ν (fun y => g (x, y))) ν).toReal
    Integrable weighted μ ∧
      (∫ x, weighted x ∂μ) =
        (∫ z, g z * Real.log (g z) ∂μ.prod ν) - ∫ x, p x * Real.log (p x) ∂μ := by
  let p (x : X) := ∫ y, g (x, y) ∂ν
  let weight (x : X) := p x * (klDiv (normalizedWeightTilt ν (fun y => g (x, y))) ν).toReal
  let glog (z : X × Y) := g z * Real.log (g z)
  have hgSection (x : X) : Measurable (fun y => g (x, y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hpMeas : Measurable p := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hpRange (x : X) : p x ∈ Set.Icc (0 : ℝ) 1 := by
    have hgInt : Integrable (fun y => g (x, y)) ν :=
      integrable_continuous_comp_of_Icc ν (hgSection x) (fun y => hRange (x, y)) continuous_id
    refine ⟨integral_nonneg (fun y => (hRange (x, y)).1), ?_⟩
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      (integral_mono hgInt (integrable_const (1 : ℝ)) (fun y => (hRange (x, y)).2))
  have hGlog : Integrable glog (μ.prod ν) :=
    integrable_continuous_comp_of_Icc _ hg hRange Real.continuous_mul_log
  have hPlog : Integrable (fun x => p x * Real.log (p x)) μ :=
    integrable_continuous_comp_of_Icc μ hpMeas hpRange Real.continuous_mul_log
  have hInner : Integrable (fun x => ∫ y, glog (x, y) ∂ν) μ := hGlog.integral_prod_left
  have hAE : weight =ᵐ[μ] fun x => (∫ y, glog (x, y) ∂ν) - p x * Real.log (p x) := by
    filter_upwards [hp] with x hx
    exact (normalizedWeightTilt_entropy_increment ν (fun y => g (x, y)) (hgSection x)
      (fun y => hRange (x, y)) hx).2
  change Integrable weight μ ∧ (∫ x, weight x ∂μ) = _
  refine ⟨(hInner.sub hPlog).congr hAE.symm, ?_⟩
  rw [integral_congr_ae hAE, integral_sub hInner hPlog, ← integral_prod glog hGlog]

end ModerateDeviations
