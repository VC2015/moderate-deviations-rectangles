import GenericChaining.GaussianTail
import Mathlib.InformationTheory.KullbackLeibler.Basic
import RectangleCLT.GaussianMoments

/-!
# A one-step Gaussian mean displacement bound

Relative entropy controls the mean displacement of any tilt of a Gaussian
transition. The proof uses the variational entropy inequality and the exact
Gaussian exponential moment.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory InformationTheory RectangleCLT
open scoped ENNReal

private theorem integral_exp_sub_llr_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : μ ≪ ν) {f : Ω → ℝ} (hf : Measurable f)
    (hExp : Integrable (fun x => Real.exp (f x)) ν) :
    Integrable (fun x => Real.exp (f x - llr μ ν x)) μ ∧
      (∫ x, Real.exp (f x - llr μ ν x) ∂μ) ≤ ∫ x, Real.exp (f x) ∂ν := by
  let g : Ω → ℝ := fun x => Real.exp (f x - llr μ ν x)
  have hℓ : Measurable (llr μ ν) :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal.log
  have hg : Measurable g := (hf.sub hℓ).exp
  have hg₀ : ∀ x, 0 ≤ g x := fun _ => Real.exp_nonneg _
  have hDensityLe : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤
      ENNReal.ofReal (∫ x, Real.exp (f x) ∂ν) := calc
    _ = ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (g x) ∂ν := by
      have h := lintegral_withDensity_eq_lintegral_mul ν (Measure.measurable_rnDeriv μ ν)
        hg.ennreal_ofReal
      rw [Measure.withDensity_rnDeriv_eq _ _ hAC] at h
      exact h
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
      by_cases hzero : μ.rnDeriv ν x = 0
      · simp [hzero]
      · have hr : 0 < (μ.rnDeriv ν x).toReal := ENNReal.toReal_pos hzero hx.ne
        rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        change (μ.rnDeriv ν x).toReal * Real.exp (f x - Real.log (μ.rnDeriv ν x).toReal) ≤ _
        rw [Real.exp_sub, Real.exp_log hr, mul_comm, div_mul_cancel₀ _ hr.ne']
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hExp (ae_of_all _ fun _ => Real.exp_nonneg _)).symm
  have hgInt : Integrable g μ :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable (ae_of_all _ hg₀)).mp
      (hDensityLe.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hgInt, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Real.exp_nonneg _)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ hg₀)]

/-- The variational entropy inequality for an integrable test function
with a finite exponential moment under the reference probability law. -/
theorem integral_sub_log_integral_exp_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAC : μ ≪ ν) (hLLR : Integrable (llr μ ν) μ)
    {f : Ω → ℝ} (hf : Measurable f) (hfInt : Integrable f μ)
    (hExp : Integrable (fun x => Real.exp (f x)) ν) :
    (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν) ≤ (klDiv μ ν).toReal := by
  let Z := ∫ x, Real.exp (f x) ∂ν
  let k := Real.log Z
  let g : Ω → ℝ := fun x => Real.exp (f x - k - llr μ ν x)
  have hZ : 0 < Z := by
    have h := mgf_pos (X := f) (μ := ν) (t := 1) (by simpa only [one_mul] using hExp)
    simpa only [mgf, one_mul] using h
  have hNormalized (x : Ω) : Real.exp (f x - k) = (Real.exp k)⁻¹ * Real.exp (f x) := by
    rw [Real.exp_sub, div_eq_mul_inv, mul_comm]
  have hNormInt : Integrable (fun x => Real.exp (f x - k)) ν := by
    simpa only [hNormalized] using hExp.const_mul ((Real.exp k)⁻¹)
  have hNorm : (∫ x, Real.exp (f x - k) ∂ν) = 1 := by
    simp_rw [hNormalized]
    rw [integral_const_mul, show Real.exp k = Z from Real.exp_log hZ]
    exact inv_mul_cancel₀ hZ.ne'
  obtain ⟨hgInt, hgMean⟩ := integral_exp_sub_llr_le μ ν hAC (hf.sub_const k) hNormInt
  rw [hNorm] at hgMean
  have hCentered : Integrable (fun x => f x - k) μ := hfInt.sub (integrable_const k)
  have hExpr : Integrable (fun x => f x - k - llr μ ν x) μ := hCentered.sub hLLR
  have hExprOne : Integrable (fun x => f x - k - llr μ ν x + 1) μ :=
    hExpr.add (integrable_const (1 : ℝ))
  have hJensen := integral_mono hExprOne hgInt
    (fun x => by simpa only [g, add_comm] using Real.add_one_le_exp (f x - k - llr μ ν x))
  rw [integral_add hExpr (integrable_const (1 : ℝ)), integral_sub hCentered hLLR,
    integral_sub hfInt (integrable_const k)] at hJensen
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hJensen
  rw [toReal_klDiv_of_measure_eq hAC (by simp)]
  change (∫ x, f x ∂μ) - k ≤ ∫ x, llr μ ν x ∂μ
  linarith only [hJensen, hgMean]

/-- The Gaussian transition with mean `base` and coordinate variance
`variance`. Its reference increments are independent. -/
def isotropicGaussianTransition {d : ℕ} (base : Vector d) (variance : ℝ) : Measure (Vector d) :=
  (standardGaussian d).map (fun z => base + Real.sqrt variance • z)

private theorem measurable_isotropicGaussianSample {d : ℕ} (base : Vector d) (variance : ℝ) :
    Measurable (fun z : Vector d => base + Real.sqrt variance • z) :=
  measurable_const.add (measurable_const.smul measurable_id)

instance {d : ℕ} (base : Vector d) (variance : ℝ) :
    IsProbabilityMeasure (isotropicGaussianTransition base variance) :=
  isProbabilityMeasure_map (measurable_isotropicGaussianSample base variance).aemeasurable

private theorem integral_exp_isotropicGaussianTransition_centered_linear {d : ℕ}
    (base θ : Vector d) {variance : ℝ} (hv : 0 ≤ variance) :
    (∫ z, Real.exp (∑ j, θ j * (z j - base j)) ∂isotropicGaussianTransition base variance) =
      Real.exp (variance * (∑ j, θ j ^ 2) / 2) := by
  let a : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm θ
  have ha (j : Fin d) : a j = θ j := rfl
  have hNorm : ‖a‖ ^ 2 = ∑ j, θ j ^ 2 := by
    simpa only [ha, Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) a)
  have hf : Measurable (fun z : Vector d => Real.exp (∑ j, θ j * (z j - base j))) :=
    (Finset.measurable_sum _ (fun j _ => measurable_const.mul ((measurable_pi_apply j).sub_const _))).exp
  rw [isotropicGaussianTransition, integral_map (measurable_isotropicGaussianSample base variance).aemeasurable
    hf.aestronglyMeasurable]
  have hPull (z : Vector d) :
      (∑ j, θ j * ((base + Real.sqrt variance • z) j - base j)) =
        Real.sqrt variance * GenericChaining.gaussianLinear a z := by
    rw [GenericChaining.gaussianLinear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, ha]
    ring
  simp_rw [hPull]
  change mgf (GenericChaining.gaussianLinear a) (GenericChaining.standardGaussian d)
    (Real.sqrt variance) = _
  rw [GenericChaining.gaussianLinear_mgf, hNorm, Real.sq_sqrt hv, mul_comm variance]

/-- A finite-dimensional Gaussian transition requires at least the squared
mean displacement divided by twice the coordinate variance in relative
entropy. The extended-real statement also covers infinite entropy. -/
theorem gaussianTransition_meanEnergy_le_klDiv {d : ℕ} (base : Vector d)
    {variance : ℝ} (hv : 0 < variance) (μ : Measure (Vector d)) [IsProbabilityMeasure μ]
    (hInt : ∀ j : Fin d, Integrable (fun z => z j) μ) :
    ENNReal.ofReal ((∑ j, ((∫ z, z j ∂μ) - base j) ^ 2) / (2 * variance)) ≤
      klDiv μ (isotropicGaussianTransition base variance) := by
  let ν := isotropicGaussianTransition base variance
  let δ (j : Fin d) := (∫ z, z j ∂μ) - base j
  let θ (j : Fin d) := δ j / variance
  let f (z : Vector d) := ∑ j, θ j * (z j - base j)
  by_cases hTop : klDiv μ ν = ⊤
  · exact hTop ▸ le_top
  obtain ⟨hAC, hLLR⟩ := klDiv_ne_top_iff.mp hTop
  have hf : Measurable f :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul ((measurable_pi_apply j).sub_const _))
  have hFInt : Integrable f μ :=
    integrable_finset_sum _ (fun j _ => ((hInt j).sub (integrable_const (base j))).const_mul (θ j))
  have hExp : (∫ z, Real.exp (f z) ∂ν) = Real.exp (variance * (∑ j, θ j ^ 2) / 2) :=
    integral_exp_isotropicGaussianTransition_centered_linear base θ hv.le
  have hExpInt : Integrable (fun z => Real.exp (f z)) ν := by
    have hM : 0 < mgf f ν 1 := by simp only [mgf, one_mul, hExp, Real.exp_pos]
    simpa only [one_mul] using mgf_pos_iff.mp hM
  have hPointInt (j : Fin d) : Integrable (fun z => θ j * (z j - base j)) μ :=
    ((hInt j).sub (integrable_const (base j))).const_mul (θ j)
  have hMean : (∫ z, f z ∂μ) = ∑ j, θ j * δ j := by
    unfold f
    rw [integral_finset_sum _ (fun j _ => hPointInt j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, integral_sub (hInt j) (integrable_const (base j)), integral_const]
    simp [δ]
  have hVar := integral_sub_log_integral_exp_le_klDiv μ ν hAC hLLR hf hFInt hExpInt
  rw [hMean, hExp, Real.log_exp] at hVar
  have hCalc :
      (∑ j, θ j * δ j) - variance * (∑ j, θ j ^ 2) / 2 = (∑ j, δ j ^ 2) / (2 * variance) := by
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [θ]
    field_simp [hv.ne']; ring
  rw [hCalc] at hVar
  rw [← ENNReal.ofReal_toReal hTop]
  exact ENNReal.ofReal_le_ofReal hVar

/-- A probability law of finite relative entropy with respect to an
isotropic Gaussian transition has integrable coordinates. -/
theorem integrable_coordinate_of_isotropicGaussianTransition_klDiv_ne_top
    {d : ℕ} (base : Vector d) {variance : ℝ} (hv : 0 ≤ variance)
    (μ : Measure (Vector d)) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (isotropicGaussianTransition base variance) ≠ ⊤) (j : Fin d) :
    Integrable (fun z => z j) μ := by
  classical
  let ν := isotropicGaussianTransition base variance
  let f (z : Vector d) := z j - base j
  have hf : Measurable f := (measurable_pi_apply j).sub_const _
  obtain ⟨hAC, hLLR⟩ := klDiv_ne_top_iff.mp hKL
  have hExp (t : ℝ) : Integrable (fun z => Real.exp (t * f z)) ν := by
    let θ : Vector d := Pi.single j t
    have hSingle (z : Vector d) : (∑ i, θ i * (z i - base i)) = t * f z := by
      rw [Finset.sum_eq_single j]
      · simp [θ, f]
      · intro i _ hi
        simp [θ, Pi.single_apply, hi]
      · simp
    have hMGF : mgf f ν t = Real.exp (variance * (∑ i, θ i ^ 2) / 2) := by
      simp_rw [mgf, ← hSingle]
      exact integral_exp_isotropicGaussianTransition_centered_linear base θ hv
    exact mgf_pos_iff.mp (by rw [hMGF]; positivity)
  have hPlus : Integrable (fun z => Real.exp (f z)) ν := by simpa only [one_mul] using hExp 1
  have hMinus : Integrable (fun z => Real.exp (-f z)) ν := by simpa only [neg_one_mul] using hExp (-1)
  have hAbsExp : Integrable (fun z => Real.exp |f z|) ν := by
    refine (hPlus.add hMinus).mono' hf.abs.exp.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    change Real.exp |f z| ≤ Real.exp (f z) + Real.exp (-f z)
    by_cases h : 0 ≤ f z
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos (le_of_not_ge h)]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  obtain ⟨hg, _⟩ := integral_exp_sub_llr_le μ ν hAC hf.abs hAbsExp
  have hF : Integrable f μ := by
    refine (hLLR.add hg).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    change |f z| ≤ llr μ ν z + Real.exp (|f z| - llr μ ν z)
    linarith only [Real.add_one_le_exp (|f z| - llr μ ν z)]
  have hCoord : Integrable (fun z => z j - base j + base j) μ := hF.add (integrable_const _)
  simpa only [sub_add_cancel] using hCoord

/-- The Gaussian mean-energy bound for an arbitrary probability tilt.
Finite relative entropy supplies the integrable coordinates. -/
theorem gaussianTransition_meanEnergy_le_klDiv_unconditional {d : ℕ} (base : Vector d)
    {variance : ℝ} (hv : 0 < variance) (μ : Measure (Vector d)) [IsProbabilityMeasure μ] :
    ENNReal.ofReal ((∑ j, ((∫ z, z j ∂μ) - base j) ^ 2) / (2 * variance)) ≤
      klDiv μ (isotropicGaussianTransition base variance) := by
  by_cases hTop : klDiv μ (isotropicGaussianTransition base variance) = ⊤
  · rw [hTop]
    exact le_top
  · exact gaussianTransition_meanEnergy_le_klDiv base hv μ
      (integrable_coordinate_of_isotropicGaussianTransition_klDiv_ne_top base hv.le μ hTop)

/-- The real-valued form of the mean-energy bound when relative entropy
is finite. -/
theorem gaussianTransition_meanEnergy_le_toReal_klDiv {d : ℕ} (base : Vector d)
    {variance : ℝ} (hv : 0 < variance) (μ : Measure (Vector d)) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (isotropicGaussianTransition base variance) ≠ ⊤) :
    (∑ j, ((∫ z, z j ∂μ) - base j) ^ 2) / (2 * variance) ≤
      (klDiv μ (isotropicGaussianTransition base variance)).toReal := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hKL]
  exact gaussianTransition_meanEnergy_le_klDiv_unconditional base hv μ

end ModerateDeviations
