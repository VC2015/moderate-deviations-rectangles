import ModerateDeviations.Denominator
import ModerateDeviations.HeterogeneousGaussianMoment
import ModerateDeviations.HeterogeneousGoodState
import Mathlib.Analysis.Calculus.MeanValue
import ModerateDeviations.HeterogeneousReplacementTelescope
import RectangleCLT.GaussianComparisonLaw
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian empirical denominators at the heterogeneous replacement endpoint

The squares of independent centered Gaussians have a two-sided Bernstein
bound with the sum of squared variances and the largest row variance as
its two scales. The formula also applies to degenerate rows.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators NNReal

private theorem gaussian_centered_square_integrand (v : ℝ≥0) (t x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (t * (x ^ 2 - (v : ℝ))) =
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-t * (v : ℝ))) *
        Real.exp (-(1 / (2 * (v : ℝ)) - t) * x ^ 2) := by
  simp only [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem gaussian_centered_square_mgf (v : ℝ≥0) (t : ℝ)
    (ht : 0 < 1 - 2 * t * (v : ℝ)) :
    Integrable (fun x => Real.exp (t * (x ^ 2 - (v : ℝ)))) (gaussianReal 0 v) ∧
      mgf (fun x => x ^ 2 - (v : ℝ)) (gaussianReal 0 v) t =
        Real.exp (-t * (v : ℝ) - Real.log (1 - 2 * t * (v : ℝ)) / 2) := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, integrable_dirac, mgf]
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  let b := 1 / (2 * (v : ℝ)) - t
  have hb : 0 < b := by
    dsimp [b]
    apply sub_pos.mpr
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
    linarith [show 2 * t * (v : ℝ) = t * (2 * (v : ℝ)) by ring]
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 hv]
    apply (integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mpr
    simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      smul_eq_mul, gaussian_centered_square_integrand]
    simpa only [mul_comm (Real.exp (t * (_ ^ 2 - (v : ℝ)))) (gaussianPDFReal 0 v _),
      gaussian_centered_square_integrand] using
        (integrable_exp_neg_mul_sq hb).const_mul
          ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-t * (v : ℝ)))
  · rw [mgf, integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, gaussian_centered_square_integrand, integral_const_mul, integral_gaussian]
    have hexp : Real.exp (-Real.log (1 - 2 * t * (v : ℝ)) / 2) =
        (Real.sqrt (1 - 2 * t * (v : ℝ)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, Real.rpow_def_of_pos ht]
      congr 1
      ring
    have hmul : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt (Real.pi / b) =
        (Real.sqrt (1 - 2 * t * (v : ℝ)))⁻¹ := by
      rw [show Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi * (v : ℝ)) /
        Real.sqrt (1 - 2 * t * (v : ℝ)) by
          rw [← Real.sqrt_div (by positivity)]
          congr 1
          apply (div_eq_div_iff (by positivity : b ≠ 0) ht.ne').mpr
          dsimp [b]
          field_simp [hv'.ne']; ring]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    change (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-t * (v : ℝ)) *
      Real.sqrt (Real.pi / b) = _
    calc
      _ = Real.exp (-t * (v : ℝ)) * Real.exp (-Real.log (1 - 2 * t * (v : ℝ)) / 2) := by
        rw [hexp, mul_right_comm, hmul, mul_comm]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem gaussian_centered_square_cgf_bound {x : ℝ} (hx : |x| ≤ 1 / 4) :
    -x - Real.log (1 - 2 * x) / 2 ≤ 4 * x ^ 2 := by
  have hx' := abs_le.mp hx
  have hden : 0 < 1 - 2 * x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at hlog
  have hquad : -x + ((1 - 2 * x)⁻¹ - 1) / 2 = 2 * x ^ 2 / (1 - 2 * x) := by
    field_simp [hden.ne']; ring
  calc
    _ ≤ -x + ((1 - 2 * x)⁻¹ - 1) / 2 := by linarith
    _ = _ := hquad
    _ ≤ 4 * x ^ 2 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 / 4 - x by linarith)]

private theorem gaussian_square_sum_mgf_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    (v : ι → ℝ≥0) (hLaw : ∀ i, μ.map (Y i) = gaussianReal 0 (v i))
    {t : ℝ} (ht : ∀ i, |t * (v i : ℝ)| ≤ 1 / 4) :
    Integrable (fun ω => Real.exp (t * (∑ i, (Y i ω ^ 2 - (v i : ℝ))))) μ ∧
      mgf (fun ω => ∑ i, (Y i ω ^ 2 - (v i : ℝ))) μ t ≤
        Real.exp (4 * t ^ 2 * ∑ i, (v i : ℝ) ^ 2) := by
  classical
  let Z := fun i ω => Y i ω ^ 2 - (v i : ℝ)
  have hZm (i : ι) : Measurable (Z i) := ((hY i).pow_const 2).sub_const _
  have hZi : iIndepFun Z μ :=
    hInd.comp (fun i (x : ℝ) => x ^ 2 - (v i : ℝ))
      (fun i => (measurable_id.pow_const 2).sub_const _)
  have hRow (i : ι) := gaussian_centered_square_mgf (v i) t
    (by linarith [(abs_le.mp (ht i)).2] : 0 < 1 - 2 * t * (v i : ℝ))
  have hMeas (i : ι) : Measurable (fun x : ℝ => Real.exp (t * (x ^ 2 - (v i : ℝ)))) :=
    (((measurable_id.pow_const 2).sub_const (v i : ℝ)).const_mul t).exp
  have hInt (i : ι) : Integrable (fun ω => Real.exp (t * Z i ω)) μ := by
    apply (integrable_map_measure (hMeas i).aestronglyMeasurable (hY i).aemeasurable).mp
    rw [hLaw i]
    exact (hRow i).1
  have hCgf (i : ι) : cgf (Z i) μ t ≤ 4 * (t * (v i : ℝ)) ^ 2 := by
    have hMap := integral_map (μ := μ) (hY i).aemeasurable (hMeas i).aestronglyMeasurable
    rw [hLaw i] at hMap
    change Real.log (∫ ω, Real.exp (t * Z i ω) ∂μ) ≤ _
    rw [← hMap, ← mgf, (hRow i).2, Real.log_exp]
    convert gaussian_centered_square_cgf_bound (ht i) using 1
    ring_nf
  have hSumInt := hZi.integrable_exp_mul_sum hZm
    (s := Finset.univ) (fun i _ => hInt i)
  have hCgfSum := hZi.cgf_sum hZm (s := Finset.univ) (fun i _ => hInt i)
  have hPos : 0 < mgf (∑ i, Z i) μ t := mgf_pos hSumInt
  constructor
  · simpa only [Finset.sum_apply, Z] using hSumInt
  · change mgf (fun ω => ∑ i, Z i ω) μ t ≤ _
    rw [show (fun ω => ∑ i, Z i ω) = ∑ i, Z i by
      ext ω
      simp only [Finset.sum_apply]]
    rw [← Real.exp_log hPos, ← cgf, hCgfSum, Real.exp_le_exp]
    calc
      _ ≤ ∑ i, 4 * (t * (v i : ℝ)) ^ 2 := Finset.sum_le_sum (fun i _ => hCgf i)
      _ = _ := by simp_rw [mul_pow, ← mul_assoc, Finset.mul_sum]

/-- Two-sided Bernstein bound for a sum of independent, non-identically
distributed centered Gaussian squares. The two scales are the largest
variance and the square root of the sum of squared variances. -/
theorem gaussian_square_sum_abs_tail
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    (v : ι → ℝ≥0) (hLaw : ∀ i, μ.map (Y i) = gaussianReal 0 (v i))
    {b s u : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (hu : 0 < u)
    (hMax : ∀ i, (v i : ℝ) ≤ b) (hVar : (∑ i, (v i : ℝ) ^ 2) ≤ s ^ 2) :
    μ.real {ω | 4 * s * Real.sqrt u + 8 * b * u < |∑ i, (Y i ω ^ 2 - (v i : ℝ))|} ≤
      2 * Real.exp (-u) := by
  let q := Real.sqrt u
  let a := 2 * s + 4 * b * q
  let t := q / a
  let R := 4 * s * q + 8 * b * u
  let Z := fun ω => ∑ i, (Y i ω ^ 2 - (v i : ℝ))
  have hq : 0 < q := Real.sqrt_pos.mpr hu
  have hq2 : q ^ 2 = u := Real.sq_sqrt hu.le
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < t := div_pos hq ha
  have hta : t * a = q := div_mul_cancel₀ _ ha.ne'
  have hts : 2 * (t * s) ≤ q := by
    calc
      _ ≤ 2 * (t * s) + t * (4 * b * q) := le_add_of_nonneg_right (by positivity)
      _ = t * a := by dsimp [a]; ring
      _ = _ := hta
  have htb : 4 * (t * b) ≤ 1 := by
    apply (mul_le_mul_right hq).mp
    calc
      _ = t * a - 2 * (t * s) := by dsimp [a]; ring
      _ ≤ 1 * q := by rw [hta, one_mul]; exact sub_le_self _ (by positivity)
  have hSmall (i : ι) : |t * (v i : ℝ)| ≤ 1 / 4 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (hMax i) ht.le]
  have hUpper := gaussian_square_sum_mgf_bound Y hY hInd v hLaw hSmall
  have hLower := gaussian_square_sum_mgf_bound Y hY hInd v hLaw
    (t := -t) (fun i => by simpa only [neg_mul, abs_neg] using hSmall i)
  have hExp : 4 * t ^ 2 * ∑ i, (v i : ℝ) ^ 2 ≤ u := by
    calc
      _ ≤ 4 * t ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hVar (by positivity)
      _ = (2 * (t * s)) ^ 2 := by ring
      _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hts 2
      _ = _ := hq2
  have hProd : t * R = 2 * u := by
    dsimp only [R]
    rw [← hq2]
    calc
      _ = 2 * q * (t * a) := by dsimp [a]; ring
      _ = _ := by rw [hta]; ring
  have hPosTail : μ.real {ω | R ≤ Z ω} ≤ Real.exp (-u) := by
    calc
      _ ≤ Real.exp (-t * R) * mgf Z μ t := measure_ge_le_exp_mul_mgf R ht.le hUpper.1
      _ ≤ Real.exp (-t * R) * Real.exp u :=
        mul_le_mul_of_nonneg_left (hUpper.2.trans (Real.exp_le_exp.mpr hExp)) (by positivity)
      _ = _ := by rw [← Real.exp_add, neg_mul, hProd]; ring_nf
  have hNegTail : μ.real {ω | Z ω ≤ -R} ≤ Real.exp (-u) := by
    have hLower' := hLower.2
    rw [neg_sq] at hLower'
    calc
      _ ≤ Real.exp (-(-t) * (-R)) * mgf Z μ (-t) :=
        measure_le_le_exp_mul_mgf (-R) (neg_nonpos.mpr ht.le) hLower.1
      _ ≤ Real.exp (-(-t) * (-R)) * Real.exp u :=
        mul_le_mul_of_nonneg_left (hLower'.trans (Real.exp_le_exp.mpr hExp)) (by positivity)
      _ = _ := by rw [← Real.exp_add, neg_neg, mul_neg, hProd]; ring_nf
  have hSub : {ω | R < |Z ω|} ⊆ {ω | R ≤ Z ω} ∪ {ω | Z ω ≤ -R} := by
    intro ω hω
    change R < |Z ω| at hω
    rcases (lt_abs.mp hω) with hp | hn
    · exact Or.inl hp.le
    · exact Or.inr (le_neg_of_le_neg hn.le)
  calc
    _ ≤ μ.real ({ω | R ≤ Z ω} ∪ {ω | Z ω ≤ -R}) := measureReal_mono hSub
    _ ≤ μ.real {ω | R ≤ Z ω} + μ.real {ω | Z ω ≤ -R} := measureReal_union_le _ _
    _ ≤ _ := by linarith

private theorem map_gaussian_product_eval
    {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    (Measure.pi (fun k => gaussianLaw (A k))).map (fun a : Fin n → Vector d => a i) =
      gaussianLaw (A i) := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change Measure.pi (fun k => gaussianLaw (A k)) (Function.eval i ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro k _ hki
    simp [Function.update_of_ne hki]
  · simp

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

/-- Endpoint variance of a coordinate of the independent matched Gaussian row. -/
def matchedGaussianCoordinateVariance (_h : Observations μ X) (i : Fin n) (j : Fin d) : ℝ≥0 :=
  ⟨∫ ω, X i ω j ^ 2 ∂μ, integral_nonneg (fun _ => sq_nonneg _)⟩

private theorem matchedGaussianCoordinateVariance_diag (h : Observations μ X) (i : Fin n)
    (j : Fin d) :
    (h.matchedRowGaussianFactor i * (h.matchedRowGaussianFactor i).transpose) j j =
      (h.matchedGaussianCoordinateVariance i j : ℝ) := by
  rw [h.matchedRowGaussianFactor_covariance]
  simp [covariance, h.centered, matchedGaussianCoordinateVariance, pow_two]

omit [IsProbabilityMeasure μ] in
private theorem matchedGaussianCoordinateVariance_sum (h : Observations μ X) (j : Fin d) :
    (∑ i, (h.matchedGaussianCoordinateVariance i j : ℝ)) = (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.sampleSize; omega)
  have hsum := h.aggregateVariance j
  simp only [one_div, inv_mul_eq_div] at hsum
  simpa only [matchedGaussianCoordinateVariance, NNReal.coe_mk, one_mul] using
    (div_eq_iff hn.ne').mp hsum

instance (h : Observations μ X) : IsProbabilityMeasure (h.matchedRowHybrid n) := by
  rw [h.matchedRowHybrid_all]
  infer_instance

private theorem matchedRowHybrid_all_independent (h : Observations μ X) :
    iIndepFun (fun i (a : Fin n → Vector d) => a i) (h.matchedRowHybrid n) := by
  rw [h.matchedRowHybrid_all]
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
  rw [show (fun a : Fin n → Vector d => fun i => a i) = id by rfl, Measure.map_id]
  simp_rw [map_gaussian_product_eval]

private theorem matchedRowHybrid_all_map_coordinate (h : Observations μ X) (i : Fin n)
    (j : Fin d) :
    (h.matchedRowHybrid n).map (fun a : Fin n → Vector d => a i j) =
      gaussianReal 0 (h.matchedGaussianCoordinateVariance i j) := by
  rw [h.matchedRowHybrid_all]
  change (Measure.pi (fun k => gaussianLaw (h.matchedRowGaussianFactor k))).map
    ((fun y : Vector d => y j) ∘ (fun a : Fin n → Vector d => a i)) = _
  rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i), map_gaussian_product_eval]
  exact gaussianLaw_map_eval_eq_gaussianReal _ _ _ (h.matchedGaussianCoordinateVariance_diag i j)

/-- The ordinary normalized sum of the independent matched Gaussian rows
has the Gaussian target law, with the full original correlation matrix. -/
theorem matchedRowHybrid_map_ordinarySum (h : Observations μ X) :
    (h.matchedRowHybrid n).map (ordinarySum (fun i (a : Fin n → Vector d) => a i)) =
      h.gaussianTarget := by
  let A := h.matchedRowGaussianFactor
  let E : Fin n → Type := fun _ => Vector d
  let spaces : ∀ i, MeasureSpace (E i) := fun i => ⟨gaussianLaw (A i)⟩
  have hFinite (i : Fin n) : SigmaFinite (@MeasureTheory.MeasureSpace.volume (E i) (spaces i)) := by
    change SigmaFinite (gaussianLaw (A i))
    infer_instance
  let W := ordinarySum (fun i (a : Fin n → Vector d) => a i)
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hW (a : Fin n → Vector d) : W a = c • ∑ i, a i := rfl
  have hMeas : Measurable W := by
    rw [show W = _ from funext hW]
    exact measurable_const.smul (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  letI : IsProbabilityMeasure ((h.matchedRowHybrid n).map W) :=
    isProbabilityMeasure_map hMeas.aemeasurable
  change (h.matchedRowHybrid n).map W = h.gaussianTarget
  apply measure_eq_of_vectorFourier_eq
  intro t
  have hFourier (a : Fin n → Vector d) :
      vectorFourierKernel t (W a) = ∏ i, vectorFourierKernel (c • t) (a i) := by
    rw [hW]
    simp only [vectorFourierKernel, ← Complex.exp_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    congr 1
    rw [show dotProduct (∑ i, a i) t = ∑ i, dotProduct (a i) t by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm]
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  have hInner (j k : Fin d) :
      (h.gaussianFactor * h.gaussianFactor.transpose) j k =
        c ^ 2 * ∑ i, (A i * (A i).transpose) j k := by
    rw [h.gaussianFactor_covariance, h.correlation_apply]
    have hc : c ^ 2 = 1 / (n : ℝ) := by
      simp only [c, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
    simp only [hc, A, h.matchedRowGaussianFactor_covariance, covariance, h.centered, mul_zero,
      sub_zero]
  have hQuad :
      dotProduct t ((h.gaussianFactor * h.gaussianFactor.transpose).mulVec t) =
        ∑ i, dotProduct (c • t) ((A i * (A i).transpose).mulVec (c • t)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, hInner,
      Finset.mul_sum, Finset.sum_mul]
    let f := fun j k i => t j * (c ^ 2 * (A i * (A i).transpose) j k * t k)
    change (∑ j, ∑ k, ∑ i, f j k i) = _
    calc
      _ = ∑ j, ∑ i, ∑ k, f j k i := by
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ i, ∑ j, ∑ k, f j k i := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [f]
        ring
  unfold vectorFourier
  rw [integral_map hMeas.aemeasurable (measurable_vectorFourierKernel t).aestronglyMeasurable]
  simp_rw [hFourier, h.matchedRowHybrid_all]
  change (∫ a : Fin n → Vector d, ∏ i, vectorFourierKernel (c • t) (a i)) =
    vectorFourier h.gaussianTarget t
  rw [@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ E
    (fun _ => vectorFourierKernel (c • t)) spaces hFinite]
  change (∏ i, vectorFourier (gaussianLaw (A i)) (c • t)) =
    vectorFourier (gaussianLaw h.gaussianFactor) t
  simp_rw [vectorFourier_gaussianLaw, hQuad, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- A uniform absolute moment bound controls every matched row variance,
with the same exponent as in the heterogeneous endpoint estimate. -/
theorem matchedGaussianCoordinateVariance_le_of_moment (h : Observations μ X)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K) (i : Fin n) (j : Fin d)
    (hInt : Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) :
    (h.matchedGaussianCoordinateVariance i j : ℝ) ≤ K ^ (2 / q) := by
  have hq' : 0 < q := by linarith
  have hs : Integrable (fun ω => X i ω j ^ 2) μ := by
    simpa only [pow_two] using (h.squareIntegrable i j).integrable_mul (h.squareIntegrable i j)
  apply (Real.rpow_le_rpow_iff (h.matchedGaussianCoordinateVariance i j).coe_nonneg
    (Real.rpow_nonneg hK _) (show 0 < q / 2 by positivity)).mp
  rw [← Real.rpow_mul hK, show (2 / q) * (q / 2) = 1 by field_simp [hq'.ne'], Real.rpow_one]
  exact (row_second_moment_rpow_le (fun ω => X i ω j) hq hs hInt).trans hMoment

end Observations

/-- Bernstein radius for the empirical denominator of the Gaussian endpoint
when each row-coordinate variance is at most `b`. -/
def gaussianEmpiricalSecondMomentRadius (b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (4 * Real.sqrt (b * (n : ℝ)) * Real.sqrt u + 8 * b * u) / (n : ℝ)

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

/-- The unnormalized endpoint denominator has the weighted chi-square law
formed by the original row variances and independent standard normals. -/
theorem matchedRowHybrid_map_empiricalSecondMoment (h : Observations μ X) (j : Fin d) :
    (h.matchedRowHybrid n).map (fun a : Fin n → Vector d =>
      (n : ℝ) * empiricalSecondMoment (fun i (a : Fin n → Vector d) => a i) a j) =
      (standardGaussian n).map (fun z : Vector n =>
        ∑ i, (h.matchedGaussianCoordinateVariance i j : ℝ) * z i ^ 2) := by
  let v := fun i => h.matchedGaussianCoordinateVariance i j
  let ν := fun i => gaussianReal 0 (v i)
  letI : ∀ i : Fin n, SigmaFinite (ν i) := fun i => by
    dsimp [ν]
    infer_instance
  let evalj := fun (a : Fin n → Vector d) (i : Fin n) => a i j
  let rescale := fun (z : Vector n) (i : Fin n) => Real.sqrt (v i : ℝ) * z i
  let sqSum := fun (y : Vector n) => ∑ i, y i ^ 2
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.sampleSize; omega)
  have hEval : MeasurePreserving evalj (h.matchedRowHybrid n) (Measure.pi ν) := by
    rw [h.matchedRowHybrid_all]
    refine measurePreserving_pi (fun i : Fin n => gaussianLaw (h.matchedRowGaussianFactor i)) ν
      (f := fun _ (x : Vector d) => x j) ?_
    intro i
    exact ⟨measurable_pi_apply j,
      gaussianLaw_map_eval_eq_gaussianReal _ _ _ (h.matchedGaussianCoordinateVariance_diag i j)⟩
  have hScale : MeasurePreserving rescale (standardGaussian n) (Measure.pi ν) := by
    unfold standardGaussian
    refine measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1) ν
      (f := fun i x => Real.sqrt (v i : ℝ) * x) ?_
    intro i
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt (v i).coe_nonneg
  have hSq : Measurable sqSum :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)
  calc
    _ = ((h.matchedRowHybrid n).map evalj).map sqSum := by
      rw [Measure.map_map hSq hEval.measurable]
      congr 1
      ext a
      simp only [Function.comp_apply, sqSum, evalj, empiricalSecondMoment, ← mul_assoc]
      rw [mul_one_div_cancel hn.ne', one_mul]
    _ = ((standardGaussian n).map rescale).map sqSum := by rw [hEval.map_eq, hScale.map_eq]
    _ = _ := by
      rw [Measure.map_map hSq hScale.measurable]
      congr 1
      ext z
      simp only [Function.comp_apply, sqSum, rescale, mul_pow, Real.sq_sqrt (v _).coe_nonneg, v]

/-- The normalized Gaussian empirical denominator in any coordinate has
the Bernstein tail at the last hybrid, with the original row variances. -/
theorem matchedRowHybrid_empiricalSecondMoment_coordinate_tail (h : Observations μ X)
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u) (j : Fin d)
    (hMax : ∀ i, (h.matchedGaussianCoordinateVariance i j : ℝ) ≤ b) :
    (h.matchedRowHybrid n).real
      {a | gaussianEmpiricalSecondMomentRadius b n u <
        |empiricalSecondMoment (fun i (a : Fin n → Vector d) => a i) a j - 1|} ≤
      2 * Real.exp (-u) := by
  let Y := fun i (a : Fin n → Vector d) => a i j
  let v := fun i => h.matchedGaussianCoordinateVariance i j
  let s := Real.sqrt (b * (n : ℝ))
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := h.sampleSize; omega)
  have hY (i : Fin n) : Measurable (Y i) := (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hInd : iIndepFun Y (h.matchedRowHybrid n) :=
    h.matchedRowHybrid_all_independent.comp (fun _ (x : Vector d) => x j)
      (fun _ => measurable_pi_apply j)
  have hS : (∑ i, (v i : ℝ) ^ 2) ≤ s ^ 2 := by
    calc
      _ ≤ ∑ i, b * (v i : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact show (v i : ℝ) ^ 2 ≤ b * (v i : ℝ) by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hMax i) (v i).coe_nonneg
      _ = b * (n : ℝ) := by rw [← Finset.mul_sum, h.matchedGaussianCoordinateVariance_sum j]
      _ = _ := (Real.sq_sqrt (by positivity)).symm
  have hTail := gaussian_square_sum_abs_tail Y hY hInd v
    (fun i => h.matchedRowHybrid_all_map_coordinate i j) hb (Real.sqrt_nonneg _) hu hMax hS
  have hSum (a : Fin n → Vector d) :
      (∑ i, (Y i a ^ 2 - (v i : ℝ))) =
        (n : ℝ) * (empiricalSecondMoment (fun i (a : Fin n → Vector d) => a i) a j - 1) := by
    simp only [Finset.sum_sub_distrib, Y, v, h.matchedGaussianCoordinateVariance_sum j,
      empiricalSecondMoment, mul_sub, ← mul_assoc]
    field_simp [hn.ne']
  simp_rw [hSum, abs_mul, abs_of_pos hn] at hTail
  simp only [gaussianEmpiricalSecondMomentRadius]
  convert hTail using 2
  ext a
  simp only [Set.mem_setOf_eq, div_lt_iff₀ hn, s]
  rw [mul_comm (n : ℝ)]

/-- The Gaussian endpoint denominator tail holds simultaneously over all coordinates. -/
theorem matchedRowHybrid_empiricalSecondMoment_tail (h : Observations μ X)
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hMax : ∀ i j, (h.matchedGaussianCoordinateVariance i j : ℝ) ≤ b) :
    (h.matchedRowHybrid n).real
      {a | ∃ j, gaussianEmpiricalSecondMomentRadius b n u <
        |empiricalSecondMoment (fun i (a : Fin n → Vector d) => a i) a j - 1|} ≤
      2 * (d : ℝ) * Real.exp (-u) := by
  let E := fun j => {a : Fin n → Vector d | gaussianEmpiricalSecondMomentRadius b n u <
    |empiricalSecondMoment (fun i (a : Fin n → Vector d) => a i) a j - 1|}
  change (h.matchedRowHybrid n).real {a | ∃ j, a ∈ E j} ≤ _
  rw [show {a | ∃ j, a ∈ E j} = ⋃ j, E j by ext a; simp]
  calc
    _ ≤ ∑ j, (h.matchedRowHybrid n).real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin d, 2 * Real.exp (-u) :=
      Finset.sum_le_sum (fun j _ =>
        h.matchedRowHybrid_empiricalSecondMoment_coordinate_tail hb hu j (fun i => hMax i j))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The ordinary Gaussian endpoint is uniformly bounded across coordinates
at the usual Gaussian confidence radius. -/
theorem matchedRowHybrid_ordinarySum_norm_tail (h : Observations μ X) {u : ℝ} (hu : 0 < u) :
    (h.matchedRowHybrid n).real
      {a | Real.sqrt (2 * u) < ‖ordinarySum (fun i (a : Fin n → Vector d) => a i) a‖} ≤
      2 * (d : ℝ) * Real.exp (-u) := by
  let W := ordinarySum (fun i (a : Fin n → Vector d) => a i)
  let t := Real.sqrt (2 * u)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t ^ 2 = 2 * u := Real.sq_sqrt (by positivity)
  have hW : Measurable W := measurable_const.smul
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hSet : MeasurableSet {z : Vector d | t < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  change (h.matchedRowHybrid n).real (W ⁻¹' {z : Vector d | t < ‖z‖}) ≤ _
  rw [← map_measureReal_apply hW hSet, h.matchedRowHybrid_map_ordinarySum]
  let ν := h.gaussianTarget
  have hInt : Integrable (fun x : Vector d => Real.exp (t * ‖x‖)) ν :=
    gaussianLaw_integrable_exp_norm h.dimension h.gaussianFactor t
  have hMgf : mgf (fun x : Vector d => ‖x‖) ν t ≤ (2 * (d : ℝ)) * Real.exp (t ^ 2 / 2) := by
    exact gaussianLaw_integral_exp_norm_le h.dimension h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j]) t
  calc
    _ ≤ ν.real {z : Vector d | t ≤ ‖z‖} := measureReal_mono (fun _ hz => (show t < _ from hz).le)
    _ ≤ Real.exp (-t * t) * mgf (fun x : Vector d => ‖x‖) ν t :=
      measure_ge_le_exp_mul_mgf t ht hInt
    _ ≤ Real.exp (-t * t) * ((2 * (d : ℝ)) * Real.exp (t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hMgf (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, ← pow_two, ht₂]
      congr 2
      ring

end Observations

/-- A simultaneous numerator and denominator bound controls each signed
score. The sign is the choice of upper or lower face of the rectangle. -/
theorem replacementScore_sub_le_of_normalization_bounds
    {w v M r σ : ℝ} (hW : |w| ≤ M) (hV : |v - 1| ≤ r) (hr : r ≤ 1 / 2)
    (hσ : |σ| = 1) :
    |replacementScore (σ * (w / Real.sqrt v)) - replacementScore (σ * w)| ≤
      2 * M * r * (1 + 4 * M) := by
  let x := σ * w
  let y := σ * (w / Real.sqrt v)
  have hM₀ : 0 ≤ M := (abs_nonneg w).trans hW
  have hr₀ : 0 ≤ r := (abs_nonneg (v - 1)).trans hV
  have hx : |x| ≤ M := by dsimp [x]; rwa [abs_mul, hσ, one_mul]
  have hxy : |y - x| ≤ 2 * M * r := by
    rw [show y - x = (σ * w) * ((Real.sqrt v)⁻¹ - 1) by
      dsimp [x, y]
      rw [div_eq_mul_inv]
      ring, abs_mul]
    exact (mul_le_mul hx
      ((abs_inv_sqrt_sub_one_le (hV.trans hr)).trans
        (mul_le_mul_of_nonneg_left hV (by norm_num)))
      (abs_nonneg _) hM₀).trans_eq (by ring)
  have hy : |y| ≤ 2 * M := by
    calc
      _ = |y - x + x| := by rw [sub_add_cancel]
      _ ≤ |y - x| + |x| := abs_add _ _
      _ ≤ 2 * M * r + M := add_le_add hxy hx
      _ ≤ _ := by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hr)]
  have hx' : x ∈ Set.Icc (-(2 * M)) (2 * M) :=
    abs_le.mp (hx.trans (by linarith))
  have hy' : y ∈ Set.Icc (-(2 * M)) (2 * M) := abs_le.mp hy
  have hDer : ∀ z ∈ Set.Icc (-(2 * M)) (2 * M),
      ‖replacementScoreSlope z‖ ≤ 1 + 4 * M := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact (replacementScoreSlope_abs_le z).trans
      (by linarith [show |z| ≤ 2 * M from abs_le.mpr hz])
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_replacementScore z).hasDerivWithinAt) hDer (convex_Icc _ _) hx' hy'
  simp only [Real.norm_eq_abs] at hMV
  exact hMV.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq (by ring))

/-- Uniform Gaussian endpoint score radius on the simultaneous good event. -/
def gaussianEndpointScoreRadius (b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  2 * Real.sqrt (2 * u) * gaussianEmpiricalSecondMomentRadius b n u *
    (1 + 4 * Real.sqrt (2 * u))

/-- In the regime `1 ≤ u ≤ n`, the endpoint score radius is of order
`u^(3/2) / sqrt n`, with an explicit constant depending on the variance bound. -/
theorem gaussianEndpointScoreRadius_le {b u : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hu : 1 ≤ u) (hun : u ≤ (n : ℝ)) :
    gaussianEndpointScoreRadius b n u ≤
      (80 * Real.sqrt b + 160 * b) * (u * Real.sqrt u / Real.sqrt (n : ℝ)) := by
  let N := (n : ℝ)
  let M := Real.sqrt (2 * u)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hN : 0 < N := zero_lt_one.trans_le (hu.trans hun)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsU : Real.sqrt u ≤ Real.sqrt N := Real.sqrt_le_sqrt hun
  have hM₂ : M ^ 2 = 2 * u := Real.sq_sqrt (by positivity)
  have hM : M ≤ 2 * u := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu)]
  have hNum : 2 * M * (1 + 4 * M) ≤ 20 * u := by nlinarith
  have hRadius : gaussianEmpiricalSecondMomentRadius b n u ≤
      (4 * Real.sqrt b + 8 * b) * (Real.sqrt u / Real.sqrt N) := by
    have hFirst :
        4 * Real.sqrt (b * N) * Real.sqrt u / N = 4 * Real.sqrt b * (Real.sqrt u / Real.sqrt N) := by
      rw [Real.sqrt_mul hb]
      field_simp [hsN.ne']
      rw [show 4 * (Real.sqrt b * Real.sqrt N) * Real.sqrt u * Real.sqrt N =
        4 * Real.sqrt b * Real.sqrt u * (Real.sqrt N) ^ 2 by ring, Real.sq_sqrt hN.le]
    have hRest : u / N ≤ Real.sqrt u / Real.sqrt N := by
      apply (div_le_div_iff₀ hN hsN).mpr
      calc
        u * Real.sqrt N = Real.sqrt u * (Real.sqrt u * Real.sqrt N) := by
          rw [show Real.sqrt u * (Real.sqrt u * Real.sqrt N) =
            (Real.sqrt u) ^ 2 * Real.sqrt N by ring, Real.sq_sqrt hu₀]
        _ ≤ Real.sqrt u * (Real.sqrt N * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsU hsN.le) (Real.sqrt_nonneg _)
        _ = Real.sqrt u * N := by rw [← pow_two, Real.sq_sqrt hN.le]
    unfold gaussianEmpiricalSecondMomentRadius
    change (4 * Real.sqrt (b * N) * Real.sqrt u + 8 * b * u) / N ≤ _
    rw [add_div, hFirst, mul_div_assoc, add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hRest (by positivity)) _
  have hNonneg : 0 ≤ gaussianEmpiricalSecondMomentRadius b n u := by
    unfold gaussianEmpiricalSecondMomentRadius
    positivity
  calc
    _ = (2 * M * (1 + 4 * M)) * gaussianEmpiricalSecondMomentRadius b n u := by
      unfold gaussianEndpointScoreRadius
      dsimp only [M]
      ring
    _ ≤ (20 * u) * ((4 * Real.sqrt b + 8 * b) * (Real.sqrt u / Real.sqrt N)) :=
      mul_le_mul hNum hRadius hNonneg (by positivity)
    _ = _ := by dsimp only [N]; ring

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

/-- Outside a single exceptional event, each upper or lower Gaussian score
changes by at most the endpoint radius after self-normalization. -/
theorem matchedRowHybrid_replacementScore_tail (h : Observations μ X)
    {b u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hMax : ∀ i j, (h.matchedGaussianCoordinateVariance i j : ℝ) ≤ b)
    (hr : gaussianEmpiricalSecondMomentRadius b n u ≤ 1 / 2) :
    (h.matchedRowHybrid n).real {a | ∃ j σ, |σ| = 1 ∧ gaussianEndpointScoreRadius b n u <
      |replacementScore (σ * selfNormalizedSum (fun i (a : Fin n → Vector d) => a i) a j) -
        replacementScore (σ * ordinarySum (fun i (a : Fin n → Vector d) => a i) a j)|} ≤
      4 * (d : ℝ) * Real.exp (-u) := by
  let Z := fun i (a : Fin n → Vector d) => a i
  let M := Real.sqrt (2 * u)
  let r := gaussianEmpiricalSecondMomentRadius b n u
  let E := {a | M < ‖ordinarySum Z a‖}
  let F := {a | ∃ j, r < |empiricalSecondMoment Z a j - 1|}
  have hSub : {a | ∃ j σ, |σ| = 1 ∧ gaussianEndpointScoreRadius b n u <
      |replacementScore (σ * selfNormalizedSum Z a j) -
        replacementScore (σ * ordinarySum Z a j)|} ⊆ E ∪ F := by
    intro a ha
    rcases ha with ⟨j, σ, hσ, ha⟩
    by_contra! hbads
    have hW : |ordinarySum Z a j| ≤ M :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (ordinarySum Z a) j :
        |ordinarySum Z a j| ≤ ‖ordinarySum Z a‖).trans
        (le_of_not_gt (fun hgt => hbads (Or.inl hgt)))
    have hV : |empiricalSecondMoment Z a j - 1| ≤ r :=
      le_of_not_gt (fun hgt => hbads (Or.inr ⟨j, hgt⟩))
    exact (not_lt_of_ge (replacementScore_sub_le_of_normalization_bounds hW hV hr hσ)) ha
  calc
    _ ≤ (h.matchedRowHybrid n).real (E ∪ F) := measureReal_mono hSub
    _ ≤ (h.matchedRowHybrid n).real E + (h.matchedRowHybrid n).real F := measureReal_union_le _ _
    _ ≤ (2 * (d : ℝ) * Real.exp (-u)) + (2 * (d : ℝ) * Real.exp (-u)) :=
      add_le_add (h.matchedRowHybrid_ordinarySum_norm_tail hu)
        (h.matchedRowHybrid_empiricalSecondMoment_tail hb hu hMax)
    _ = _ := by ring

/-- The logarithmic confidence choice gives the Gaussian endpoint's
inverse-square exceptional probability under the original moment bound. -/
theorem matchedRowHybrid_replacementScore_log_tail_of_moment (h : Observations μ X)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 < K)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hr : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n
      (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2) :
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    (h.matchedRowHybrid n).real {a | ∃ j σ, |σ| = 1 ∧
      gaussianEndpointScoreRadius (K ^ (2 / q)) n u <
      |replacementScore (σ * selfNormalizedSum (fun i (a : Fin n → Vector d) => a i) a j) -
        replacementScore (σ * ordinarySum (fun i (a : Fin n → Vector d) => a i) a j)|} ≤
      4 / (n : ℝ) ^ 2 := by
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by have := h.sampleSize; omega)
  have hn : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.dimension
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast h.dimension
  have hu : 0 < u := by
    dsimp [u]
    linarith [Real.log_pos hn₁, Real.log_nonneg hd₁]
  have hexp : Real.exp (-u) = (((n : ℝ) ^ 2) * (d : ℝ))⁻¹ := by
    rw [show -u = -((Real.log (n : ℝ) + Real.log (n : ℝ)) + Real.log (d : ℝ)) by
      dsimp [u]
      ring, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log hn, Real.exp_log hd, pow_two]
  have hTail := h.matchedRowHybrid_replacementScore_tail (Real.rpow_pos_of_pos hK _) hu
    (fun i j => h.matchedGaussianCoordinateVariance_le_of_moment hq hK.le i j
      (hInt i j) (hMoment i j)) hr
  have hProb : 4 * (d : ℝ) * Real.exp (-u) = 4 / (n : ℝ) ^ 2 := by
    rw [hexp]
    field_simp [hn.ne', hd.ne']
    ring
  exact hTail.trans_eq hProb

/-- Replacing the Gaussian hybrid's self-normalized endpoint by the target
Gaussian changes any bounded Lipschitz test of the signed face scores
by its Lipschitz constant times the score radius, plus `4 / n²`. -/
theorem matchedRowHybrid_integral_faceScore_test_sub_le
    {ι : Type*} [Fintype ι] (h : Observations μ X)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 < K)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hr : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n
      (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2)
    (coord : ι → Fin d) (sign threshold : ι → ℝ) (hSign : ∀ j, |sign j| = 1)
    (F : (ι → ℝ) → ℝ) {C : ℝ≥0} (hLip : LipschitzWith C F)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    let score := fun (x : Vector d) j =>
      replacementScore (sign j * x (coord j)) - replacementScore (threshold j)
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    |(∫ a, F (score (selfNormalizedSum (fun i (a : Fin n → Vector d) => a i) a))
        ∂h.matchedRowHybrid n) - ∫ x, F (score x) ∂h.gaussianTarget| ≤
      (C : ℝ) * gaussianEndpointScoreRadius (K ^ (2 / q)) n u + 4 / (n : ℝ) ^ 2 := by
  let score := fun (x : Vector d) j =>
    replacementScore (sign j * x (coord j)) - replacementScore (threshold j)
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  let r := gaussianEndpointScoreRadius (K ^ (2 / q)) n u
  let ν := h.matchedRowHybrid n
  let Y := fun i (a : Fin n → Vector d) => a i
  let W := ordinarySum Y
  let T := selfNormalizedSum Y
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hr₀ : 0 ≤ r := by
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := h.sampleSize; omega)
    have hd : 1 ≤ (d : ℝ) := by exact_mod_cast h.dimension
    have hu : 0 ≤ u := by dsimp [u]; positivity
    dsimp [r, gaussianEndpointScoreRadius, gaussianEmpiricalSecondMomentRadius]
    positivity
  have hW : Measurable W := measurable_const.smul
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hV (j : Fin d) : Measurable (fun a => empiricalSecondMoment Y a j) :=
    measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const 2))
  have hT : Measurable T := measurable_pi_iff.mpr (fun j =>
    ((measurable_pi_apply j).comp hW).div (Real.continuous_sqrt.measurable.comp (hV j)))
  have hG : Measurable replacementScore :=
    (continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_replacementScore x).continuousAt)).measurable
  have hScore : Measurable score := by
    apply measurable_pi_iff.mpr
    intro j
    have hj : Measurable (fun x : Vector d => sign j * x (coord j)) :=
      measurable_const.mul (measurable_pi_apply (coord j))
    exact (hG.comp hj).sub_const _
  have hFn : Integrable (F ∘ score ∘ T) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hLip.continuous.measurable.comp (hScore.comp hT)).aestronglyMeasurable)
    exact ae_of_all _ (fun a => by
      rw [Function.comp_apply, Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hF _).1]
      exact (hF _).2)
  have hFg : Integrable (F ∘ score ∘ W) ν := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hLip.continuous.measurable.comp (hScore.comp hW)).aestronglyMeasurable)
    exact ae_of_all _ (fun a => by
      rw [Function.comp_apply, Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hF _).1]
      exact (hF _).2)
  let good := {a | ‖score (T a) - score (W a)‖ ≤ r}
  have hGood : MeasurableSet good :=
    measurableSet_le ((hScore.comp hT).sub (hScore.comp hW)).norm measurable_const
  have hBad : ν.real goodᶜ ≤ 4 / (n : ℝ) ^ 2 := by
    refine (measureReal_mono ?_).trans
      (h.matchedRowHybrid_replacementScore_log_tail_of_moment hq hK hInt hMoment hr)
    intro a ha
    have hnot : ¬ ‖score (T a) - score (W a)‖ ≤ r := ha
    have hExist : ∃ j, r < ‖(score (T a) - score (W a)) j‖ := by
      by_contra hNone
      apply hnot
      exact (pi_norm_le_iff_of_nonneg hr₀).mpr
        (fun j => le_of_not_gt (fun hj => hNone ⟨j, hj⟩))
    obtain ⟨j, hj⟩ := hExist
    refine ⟨coord j, sign j, hSign j, ?_⟩
    simp only [Pi.sub_apply, Real.norm_eq_abs, score] at hj
    convert hj using 2
    ring
  change |(∫ a, F (score (T a)) ∂ν) - ∫ x, F (score x) ∂h.gaussianTarget| ≤ _
  have hMap := integral_map (μ := ν) hW.aemeasurable
    ((hLip.continuous.measurable.comp hScore).aestronglyMeasurable)
  have hLaw : ν.map W = h.gaussianTarget := h.matchedRowHybrid_map_ordinarySum
  rw [hLaw] at hMap
  simp only [Function.comp_apply] at hMap
  rw [hMap]
  have hBound := abs_integral_sub_le_good_bad ν good hGood hFn hFg
    (m := fun _ => (C : ℝ) * r) (badCost := 1) (integrable_const _)
    (fun a ha => by
      have hh := hLip.dist_le_mul (score (T a)) (score (W a))
      rw [Real.dist_eq, dist_eq_norm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (show _ ≤ r from ha) C.coe_nonneg))
    (fun a _ => by
      change |F (score (T a)) - F (score (W a))| ≤ (1 : ℝ)
      exact abs_le.mpr ⟨by linarith [(hF (score (T a))).1, (hF (score (W a))).2],
        by linarith [(hF (score (T a))).2, (hF (score (W a))).1]⟩)
  rw [setIntegral_const, smul_eq_mul, one_mul] at hBound
  exact hBound.trans (add_le_add
    (by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (measureReal_le_one (μ := ν) (s := good)) (mul_nonneg C.coe_nonneg hr₀))) hBad)

end Observations

end ModerateDeviations
