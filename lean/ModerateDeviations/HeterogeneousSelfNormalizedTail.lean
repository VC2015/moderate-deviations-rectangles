import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic

/-!
# An exponential moment for the regularized self-normalized sum

The retained rows in Appendix C.3 need only be independent, centered,
and square integrable for this bound.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private theorem exp_sub_half_sq_le_quadratic (x : ℝ) :
    Real.exp (x - x ^ 2 / 2) ≤ 1 + x + x ^ 2 / 2 := by
  let p : ℝ → ℝ := fun y => 1 + y + y ^ 2 / 2
  have hp (y : ℝ) : 0 < p y := by
    dsimp [p]
    nlinarith only [sq_nonneg (y + 1)]
  let f : ℝ → ℝ := fun y => Real.log (p y) - y + y ^ 2 / 2
  let f' : ℝ → ℝ := fun y => y * (1 + y / 2 + y ^ 2 / 2) / p y
  have hderiv (y : ℝ) : HasDerivAt f (f' y) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (2 * y / 2) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 : ℝ)
    have hpoly : HasDerivAt p (1 + 2 * y / 2) y := by
      simpa [p] using (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).add hsq)
    convert (((hpoly.log (hp y).ne').sub (hasDerivAt_id y)).add hsq) using 1
    change y * (1 + y / 2 + y ^ 2 / 2) / p y = (1 + 2 * y / 2) / p y - 1 + 2 * y / 2
    apply (div_eq_iff (hp y).ne').mpr
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (hp y).ne']
    dsimp [p]
    ring
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hderiv y).continuousAt
  have hfactor (y : ℝ) : 0 < 1 + y / 2 + y ^ 2 / 2 := by
    nlinarith only [sq_nonneg (y + 1 / 2)]
  have hpos : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf.continuousOn
      (fun y _ => (hderiv y).hasDerivWithinAt)
    intro y hy
    exact div_nonneg (mul_nonneg (interior_subset hy) (hfactor y).le) (hp y).le
  have hneg : AntitoneOn f (Set.Iic 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hf.continuousOn
      (fun y _ => (hderiv y).hasDerivWithinAt)
    intro y hy
    have hy' : y ∈ Set.Iic (0 : ℝ) := interior_subset hy
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hy' (hfactor y).le) (hp y).le
  have hzero : f 0 = 0 := by norm_num [f, p]
  have hmin : 0 ≤ f x := by
    rw [← hzero]
    rcases le_total 0 x with hx | hx
    · exact hpos (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
    · exact hneg hx (Set.mem_Iic.mpr (le_refl (0 : ℝ))) hx
  calc
    _ ≤ Real.exp (Real.log (p x)) := Real.exp_le_exp.mpr (by dsimp [f] at hmin; linarith)
    _ = _ := Real.exp_log (hp x)

private theorem integrable_exp_sub_half_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Z ω - (t * Z ω) ^ 2 / 2)) μ := by
  have hprod : Measurable (fun ω => t * Z ω) := measurable_const.mul hZ
  exact (integrable_const (Real.exp (1 / 2))).mono'
    ((hprod.sub ((hprod.pow_const 2).div_const 2)).exp).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      nlinarith only [sq_nonneg (t * Z ω - 1)])

private theorem integral_exp_sub_half_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) (hInt : Integrable Z μ)
    (hSqInt : Integrable (fun ω => Z ω ^ 2) μ) (hMean : ∫ ω, Z ω ∂μ = 0)
    (t : ℝ) :
    (∫ ω, Real.exp (t * Z ω - (t * Z ω) ^ 2 / 2) ∂μ) ≤
      Real.exp (t ^ 2 / 2 * ∫ ω, Z ω ^ 2 ∂μ) := by
  have hquad : Integrable (fun ω => t ^ 2 / 2 * Z ω ^ 2) μ := hSqInt.const_mul _
  have hlin : Integrable (fun ω => t * Z ω) μ := hInt.const_mul _
  calc
    _ ≤ ∫ ω, 1 + t * Z ω + t ^ 2 / 2 * Z ω ^ 2 ∂μ := by
      have hbound : Integrable (fun ω => 1 + t * Z ω + t ^ 2 / 2 * Z ω ^ 2) μ :=
        ((integrable_const (1 : ℝ)).add hlin).add hquad
      apply integral_mono (integrable_exp_sub_half_sq μ hZ t) hbound
      intro ω
      simpa only [mul_pow, div_mul_eq_mul_div] using exp_sub_half_sq_le_quadratic (t * Z ω)
    _ = 1 + t ^ 2 / 2 * ∫ ω, Z ω ^ 2 ∂μ := by
      have ha : Integrable (fun ω => 1 + t * Z ω) μ := (integrable_const (1 : ℝ)).add hlin
      rw [integral_add ha hquad]
      rw [show (∫ ω, 1 + t * Z ω ∂μ) = (∫ _ : Ω, (1 : ℝ) ∂μ) + ∫ ω, t * Z ω ∂μ from
        integral_add (integrable_const (1 : ℝ)) hlin]
      simp [integral_const_mul, hMean]
    _ ≤ _ := by
      simpa [add_comm] using Real.add_one_le_exp (t ^ 2 / 2 * ∫ ω, Z ω ^ 2 ∂μ)

/-- The joint linear-quadratic transform of an independent centered sum
is bounded by one after adding the total population variance. -/
theorem selfNormalized_canonical_exponential
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hIndep : iIndepFun Z μ)
    (hInt : ∀ i, Integrable (Z i) μ) (hSq : ∀ i, Integrable (fun ω => Z i ω ^ 2) μ)
    (hMean : ∀ i, ∫ ω, Z i ω ∂μ = 0) (t : ℝ) :
    let b := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ
    Integrable (fun ω => Real.exp
      (t * (∑ i, Z i ω) - t ^ 2 * ((∑ i, Z i ω ^ 2) + b) / 2)) μ ∧
    (∫ ω, Real.exp (t * (∑ i, Z i ω) - t ^ 2 * ((∑ i, Z i ω ^ 2) + b) / 2) ∂μ) ≤ 1 := by
  classical
  dsimp only
  let b := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ
  let g : ℝ → ℝ := fun x => t * x - (t * x) ^ 2 / 2
  let Y : ι → Ω → ℝ := fun i ω => g (Z i ω)
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  have hY (i : ι) : Measurable (Y i) := hg.comp (hZ i)
  have hYIndep : iIndepFun Y μ := hIndep.comp (fun _ => g) (fun _ => hg)
  have hform (ω : Ω) :
      t * (∑ i, Z i ω) - t ^ 2 * ((∑ i, Z i ω ^ 2) + b) / 2 =
        -(t ^ 2 / 2 * b) + ∑ i, Y i ω := by
    simp only [Y, g, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_pow, div_eq_mul_inv]
    rw [show (∑ i, t ^ 2 * Z i ω ^ 2 * (2 : ℝ)⁻¹) =
      t ^ 2 * (∑ i, Z i ω ^ 2) * (2 : ℝ)⁻¹ by
        simp only [Finset.sum_mul, Finset.mul_sum]]
    ring
  have hSumInt : Integrable (fun ω => Real.exp (∑ i, Y i ω)) μ := by
    have hmeas : Measurable (fun ω => ∑ i, Y i ω) := Finset.measurable_sum _ (fun i _ => hY i)
    refine (integrable_const (Real.exp ((Fintype.card ι : ℝ) * (1 / 2)))).mono'
      hmeas.exp.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ∑ _ : ι, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
        dsimp [Y, g]
        nlinarith only [sq_nonneg (t * Z i ω - 1)]
      _ = _ := by simp [nsmul_eq_mul]
  change Integrable (fun ω => Real.exp (t * (∑ i, Z i ω) -
    t ^ 2 * ((∑ i, Z i ω ^ 2) + b) / 2)) μ ∧
    (∫ ω, Real.exp (t * (∑ i, Z i ω) - t ^ 2 * ((∑ i, Z i ω ^ 2) + b) / 2) ∂μ) ≤ 1
  simp_rw [hform, Real.exp_add]
  refine ⟨hSumInt.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hprod :
      (∫ ω, Real.exp (∑ i, Y i ω) ∂μ) ≤ Real.exp (t ^ 2 / 2 * b) := by
    have heq : (∫ ω, Real.exp (∑ i, Y i ω) ∂μ) = mgf (∑ i, Y i) μ 1 := by
      simp [mgf, Finset.sum_apply]
    rw [heq, hYIndep.mgf_sum hY, show t ^ 2 / 2 * b =
      ∑ i, (t ^ 2 / 2 * ∫ ω, Z i ω ^ 2 ∂μ) from Finset.mul_sum .., Real.exp_sum]
    apply Finset.prod_le_prod (fun _ _ => mgf_nonneg)
    intro i _
    simpa [mgf, Y, g] using integral_exp_sub_half_sq_le μ (hZ i) (hInt i) (hSq i) (hMean i) t
  calc
    _ ≤ Real.exp (-(t ^ 2 / 2 * b)) * Real.exp (t ^ 2 / 2 * b) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem lintegral_gaussian_exponential (s d : ℝ) (hd : 0 < d) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (t * s - t ^ 2 * d / 2))) =
      ENNReal.ofReal (Real.exp (s ^ 2 / (2 * d)) * Real.sqrt (Real.pi / (d / 2))) := by
  have hcomplete (t : ℝ) :
      t * s - t ^ 2 * d / 2 = s ^ 2 / (2 * d) + -(d / 2) * (t - s / d) ^ 2 := by
    field_simp [hd.ne']; ring
  let g : ℝ → ℝ := fun t => Real.exp (-(d / 2) * t ^ 2)
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hg : Integrable g volume := integrable_exp_neg_mul_sq (half_pos hd)
  calc
    _ = ENNReal.ofReal (Real.exp (s ^ 2 / (2 * d))) *
        (∫⁻ t : ℝ, ENNReal.ofReal (g (t - s / d))) := by
      simp_rw [hcomplete, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact lintegral_const_mul _ (hgm.comp (measurable_id.sub_const _)).ennreal_ofReal
    _ = _ := by
      rw [lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (g t)), ←
        ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun t => Real.exp_nonneg _)]
      rw [show (∫ t, g t) = _ from integral_gaussian (d / 2),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- Integrate the canonical transform against a centered Gaussian density
whose precision is the population variance of the sum. -/
private theorem selfNormalized_gaussian_mixture
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S Q : Ω → ℝ} (hS : Measurable S) (hQ : Measurable Q) (hQ₀ : ∀ ω, 0 ≤ Q ω)
    {b : ℝ} (hb : 0 < b)
    (hcanonical : ∀ t : ℝ,
      Integrable (fun ω => Real.exp (t * S ω - t ^ 2 * (Q ω + b) / 2)) μ ∧
        (∫ ω, Real.exp (t * S ω - t ^ 2 * (Q ω + b) / 2) ∂μ) ≤ 1) :
    Integrable (fun ω =>
      Real.exp ((S ω) ^ 2 / (2 * (Q ω + 2 * b))) / Real.sqrt ((Q ω + 2 * b) / b)) μ ∧
      (∫ ω, Real.exp ((S ω) ^ 2 / (2 * (Q ω + 2 * b))) /
        Real.sqrt ((Q ω + 2 * b) / b) ∂μ) ≤ 1 := by
  let D : Ω → ℝ := fun ω => Q ω + 2 * b
  let C := Real.sqrt (Real.pi / (b / 2))
  let f : Ω → ℝ := fun ω => Real.exp ((S ω) ^ 2 / (2 * D ω)) / Real.sqrt (D ω / b)
  let k : ℝ → ℝ := fun t => Real.exp (-(b / 2) * t ^ 2)
  let g : Ω → ℝ → ℝ≥0∞ := fun ω t => ENNReal.ofReal
    (Real.exp (t * S ω - t ^ 2 * D ω / 2))
  have hD : Measurable D := hQ.add_const _
  have hD₀ (ω : Ω) : 0 < D ω := by dsimp [D]; linarith only [hQ₀ ω, hb]
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos Real.pi_pos (half_pos hb))
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  have hf₀ (ω : Ω) : 0 ≤ f ω := div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hg : Measurable (Function.uncurry g) := by
    change Measurable (fun z : Ω × ℝ => ENNReal.ofReal
      (Real.exp (z.2 * S z.1 - z.2 ^ 2 * D z.1 / 2)))
    fun_prop
  have hgauss (ω : Ω) : (∫⁻ t, g ω t) = ENNReal.ofReal C * ENNReal.ofReal (f ω) := by
    rw [lintegral_gaussian_exponential _ _ (hD₀ ω), ← ENNReal.ofReal_mul hC.le]
    congr 1
    dsimp only [C, f]
    have hr : Real.sqrt (Real.pi / (D ω / 2)) =
        Real.sqrt (Real.pi / (b / 2)) / Real.sqrt (D ω / b) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hb.ne', (hD₀ ω).ne']
    rw [hr]
    ring
  have hfixed (t : ℝ) : (∫⁻ ω, g ω t ∂μ) ≤ ENNReal.ofReal (k t) := by
    let F : Ω → ℝ := fun ω => Real.exp (t * S ω - t ^ 2 * (Q ω + b) / 2)
    have hsplit (ω : Ω) : g ω t = ENNReal.ofReal (k t) * ENNReal.ofReal (F ω) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      change ENNReal.ofReal (Real.exp (t * S ω - t ^ 2 * D ω / 2)) =
        ENNReal.ofReal (Real.exp (-(b / 2) * t ^ 2) * Real.exp (t * S ω - t ^ 2 * (Q ω + b) / 2))
      rw [← Real.exp_add]
      congr 2
      dsimp [D]
      ring
    have hFint : Integrable F μ := (hcanonical t).1
    have hF : Measurable F := by
      dsimp only [F]
      fun_prop
    simp_rw [hsplit]
    rw [lintegral_const_mul _ hF.ennreal_ofReal, ←
      ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ fun _ => Real.exp_nonneg _)]
    calc
      _ ≤ ENNReal.ofReal (k t) * 1 :=
        mul_le_mul_left' (ENNReal.ofReal_le_one.mpr (hcanonical t).2) _
      _ = _ := mul_one _
  have hmain :
      ENNReal.ofReal C * (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← lintegral_const_mul _ hf.ennreal_ofReal]
    simp_rw [← hgauss]
    rw [lintegral_lintegral_swap hg.aemeasurable]
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal (k t) := lintegral_mono hfixed
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (half_pos hb))
          (ae_of_all _ fun t => Real.exp_nonneg _), integral_gaussian]
  have hmass : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ 1 := by
    apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top).mp
    simpa only [mul_one] using hmain
  have hFint : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hf₀)).mp
      ((hmass.trans_lt ENNReal.one_lt_top).ne)
  refine ⟨hFint, ENNReal.ofReal_le_one.mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ hf₀)]
  exact hmass

/-- Independent centered square-integrable rows have a uniform exponential moment
with denominator given by their quadratic sum and total population variance. -/
theorem selfNormalized_exp_sq_moment
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hIndep : iIndepFun Z μ)
    (hInt : ∀ i, Integrable (Z i) μ) (hSq : ∀ i, Integrable (fun ω => Z i ω ^ 2) μ)
    (hMean : ∀ i, ∫ ω, Z i ω ∂μ = 0) (hb : 0 < ∑ i, ∫ ω, Z i ω ^ 2 ∂μ) :
    let b := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ
    let E := fun ω => Real.exp ((∑ i, Z i ω) ^ 2 / (4 * ((∑ i, Z i ω ^ 2) + 2 * b)))
    Integrable E μ ∧ (∫ ω, E ω ∂μ) ≤ 2 := by
  classical
  let b := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ
  let S : Ω → ℝ := fun ω => ∑ i, Z i ω
  let Q : Ω → ℝ := fun ω => ∑ i, Z i ω ^ 2
  let T : Ω → ℝ := fun ω => (Q ω + 2 * b) / b
  let E : Ω → ℝ := fun ω => Real.exp (S ω ^ 2 / (4 * (Q ω + 2 * b)))
  let F : Ω → ℝ := fun ω =>
    Real.exp (S ω ^ 2 / (2 * (Q ω + 2 * b))) / Real.sqrt (T ω)
  let A : Ω → ℝ := fun ω => (T ω + 1) / 2
  have hS : Measurable S := Finset.measurable_sum _ (fun i _ => hZ i)
  have hQ : Measurable Q := Finset.measurable_sum _ (fun i _ => (hZ i).pow_const 2)
  have hQ₀ (ω : Ω) : 0 ≤ Q ω := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hdenom (ω : Ω) : 0 < Q ω + 2 * b := by linarith only [hQ₀ ω, hb]
  have hT₀ (ω : Ω) : 0 < T ω := div_pos (hdenom ω) hb
  have hE : Measurable E := by dsimp only [E]; fun_prop
  have hQint : Integrable Q μ := integrable_finset_sum _ (fun i _ => hSq i)
  have hTint : Integrable T μ := (hQint.add (integrable_const _)).div_const _
  have hAint : Integrable A μ := (hTint.add (integrable_const _)).div_const _
  obtain ⟨hFint, hFmean⟩ := selfNormalized_gaussian_mixture μ hS hQ hQ₀ hb
    (fun t => selfNormalized_canonical_exponential μ Z hZ hIndep hInt hSq hMean t)
  change Integrable E μ ∧ (∫ ω, E ω ∂μ) ≤ 2
  change Integrable F μ at hFint
  change (∫ ω, F ω ∂μ) ≤ 1 at hFmean
  -- Two applications of the arithmetic-geometric mean inequality remove the
  -- square-root denominator and leave only the first moment of the quadratic sum.
  have hbound (ω : Ω) : E ω ≤ (F ω + A ω) / 2 := by
    have hroot : 0 < Real.sqrt (T ω) := Real.sqrt_pos.2 (hT₀ ω)
    have hsq : (E ω) ^ 2 = Real.exp (S ω ^ 2 / (2 * (Q ω + 2 * b))) := by
      rw [pow_two]
      dsimp only [E]
      rw [← Real.exp_add]
      congr 1
      field_simp [(hdenom ω).ne']; ring
    have hsqrt : Real.sqrt (T ω) ≤ A ω := by
      dsimp only [A]
      apply (Real.sqrt_le_left (by linarith only [(hT₀ ω).le])).mpr
      nlinarith only [sq_nonneg (T ω - 1)]
    have hcore : E ω ≤ (F ω + Real.sqrt (T ω)) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      apply (mul_le_mul_right hroot).mp
      dsimp only [F]
      rw [add_mul, div_mul_cancel₀ _ hroot.ne', ← hsq]
      nlinarith only [sq_nonneg (E ω - Real.sqrt (T ω))]
    linarith only [hcore, hsqrt]
  have hDom : Integrable (fun ω => (F ω + A ω) / 2) μ := (hFint.add hAint).div_const _
  have hEint : Integrable E μ := hDom.mono' hE.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact hbound ω)
  have hQmean : (∫ ω, Q ω ∂μ) = b := by
    exact integral_finset_sum _ (fun i _ => hSq i)
  have hTmean : (∫ ω, T ω ∂μ) = 3 := by
    dsimp only [T]
    rw [integral_div, integral_add hQint (integrable_const _), hQmean]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    field_simp [hb.ne']
    ring
  have hAmean : (∫ ω, A ω ∂μ) = 2 := by
    dsimp only [A]
    rw [integral_div, integral_add hTint (integrable_const _), hTmean]
    norm_num
  refine ⟨hEint, (integral_mono hEint hDom hbound).trans ?_⟩
  rw [integral_div, integral_add hFint hAint, hAmean]
  linarith only [hFmean]

/-- The regularized scalar tail bound used in Appendix C.3. -/
theorem selfNormalized_scalar_tail
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (hIndep : iIndepFun Z μ)
    (hInt : ∀ i, Integrable (Z i) μ) (hSq : ∀ i, Integrable (fun ω => Z i ω ^ 2) μ)
    (hMean : ∀ i, ∫ ω, Z i ω ∂μ = 0) (hb : 0 < ∑ i, ∫ ω, Z i ω ^ 2 ∂μ)
    {u : ℝ} (hu : 0 ≤ u) :
    let b := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ
    μ.real {ω | u * Real.sqrt ((∑ i, Z i ω ^ 2) + 5 * b) ≤ |∑ i, Z i ω|} ≤
      Real.sqrt 2 * Real.exp (-(u ^ 2) / 8) := by
  classical
  let b := ∑ i, ∫ ω, Z i ω ^ 2 ∂μ
  let S : Ω → ℝ := fun ω => ∑ i, Z i ω
  let Q : Ω → ℝ := fun ω => ∑ i, Z i ω ^ 2
  let E : Ω → ℝ := fun ω => Real.exp (S ω ^ 2 / (4 * (Q ω + 2 * b)))
  let A : Set Ω := {ω | u * Real.sqrt (Q ω + 5 * b) ≤ |S ω|}
  change μ.real A ≤ _
  obtain ⟨hEint, hEmean⟩ := selfNormalized_exp_sq_moment μ Z hZ hIndep hInt hSq hMean hb
  change Integrable E μ at hEint
  change (∫ ω, E ω ∂μ) ≤ 2 at hEmean
  have hsub : A ⊆ {ω | Real.exp (u ^ 2 / 4) ≤ E ω} := by
    intro ω hω
    change u * Real.sqrt (Q ω + 5 * b) ≤ |S ω| at hω
    have hQ₀ : 0 ≤ Q ω := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hQ₂ : 0 < Q ω + 2 * b := by linarith only [hQ₀, hb]
    have hQ₅ : 0 ≤ Q ω + 5 * b := by linarith only [hQ₀, hb]
    have hs := (sq_le_sq₀ (mul_nonneg hu (Real.sqrt_nonneg _)) (abs_nonneg _)).mpr hω
    rw [mul_pow, Real.sq_sqrt hQ₅, sq_abs] at hs
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < 4 * (Q ω + 2 * b))).mpr
    nlinarith only [hs, mul_nonneg (sq_nonneg u) hb.le]
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω => Real.exp_nonneg (S ω ^ 2 / (4 * (Q ω + 2 * b))))
    hEint (Real.exp (u ^ 2 / 4))
  have htail : μ.real A ≤ 2 * Real.exp (-(u ^ 2) / 4) := by
    rw [show -(u ^ 2) / 4 = -(u ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
      (hMarkov.trans hEmean)
  have h₀ : 0 ≤ μ.real A := measureReal_nonneg
  have h₁ : μ.real A ≤ 1 := measureReal_le_one
  apply (sq_le_sq₀ h₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))).mp
  calc
    _ = μ.real A * μ.real A := pow_two _
    _ ≤ 1 * (2 * Real.exp (-(u ^ 2) / 4)) :=
      mul_le_mul h₁ htail h₀ zero_le_one
    _ = _ := by
      rw [one_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring

end ModerateDeviations
