import ModerateDeviations.EllipticalRadialReduction
import ModerateDeviations.HeterogeneousGaussianBridgeMean
import ModerateDeviations.GaussianCopies

/-! Symmetrization and a Gaussian rotation for centered squared projections. -/

namespace ModerateDeviations

open MeasureTheory GenericChaining RectangleCLT
open scoped BigOperators

noncomputable section

private theorem integral_norm_le_symmetrized {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ι → ℝ} (hf : Measurable f)
    (hI : ∀ a, Integrable (fun ω => f ω a) μ)
    (hMean : ∀ a, (∫ ω, f ω a ∂μ) = 0) :
    (∫ ω, ‖f ω‖ ∂μ) ≤ ∫ z : Ω × Ω, ‖f z.1 - f z.2‖ ∂μ.prod μ := by
  let D (z : Ω × Ω) := f z.1 - f z.2
  have hD : Measurable D := (hf.comp measurable_fst).sub (hf.comp measurable_snd)
  have hDI (a : ι) : Integrable (fun z => D z a) (μ.prod μ) := by
    have hFst : Integrable (fun z : Ω × Ω => f z.1 a) (μ.prod μ) := by
      simpa only [mul_one] using (hI a).mul_prod (integrable_const (1 : ℝ) (μ := μ))
    have hSnd : Integrable (fun z : Ω × Ω => f z.2 a) (μ.prod μ) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod (hI a)
    exact hFst.sub hSnd
  have hDN := integrable_norm_finiteFamily hD hDI
  have hPoint (ω : Ω) : ‖f ω‖ ≤ ∫ y, ‖D (ω, y)‖ ∂μ := by
    have hCoord (a : ι) : Integrable (fun y => D (ω, y) a) μ := by
      change Integrable (fun y => f ω a - f y a) μ
      exact (integrable_const (f ω a)).sub (hI a)
    have hDNI := integrable_norm_finiteFamily (hD.comp (measurable_const.prodMk measurable_id)) hCoord
    apply (pi_norm_le_iff_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).mpr
    intro a
    have hEq : (∫ y, D (ω, y) a ∂μ) = f ω a := by
      simp only [D, Pi.sub_apply, integral_sub (integrable_const _) (hI a), integral_const,
        hMean, measureReal_univ_eq_one, one_smul, sub_zero]
    rw [Real.norm_eq_abs, ← hEq]
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono (hCoord a).abs hDNI (fun y => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (D (ω, y)) a)
  rw [integral_prod _ hDN]
  exact integral_mono (integrable_norm_finiteFamily hf hI) hDN.integral_prod_left hPoint

private theorem gaussianLinear_input_add_smul {m : ℕ} (v : EuclideanSpace ℝ (Fin m))
    (c d : ℝ) (g h : Vector m) :
    gaussianLinear v (c • g + d • h) = c * gaussianLinear v g + d * gaussianLinear v h := by
  simp only [gaussianLinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The weighted centered Gaussian square process is bounded by twice the
expected norm of its decoupled Gaussian product process. -/
theorem gaussian_weightedSquaredProjection_le_decoupled {ι : Type*} [Fintype ι] {n m : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin m)) (w : Fin n → ℝ) :
    (∫ g, ‖weightedSquaredProjectionSum v w 1 g‖ ∂(copyMeasure n (RectangleCLT.standardGaussian m))) ≤
      2 * ∫ z : (Fin n → Vector m) × (Fin n → Vector m),
        ‖fun a => ∑ i, w i * gaussianLinear (v a) (z.1 i) * gaussianLinear (v a) (z.2 i)‖
        ∂((copyMeasure n (RectangleCLT.standardGaussian m)).prod
          (copyMeasure n (RectangleCLT.standardGaussian m))) := by
  let γ := copyMeasure n (RectangleCLT.standardGaussian m)
  let Γ := (RectangleCLT.standardGaussian (n * m)).prod (RectangleCLT.standardGaussian (n * m))
  let F := weightedSquaredProjectionSum v w 1
  let D (z : (Fin n → Vector m) × (Fin n → Vector m)) := F z.1 - F z.2
  let B (z : (Fin n → Vector m) × (Fin n → Vector m)) : ι → ℝ :=
    fun a => ∑ i, w i * gaussianLinear (v a) (z.1 i) * gaussianLinear (v a) (z.2 i)
  have hF : Measurable F := measurable_weightedSquaredProjectionSum v w 1
  have hSquare (a : ι) (i : Fin n) : Integrable (fun g : Fin n → Vector m =>
      gaussianLinear (v a) (g i) ^ 2) γ := by
    have h := gaussianLinear_integrable_pow (v a) 2
    change Integrable _ (RectangleCLT.standardGaussian m) at h
    rw [← map_copy_eval n (RectangleCLT.standardGaussian m) i] at h
    exact h.comp_measurable (measurable_pi_apply i)
  have hTerm (a : ι) (i : Fin n) : Integrable (fun g : Fin n → Vector m =>
      w i * (gaussianLinear (v a) (g i) ^ 2 - ‖v a‖ ^ 2)) γ :=
    ((hSquare a i).sub (integrable_const _)).const_mul _
  have hFi (a : ι) : Integrable (fun g => F g a) γ := by
    simpa only [F, weightedSquaredProjectionSum, one_mul] using
      integrable_finset_sum Finset.univ (fun i _ => hTerm a i)
  have hMean (a : ι) : (∫ g, F g a ∂γ) = 0 := by
    simp only [F, weightedSquaredProjectionSum, one_mul]
    rw [integral_finset_sum _ (fun i _ => hTerm a i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, integral_sub (hSquare a i) (integrable_const _),
      integral_const, measureReal_univ_eq_one, one_smul]
    have hGaussian : (∫ g : Vector m, gaussianLinear (v a) g ^ 2 ∂(RectangleCLT.standardGaussian m)) =
        ‖v a‖ ^ 2 := gaussianLinear_integral_sq _
    rw [integral_copy_eval n (RectangleCLT.standardGaussian m) i
      ((gaussianLinear_measurable (v a)).pow_const 2), hGaussian, sub_self, mul_zero]
  have hD : Measurable D := (hF.comp measurable_fst).sub (hF.comp measurable_snd)
  have hB : Measurable B := by
    apply measurable_pi_iff.mpr
    intro a
    apply Finset.measurable_sum
    intro i _
    have hEval : Measurable (fun g : Fin n → Vector m => gaussianLinear (v a) (g i)) :=
      (gaussianLinear_measurable (v a)).comp (measurable_pi_apply i)
    exact ((hEval.comp measurable_fst).const_mul (w i)).mul (hEval.comp measurable_snd)
  let split := Prod.map (@splitGaussianSample n m) (@splitGaussianSample n m)
  have hSplit : MeasurePreserving split Γ (γ.prod γ) :=
    (show MeasurePreserving (@splitGaussianSample n m) (RectangleCLT.standardGaussian (n * m)) γ from
      ⟨measurable_splitGaussianSample, map_splitGaussianSample⟩).prod
    (show MeasurePreserving (@splitGaussianSample n m) (RectangleCLT.standardGaussian (n * m)) γ from
      ⟨measurable_splitGaussianSample, map_splitGaussianSample⟩)
  let c := Real.sqrt (1 / 2 : ℝ)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let rot := gaussianBridgeMix (d := n * m) c c
  have hRot : MeasurePreserving rot Γ Γ := gaussianBridgeMix_preserving (by rw [hc]; norm_num)
  have hDiff (z : Vector (n * m) × Vector (n * m)) :
      D (split (rot z)) = (2 : ℝ) • B (split z) := by
    funext a
    simp only [D, F, weightedSquaredProjectionSum, one_mul, Pi.sub_apply, B,
      Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let x := splitGaussianSample z.1 i
    let y := splitGaussianSample z.2 i
    change w i * (gaussianLinear (v a) (c • x + c • y) ^ 2 - ‖v a‖ ^ 2) -
      w i * (gaussianLinear (v a) (c • x - c • y) ^ 2 - ‖v a‖ ^ 2) =
        2 * (w i * gaussianLinear (v a) x * gaussianLinear (v a) y)
    rw [sub_eq_add_neg (c • x), ← neg_smul, gaussianLinear_input_add_smul,
      gaussianLinear_input_add_smul]
    calc
      _ = (4 * c ^ 2) * (w i * gaussianLinear (v a) x * gaussianLinear (v a) y) := by ring
      _ = _ := by rw [hc]; ring
  change (∫ g, ‖F g‖ ∂γ) ≤ 2 * ∫ z, ‖B z‖ ∂γ.prod γ
  calc
    _ ≤ ∫ z, ‖D z‖ ∂γ.prod γ := integral_norm_le_symmetrized γ hF hFi hMean
    _ = ∫ z, ‖D (split (rot z))‖ ∂Γ := by
      have hPres := hSplit.comp hRot
      rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable hD.norm.aestronglyMeasurable]
      rfl
    _ = 2 * ∫ z, ‖B (split z)‖ ∂Γ := by
      simp_rw [hDiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [integral_const_mul]
    _ = 2 * ∫ z, ‖B z‖ ∂γ.prod γ := by
      rw [← hSplit.map_eq, integral_map hSplit.measurable.aemeasurable hB.norm.aestronglyMeasurable]

end

end ModerateDeviations
