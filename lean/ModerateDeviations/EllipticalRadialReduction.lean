import ModerateDeviations.EllipticalContrastExpectation
import Mathlib.Probability.Variance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Radial and angular reductions for the iid elliptical contrast bound. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open GenericChaining (gaussianLinear gaussianLinear_measurable)
open scoped BigOperators ENNReal

noncomputable section

/-- A weighted fluctuation of squared projections, with the Gaussian second
moments as the centers. On unit directions the scale is the latent dimension. -/
def weightedSquaredProjectionSum {ι : Type*} {n m : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin m)) (w : Fin n → ℝ) (s : ℝ) (z : Fin n → Vector m) :
    ι → ℝ := fun a => ∑ i, w i * (s * gaussianLinear (v a) (z i) ^ 2 - ‖v a‖ ^ 2)

/-- The finite weighted squared-projection process is measurable. -/
theorem measurable_weightedSquaredProjectionSum {ι : Type*} {n m : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin m)) (w : Fin n → ℝ) (s : ℝ) :
    Measurable (weightedSquaredProjectionSum v w s) := by
  apply measurable_pi_iff.mpr
  intro a
  unfold weightedSquaredProjectionSum
  apply Finset.measurable_sum
  intro i _
  have hEval : Measurable (fun z : Fin n → Vector m => gaussianLinear (v a) (z i)) :=
    (gaussianLinear_measurable (v a)).comp (measurable_pi_apply i)
  exact (((hEval.pow_const 2).const_mul s).sub_const _).const_mul _

/-- A finite measurable family with integrable coordinates has integrable maximum norm. -/
theorem integrable_norm_finiteFamily {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {f : Ω → ι → ℝ} (hM : Measurable f)
    (hI : ∀ a, Integrable (fun ω => f ω a) μ) : Integrable (fun ω => ‖f ω‖) μ := by
  have hdom := integrable_finset_sum Finset.univ (fun a _ => (hI a).norm)
  refine hdom.mono' hM.norm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => norm_nonneg (f ω a))).mpr
  intro a
  exact Finset.single_le_sum (fun b _ => norm_nonneg (f ω b)) (Finset.mem_univ a)

private theorem gaussianLinear_smul_input {m : ℕ} (v : EuclideanSpace ℝ (Fin m))
    (r : ℝ) (θ : Vector m) : gaussianLinear v (r • θ) = r * gaussianLinear v θ := by
  simp only [gaussianLinear, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem integral_copyMeasure_prod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : (Fin n → X × Y) → Z) :
    (∫ z : (Fin n → X) × (Fin n → Y), f (fun i => (z.1 i, z.2 i))
      ∂(copyMeasure n P).prod (copyMeasure n Q)) = ∫ z, f z ∂copyMeasure n (P.prod Q) := by
  have h := MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin n))
    (measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _ => P) (fun _ => Q))
  exact h.integral_comp' f

/-- Averaging over independent Gaussian radii inside the maximum bounds the
spherical fluctuation by the Gaussian fluctuation at the same weights. -/
theorem spherical_weightedSquaredProjection_le_gaussian {ι : Type*} [Fintype ι] {n m : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin m)) (w : Fin n → ℝ)
    (H : Measure ℝ) (Q : Measure (Vector m)) [IsProbabilityMeasure H] [IsProbabilityMeasure Q]
    (hHInt : Integrable (fun r : ℝ => r ^ 2) H) (hH : (∫ r : ℝ, r ^ 2 ∂H) = (m : ℝ))
    (hQ : ∀ a, Integrable (fun θ => gaussianLinear (v a) θ ^ 2) Q)
    (hPolar : (H.prod Q).map (fun z : ℝ × Vector m => z.1 • z.2) = standardGaussian m) :
    (∫ θ, ‖weightedSquaredProjectionSum v w (m : ℝ) θ‖ ∂copyMeasure n Q) ≤
      ∫ g, ‖weightedSquaredProjectionSum v w 1 g‖ ∂copyMeasure n (standardGaussian m) := by
  let ν := copyMeasure n H
  let σ := copyMeasure n Q
  let F (z : (Fin n → ℝ) × (Fin n → Vector m)) : ι → ℝ :=
    weightedSquaredProjectionSum v w 1 (fun i => z.1 i • z.2 i)
  have hmP : Measurable (fun z : ℝ × Vector m => z.1 • z.2) := measurable_fst.smul measurable_snd
  have hmF : Measurable F := (measurable_weightedSquaredProjectionSum v w 1).comp
    (measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_fst).smul
      ((measurable_pi_apply i).comp measurable_snd))
  have hR (i : Fin n) : Integrable (fun r : Fin n → ℝ => (r i) ^ 2) ν := by
    have hmap := hHInt
    rw [← map_copy_eval n H i] at hmap
    exact hmap.comp_measurable (measurable_pi_apply i)
  have hQ' (a : ι) (i : Fin n) : Integrable (fun θ : Fin n → Vector m => gaussianLinear (v a) (θ i) ^ 2) σ := by
    have hmap := hQ a
    rw [← map_copy_eval n Q i] at hmap
    exact hmap.comp_measurable (measurable_pi_apply i)
  have hFi (a : ι) : Integrable (fun z => F z a) (ν.prod σ) := by
    simp only [F, weightedSquaredProjectionSum, one_mul, gaussianLinear_smul_input, mul_pow]
    exact integrable_finset_sum _ fun i _ =>
      (((hR i).mul_prod (hQ' a i)).sub (integrable_const _)).const_mul _
  have hFn : Integrable (fun z => ‖F z‖) (ν.prod σ) := integrable_norm_finiteFamily hmF hFi
  have hEach (θ : Fin n → Vector m) (a : ι) (i : Fin n) :
      Integrable (fun r : Fin n → ℝ => w i * ((r i)^2 * gaussianLinear (v a) (θ i)^2 - ‖v a‖^2)) ν :=
    (((hR i).mul_const _).sub (integrable_const _)).const_mul _
  have hS (θ : Fin n → Vector m) (a : ι) :
      weightedSquaredProjectionSum v w (m : ℝ) θ a = ∫ r, F (r, θ) a ∂ν := by
    simp only [F, weightedSquaredProjectionSum, one_mul, gaussianLinear_smul_input, mul_pow]
    rw [integral_finset_sum _ (fun i _ => hEach θ a i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_sub ((hR i).mul_const _) (integrable_const _),
      integral_mul_const, integral_const, measureReal_univ_eq_one, one_smul]
    have hRi : (∫ r : Fin n → ℝ, (r i)^2 ∂ν) = (m : ℝ) :=
      (integral_copy_eval n H i (f := fun r => r ^ 2) (by fun_prop)).trans hH
    rw [hRi]
  have hSection (θ : Fin n → Vector m) (a : ι) : Integrable (fun r => F (r, θ) a) ν := by
    simp only [F, weightedSquaredProjectionSum, one_mul, gaussianLinear_smul_input, mul_pow]
    exact integrable_finset_sum _ fun i _ => hEach θ a i
  have hθ (θ : Fin n → Vector m) : Integrable (fun r => ‖F (r, θ)‖) ν :=
    integrable_norm_finiteFamily (hmF.comp (measurable_id.prodMk measurable_const)) (hSection θ)
  have hPoint (θ : Fin n → Vector m) : ‖weightedSquaredProjectionSum v w (m : ℝ) θ‖ ≤
      ∫ r, ‖F (r, θ)‖ ∂ν := by
    apply (pi_norm_le_iff_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).mpr
    intro a
    rw [Real.norm_eq_abs, hS θ a]
    apply abs_integral_le_integral_abs.trans
    have hAbs : Integrable (fun r => |F (r, θ) a|) ν := by
      simpa only [Real.norm_eq_abs] using (hSection θ a).norm
    exact integral_mono hAbs (hθ θ) (fun r => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F (r, θ)) a)
  have hSInt : Integrable (fun θ => ‖weightedSquaredProjectionSum v w (m : ℝ) θ‖) σ := by
    refine hFn.integral_prod_right.mono'
      (measurable_weightedSquaredProjectionSum v w (m : ℝ)).norm.aestronglyMeasurable
      (ae_of_all _ fun θ => ?_)
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hPoint θ
  calc
    _ ≤ ∫ θ, ∫ r, ‖F (r, θ)‖ ∂ν ∂σ := integral_mono hSInt hFn.integral_prod_right hPoint
    _ = ∫ z, ‖F z‖ ∂ν.prod σ := (integral_prod_symm _ hFn).symm
    _ = ∫ z : Fin n → ℝ × Vector m, ‖weightedSquaredProjectionSum v w 1
        (fun i => (z i).1 • (z i).2)‖ ∂copyMeasure n (H.prod Q) :=
      integral_copyMeasure_prod H Q (fun z => ‖weightedSquaredProjectionSum v w 1
        (fun i => (z i).1 • (z i).2)‖)
    _ = _ := by
      rw [← hPolar, ← map_copyMeasure_coordwise _ n hmP]
      have hSample : Measurable (fun z : Fin n → ℝ × Vector m => fun i => (z i).1 • (z i).2) :=
        measurable_pi_iff.mpr fun i => hmP.comp (measurable_pi_apply i)
      exact (integral_map hSample.aemeasurable
        (measurable_weightedSquaredProjectionSum v w 1).norm.aestronglyMeasurable).symm


/-- The mean absolute error of an iid empirical mean is bounded by its
root mean squared sample error, using the uncentered second moment. -/
theorem integral_abs_copyAverage_sub_mean_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (f : Ω → ℝ) (hf : Measurable f) (hf₂ : MemLp f 2 P) :
    (∫ r, |(n : ℝ)⁻¹ * (∑ i, f (r i)) - ∫ x, f x ∂P| ∂copyMeasure n P) ≤
      Real.sqrt ((∫ x, f x ^ 2 ∂P) / (n : ℝ)) := by
  let ν := copyMeasure n P
  let X : Fin n → (Fin n → Ω) → ℝ := fun i r => f (r i)
  let S : (Fin n → Ω) → ℝ := ∑ i, X i
  let Y : (Fin n → Ω) → ℝ := fun r => (n : ℝ)⁻¹ * S r
  let b := ∫ x, f x ∂P
  let L := ∫ x, f x ^ 2 ∂P
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX (i : Fin n) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hX₂ (i : Fin n) : MemLp (X i) 2 ν := by
    have h := hf₂
    rw [← map_copy_eval n P i] at h
    exact (memLp_map_measure_iff hf.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp h
  have hS₂ : MemLp S 2 ν := memLp_finset_sum' _ fun i _ => hX₂ i
  have hSApply (r : Fin n → Ω) : S r = ∑ i, X i r := Finset.sum_apply _ _ _
  have hSm : Measurable S := by
    rw [show S = (fun r => ∑ i, X i r) from funext hSApply]
    exact Finset.measurable_sum _ fun i _ => hX i
  have hY₂ : MemLp Y 2 ν := hS₂.const_mul _
  have hYm : Measurable Y := hSm.const_mul _
  have hMeanX (i : Fin n) : (∫ r, X i r ∂ν) = b := integral_copy_eval n P i hf
  have hMeanS : (∫ r, S r ∂ν) = (n : ℝ) * b := by
    simp only [hSApply]
    rw [integral_finset_sum _ (fun i _ => (hX₂ i).integrable one_le_two)]
    simp only [hMeanX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMeanY : (∫ r, Y r ∂ν) = b := by
    rw [show (fun r => Y r) = (fun r => (n : ℝ)⁻¹ * S r) from rfl, integral_const_mul, hMeanS,
      ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
  have hInd : iIndepFun X ν := (iIndepFun_copy_eval n P).comp (fun _ => f) (fun _ => hf)
  have hXSq (i : Fin n) : (∫ r, (X i r)^2 ∂ν) = L :=
    integral_copy_eval n P i (hf.pow_const 2)
  have hVarX (i : Fin n) : variance (X i) ν ≤ L := by
    exact (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans_eq (hXSq i)
  have hVarS : variance S ν ≤ (n : ℝ) * L := by
    unfold S
    rw [IndepFun.variance_sum (fun i _ => hX₂ i) (fun _ _ _ _ hij => hInd.indepFun hij)]
    exact (Finset.sum_le_sum (fun i _ => hVarX i)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hVarY : (∫ r, (Y r - b)^2 ∂ν) ≤ L / (n : ℝ) := by
    rw [← hMeanY, ← variance_eq_integral hYm.aemeasurable, show variance Y ν =
      (n : ℝ)⁻¹ ^ 2 * variance S ν from variance_mul _ _ _]
    refine (mul_le_mul_of_nonneg_left hVarS (sq_nonneg _)).trans_eq ?_
    field_simp [hnR.ne']
    ring
  have hP := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all ν fun r => abs_nonneg (Y r - b)) (ae_of_all ν fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (f := fun r => |Y r-b|) (g := fun _ => (1 : ℝ))
    (by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using (hY₂.sub (memLp_const b)).norm)
    (by exact memLp_const _)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hP
  have hA : (∫ r, |Y r - b| ∂ν) ≤ Real.sqrt (∫ r, (Y r - b)^2 ∂ν) := by
    simpa only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const,
      measureReal_univ_eq_one, one_smul, Real.sqrt_one] using hP
  simpa only [Y, hSApply, X, b, L, ν] using hA.trans (Real.sqrt_le_sqrt hVarY)

/-- For iid normalized squared radii, the deterministic weighted Gaussian
bound controls the squared-projection discrepancy after averaging the radii. -/
theorem iid_ellipticalProjection_le_of_weightedGaussian {ι : Type*} [Fintype ι] {n m : ℕ}
    (hn : 0 < n) (v : ι → EuclideanSpace ℝ (Fin m)) (hv : ∀ a, ‖v a‖ ≤ 1)
    (P H : Measure ℝ) (Q : Measure (Vector m))
    [IsProbabilityMeasure P] [IsProbabilityMeasure H] [IsProbabilityMeasure Q]
    (hP₂ : MemLp (id : ℝ → ℝ) 2 P) (hP : (∫ x : ℝ, x ∂P) = 1)
    (hHInt : Integrable (fun r : ℝ => r ^ 2) H) (hH : (∫ r : ℝ, r ^ 2 ∂H) = (m : ℝ))
    (hQ : ∀ a, Integrable (fun θ => gaussianLinear (v a) θ ^ 2) Q)
    (hPolar : (H.prod Q).map (fun z : ℝ × Vector m => z.1 • z.2) = standardGaussian m)
    {C : ℝ} (hCG : ∀ w : Fin n → ℝ,
      (∫ g, ‖weightedSquaredProjectionSum v w 1 g‖ ∂copyMeasure n (standardGaussian m)) ≤
        C * Real.sqrt (∑ i, (w i)^2)) :
    (∫ z : (Fin n → ℝ) × (Fin n → Vector m),
      ‖fun a => (n : ℝ)⁻¹ * (∑ i, z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2)) -
        ‖v a‖^2‖ ∂(copyMeasure n P).prod (copyMeasure n Q)) ≤
      (1+C) * Real.sqrt ((∫ x : ℝ, x ^ 2 ∂P) / (n : ℝ)) := by
  let ν := copyMeasure n P
  let σ := copyMeasure n Q
  let w (x : Fin n → ℝ) (i : Fin n) := (n : ℝ)⁻¹ * x i
  let U (x : Fin n → ℝ) := ∑ i, (w x i)^2
  let K (x : Fin n → ℝ) := |(n : ℝ)⁻¹ * (∑ i, x i) - 1|
  let B : ι → ℝ := fun a => ‖v a‖^2
  let F (z : (Fin n → ℝ) × (Fin n → Vector m)) : ι → ℝ :=
    fun a => (n : ℝ)⁻¹ * (∑ i, z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2)) - B a
  let G (z : (Fin n → ℝ) × (Fin n → Vector m)) : ι → ℝ :=
    weightedSquaredProjectionSum v (w z.1) (m : ℝ) z.2
  have hWm (i : Fin n) : Measurable (fun r => w r i) := (measurable_pi_apply i).const_mul _
  have hΛ (a : ι) (i : Fin n) : Measurable (fun z : Fin n → Vector m =>
      (m : ℝ) * gaussianLinear (v a) (z i)^2) :=
    (((gaussianLinear_measurable (v a)).comp (measurable_pi_apply i)).pow_const 2).const_mul _
  have hFm : Measurable F := by
    apply measurable_pi_iff.mpr
    intro a
    have hEach (i : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin n → Vector m) =>
        z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2)) :=
      ((measurable_pi_apply i).comp measurable_fst).mul ((hΛ a i).comp measurable_snd)
    exact ((Finset.measurable_sum _ (fun i _ => hEach i)).const_mul _).sub_const _
  have hGm : Measurable G := by
    apply measurable_pi_iff.mpr
    intro a
    have hEach (i : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin n → Vector m) =>
        w z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2 - B a)) :=
      ((hWm i).comp measurable_fst).mul (((hΛ a i).comp measurable_snd).sub_const _)
    exact Finset.measurable_sum _ fun i _ => hEach i
  have hXi (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) ν := by
    have h : Integrable (id : ℝ → ℝ) P := hP₂.integrable one_le_two
    rw [← map_copy_eval n P i] at h
    exact h.comp_measurable (measurable_pi_apply i)
  have hQi (a : ι) (i : Fin n) : Integrable (fun θ : Fin n → Vector m =>
      (m : ℝ) * gaussianLinear (v a) (θ i)^2) σ := by
    have h := (hQ a).const_mul (m : ℝ)
    rw [← map_copy_eval n Q i] at h
    exact h.comp_measurable (measurable_pi_apply i)
  have hF : Integrable (fun z => ‖F z‖) (ν.prod σ) := by
    apply integrable_norm_finiteFamily hFm
    intro a
    have hEach (i : Fin n) : Integrable (fun z : (Fin n → ℝ) × (Fin n → Vector m) =>
        z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2)) (ν.prod σ) :=
      (hXi i).mul_prod (hQi a i)
    exact ((integrable_finset_sum _ (fun i _ => hEach i)).const_mul _).sub (integrable_const _)
  have hG : Integrable (fun z => ‖G z‖) (ν.prod σ) := by
    apply integrable_norm_finiteFamily hGm
    intro a
    have hEach (i : Fin n) : Integrable (fun z : (Fin n → ℝ) × (Fin n → Vector m) =>
        w z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2 - B a)) (ν.prod σ) :=
      ((hXi i).const_mul ((n : ℝ)⁻¹)).mul_prod ((hQi a i).sub (integrable_const _))
    exact integrable_finset_sum _ fun i _ => hEach i
  have hK : Integrable K ν := by
    have he : Integrable (fun x : Fin n → ℝ => (n : ℝ)⁻¹ * (∑ i, x i) - 1) ν :=
      ((integrable_finset_sum _ (fun i _ => hXi i)).const_mul _).sub (integrable_const _)
    simpa only [Real.norm_eq_abs] using he.norm
  have hB : ‖B‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro a
    simp only [B, Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hv a) 2
  have hPoint (z : (Fin n → ℝ) × (Fin n → Vector m)) : ‖F z‖ ≤ ‖G z‖ + K z.1 := by
    let e := (n : ℝ)⁻¹ * (∑ i, z.1 i) - 1
    have hSplit : F z = G z + e • B := by
      funext a
      simp only [F, G, w, e, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        weightedSquaredProjectionSum, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        mul_assoc, ← Finset.sum_mul]
      ring
    rw [hSplit]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg e) hB) _
  have hUInt : Integrable U ν := by
    have hXi₂ (i : Fin n) : Integrable (fun x : Fin n → ℝ => (x i)^2) ν := by
      have h := hP₂.integrable_sq
      rw [← map_copy_eval n P i] at h
      exact h.comp_measurable (measurable_pi_apply i)
    simp only [U, w, mul_pow]
    exact integrable_finset_sum _ fun i _ => (hXi₂ i).const_mul _
  have hU₀ (x : Fin n → ℝ) : 0 ≤ U x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUm : Measurable U := Finset.measurable_sum _ fun i _ => (hWm i).pow_const 2
  have hUSqrt : Integrable (fun x => Real.sqrt (U x)) ν := by
    refine ((integrable_const (1 : ℝ)).add hUInt).mono' (Real.continuous_sqrt.measurable.comp hUm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have hz := Real.sq_sqrt (hU₀ x)
    nlinarith only [hz, hU₀ x, sq_nonneg (Real.sqrt (U x) - 1)]
  have hUMean : (∫ x, U x ∂ν) = (∫ x : ℝ, x^2 ∂P) / (n : ℝ) := by
    have hx (i : Fin n) : (∫ r : Fin n → ℝ, (r i)^2 ∂ν) = ∫ r : ℝ, r^2 ∂P :=
      integral_copy_eval n P i (f := fun r => r^2) (by fun_prop)
    have hEach (i : Fin n) : Integrable (fun r : Fin n → ℝ => (w r i)^2) ν := by
      have hi := hP₂.integrable_sq
      rw [← map_copy_eval n P i] at hi
      simpa only [w, mul_pow] using (hi.comp_measurable (measurable_pi_apply i)).const_mul ((n : ℝ)⁻¹^2)
    unfold U
    rw [integral_finset_sum _ (fun i _ => hEach i)]
    simp only [w, mul_pow, integral_const_mul, hx, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne']
    ring
  have hSqrtBound : (∫ x, Real.sqrt (U x) ∂ν) ≤ Real.sqrt ((∫ x : ℝ, x^2 ∂P) / (n : ℝ)) := by
    rw [← hUMean]
    exact Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
      isClosed_Ici (ae_of_all _ hU₀) hUInt hUSqrt
  have hC : 0 ≤ C := by
    let w₀ : Fin n → ℝ := fun _ => 1
    have hp : 0 < Real.sqrt (∑ i, (w₀ i)^2) := by
      apply Real.sqrt_pos.mpr
      simp [w₀, Nat.cast_pos.mpr hn]
    exact nonneg_of_mul_nonneg_left ((integral_nonneg fun _ => norm_nonneg _).trans (hCG w₀)) hp
  have hAngular : (∫ z, ‖G z‖ ∂ν.prod σ) ≤ C * Real.sqrt ((∫ x : ℝ, x^2 ∂P) / (n : ℝ)) := by
    rw [integral_prod _ hG]
    calc
      _ ≤ ∫ x, C * Real.sqrt (U x) ∂ν :=
        integral_mono hG.integral_prod_left (hUSqrt.const_mul _) (fun x =>
          (spherical_weightedSquaredProjection_le_gaussian v (w x) H Q hHInt hH hQ hPolar).trans (hCG (w x)))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hSqrtBound hC
  have hRadial : (∫ z : (Fin n → ℝ) × (Fin n → Vector m), K z.1 ∂ν.prod σ) ≤
      Real.sqrt ((∫ x : ℝ, x^2 ∂P) / (n : ℝ)) := by
    rw [integral_fun_fst, measureReal_univ_eq_one, one_smul]
    have h := integral_abs_copyAverage_sub_mean_le P hn id measurable_id hP₂
    simpa only [K, id_eq, hP] using h
  change (∫ z, ‖F z‖ ∂ν.prod σ) ≤ _
  calc
    _ ≤ ∫ z, ‖G z‖ + K z.1 ∂ν.prod σ := integral_mono hF
      (hG.add (by simpa only [mul_one] using hK.mul_prod (integrable_const (1 : ℝ)))) hPoint
    _ ≤ _ := by
      rw [integral_add hG (by simpa only [mul_one] using hK.mul_prod (integrable_const (1 : ℝ)))]
      exact (add_le_add hAngular hRadial).trans_eq (by ring)

end

end ModerateDeviations
