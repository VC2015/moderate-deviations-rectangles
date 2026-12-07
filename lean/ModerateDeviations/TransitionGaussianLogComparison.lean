import RectangleCLT.GaussianComparisonInterpolation
import RectangleCLT.InterpolationIntegration
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The Gaussian log-expectation comparison in the transition argument. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT Set
open scoped BigOperators Matrix

noncomputable section

private def partialOne {d : ℕ} (F : Vector d → ℝ) (x : Vector d) (j : Fin d) : ℝ :=
  fderiv ℝ F x (Pi.single j 1)

private def partialTwo {d : ℕ} (F : Vector d → ℝ) (x : Vector d) (j k : Fin d) : ℝ :=
  fderiv ℝ (fun y => partialOne F y j) x (Pi.single k 1)

private theorem clm_vector_sum {d : ℕ} (L : Vector d →L[ℝ] ℝ) (y : Vector d) :
    L y = ∑ j, y j * L (Pi.single j 1) := by
  have hy : (∑ j, y j • (Pi.single j 1 : Vector d)) = y := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  conv_lhs => rw [← hy]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]

private theorem contDiff_partialOne {d : ℕ} {F : Vector d → ℝ} (hF : ContDiff ℝ 2 F) (j : Fin d) :
    ContDiff ℝ 1 (fun x => partialOne F x j) := by
  exact (hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private theorem continuous_partialTwo {d : ℕ} {F : Vector d → ℝ} (hF : ContDiff ℝ 2 F)
    (j k : Fin d) : Continuous (fun x => partialTwo F x j k) :=
  ((contDiff_partialOne hF j).continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem partialTwo_eq_iteratedFDeriv {d : ℕ} {F : Vector d → ℝ} (hF : ContDiff ℝ 2 F)
    (x : Vector d) (j k : Fin d) :
    partialTwo F x j k = iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1) := by
  let e : Fin 1 → Vector d := fun _ => Pi.single j 1
  have hd := ((hF.differentiable_iteratedFDeriv (m := 1) (by norm_num)) x).hasFDerivAt
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vector d) ℝ e).hasFDerivAt.comp x hd
  have heq : (fun y => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vector d) ℝ e)
      (iteratedFDeriv ℝ 1 F y)) = (fun y => partialOne F y j) := by
    funext y
    simp [partialOne, e, iteratedFDeriv_one_apply]
  change HasFDerivAt (fun y => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vector d) ℝ e)
    (iteratedFDeriv ℝ 1 F y)) _ x at h
  rw [heq] at h
  rw [partialTwo, h.fderiv, iteratedFDeriv_succ_apply_left]
  simp [e]

private theorem partial_direction_bound {d : ℕ} {F : Vector d → ℝ} {L : ℝ}
    (hG : ∀ x, (∑ j, |partialOne F x j|) ≤ L) (x w : Vector d) :
    ‖fderiv ℝ F x w‖ ≤ L * ‖w‖ := by
  rw [clm_vector_sum, Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |w j * partialOne F x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |partialOne F x j| * ‖w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, mul_comm |w j|]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hG x) (norm_nonneg _)

private theorem partialOne_bound {d : ℕ} {F : Vector d → ℝ} {L : ℝ}
    (hG : ∀ x, (∑ j, |partialOne F x j|) ≤ L) (x : Vector d) (j : Fin d) :
    |partialOne F x j| ≤ L :=
  (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hG x)

private theorem partialTwo_bound {d : ℕ} {F : Vector d → ℝ} {L : ℝ}
    (hH : ∀ x, (∑ j, ∑ k, |partialTwo F x j k|) ≤ L)
    (x : Vector d) (j k : Fin d) : |partialTwo F x j k| ≤ L := by
  apply le_trans (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  exact (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (hH x)

private theorem gaussian_partialOne_scaled_stein {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) {L H : ℝ} (hG : ∀ x j, |partialOne F x j| ≤ L)
    (hH : ∀ x j k, |partialTwo F x j k| ≤ H)
    (A : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (r : Vector d) (j : Fin d) :
    (∫ x, x j * partialOne F (a • x + r) j ∂gaussianLaw A) =
      ∑ k, (A * A.transpose) j k *
        ∫ x, a * partialTwo F (a • x + r) j k ∂gaussianLaw A := by
  have hp : Continuous (fun x : Vector d => a • x + r) := by fun_prop
  apply gaussianLaw_stein A j
  · intro x l
    have hLine : HasDerivAt (fun t : ℝ => a • (x + t • fun k => A k l) + r)
        (a • fun k => A k l) 0 := by
      simpa only [one_smul] using
        ((((hasDerivAt_id (0 : ℝ)).smul_const (fun k => A k l)).const_add x).const_smul a).add_const r
    have hd := ((contDiff_partialOne hF j).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hLine
    simp only [zero_smul, add_zero] at hd
    convert hd using 1
    rw [clm_vector_sum]
    exact Finset.sum_congr rfl (fun k _ => by simp only [partialTwo, Pi.smul_apply, smul_eq_mul]; ring)
  · exact ((contDiff_partialOne hF j).continuous.comp hp).measurable
  · intro k
    exact (continuous_const.mul ((continuous_partialTwo hF j k).comp hp)).measurable
  · exact ⟨L, fun x => hG _ _⟩
  · refine ⟨|a| * H, fun x k => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hH _ _ _) (abs_nonneg _)

private def gaussianTestExpectation {d : ℕ} (F : Vector d → ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : ℝ :=
  ∫ z, F (FaceSmoother.gaussianComparisonPoint t z) ∂(gaussianLaw A).prod (gaussianLaw B)

private theorem integrable_test_on_gaussian_path {d : ℕ} {F : Vector d → ℝ}
    (hF : Continuous F) (hB : ∀ x, ‖F x‖ ≤ 1) (A B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Integrable (fun z => F (FaceSmoother.gaussianComparisonPoint t z))
      ((gaussianLaw A).prod (gaussianLaw B)) :=
  (integrable_const (1 : ℝ)).mono'
    (hF.comp (FaceSmoother.continuous_gaussianComparisonPoint t)).aestronglyMeasurable
    (ae_of_all _ fun z => hB (FaceSmoother.gaussianComparisonPoint t z))

private theorem continuous_gaussianTestExpectation {d : ℕ} {F : Vector d → ℝ}
    (hF : Continuous F) (hB : ∀ x, ‖F x‖ ≤ 1) (A B : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (gaussianTestExpectation F A B) := by
  unfold gaussianTestExpectation
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (F := fun t : ℝ => fun z : Vector d × Vector d => F (FaceSmoother.gaussianComparisonPoint t z))
  · intro t
    exact (hF.comp (FaceSmoother.continuous_gaussianComparisonPoint t)).aestronglyMeasurable
  · intro t
    exact ae_of_all _ (fun z => hB _)
  · exact integrable_const _
  · filter_upwards [] with z
    apply hF.comp
    unfold FaceSmoother.gaussianComparisonPoint
    fun_prop

private theorem hasDerivAt_gaussianTestExpectation_raw {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) (hB : ∀ x, ‖F x‖ ≤ 1) {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ x, (∑ j, |partialOne F x j|) ≤ L)
    (A B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (gaussianTestExpectation F A B)
      (∫ z, fderiv ℝ F (FaceSmoother.gaussianComparisonPoint t z)
        (FaceSmoother.gaussianComparisonVelocity t z) ∂(gaussianLaw A).prod (gaussianLaw B)) t := by
  let P := (gaussianLaw A).prod (gaussianLaw B)
  let ε := min t (1 - t) / 2
  let a := 1 / (2 * Real.sqrt ((1 - t) / 2))
  let b := 1 / (2 * Real.sqrt (t / 2))
  have htcomp : 0 < 1 - t := sub_pos.mpr ht1
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεt : ε ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε1 : ε ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hlocal {r : ℝ} (hr : r ∈ Metric.ball t ε) :
      t / 2 < r ∧ (1 - t) / 2 < 1 - r := by
    have habs : |r - t| < ε := by simpa only [Metric.mem_ball, Real.dist_eq] using hr
    have hh := abs_lt.mp habs
    constructor <;> linarith
  have hrpos {r : ℝ} (hr : r ∈ Metric.ball t ε) : 0 < r :=
    lt_trans (by positivity : 0 < t / 2) (hlocal hr).1
  have hrone {r : ℝ} (hr : r ∈ Metric.ball t ε) : r < 1 := by
    have := (hlocal hr).2
    linarith
  have hca {r : ℝ} (hr : r ∈ Metric.ball t ε) : 1 / (2 * Real.sqrt (1 - r)) ≤ a := by
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlocal hr).2.le) (by norm_num))
  have hcb {r : ℝ} (hr : r ∈ Metric.ball t ε) : 1 / (2 * Real.sqrt r) ≤ b := by
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlocal hr).1.le) (by norm_num))
  have hF' (r : ℝ) : Continuous (fun z => F (FaceSmoother.gaussianComparisonPoint r z)) :=
    hF.continuous.comp (FaceSmoother.continuous_gaussianComparisonPoint r)
  have hD (r : ℝ) : Continuous (fun z : Vector d × Vector d =>
      fderiv ℝ F (FaceSmoother.gaussianComparisonPoint r z) (FaceSmoother.gaussianComparisonVelocity r z)) := by
    apply ((hF.continuous_fderiv (by norm_num)).comp (FaceSmoother.continuous_gaussianComparisonPoint r)).clm_apply
    unfold FaceSmoother.gaussianComparisonVelocity
    fun_prop
  have hNA : Integrable (fun z : Vector d × Vector d => ‖z.1‖) P := by
    simpa only [mul_one] using (gaussianLaw_integrable_norm A).mul_prod (integrable_const (1 : ℝ))
  have hNB : Integrable (fun z : Vector d × Vector d => ‖z.2‖) P := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod (gaussianLaw_integrable_norm B)
  have hInt : Integrable (fun z : Vector d × Vector d => L * (a * ‖z.1‖ + b * ‖z.2‖)) P :=
    ((hNA.const_mul a).add (hNB.const_mul b)).const_mul L
  have hBound (z : Vector d × Vector d) (r : ℝ) (hr : r ∈ Metric.ball t ε) :
      ‖fderiv ℝ F (FaceSmoother.gaussianComparisonPoint r z)
        (FaceSmoother.gaussianComparisonVelocity r z)‖ ≤ L * (a * ‖z.1‖ + b * ‖z.2‖) := by
    apply (partial_direction_bound hG _ _).trans
    apply mul_le_mul_of_nonneg_left _ hL
    unfold FaceSmoother.gaussianComparisonVelocity
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_neg]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (1 - r))),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt r))]
    exact add_le_add (mul_le_mul_of_nonneg_right (hca hr) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hcb hr) (norm_nonneg _))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (bound := fun z : Vector d × Vector d => L * (a * ‖z.1‖ + b * ‖z.2‖)) (ε := ε)
    (F := fun r z => F (FaceSmoother.gaussianComparisonPoint r z))
    (F' := fun r z => fderiv ℝ F (FaceSmoother.gaussianComparisonPoint r z)
      (FaceSmoother.gaussianComparisonVelocity r z)) (x₀ := t) hε
    (Filter.Eventually.of_forall fun r => (hF' r).aestronglyMeasurable)
    (integrable_test_on_gaussian_path hF.continuous hB A B t)
    (hD t).aestronglyMeasurable (ae_of_all _ hBound) hInt
    (ae_of_all _ fun z r hr => ((hF.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r
      (FaceSmoother.hasDerivAt_gaussianComparisonPoint z (hrpos hr) (hrone hr)))
  exact hd.2

private theorem integrable_partialTwo_scaled_prod {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) {H : ℝ} (hH : ∀ x j k, |partialTwo F x j k| ≤ H)
    (A B : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (j k : Fin d) :
    Integrable (fun z : Vector d × Vector d => partialTwo F (a • z.1 + b • z.2) j k)
      ((gaussianLaw A).prod (gaussianLaw B)) := by
  have hp : Continuous (fun z : Vector d × Vector d => a • z.1 + b • z.2) := by fun_prop
  apply (integrable_const H).mono' ((continuous_partialTwo hF j k).comp hp).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    simpa only [Real.norm_eq_abs] using hH (a • z.1 + b • z.2) j k

private theorem integrable_partialOne_scaled_prod_first {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) {L : ℝ} (hG : ∀ x j, |partialOne F x j| ≤ L)
    (A B : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (j : Fin d) :
    Integrable (fun z : Vector d × Vector d => z.1 j * partialOne F (a • z.1 + b • z.2) j)
      ((gaussianLaw A).prod (gaussianLaw B)) := by
  have hx : Integrable (fun z : Vector d × Vector d => z.1 j) ((gaussianLaw A).prod (gaussianLaw B)) := by
    simpa only [mul_one] using (gaussianLaw_integrable_coordinate A j).mul_prod (integrable_const (1 : ℝ))
  have hp : Continuous (fun z : Vector d × Vector d => a • z.1 + b • z.2) := by fun_prop
  have h := hx.bdd_mul (((contDiff_partialOne hF j).continuous.comp hp).aestronglyMeasurable)
    ⟨L, fun z => by simpa only [Real.norm_eq_abs] using hG (a • z.1 + b • z.2) j⟩
  simpa only [mul_comm] using h

private theorem gaussian_partialOne_product_stein {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) {L H : ℝ} (hG : ∀ x j, |partialOne F x j| ≤ L)
    (hH : ∀ x j k, |partialTwo F x j k| ≤ H)
    (A B : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (j : Fin d) :
    (∫ z : Vector d × Vector d, z.1 j * partialOne F (a • z.1 + b • z.2) j
      ∂(gaussianLaw A).prod (gaussianLaw B)) =
      a * ∑ k, (A * A.transpose) j k * ∫ z : Vector d × Vector d,
        partialTwo F (a • z.1 + b • z.2) j k ∂(gaussianLaw A).prod (gaussianLaw B) := by
  have hDD (k : Fin d) := integrable_partialTwo_scaled_prod hF hH A B a b j k
  rw [integral_prod_symm _ (integrable_partialOne_scaled_prod_first hF hG A B a b j)]
  simp_rw [gaussian_partialOne_scaled_stein hF hG hH A a, integral_const_mul]
  rw [integral_finset_sum Finset.univ
    (fun k _ => ((hDD k).integral_prod_right.const_mul a).const_mul ((A * A.transpose) j k))]
  simp_rw [integral_const_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← integral_prod_symm _ (hDD k)]
  ring

private theorem gaussian_partialOne_product_stein_second {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) {L H : ℝ} (hG : ∀ x j, |partialOne F x j| ≤ L)
    (hH : ∀ x j k, |partialTwo F x j k| ≤ H)
    (A B : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (j : Fin d) :
    (∫ z : Vector d × Vector d, z.2 j * partialOne F (a • z.1 + b • z.2) j
      ∂(gaussianLaw A).prod (gaussianLaw B)) =
      b * ∑ k, (B * B.transpose) j k * ∫ z : Vector d × Vector d,
        partialTwo F (a • z.1 + b • z.2) j k ∂(gaussianLaw A).prod (gaussianLaw B) := by
  have hLeft := integral_prod_swap (μ := gaussianLaw A) (ν := gaussianLaw B)
    (fun z : Vector d × Vector d => z.2 j * partialOne F (a • z.1 + b • z.2) j)
  have hRight (k : Fin d) := integral_prod_swap (μ := gaussianLaw A) (ν := gaussianLaw B)
    (fun z : Vector d × Vector d => partialTwo F (a • z.1 + b • z.2) j k)
  rw [← hLeft]
  conv_rhs => enter [2, 2, k, 2]; rw [← hRight k]
  simpa only [Prod.swap, add_comm] using
    gaussian_partialOne_product_stein hF hG hH B A b a j

private def gaussianTestCovarianceDerivative {d : ℕ} (F : Vector d → ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : ℝ :=
  ∫ z, (1 / 2 : ℝ) * ∑ j, ∑ k,
    ((B * B.transpose) j k - (A * A.transpose) j k) *
      partialTwo F (FaceSmoother.gaussianComparisonPoint t z) j k
    ∂(gaussianLaw A).prod (gaussianLaw B)

private theorem hasDerivAt_gaussianTestExpectation {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) (hB : ∀ x, ‖F x‖ ≤ 1) {L H : ℝ} (hL : 0 ≤ L)
    (hG : ∀ x, (∑ j, |partialOne F x j|) ≤ L)
    (hH : ∀ x, (∑ j, ∑ k, |partialTwo F x j k|) ≤ H)
    (A B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (gaussianTestExpectation F A B) (gaussianTestCovarianceDerivative F A B t) t := by
  let P := (gaussianLaw A).prod (gaussianLaw B)
  let a := Real.sqrt (1 - t)
  let b := Real.sqrt t
  let u := 1 / (2 * a)
  let v := 1 / (2 * b)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht1)).ne'
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hG' := partialOne_bound hG
  have hH' := partialTwo_bound hH
  let X (j : Fin d) (z : Vector d × Vector d) := z.1 j * partialOne F (a • z.1 + b • z.2) j
  let Y (j : Fin d) (z : Vector d × Vector d) := z.2 j * partialOne F (a • z.1 + b • z.2) j
  let T (j k : Fin d) (z : Vector d × Vector d) := partialTwo F (a • z.1 + b • z.2) j k
  have hIX (j : Fin d) : Integrable (X j) P := integrable_partialOne_scaled_prod_first hF hG' A B a b j
  have hIY (j : Fin d) : Integrable (Y j) P := by
    have h := (integrable_partialOne_scaled_prod_first hF hG' B A b a j).swap
    change Integrable (fun z : Vector d × Vector d =>
      z.2 j * partialOne F (b • z.2 + a • z.1) j) P at h
    simpa only [Y, add_comm] using h
  have hIT (j k : Fin d) : Integrable (T j k) P := integrable_partialTwo_scaled_prod hF hH' A B a b j k
  have hSplit (z : Vector d × Vector d) :
      fderiv ℝ F (FaceSmoother.gaussianComparisonPoint t z) (FaceSmoother.gaussianComparisonVelocity t z) =
        ∑ j, (-u * X j z + v * Y j z) := by
    rw [clm_vector_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [X, Y, FaceSmoother.gaussianComparisonVelocity, FaceSmoother.gaussianComparisonPoint,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, u, v, partialOne]
    ring
  have hEq : (∫ z, fderiv ℝ F (FaceSmoother.gaussianComparisonPoint t z)
        (FaceSmoother.gaussianComparisonVelocity t z) ∂P) = gaussianTestCovarianceDerivative F A B t := by
    simp_rw [hSplit]
    unfold gaussianTestCovarianceDerivative
    change (∫ z, ∑ j, (-u * X j z + v * Y j z) ∂P) =
      ∫ z, (1 / 2 : ℝ) * ∑ j, ∑ k,
        ((B * B.transpose) j k - (A * A.transpose) j k) * T j k z ∂P
    have hXY (j : Fin d) : Integrable (fun z => -u * X j z + v * Y j z) P :=
      ((hIX j).const_mul (-u)).add ((hIY j).const_mul v)
    rw [integral_finset_sum _ (fun j _ => hXY j),
      integral_const_mul,
      integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => (hIT j k).const_mul _)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add ((hIX j).const_mul (-u)) ((hIY j).const_mul v), integral_const_mul,
      integral_const_mul, integral_finset_sum _ (fun k _ => (hIT j k).const_mul _)]
    dsimp only [X, Y]
    rw [gaussian_partialOne_product_stein hF hG' hH' A B a b j,
      gaussian_partialOne_product_stein_second hF hG' hH' A B a b j]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
    change -u * (a * ((A * A.transpose) j k * ∫ z, T j k z ∂P)) +
      v * (b * ((B * B.transpose) j k * ∫ z, T j k z ∂P)) = _
    dsimp only [u, v]
    field_simp [ha, hb]
    ring
  rw [← hEq]
  exact hasDerivAt_gaussianTestExpectation_raw hF hB hL hG A B ht0 ht1

private theorem gaussianTestLogExpectation_le {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) (hPos : ∀ x, 0 < F x) (hOne : ∀ x, F x ≤ 1) {L H : ℝ}
    (hG : ∀ x, (∑ j, |partialOne F x j|) ≤ L * F x)
    (hH : ∀ x, (∑ j, ∑ k, |partialTwo F x j k|) ≤ H * F x)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hEntry : ∀ j k, |(B * B.transpose) j k - (A * A.transpose) j k| ≤ δ) :
    |Real.log ((∫ x, F x ∂gaussianLaw B) / (∫ x, F x ∂gaussianLaw A))| ≤ H * δ / 2 := by
  let P := (gaussianLaw A).prod (gaussianLaw B)
  let E := gaussianTestExpectation F A B
  let D := gaussianTestCovarianceDerivative F A B
  let Δ : Fin d → Fin d → ℝ := fun j k => (B * B.transpose) j k - (A * A.transpose) j k
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hG 0)) (hPos 0)
  have hH₀ : 0 ≤ H := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hH 0)) (hPos 0)
  have hBn (x : Vector d) : ‖F x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hPos x).le]
    exact hOne x
  have hG' (x : Vector d) : (∑ j, |partialOne F x j|) ≤ L :=
    (hG x).trans (mul_le_of_le_one_right hL (hOne x))
  have hH' (x : Vector d) : (∑ j, ∑ k, |partialTwo F x j k|) ≤ H :=
    (hH x).trans (mul_le_of_le_one_right hH₀ (hOne x))
  have hEpos (t : ℝ) : 0 < E t := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hPos (FaceSmoother.gaussianComparisonPoint t z)).le)
      (integrable_test_on_gaussian_path hF.continuous hBn A B t)).mpr
    rw [show Function.support (fun z => F (FaceSmoother.gaussianComparisonPoint t z)) = univ by
      ext z
      simp [Function.mem_support, (hPos (FaceSmoother.gaussianComparisonPoint t z)).ne'], measure_univ]
    exact zero_lt_one
  have hEcont : Continuous E := continuous_gaussianTestExpectation hF.continuous hBn A B
  have hLogCont : ContinuousOn (fun t => Real.log (E t)) (Icc 0 1) :=
    hEcont.continuousOn.log (fun t _ => (hEpos t).ne')
  have hD (t : ℝ) : |D t| ≤ (H * δ / 2) * E t := by
    let u := FaceSmoother.gaussianComparisonPoint (p := d) t
    let J (z : Vector d × Vector d) := (1 / 2 : ℝ) * ∑ j, ∑ k, Δ j k * partialTwo F (u z) j k
    change |∫ z, J z ∂P| ≤ (H * δ / 2) * ∫ z, F (u z) ∂P
    rw [← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    have hJ : Integrable J P := by
      exact (integrable_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ =>
        (integrable_partialTwo_scaled_prod hF (partialTwo_bound hH') A B
          (Real.sqrt (1 - t)) (Real.sqrt t) j k).const_mul (Δ j k)))).const_mul _
    have hJabs : Integrable (fun z => |J z|) P := by simpa only [Real.norm_eq_abs] using hJ.norm
    apply integral_mono hJabs ((integrable_test_on_gaussian_path hF.continuous hBn A B t).const_mul _)
    intro z
    change |J z| ≤ (H * δ / 2) * F (u z)
    rw [show |J z| = (1 / 2 : ℝ) * |∑ j, ∑ k, Δ j k * partialTwo F (u z) j k| by
      unfold J; rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]]
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ j, ∑ k, |Δ j k * partialTwo F (u z) j k| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ j, ∑ k, δ * |partialTwo F (u z) j k| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hEntry j k) (abs_nonneg _)
      _ = (δ / 2) * (∑ j, ∑ k, |partialTwo F (u z) j k|) := by simp only [← Finset.mul_sum]; ring
      _ ≤ (δ / 2) * (H * F (u z)) := mul_le_mul_of_nonneg_left (hH _) (by positivity)
      _ = _ := by ring
  have hBound := abs_sub_le_integral_of_derivative_bound
    (d := fun t => D t / E t) (g := fun _ => H * δ / 2) hLogCont
    (fun t ht => (hasDerivAt_gaussianTestExpectation hF hBn hL hG' hH' A B ht.1 ht.2).log
      (hEpos t).ne') continuous_const.integrableOn_Icc
    (fun t _ => by
      rw [abs_div, abs_of_pos (hEpos t), div_le_iff₀ (hEpos t)]
      exact hD t)
  have h0 : E 0 = ∫ x, F x ∂gaussianLaw A := by
    simp only [E, gaussianTestExpectation, FaceSmoother.gaussianComparisonPoint, sub_zero,
      Real.sqrt_one, Real.sqrt_zero, one_smul, zero_smul, add_zero, integral_fun_fst,
      measureReal_univ_eq_one, one_smul]
  have h1 : E 1 = ∫ x, F x ∂gaussianLaw B := by
    simp only [E, gaussianTestExpectation, FaceSmoother.gaussianComparisonPoint, sub_self,
      Real.sqrt_one, Real.sqrt_zero, one_smul, zero_smul, zero_add, integral_fun_snd,
      measureReal_univ_eq_one, one_smul]
  rw [← h1, ← h0, Real.log_div (hEpos 1).ne' (hEpos 0).ne']
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hBound

private theorem fderiv_const_add_argument {d : ℕ} {F : Vector d → ℝ}
    (hF : Differentiable ℝ F) (v x : Vector d) :
    fderiv ℝ (fun y => F (v + y)) x = fderiv ℝ F (v + x) := by
  have h := ((hF (v + x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_add v)
  simpa only [ContinuousLinearMap.comp_id] using h.fderiv

/-- Gaussian log-expectation comparison in the entrywise covariance norm.
The interpolation acts on covariance factors and includes singular laws. -/
theorem gaussianLogExpectation_comparison {d : ℕ} (F : Vector d → ℝ) (hF : ContDiff ℝ 2 F)
    (hPos : ∀ x, 0 < F x) (hOne : ∀ x, F x ≤ 1) {A₁ A₂ : ℝ}
    (hFirst : ∀ x, (∑ j : Fin d, |fderiv ℝ F x (Pi.single j 1)|) ≤ A₁ * F x)
    (hSecond : ∀ x, (∑ j : Fin d, ∑ k : Fin d,
      |iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)|) ≤ A₂ * F x)
    (A B : Matrix (Fin d) (Fin d) ℝ) (v : Vector d) :
    |Real.log ((∫ x, F (v + x) ∂gaussianLaw B) / (∫ x, F (v + x) ∂gaussianLaw A))| ≤
      A₂ * ‖fun j k => (B * B.transpose) j k - (A * A.transpose) j k‖ / 2 := by
  let G : Vector d → ℝ := fun x => F (v + x)
  let Δ : Fin d → Fin d → ℝ := fun j k => (B * B.transpose) j k - (A * A.transpose) j k
  have hContG : ContDiff ℝ 2 G := hF.comp (contDiff_const.add contDiff_id)
  have hPart (x : Vector d) (j : Fin d) : partialOne G x j = partialOne F (v + x) j := by
    unfold partialOne G
    rw [fderiv_const_add_argument (hF.differentiable (by norm_num))]
  have hPart₂ (x : Vector d) (j k : Fin d) : partialTwo G x j k = partialTwo F (v + x) j k := by
    unfold partialTwo
    simp_rw [hPart]
    rw [fderiv_const_add_argument ((contDiff_partialOne hF j).differentiable (by norm_num))]
  refine gaussianTestLogExpectation_le hContG (fun x => hPos (v + x)) (fun x => hOne (v + x)) (L := A₁)
    ?_ ?_ A B (δ := ‖Δ‖) (norm_nonneg _) ?_
  · intro x
    simp_rw [hPart]
    exact hFirst (v + x)
  · intro x
    simpa only [hPart₂, partialTwo_eq_iteratedFDeriv hF] using hSecond (v + x)
  · intro j k
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Δ j) k).trans (norm_le_pi_norm Δ j)

/-- The Gaussian comparison with coordinate tuples indexed uniformly by
`Fin k → Fin d`, as in the multiplicative replacement bound. -/
theorem gaussianLogExpectation_comparison_of_coordinate_sums {d : ℕ}
    (F : Vector d → ℝ) (hF : ContDiff ℝ 2 F) (hPos : ∀ x, 0 < F x) (hOne : ∀ x, F x ≤ 1)
    {A₁ A₂ : ℝ}
    (hFirst : ∀ x, (∑ a : Fin 1 → Fin d, |iteratedFDeriv ℝ 1 F x (fun l => Pi.single (a l) 1)|) ≤ A₁ * F x)
    (hSecond : ∀ x, (∑ a : Fin 2 → Fin d, |iteratedFDeriv ℝ 2 F x (fun l => Pi.single (a l) 1)|) ≤ A₂ * F x)
    (A B : Matrix (Fin d) (Fin d) ℝ) (v : Vector d) :
    |Real.log ((∫ x, F (v + x) ∂gaussianLaw B) / (∫ x, F (v + x) ∂gaussianLaw A))| ≤
      A₂ * ‖fun j k => (B * B.transpose) j k - (A * A.transpose) j k‖ / 2 := by
  apply gaussianLogExpectation_comparison F hF hPos hOne (A₁ := A₁) _ _ A B v
  · intro x
    apply le_trans _ (hFirst x)
    apply le_of_eq
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm
    intro j
    rw [iteratedFDeriv_one_apply]
    rfl
  · intro x
    apply le_trans _ (hSecond x)
    apply le_of_eq
    let S (jk : Fin d × Fin d) :=
      |iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single jk.2 1) fun _ => Pi.single jk.1 1)|
    calc
      _ = ∑ jk, S jk := (Fintype.sum_prod_type S).symm
      _ = _ := by
        apply Fintype.sum_equiv ((Equiv.prodComm (Fin d) (Fin d)).trans (finTwoArrowEquiv (Fin d)).symm)
        intro jk
        unfold S
        congr 2
        funext l
        fin_cases l
        · rfl
        · rfl

/-- Heat derivative of a bounded smooth test along the Gaussian square-root
interpolation, expressed using the actual coordinate Hessian. -/
theorem hasDerivAt_transitionGaussianExpectation {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) (hB : ∀ x, ‖F x‖ ≤ 1) {L H : ℝ} (hL : 0 ≤ L)
    (hG : ∀ x, (∑ j : Fin d, |fderiv ℝ F x (Pi.single j 1)|) ≤ L)
    (hH : ∀ x, (∑ j : Fin d, ∑ k : Fin d,
      |iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)|) ≤ H)
    (A B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun r => ∫ z, F (FaceSmoother.gaussianComparisonPoint r z)
      ∂(gaussianLaw A).prod (gaussianLaw B))
      (∫ z, (1 / 2 : ℝ) * ∑ j, ∑ k, ((B * B.transpose) j k - (A * A.transpose) j k) *
        iteratedFDeriv ℝ 2 F (FaceSmoother.gaussianComparisonPoint t z)
          (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1) ∂(gaussianLaw A).prod (gaussianLaw B)) t := by
  have hH' (x : Vector d) : (∑ j, ∑ k, |partialTwo F x j k|) ≤ H := by
    simpa only [partialTwo_eq_iteratedFDeriv hF] using hH x
  simpa only [gaussianTestExpectation, gaussianTestCovarianceDerivative, partialTwo_eq_iteratedFDeriv hF] using
    hasDerivAt_gaussianTestExpectation hF hB hL hG hH' A B ht0 ht1

end

end ModerateDeviations
