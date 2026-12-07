import ModerateDeviations.HeterogeneousGaussianMoment
import ModerateDeviations.HeterogeneousReplacementTelescope
import Mathlib.Probability.Moments.Basic

/-!
# The retained denominator under the actual mixed product law

The independent retained rows may come from different original and
Gaussian laws. Rowwise covariance matching leaves every retained
marginal second moment unchanged.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

private theorem map_eval_finite_probability_product
    {ι V : Type*} [Fintype ι] [MeasurableSpace V]
    (w : ι → Measure V) [∀ j, IsProbabilityMeasure (w j)] (l : ι) :
    (Measure.pi w).map (fun a : ι → V => a l) = w l := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply l) hs]
  let r : ι → Set V := fun j => if j = l then s else Set.univ
  have hr : (fun a : ι → V => a l) ⁻¹' s = Set.pi Set.univ r := by
    ext a
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      by_cases hEq : j = l
      · simpa [r, hEq] using h
      · simp [r, hEq]
    · intro h
      simpa [r] using h l
  rw [hr, Measure.pi_pi, Finset.prod_eq_single l]
  · simp [r]
  · intro j _ hj
    simp [r, hj]
  · simp

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → Vector d}

/-- The evaluation of a retained row has its specified original or Gaussian law. -/
theorem matchedRowRetainedLaw_map_eval (h : Observations μ X)
    (i : Fin (n + 1)) (l : Fin n) :
    (h.matchedRowRetainedLaw i).map (fun a : Fin n → Vector d => a l) =
      mixedRowMarginal (fun k => μ.map (X k)) (fun k => gaussianLaw (h.matchedRowGaussianFactor k))
        i.val (i.succAbove l) := by
  letI : ∀ k, IsProbabilityMeasure (μ.map (X k)) :=
    fun k => isProbabilityMeasure_map (h.measurable k).aemeasurable
  unfold matchedRowRetainedLaw mixedRetainedProduct
  exact map_eval_finite_probability_product _ l

/-- The retained rows are independent under every mixed retained law. -/
theorem matchedRowRetainedLaw_independent (h : Observations μ X) (i : Fin (n + 1)) :
    iIndepFun (fun l (a : Fin n → Vector d) => a l) (h.matchedRowRetainedLaw i) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun l => (measurable_pi_apply l).aemeasurable)).mpr
  rw [show (fun a : Fin n → Vector d => fun l => a l) = id by rfl, Measure.map_id]
  simp_rw [h.matchedRowRetainedLaw_map_eval]
  rfl

omit [IsProbabilityMeasure μ] in
private theorem original_coordinate_sq_integrable (h : Observations μ X) (k : Fin (n + 1)) (j : Fin d) :
    Integrable (fun ω => X k ω j ^ 2) μ := by
  simpa only [pow_two] using (h.squareIntegrable k j).integrable_mul (h.squareIntegrable k j)

theorem matchedRetainedRow_square_integrable (h : Observations μ X)
    (i : Fin (n + 1)) (l : Fin n) (j : Fin d) :
    Integrable (fun a : Fin n → Vector d => a l j ^ 2) (h.matchedRowRetainedLaw i) := by
  have hMeas : Measurable (fun y : Vector d => y j ^ 2) := (measurable_pi_apply j).pow_const 2
  apply (integrable_map_measure hMeas.aestronglyMeasurable (measurable_pi_apply l).aemeasurable).mp
  rw [h.matchedRowRetainedLaw_map_eval, mixedRowMarginal]
  split_ifs
  · simpa only [pow_two] using gaussianLaw_integrable_coordinate_product
      (h.matchedRowGaussianFactor (i.succAbove l)) j j
  · exact (integrable_map_measure hMeas.aestronglyMeasurable (h.measurable (i.succAbove l)).aemeasurable).mpr
      (h.original_coordinate_sq_integrable _ j)

/-- Each retained coordinate square has its original second moment. -/
theorem integral_matchedRetainedRow_sq (h : Observations μ X)
    (i : Fin (n + 1)) (l : Fin n) (j : Fin d) :
    (∫ a : Fin n → Vector d, a l j ^ 2 ∂h.matchedRowRetainedLaw i) =
      ∫ ω, X (i.succAbove l) ω j ^ 2 ∂μ := by
  have hMeas : Measurable (fun y : Vector d => y j ^ 2) := (measurable_pi_apply j).pow_const 2
  have hMap := integral_map (μ := h.matchedRowRetainedLaw i) (φ := fun a : Fin n → Vector d => a l)
    (measurable_pi_apply l).aemeasurable (f := fun y : Vector d => y j ^ 2) hMeas.aestronglyMeasurable
  rw [← hMap, h.matchedRowRetainedLaw_map_eval, mixedRowMarginal]
  split_ifs
  · simp only [pow_two, gaussianLaw_integral_coordinate_product, h.matchedRowGaussianFactor_covariance,
      covariance, h.centered, mul_zero, sub_zero]
  · exact integral_map (h.measurable (i.succAbove l)).aemeasurable hMeas.aestronglyMeasurable

/-- The mixed retained denominator has expectation equal to the sample size
minus the removed row variance, uniformly over the replacement step. -/
theorem integral_matchedRetained_denominator (h : Observations μ X)
    (i : Fin (n + 1)) (j : Fin d) :
    (∫ a : Fin n → Vector d, (∑ l, a l j ^ 2) ∂h.matchedRowRetainedLaw i) =
      ((n : ℝ) + 1) - ∫ ω, X i ω j ^ 2 ∂μ := by
  rw [integral_finset_sum Finset.univ (fun l _ => h.matchedRetainedRow_square_integrable i l j)]
  simp_rw [h.integral_matchedRetainedRow_sq]
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hFull := h.aggregateVariance j
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff hN.ne'] at hFull
  rw [Fin.sum_univ_succAbove (fun k => ∫ ω, X k ω j ^ 2 ∂μ) i, Nat.cast_add, Nat.cast_one] at hFull
  linarith

/-- The same marginal moment envelope controls every original and Gaussian
retained row, with one standard Gaussian moment in the envelope. -/
theorem matchedRetainedRow_abs_rpow_integrable_and_le (h : Observations μ X)
    (i : Fin (n + 1)) (l : Fin n) (j : Fin d) {q K : ℝ}
    (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hXq : ∀ k, Integrable (fun ω => |X k ω j| ^ q) μ)
    (hMom : ∀ k, (∫ ω, |X k ω j| ^ q ∂μ) ≤ K) :
    Integrable (fun a : Fin n → Vector d => |a l j| ^ q) (h.matchedRowRetainedLaw i) ∧
    (∫ a : Fin n → Vector d, |a l j| ^ q ∂h.matchedRowRetainedLaw i) ≤
      (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K := by
  let k := i.succAbove l
  let g := fun y : Vector d => |y j| ^ q
  let c := ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1
  have hc : 0 ≤ c := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hq₀ : 0 ≤ q := by linarith
  have hg : Measurable g := (((continuous_apply j).abs).rpow_const (fun _ => Or.inr hq₀)).measurable
  have hEval : Measurable (fun a : Fin n → Vector d => a l) := measurable_pi_apply l
  have hIntegrable := (integrable_map_measure (μ := h.matchedRowRetainedLaw i)
    hg.aestronglyMeasurable hEval.aemeasurable).mp
  have hMap := integral_map (μ := h.matchedRowRetainedLaw i) (φ := fun a : Fin n → Vector d => a l)
    hEval.aemeasurable (f := g) hg.aestronglyMeasurable
  have hInt : Integrable g ((h.matchedRowRetainedLaw i).map (fun a => a l)) := by
    rw [h.matchedRowRetainedLaw_map_eval, mixedRowMarginal]
    split_ifs
    · exact RetainedReplacementStep.rowGaussian_integrable_abs_rpow (h.matchedRowGaussianFactor k) hq₀ j
    · exact (integrable_map_measure hg.aestronglyMeasurable (h.measurable k).aemeasurable).mpr (hXq k)
  refine ⟨hIntegrable hInt, ?_⟩
  change (∫ a : Fin n → Vector d, g (a l) ∂h.matchedRowRetainedLaw i) ≤ (1 + c) * K
  rw [← hMap, h.matchedRowRetainedLaw_map_eval, mixedRowMarginal]
  split_ifs
  · have hBound : (∫ z : Vector d, g z ∂gaussianLaw (h.matchedRowGaussianFactor k)) ≤ c * K :=
      (h.integral_rowGaussian_abs_rpow_le k (h.matchedRowGaussianFactor k)
        (h.matchedRowGaussianFactor_covariance k) hq j (hXq k)).trans
        (mul_le_mul_of_nonneg_left (hMom k) hc)
    exact hBound.trans (mul_le_mul_of_nonneg_right (by linarith) hK)
  · rw [integral_map (h.measurable k).aemeasurable hg.aestronglyMeasurable]
    exact (hMom k).trans (by nlinarith only [hK, hc, mul_nonneg hc hK])

end Observations

private theorem square_sub_min_sq_le {B q : ℝ} (hB : 0 < B) (hq : 2 ≤ q) (x : ℝ) :
    x ^ 2 - min (x ^ 2) (B ^ 2) ≤ B ^ (2 - q) * |x| ^ q := by
  by_cases hx : |x| ≤ B
  · have hSq : x ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [min_eq_left hSq, sub_self]
    positivity
  · have hxB : B ≤ |x| := le_of_not_ge hx
    have hx₀ : 0 < |x| := hB.trans_le hxB
    calc
      _ ≤ x ^ 2 := sub_le_self _ (le_min (sq_nonneg _) (sq_nonneg _))
      _ = |x| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
      _ = |x| ^ (2 - q) * |x| ^ q := by
        rw [← Real.rpow_add hx₀, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hB hxB (sub_nonpos.mpr hq)) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem integrable_min_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (B : ℝ) : Integrable (fun ω => min (Y ω ^ 2) (B ^ 2)) μ := by
  have hm : Measurable (fun ω => min (Y ω ^ 2) (B ^ 2)) := (hY.pow_const 2).min measurable_const
  exact (integrable_const (B ^ 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_right _ _)

private theorem integral_min_square_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) {B q K : ℝ} (hB : 0 < B) (hq : 2 ≤ q)
    (hSq : Integrable (fun ω => Y ω ^ 2) μ) (hYq : Integrable (fun ω => |Y ω| ^ q) μ)
    (hMom : (∫ ω, |Y ω| ^ q ∂μ) ≤ K) :
    (∫ ω, Y ω ^ 2 ∂μ) - B ^ (2 - q) * K ≤ ∫ ω, min (Y ω ^ 2) (B ^ 2) ∂μ := by
  have hClip := integrable_min_square μ Y hY B
  have hBound := integral_mono (hSq.sub hClip) (hYq.const_mul (B ^ (2 - q)))
    (fun ω => square_sub_min_sq_le hB hq (Y ω))
  change (∫ ω, Y ω ^ 2 - min (Y ω ^ 2) (B ^ 2) ∂μ) ≤
    ∫ ω, B ^ (2 - q) * |Y ω| ^ q ∂μ at hBound
  rw [integral_sub hSq hClip, integral_const_mul] at hBound
  have hWeighted := mul_le_mul_of_nonneg_left hMom (Real.rpow_nonneg hB.le (2 - q))
  linarith only [hBound, hWeighted]

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → Vector d}

/-- Truncating the actual mixed retained denominator loses at most the
sum of the deleted row's variance and the uniform marginal tail loss. -/
theorem integral_matchedRetained_truncated_denominator_ge (h : Observations μ X)
    (i : Fin (n + 1)) (j : Fin d) {B q K : ℝ}
    (hB : 0 < B) (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hXq : ∀ k, Integrable (fun ω => |X k ω j| ^ q) μ)
    (hMom : ∀ k, (∫ ω, |X k ω j| ^ q ∂μ) ≤ K) :
    ((n : ℝ) + 1) - (∫ ω, X i ω j ^ 2 ∂μ) -
      (n : ℝ) * (B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K)) ≤
      ∫ a : Fin n → Vector d, (∑ l, min (a l j ^ 2) (B ^ 2)) ∂h.matchedRowRetainedLaw i := by
  let ν := h.matchedRowRetainedLaw i
  let loss := B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K)
  have hY (l : Fin n) : Measurable (fun a : Fin n → Vector d => a l j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply l)
  have hLower (l : Fin n) := integral_min_square_lower ν (fun a => a l j) (hY l) hB hq
    (h.matchedRetainedRow_square_integrable i l j)
    (h.matchedRetainedRow_abs_rpow_integrable_and_le i l j hq hK hXq hMom).1
    (h.matchedRetainedRow_abs_rpow_integrable_and_le i l j hq hK hXq hMom).2
  have hRaw := h.integral_matchedRetained_denominator i j
  rw [integral_finset_sum Finset.univ (fun l _ => h.matchedRetainedRow_square_integrable i l j)] at hRaw
  rw [integral_finset_sum Finset.univ (fun l _ => integrable_min_square ν (fun a => a l j) (hY l) B)]
  calc
    _ = ∑ l : Fin n, ((∫ a : Fin n → Vector d, a l j ^ 2 ∂ν) - loss) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hRaw]
    _ ≤ _ := Finset.sum_le_sum (fun l _ => hLower l)

end Observations

private theorem exp_neg_le_linear_of_le_fourth {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) :
    Real.exp (-x) ≤ 1 - (4 / 5 : ℝ) * x := by
  have hs : 0 < 1 + x := by linarith
  calc
    _ ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hs (by simpa [add_comm] using Real.add_one_le_exp x)
    _ ≤ _ := by
      rw [← one_div, div_le_iff₀ hs]
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]

private theorem lower_tail_of_bounded_nonnegative_rows
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : ι → Ω → ℝ) (hY : ∀ j, Measurable (Y j)) (hIndep : iIndepFun Y ν)
    {M N : ℝ} (hM : 0 < M) (hnonneg : ∀ j ω, 0 ≤ Y j ω) (hBound : ∀ j ω, Y j ω ≤ M)
    (hMean : 3 * N / 4 ≤ ∑ j, ∫ ω, Y j ω ∂ν) :
    ν.real {ω | (∑ j, Y j ω) ≤ N / 2} ≤ Real.exp (-N / (40 * M)) := by
  let t := 1 / (4 * M)
  let S := fun ω => ∑ j, Y j ω
  have ht : 0 < t := by dsimp [t]; positivity
  have hSumMeas : Measurable S := Finset.measurable_sum _ (fun j _ => hY j)
  have hExpInt : Integrable (fun ω => Real.exp (-t * S ω)) ν :=
    (integrable_const (1 : ℝ)).mono' ((measurable_const.mul hSumMeas).exp).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
          (Finset.sum_nonneg fun j _ => hnonneg j ω))
  have hMgf (j : ι) : mgf (Y j) ν (-t) ≤ Real.exp (-(4 / 5 : ℝ) * t * (∫ ω, Y j ω ∂ν)) := by
    have hYi : Integrable (Y j) ν := (integrable_const M).mono' (hY j).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg j ω)]
        exact hBound j ω)
    have hEi : Integrable (fun ω => Real.exp (-t * Y j ω)) ν :=
      (integrable_const (1 : ℝ)).mono' ((measurable_const.mul (hY j)).exp).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hnonneg j ω)))
    have hStep (ω : Ω) : Real.exp (-t * Y j ω) ≤ 1 - ((4 / 5 : ℝ) * t) * Y j ω := by
      have hSmall : t * Y j ω ≤ 1 / 4 := by
        calc
          _ ≤ t * M := mul_le_mul_of_nonneg_left (hBound j ω) ht.le
          _ = _ := by dsimp [t]; field_simp [hM.ne'] <;> ring
      simpa only [neg_mul, mul_assoc] using exp_neg_le_linear_of_le_fourth (mul_nonneg ht.le (hnonneg j ω)) hSmall
    have hInt := integral_mono hEi ((integrable_const (1 : ℝ)).sub (hYi.const_mul ((4 / 5 : ℝ) * t))) hStep
    change mgf (Y j) ν (-t) ≤ ∫ ω, 1 - ((4 / 5 : ℝ) * t) * Y j ω ∂ν at hInt
    rw [integral_sub (integrable_const _) (hYi.const_mul _), integral_const_mul] at hInt
    simp only [integral_const, measureReal_univ_eq_one, one_smul] at hInt
    apply hInt.trans
    have hExp := Real.add_one_le_exp (-(4 / 5 : ℝ) * t * (∫ ω, Y j ω ∂ν))
    linarith only [hExp]
  have hProd : mgf S ν (-t) ≤ Real.exp (-(4 / 5 : ℝ) * t * (∑ j, ∫ ω, Y j ω ∂ν)) := by
    rw [show S = ∑ j, Y j by funext ω; simp [S, Finset.sum_apply], hIndep.mgf_sum hY,
      Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun j _ => hMgf j)
  have hTail := measure_le_le_exp_mul_mgf (X := S) (t := -t) (N / 2) (neg_nonpos.mpr ht.le) hExpInt
  calc
    _ ≤ Real.exp (- -t * (N / 2)) * mgf S ν (-t) := hTail
    _ ≤ Real.exp (t * (N / 2)) * Real.exp (-(4 / 5 : ℝ) * t * (∑ j, ∫ ω, Y j ω ∂ν)) := by
      rw [neg_neg]
      exact mul_le_mul_of_nonneg_left hProd (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hCalc : t * (N / 2) + -(4 / 5 : ℝ) * t * (3 * N / 4) = -N / (40 * M) := by
        dsimp [t]
        field_simp [hM.ne'] <;> ring
      rw [← hCalc]
      have hMean' := mul_le_mul_of_nonneg_left hMean ht.le
      nlinarith only [hMean']

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → Vector d}

/-- The actual mixed retained denominator has an exponential lower tail,
provided the removed variance and the marginal truncation loss fit the
one-eighth bounds in the manuscript's conditioning step. -/
theorem matchedRetained_denominator_lower_tail (h : Observations μ X)
    (i : Fin (n + 1)) (j : Fin d) {B q K : ℝ}
    (hB : 0 < B) (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hXq : ∀ k, Integrable (fun ω => |X k ω j| ^ q) μ)
    (hMom : ∀ k, (∫ ω, |X k ω j| ^ q ∂μ) ≤ K)
    (hRemoved : (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    (h.matchedRowRetainedLaw i).real {a | (∑ l, a l j ^ 2) < ((n : ℝ) + 1) / 2} ≤
      Real.exp (-((n : ℝ) + 1) / (40 * B ^ 2)) := by
  let ν := h.matchedRowRetainedLaw i
  let score := fun y : Vector d => min (y j ^ 2) (B ^ 2)
  let Y := fun l (a : Fin n → Vector d) => score (a l)
  have hScore : Measurable score := ((measurable_pi_apply j).pow_const 2).min measurable_const
  have hY (l : Fin n) : Measurable (Y l) := hScore.comp (measurable_pi_apply l)
  have hIndep : iIndepFun Y ν := (h.matchedRowRetainedLaw_independent i).comp (fun _ => score)
    (fun _ => hScore)
  have hMean : 3 * ((n : ℝ) + 1) / 4 ≤ ∑ l, ∫ a, Y l a ∂ν := by
    have hLower := h.integral_matchedRetained_truncated_denominator_ge i j hB hq hK hXq hMom
    have hi (l : Fin n) := integrable_min_square ν (fun a : Fin n → Vector d => a l j)
      ((measurable_pi_apply j).comp (measurable_pi_apply l)) B
    rw [integral_finset_sum Finset.univ (fun l _ => hi l)] at hLower
    have hLoss' := mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg n)
    change _ ≤ ∑ l, ∫ a : Fin n → Vector d, min (a l j ^ 2) (B ^ 2) ∂ν
    linarith only [hLower, hRemoved, hLoss']
  have hTail := lower_tail_of_bounded_nonnegative_rows ν Y hY hIndep
    (show 0 < B ^ 2 by positivity) (fun _ _ => le_min (sq_nonneg _) (sq_nonneg _))
    (fun _ _ => min_le_right _ _) hMean
  refine (measureReal_mono (μ := ν) (s₂ := {a | (∑ l, Y l a) ≤ ((n : ℝ) + 1) / 2}) ?_).trans hTail
  intro a ha
  exact (Finset.sum_le_sum (fun _ _ => min_le_left _ (B ^ 2))).trans (le_of_lt ha)

/-- The actual good denominator event for the mixed retained rows is measurable. -/
theorem measurableSet_matchedRetained_good_denominator {n d : ℕ} (a : ℝ) :
    MeasurableSet {s : Fin n → Vector d | ∀ j, a ≤ ∑ l, s l j ^ 2} := by
  apply measurableSet_retained_denominators_ge
  intro j
  exact Finset.measurable_sum _ (fun l _ => ((measurable_pi_apply j).comp (measurable_pi_apply l)).pow_const 2)

/-- The complement of the good retained denominator event has the union
bound over all coordinates, under the actual mixed product at each step. -/
theorem matchedRetained_bad_denominator_probability_le (h : Observations μ X)
    (i : Fin (n + 1)) {B q K : ℝ} (hB : 0 < B) (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hXq : ∀ k j, Integrable (fun ω => |X k ω j| ^ q) μ)
    (hMom : ∀ k j, (∫ ω, |X k ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    (h.matchedRowRetainedLaw i).real {a | ∀ j, ((n : ℝ) + 1) / 2 ≤ ∑ l, a l j ^ 2}ᶜ ≤
      (d : ℝ) * Real.exp (-((n : ℝ) + 1) / (40 * B ^ 2)) := by
  let E (j : Fin d) : Set (Fin n → Vector d) := {a | (∑ l, a l j ^ 2) < ((n : ℝ) + 1) / 2}
  have hSet : {a : Fin n → Vector d | ∀ j, ((n : ℝ) + 1) / 2 ≤ ∑ l, a l j ^ 2}ᶜ = ⋃ j, E j := by
    ext a
    simp [E, not_forall, not_le]
  rw [hSet]
  calc
    _ ≤ ∑ j, (h.matchedRowRetainedLaw i).real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin d, Real.exp (-((n : ℝ) + 1) / (40 * B ^ 2)) :=
      Finset.sum_le_sum fun j _ => h.matchedRetained_denominator_lower_tail i j hB hq hK
        (fun k => hXq k j) (fun k => hMom k j) (hRemoved j) hLoss
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Observations

end ModerateDeviations
