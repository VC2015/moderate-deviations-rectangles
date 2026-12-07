import RectangleCLTCompanion.SubexponentialClipping
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exponential moment estimates for clipped sub-Weibull variables. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT.Companion
open scoped BigOperators

noncomputable section

private theorem exp_le_one_add_linear_add_quadratic (x : ℝ) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 * Real.exp |x| := by
  have he₁ : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  by_cases hx : |x| ≤ 1
  · have ht := (le_abs_self (Real.exp x - 1 - x)).trans (Real.abs_exp_sub_one_sub_id_le hx)
    have he := mul_le_mul_of_nonneg_left he₁ (sq_nonneg x)
    linarith only [ht, he, sq_nonneg x]
  · have he := Real.exp_le_exp.mpr (le_abs_self x)
    have hAbs := (Real.add_one_le_exp |x|)
    have hSq : 1 ≤ x ^ 2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_ge hx) 2
      simpa only [one_pow, sq_abs] using hh
    have hQuad := mul_le_mul_of_nonneg_right hSq (Real.exp_nonneg |x|)
    linarith only [he, hAbs, hQuad, neg_le_abs x]

/-- On the range needed for the square of a `ψ_γ` variable, one uniform
constant is enough for the weighted second moment. -/
private theorem square_le_exp_subWeibull {r x : ℝ} (hr : 1 / 2 ≤ r) (hx : 0 ≤ x) :
    x ^ 2 ≤ 385 * Real.exp (x ^ r / 2) := by
  have hr₀ : 0 < r := by linarith
  let w := x ^ r
  have hw : 0 ≤ w := Real.rpow_nonneg hx _
  have hxw : w ^ (2 / r) = x ^ 2 := by
    dsimp only [w]
    rw [← Real.rpow_mul hx, show r * (2 / r) = (2 : ℝ) by field_simp, Real.rpow_two]
  have hExp : w ^ 4 ≤ 384 * Real.exp (w / 2) := by
    have h := Real.pow_div_factorial_le_exp (w / 2) (by positivity) 4
    norm_num at h
    nlinarith only [h]
  by_cases hw₁ : 1 ≤ w
  · have he : 2 / r ≤ 4 := (div_le_iff₀ hr₀).mpr (by linarith only [hr])
    rw [← hxw]
    have h := Real.rpow_le_rpow_of_exponent_le hw₁ he
    have hc : w ^ (4 : ℝ) = w ^ (4 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast w 4
    have h' : w ^ (2 / r) ≤ w ^ (4 : ℕ) := h.trans_eq hc
    exact h'.trans (hExp.trans (by linarith only [Real.exp_nonneg (w / 2)]))
  · rw [← hxw]
    have h := Real.rpow_le_rpow hw (le_of_not_ge hw₁) (show 0 ≤ 2 / r by positivity)
    have h' : w ^ (2 / r) ≤ 1 := h.trans_eq (Real.one_rpow _)
    exact h'.trans (by linarith [Real.one_le_exp (show 0 ≤ w / 2 by positivity)])

private theorem abs_clipAt_le_abs {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |clipAt τ x| ≤ |x| := by
  by_cases hx : |x| ≤ τ
  · have he : x = clipAt τ x := sub_eq_zero.mp (clipResidual_eq_zero hx)
    exact (congrArg abs he).ge
  · exact (abs_clipAt_le hτ x).trans (le_of_not_ge hx)

private theorem abs_mul_clipAt_le_energy {r τ t : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hτ : 0 ≤ τ) (ht : |t| ≤ (1 / 2) * τ ^ (r - 1)) (x : ℝ) :
    |t * clipAt τ x| ≤ |x| ^ r / 2 := by
  let v := |clipAt τ x|
  have hvτ : v ≤ τ := abs_clipAt_le hτ x
  have hv₀ : 0 ≤ v := abs_nonneg _
  have hvx : v ≤ |x| := abs_clipAt_le_abs hτ x
  rw [abs_mul]
  change |t| * v ≤ |x| ^ r / 2
  rcases hv₀.eq_or_lt with hv | hv
  · rw [← hv, mul_zero]
    positivity
  · have hpow := Real.rpow_le_rpow_of_exponent_nonpos hv hvτ (sub_nonpos.mpr hr₁)
    calc
      _ ≤ ((1 / 2) * τ ^ (r - 1)) * v := mul_le_mul_of_nonneg_right ht hv.le
      _ ≤ ((1 / 2) * v ^ (r - 1)) * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hv.le
      _ = (1 / 2) * (v ^ (r - 1) * v ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
      _ = v ^ r / 2 := by rw [← Real.rpow_add hv, sub_add_cancel]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow hv.le hvx hr₀) (by norm_num)

private theorem clipAt_weighted_square_le_energy {r τ t : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1)
    (hτ : 0 ≤ τ) (ht : |t| ≤ (1 / 2) * τ ^ (r - 1)) (x : ℝ) :
    clipAt τ x ^ 2 * Real.exp |t * clipAt τ x| ≤ 385 * Real.exp (|x| ^ r) := by
  have hAbs := abs_clipAt_le_abs hτ x
  have hSq : clipAt τ x ^ 2 ≤ |x| ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hE := Real.exp_le_exp.mpr (abs_mul_clipAt_le_energy (by linarith only [hr₀]) hr₁ hτ ht x)
  calc
    _ ≤ |x| ^ 2 * Real.exp (|x| ^ r / 2) :=
      mul_le_mul hSq hE (Real.exp_nonneg _) (sq_nonneg _)
    _ ≤ (385 * Real.exp (|x| ^ r / 2)) * Real.exp (|x| ^ r / 2) :=
      mul_le_mul_of_nonneg_right (square_le_exp_subWeibull hr₀ (abs_nonneg x)) (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_halves]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Centered clipping preserves a quadratic moment-generating function bound
up to Laplace parameters proportional to `τ^(r-1)`. The assumption concerns
the exponential moment of the original variable. -/
theorem centered_clipAt_mgf_le_of_subWeibull (Y : Ω → ℝ) (hY : Measurable Y)
    {r τ t M : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (hτ : 0 ≤ τ)
    (ht : |t| ≤ (1 / 2) * τ ^ (r - 1))
    (hExp : Integrable (fun ω => Real.exp (|Y ω| ^ r)) μ)
    (hM : (∫ ω, Real.exp (|Y ω| ^ r) ∂μ) ≤ M) :
    let T := fun ω => clipAt τ (Y ω)
    let m := ∫ ω, T ω ∂μ
    Integrable (fun ω => Real.exp (t * (T ω - m))) μ ∧
      mgf (fun ω => T ω - m) μ t ≤ Real.exp (770 * M * t ^ 2) := by
  let T := fun ω => clipAt τ (Y ω)
  let m := ∫ ω, T ω ∂μ
  let E := fun ω => Real.exp (|Y ω| ^ r)
  have hTmeas : Measurable T := (clipAt_continuous τ).measurable.comp hY
  have hT : Integrable T μ := (integrable_const τ).mono' hTmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, T] using abs_clipAt_le hτ (Y ω))
  have hTexp : Integrable (fun ω => Real.exp (t * T ω)) μ :=
    (integrable_const (Real.exp (|t| * τ))).mono' ((hTmeas.const_mul t).exp.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (le_abs_self (t * T ω)).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_clipAt_le hτ (Y ω)) (abs_nonneg t)))
  have hPoint (ω : Ω) : Real.exp (t * T ω) ≤ 1 + t * T ω + (770 * t ^ 2) * E ω := by
    have hBound := clipAt_weighted_square_le_energy hr₀ hr₁ hτ ht (Y ω)
    calc
      _ ≤ 1 + t * T ω + 2 * (t * T ω) ^ 2 * Real.exp |t * T ω| :=
        exp_le_one_add_linear_add_quadratic _
      _ = 1 + t * T ω + (2 * t ^ 2) * (T ω ^ 2 * Real.exp |t * T ω|) := by ring
      _ ≤ _ := by
        apply add_le_add_left
        calc
          _ ≤ (2 * t ^ 2) * (385 * E ω) := mul_le_mul_of_nonneg_left hBound (by positivity)
          _ = _ := by ring
  have hLin : Integrable (fun ω => 1 + t * T ω) μ :=
    (integrable_const (1 : ℝ)).add (hT.const_mul t)
  have hR : Integrable (fun ω => (770 * t ^ 2) * E ω) μ := hExp.const_mul _
  have hUncenter : (∫ ω, Real.exp (t * T ω) ∂μ) ≤ Real.exp (t * m + 770 * M * t ^ 2) := by
    calc
      _ ≤ ∫ ω, (1 + t * T ω) + (770 * t ^ 2) * E ω ∂μ :=
        integral_mono_ae hTexp (hLin.add hR) (ae_of_all _ hPoint)
      _ = 1 + t * m + (770 * t ^ 2) * ∫ ω, E ω ∂μ := by
        rw [integral_add hLin hR, integral_add (integrable_const (1 : ℝ)) (hT.const_mul t),
          integral_const_mul, integral_const_mul]
        simp [m]
      _ ≤ 1 + (t * m + 770 * M * t ^ 2) := by
        have hh := mul_le_mul_of_nonneg_left hM (show 0 ≤ 770 * t ^ 2 by positivity)
        linarith only [hh]
      _ ≤ _ := by
        rw [add_comm 1]
        exact Real.add_one_le_exp _
  have hSplit : (fun ω => Real.exp (t * (T ω - m))) =
      (fun ω => Real.exp (-(t * m)) * Real.exp (t * T ω)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨by rw [hSplit]; exact hTexp.const_mul _, ?_⟩
  change (∫ ω, Real.exp (t * (T ω - m)) ∂μ) ≤ _
  rw [hSplit, integral_const_mul]
  calc
    _ ≤ Real.exp (-(t * m)) * Real.exp (t * m + 770 * M * t ^ 2) :=
      mul_le_mul_of_nonneg_left hUncenter (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, neg_add_cancel_left]

/-- Scalar clipping centered with its own expectation. -/
def centeredClipAt (μ : Measure Ω) (τ : ℝ) (Y : Ω → ℝ) (ω : Ω) : ℝ :=
  clipAt τ (Y ω) - ∫ z, clipAt τ (Y z) ∂μ

/-- Independent clipped variables obey the quadratic bound with variance
proxy proportional to the number of observations. -/
theorem centered_clipAt_sum_mgf_le_of_subWeibull {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {r τ t M : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (hτ : 0 ≤ τ)
    (ht : |t| ≤ (1 / 2) * τ ^ (r - 1))
    (hExp : ∀ i, Integrable (fun ω => Real.exp (|Y i ω| ^ r)) μ)
    (hM : ∀ i, (∫ ω, Real.exp (|Y i ω| ^ r) ∂μ) ≤ M) :
    let T := fun i => centeredClipAt μ τ (Y i)
    Integrable (fun ω => Real.exp (t * (∑ i, T i) ω)) μ ∧
      mgf (∑ i, T i) μ t ≤ Real.exp ((n : ℝ) * (770 * M * t ^ 2)) := by
  let T := fun i => centeredClipAt μ τ (Y i)
  let f := fun i (y : ℝ) => clipAt τ y - ∫ ω, clipAt τ (Y i ω) ∂μ
  have hf (i : Fin n) : Measurable (f i) := (clipAt_continuous τ).measurable.sub_const _
  have hT (i : Fin n) : Measurable (T i) := (hf i).comp (hY i)
  have hIndT : iIndepFun T μ := hInd.comp f hf
  have hOne (i : Fin n) := centered_clipAt_mgf_le_of_subWeibull
    (Y i) (hY i) hr₀ hr₁ hτ ht (hExp i) (hM i)
  refine ⟨hIndT.integrable_exp_mul_sum hT (fun i _ => (hOne i).1), ?_⟩
  calc
    _ = ∏ i, mgf (T i) μ t := hIndT.mgf_sum hT _
    _ ≤ ∏ _ : Fin n, Real.exp (770 * M * t ^ 2) :=
      Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun i _ => (hOne i).2)
    _ = _ := by rw [← Real.exp_sum]; simp [nsmul_eq_mul]

/-- Two-sided Chernoff bound for the centered clipped sum. -/
theorem centered_clipAt_sum_abs_tail_of_subWeibull {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {r τ t M a : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (hτ : 0 ≤ τ)
    (ht₀ : 0 ≤ t) (ht : t ≤ (1 / 2) * τ ^ (r - 1))
    (hExp : ∀ i, Integrable (fun ω => Real.exp (|Y i ω| ^ r)) μ)
    (hM : ∀ i, (∫ ω, Real.exp (|Y i ω| ^ r) ∂μ) ≤ M) :
    μ.real {ω | a < |∑ i, centeredClipAt μ τ (Y i) ω|} ≤
      2 * Real.exp ((n : ℝ) * (770 * M * t ^ 2) - t * a) := by
  let S := ∑ i, centeredClipAt μ τ (Y i)
  have hPos := centered_clipAt_sum_mgf_le_of_subWeibull Y hY hInd hr₀ hr₁ hτ
    (by rwa [abs_of_nonneg ht₀]) hExp hM
  have hNeg := centered_clipAt_sum_mgf_le_of_subWeibull Y hY hInd hr₀ hr₁ hτ
    (t := -t) (by rwa [abs_neg, abs_of_nonneg ht₀]) hExp hM
  let E : Set Ω := {ω | a ≤ S ω}
  let F : Set Ω := {ω | S ω ≤ -a}
  have hE : μ.real E ≤ Real.exp ((n : ℝ) * (770 * M * t ^ 2) - t * a) := by
    refine (measure_ge_le_exp_mul_mgf (X := S) a ht₀ hPos.1).trans ?_
    rw [sub_eq_add_neg, Real.exp_add, mul_comm, neg_mul]
    exact mul_le_mul_of_nonneg_right hPos.2 (Real.exp_nonneg _)
  have hF : μ.real F ≤ Real.exp ((n : ℝ) * (770 * M * t ^ 2) - t * a) := by
    refine (measure_le_le_exp_mul_mgf (X := S) (-a) (neg_nonpos.mpr ht₀) hNeg.1).trans ?_
    rw [neg_neg, mul_neg, sub_eq_add_neg, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa only [neg_sq] using hNeg.2) (Real.exp_nonneg _)
  have hInclusion : {ω | a < |∑ i, centeredClipAt μ τ (Y i) ω|} ⊆ E ∪ F := by
    intro ω hω
    change a < |∑ i, centeredClipAt μ τ (Y i) ω| at hω
    rw [← Finset.sum_apply] at hω
    change a < |S ω| at hω
    by_cases h : 0 ≤ S ω
    · exact Or.inl (by change a ≤ S ω; simpa only [abs_of_nonneg h] using hω.le)
    · have hs := hω.le
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      exact Or.inr (by change S ω ≤ -a; linarith only [hs])
  calc
    _ ≤ μ.real (E ∪ F) := measureReal_mono hInclusion
    _ ≤ μ.real E + μ.real F := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hE hF).trans_eq (by ring)

private theorem abs_clipResidual_le_subWeibull_energy {r τ : ℝ}
    (hr : 1 / 2 ≤ r) (hτ : 0 ≤ τ) (x : ℝ) :
    |clipResidual τ x| ≤ (386 * Real.exp (-(τ ^ r) / 2)) * Real.exp (|x| ^ r) := by
  by_cases hx : |x| ≤ τ
  · rw [clipResidual_eq_zero hx, abs_zero]
    positivity
  · have hPow := Real.rpow_le_rpow hτ (le_of_not_ge hx) (by linarith only [hr] : 0 ≤ r)
    have hAbs : |x| ≤ 386 * Real.exp (|x| ^ r / 2) := by
      have h₁ := square_le_exp_subWeibull hr (abs_nonneg x)
      have h₂ : 1 ≤ Real.exp (|x| ^ r / 2) := Real.one_le_exp (by positivity)
      nlinarith only [h₁, h₂, abs_nonneg x, sq_nonneg (|x| - 1)]
    calc
      _ ≤ |x| := abs_clipResidual_le hτ x
      _ ≤ 386 * Real.exp (|x| ^ r / 2) := hAbs
      _ ≤ 386 * Real.exp (-(τ ^ r) / 2 + |x| ^ r) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hPow])) (by norm_num)
      _ = _ := by rw [Real.exp_add, mul_assoc]

/-- The original variable is integrable, and clipping changes its mean by an
exponentially small amount in the cutoff energy. -/
theorem clipAt_subWeibull_mean_error (Y : Ω → ℝ) (hY : Measurable Y)
    {r τ M : ℝ} (hr : 1 / 2 ≤ r) (hτ : 0 ≤ τ)
    (hExp : Integrable (fun ω => Real.exp (|Y ω| ^ r)) μ)
    (hM : (∫ ω, Real.exp (|Y ω| ^ r) ∂μ) ≤ M) :
    Integrable Y μ ∧
      |(∫ ω, Y ω ∂μ) - (∫ ω, clipAt τ (Y ω) ∂μ)| ≤ 386 * M * Real.exp (-(τ ^ r) / 2) := by
  let T := fun ω => clipAt τ (Y ω)
  let R := fun ω => clipResidual τ (Y ω)
  let a := 386 * Real.exp (-(τ ^ r) / 2)
  have hT : Integrable T μ := (integrable_const τ).mono'
    ((clipAt_continuous τ).measurable.comp hY).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, T] using abs_clipAt_le hτ (Y ω))
  have hD : ∀ ω, |R ω| ≤ a * Real.exp (|Y ω| ^ r) :=
    fun ω => abs_clipResidual_le_subWeibull_energy hr hτ (Y ω)
  have hR : Integrable R μ := (hExp.const_mul a).mono'
    ((clipResidual_continuous τ).measurable.comp hY).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hD ω)
  have hEq : Y = fun ω => T ω + R ω := by
    funext ω
    simp only [T, R, clipResidual]
    ring
  refine ⟨by rw [hEq]; exact hT.add hR, ?_⟩
  change |(∫ ω, Y ω ∂μ) - (∫ ω, T ω ∂μ)| ≤ _
  rw [hEq, integral_add hT hR, add_sub_cancel_left]
  calc
    _ ≤ ∫ ω, |R ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, a * Real.exp (|Y ω| ^ r) ∂μ := integral_mono_ae hR.abs (hExp.const_mul a) (ae_of_all _ hD)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ a)).trans_eq (by dsimp [a]; ring)

/-- The probability of changing an observation by clipping. -/
theorem subWeibull_clipAt_exception (Y : Ω → ℝ) {r τ M : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ)
    (hExp : Integrable (fun ω => Real.exp (|Y ω| ^ r)) μ)
    (hM : (∫ ω, Real.exp (|Y ω| ^ r) ∂μ) ≤ M) :
    μ.real {ω | τ < |Y ω|} ≤ M * Real.exp (-(τ ^ r)) := by
  let a := Real.exp (τ ^ r)
  let E : Set Ω := {ω | a ≤ Real.exp (|Y ω| ^ r)}
  have hSub : {ω | τ < |Y ω|} ⊆ E := by
    intro ω hω
    change a ≤ Real.exp (|Y ω| ^ r)
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow hτ (le_of_lt hω) hr)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => Real.exp_nonneg (|Y ω| ^ r))) hExp a
  have ha : 0 < a := Real.exp_pos _
  have hE : μ.real E ≤ M / a := (le_div_iff₀' ha).mpr (hMarkov.trans hM)
  calc
    _ ≤ μ.real E := measureReal_mono hSub
    _ ≤ _ := hE.trans_eq (by rw [div_eq_mul_inv]; simp [a, Real.exp_neg])

/-- A two-parameter tail bound for the original independent centered sum.
The threshold includes the total clipping bias, and the probability includes
all rowwise clipping exceptions. -/
theorem subWeibull_centered_sum_abs_tail_of_clipping {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {r τ t M a : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (hτ : 0 ≤ τ)
    (ht₀ : 0 ≤ t) (ht : t ≤ (1 / 2) * τ ^ (r - 1))
    (hExp : ∀ i, Integrable (fun ω => Real.exp (|Y i ω| ^ r)) μ)
    (hM : ∀ i, (∫ ω, Real.exp (|Y i ω| ^ r) ∂μ) ≤ M) :
    μ.real {ω | a + (n : ℝ) * (386 * M * Real.exp (-(τ ^ r) / 2)) <
        |∑ i, (Y i ω - ∫ z, Y i z ∂μ)|} ≤
      2 * Real.exp ((n : ℝ) * (770 * M * t ^ 2) - t * a) +
        (n : ℝ) * M * Real.exp (-(τ ^ r)) := by
  let E : Set Ω := {ω | a < |∑ i, centeredClipAt μ τ (Y i) ω|}
  let F (i : Fin n) : Set Ω := {ω | τ < |Y i ω|}
  have hF : μ.real (⋃ i, F i) ≤ (n : ℝ) * M * Real.exp (-(τ ^ r)) := by
    calc
      _ ≤ ∑ i, μ.real (F i) := measureReal_iUnion_fintype_le F
      _ ≤ ∑ _ : Fin n, (M * Real.exp (-(τ ^ r))) := Finset.sum_le_sum (fun i _ =>
        subWeibull_clipAt_exception (Y i) (by linarith only [hr₀]) hτ (hExp i) (hM i))
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  let b := fun i => (∫ ω, Y i ω ∂μ) - (∫ ω, clipAt τ (Y i ω) ∂μ)
  have hb : |∑ i, b i| ≤ (n : ℝ) * (386 * M * Real.exp (-(τ ^ r) / 2)) := by
    calc
      _ ≤ ∑ i, |b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (386 * M * Real.exp (-(τ ^ r) / 2)) := Finset.sum_le_sum (fun i _ =>
        (clipAt_subWeibull_mean_error (Y i) (hY i) hr₀ hτ (hExp i) (hM i)).2)
      _ = _ := by simp [nsmul_eq_mul]
  have hSub : {ω | a + (n : ℝ) * (386 * M * Real.exp (-(τ ^ r) / 2)) <
      |∑ i, (Y i ω - ∫ z, Y i z ∂μ)|} ⊆ E ∪ (⋃ i, F i) := by
    intro ω hω
    by_cases hBad : ω ∈ ⋃ i, F i
    · exact Or.inr hBad
    · apply Or.inl
      change a < |∑ i, centeredClipAt μ τ (Y i) ω|
      have hSame (i : Fin n) : Y i ω = clipAt τ (Y i ω) :=
        sub_eq_zero.mp (clipResidual_eq_zero (le_of_not_gt (fun h => hBad (Set.mem_iUnion.mpr ⟨i, h⟩))))
      have hSum : (∑ i, (Y i ω - ∫ z, Y i z ∂μ)) =
          (∑ i, centeredClipAt μ τ (Y i) ω) - ∑ i, b i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [centeredClipAt]
        dsimp [b]
        nth_rw 1 [hSame i]
        ring
      have hAbs : |(∑ i, centeredClipAt μ τ (Y i) ω) - ∑ i, b i| ≤
          |∑ i, centeredClipAt μ τ (Y i) ω| + |∑ i, b i| := by
        simpa only [zero_sub, sub_zero, abs_neg] using
          abs_sub_le (∑ i, centeredClipAt μ τ (Y i) ω) 0 (∑ i, b i)
      change a + (n : ℝ) * (386 * M * Real.exp (-(τ ^ r) / 2)) <
        |∑ i, (Y i ω - ∫ z, Y i z ∂μ)| at hω
      rw [hSum] at hω
      linarith only [hω, hAbs, hb]
  calc
    _ ≤ μ.real (E ∪ (⋃ i, F i)) := measureReal_mono hSub
    _ ≤ μ.real E + μ.real (⋃ i, F i) := measureReal_union_le _ _
    _ ≤ _ := add_le_add (centered_clipAt_sum_abs_tail_of_subWeibull Y hY hInd hr₀ hr₁ hτ ht₀ ht hExp hM) hF

end

end ModerateDeviations
