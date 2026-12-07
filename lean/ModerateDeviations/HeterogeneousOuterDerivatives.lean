import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Directional derivatives of the heterogeneous outer test

In Appendix C.3, the scores after an incoming observation differ from
the retained scores by a logarithm of a normalized weighted sum. This
file treats those positive arguments along a line and then differentiates
the smooth maximum of their logarithms.
-/

noncomputable section

namespace ModerateDeviations

open scoped BigOperators

private theorem iteratedDeriv_log_two_eq (x : ℝ) :
    iteratedDeriv 2 Real.log x = -(x ^ 2)⁻¹ := by
  change iteratedDeriv (1 + 1) Real.log x = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
  exact deriv_inv

private theorem iteratedDeriv_log_three_eq (x : ℝ) (hx : x ≠ 0) :
    iteratedDeriv 3 Real.log x = 2 / x ^ 3 := by
  have htwo : iteratedDeriv 2 Real.log = fun y => -(y ^ 2)⁻¹ :=
    funext iteratedDeriv_log_two_eq
  change iteratedDeriv (2 + 1) Real.log x = _
  rw [iteratedDeriv_succ, htwo]
  have h := ((((hasDerivAt_id x).pow 2).inv (pow_ne_zero _ hx)).neg).deriv
  simp only [id_eq] at h
  rw [h]
  norm_num
  field_simp [hx] <;> ring

/-- The second derivative of a logarithm along a scalar path, written as ratios. -/
theorem outerLog_iteratedDeriv_two_eq
    {N : ℝ → ℝ} {x : ℝ} (hN : ContDiffAt ℝ 2 N x) (hn : N x ≠ 0) :
    iteratedDeriv 2 (fun y => Real.log (N y)) x =
      iteratedDeriv 2 N x / N x - (deriv N x / N x) ^ 2 := by
  change iteratedDeriv 2 (Real.log ∘ N) x = _
  rw [iteratedDeriv_comp_two (Real.contDiffAt_log.mpr hn) hN,
    iteratedDeriv_log_two_eq, Real.deriv_log]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- The third derivative of a logarithm along a scalar path, written as ratios. -/
theorem outerLog_iteratedDeriv_three_eq
    {N : ℝ → ℝ} {x : ℝ} (hN : ContDiffAt ℝ 3 N x) (hn : N x ≠ 0) :
    iteratedDeriv 3 (fun y => Real.log (N y)) x =
      iteratedDeriv 3 N x / N x -
        3 * (iteratedDeriv 2 N x / N x) * (deriv N x / N x) +
        2 * (deriv N x / N x) ^ 3 := by
  change iteratedDeriv 3 (Real.log ∘ N) x = _
  rw [iteratedDeriv_comp_three (Real.contDiffAt_log.mpr hn) hN,
    iteratedDeriv_log_three_eq _ hn, iteratedDeriv_log_two_eq, Real.deriv_log]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- One logarithmic score adjustment, restricted to an affine line. -/
def outerLogRay (offset gain base slope x : ℝ) : ℝ :=
  offset + gain * Real.log (base + slope * x)

private theorem affine_hasDerivAt (base slope x : ℝ) :
    HasDerivAt (fun y : ℝ => base + slope * y) slope x := by
  simpa only [mul_one] using (((hasDerivAt_id x).const_mul slope).const_add base)

private theorem affine_contDiff (base slope : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun y : ℝ => base + slope * y) := by fun_prop

private theorem affine_iteratedDeriv_two (base slope x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => base + slope * y) x = 0 := by
  have heq : deriv (fun y : ℝ => base + slope * y) = fun _ => slope :=
    funext (fun y => (affine_hasDerivAt base slope y).deriv)
  change iteratedDeriv (1 + 1) (fun y : ℝ => base + slope * y) x = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq, deriv_const]

private theorem affine_iteratedDeriv_three (base slope x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => base + slope * y) x = 0 := by
  have heq : iteratedDeriv 2 (fun y : ℝ => base + slope * y) = fun _ => 0 :=
    funext (affine_iteratedDeriv_two base slope)
  change iteratedDeriv (2 + 1) (fun y : ℝ => base + slope * y) x = _
  rw [iteratedDeriv_succ, heq, deriv_const]

private theorem log_affine_contDiffAt
    {base slope x : ℝ} (h : base + slope * x ≠ 0) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun y => Real.log (base + slope * y)) x :=
  (Real.contDiffAt_log.mpr h).comp x (affine_contDiff base slope).contDiffAt

theorem outerLogRay_contDiffAt
    {offset gain base slope x : ℝ} (h : base + slope * x ≠ 0) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (outerLogRay offset gain base slope) x :=
  contDiffAt_const.add (contDiffAt_const.mul (log_affine_contDiffAt h))

/-- The exact derivatives of the logarithm of the affine-ray argument. -/
theorem outerLogRay_deriv_eq
    {offset gain base slope x : ℝ} (h : base + slope * x ≠ 0) :
    deriv (outerLogRay offset gain base slope) x = gain * (slope / (base + slope * x)) ∧
    iteratedDeriv 2 (outerLogRay offset gain base slope) x =
      -(gain * (slope / (base + slope * x)) ^ 2) ∧
    iteratedDeriv 3 (outerLogRay offset gain base slope) x =
      2 * gain * (slope / (base + slope * x)) ^ 3 := by
  have hlog := (Real.hasDerivAt_log h).comp x (affine_hasDerivAt base slope x)
  have hfirst := ((hlog.const_mul gain).const_add offset).deriv
  have hlog₂ : ContDiffAt ℝ 2 (fun y => Real.log (base + slope * y)) x :=
    log_affine_contDiffAt h
  have hlog₃ : ContDiffAt ℝ 3 (fun y => Real.log (base + slope * y)) x :=
    log_affine_contDiffAt h
  have hn₂ : ContDiffAt ℝ 2 (fun y => base + slope * y) x :=
    (affine_contDiff base slope).contDiffAt
  have hn₃ : ContDiffAt ℝ 3 (fun y => base + slope * y) x :=
    (affine_contDiff base slope).contDiffAt
  refine ⟨?_, ?_, ?_⟩
  · change deriv (fun y => offset + gain * Real.log (base + slope * y)) x = _
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm (slope : ℝ)] using hfirst
  · unfold outerLogRay
    rw [iteratedDeriv_const_add (by decide : 0 < (2 : ℕ)), iteratedDeriv_const_mul hlog₂,
      outerLog_iteratedDeriv_two_eq hn₂ h,
      affine_iteratedDeriv_two, (affine_hasDerivAt base slope x).deriv]
    ring
  · unfold outerLogRay
    rw [iteratedDeriv_const_add (by decide : 0 < (3 : ℕ)), iteratedDeriv_const_mul hlog₃,
      outerLog_iteratedDeriv_three_eq hn₃ h,
      affine_iteratedDeriv_two, affine_iteratedDeriv_three, (affine_hasDerivAt base slope x).deriv]
    ring

/-- If the normalized sum is at least one half, its logarithmic offset
has dimension-free directional bounds through order three. -/
theorem outerLogRay_deriv_bounds
    {offset gain base slope x d : ℝ} (hgain : 0 ≤ gain) (hgain₁ : gain ≤ 1)
    (hd : |slope| ≤ d) (h : 1 / 2 ≤ base + slope * x) :
    |deriv (outerLogRay offset gain base slope) x| ≤ 2 * d ∧
    |iteratedDeriv 2 (outerLogRay offset gain base slope) x| ≤ 4 * d ^ 2 ∧
    |iteratedDeriv 3 (outerLogRay offset gain base slope) x| ≤ 16 * d ^ 3 := by
  have hpos : 0 < base + slope * x := by linarith
  have hd₀ : 0 ≤ d := (abs_nonneg _).trans hd
  have hratio : |slope / (base + slope * x)| ≤ 2 * d := by
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * d by positivity)
    linarith
  obtain ⟨h₁, h₂, h₃⟩ :=
    outerLogRay_deriv_eq (offset := offset) (gain := gain) hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁, abs_mul, abs_of_nonneg hgain]
    exact (mul_le_mul hgain₁ hratio (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [h₂, abs_neg, abs_mul, abs_pow, abs_of_nonneg hgain]
    calc
      _ ≤ 1 * (2 * d) ^ 2 :=
        mul_le_mul hgain₁ (pow_le_pow_left₀ (abs_nonneg _) hratio 2)
          (pow_nonneg (abs_nonneg _) _) zero_le_one
      _ = _ := by ring
  · rw [h₃, abs_mul, abs_mul, abs_pow, abs_of_nonneg hgain,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * 1 * (2 * d) ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgain₁ (by norm_num))
          (pow_le_pow_left₀ (abs_nonneg _) hratio 3)
          (pow_nonneg (abs_nonneg _) _) (by norm_num)
      _ = _ := by ring

private theorem outer_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [← sub_eq_add_neg, abs_neg] using abs_add a (-b)

/-- Relative bounds on the derivatives of a positive sum imply absolute
derivative bounds for its scaled logarithm. -/
theorem scaledOuterLog_deriv_bounds_of_relative
    {N : ℝ → ℝ} {x τ a b c : ℝ} (hN : ContDiffAt ℝ 3 N x)
    (hpos : 0 < N x) (hτ : 0 ≤ τ)
    (h₁ : |deriv N x| ≤ a * N x) (h₂ : |iteratedDeriv 2 N x| ≤ b * N x)
    (h₃ : |iteratedDeriv 3 N x| ≤ c * N x) :
    |deriv (fun y => τ * Real.log (N y)) x| ≤ τ * a ∧
    |iteratedDeriv 2 (fun y => τ * Real.log (N y)) x| ≤ τ * (b + a ^ 2) ∧
    |iteratedDeriv 3 (fun y => τ * Real.log (N y)) x| ≤ τ * (c + 3 * b * a + 2 * a ^ 3) := by
  have hr (y D : ℝ) (h : |y| ≤ D * N x) : |y / N x| ≤ D := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr h
  have ha := hr _ _ h₁
  have hb := hr _ _ h₂
  have hc := hr _ _ h₃
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans hb
  have ha₂ : |deriv N x / N x| ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) ha 2
  have ha₃ : |deriv N x / N x| ^ 3 ≤ a ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) ha 3
  have hdiff := (hN.differentiableAt (by norm_num)).hasDerivAt
  have hfirst := (((Real.hasDerivAt_log hpos.ne').comp x hdiff).const_mul τ).deriv
  have heq : deriv (fun y => τ * Real.log (N y)) x = τ * (deriv N x / N x) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm (deriv N x)] using hfirst
  have hN₂ : ContDiffAt ℝ 2 N x := hN.of_le (by decide)
  have hLog₂ : ContDiffAt ℝ 2 (fun y => Real.log (N y)) x :=
    (Real.contDiffAt_log.mpr hpos.ne').comp x hN₂
  have hLog₃ : ContDiffAt ℝ 3 (fun y => Real.log (N y)) x :=
    (Real.contDiffAt_log.mpr hpos.ne').comp x hN
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, abs_mul, abs_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left ha hτ
  · rw [iteratedDeriv_const_mul hLog₂, outerLog_iteratedDeriv_two_eq hN₂ hpos.ne',
      abs_mul, abs_of_nonneg hτ]
    apply mul_le_mul_of_nonneg_left _ hτ
    exact (outer_abs_sub_le _ _).trans (by rw [abs_pow]; exact add_le_add hb ha₂)
  · rw [iteratedDeriv_const_mul hLog₃, outerLog_iteratedDeriv_three_eq hN hpos.ne',
      abs_mul, abs_of_nonneg hτ]
    apply mul_le_mul_of_nonneg_left _ hτ
    calc
      _ ≤ |iteratedDeriv 3 N x / N x| +
          |3 * (iteratedDeriv 2 N x / N x) * (deriv N x / N x)| +
          |2 * (deriv N x / N x) ^ 3| :=
        (abs_add _ _).trans (add_le_add_right (outer_abs_sub_le _ _) _)
      _ ≤ _ := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (add_le_add hc
          (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num))
            ha (abs_nonneg _) (mul_nonneg (by norm_num) hb₀)))
          (mul_le_mul_of_nonneg_left ha₃ (by norm_num))

private theorem iteratedDeriv_exp_eq (m : ℕ) (x : ℝ) :
    iteratedDeriv m Real.exp x = Real.exp x := by
  have h := congr_fun (iteratedDeriv_exp_const_mul m (1 : ℝ)) x
  simpa only [one_mul, one_pow] using h

/-- Exponentiating a smooth coordinate gives relative directional
derivative bounds. Its positive value remains as a common weight. -/
theorem outerExp_deriv_bounds_of_abs
    {f : ℝ → ℝ} {x a b c : ℝ} (hf : ContDiffAt ℝ 3 f x)
    (h₁ : |deriv f x| ≤ a) (h₂ : |iteratedDeriv 2 f x| ≤ b)
    (h₃ : |iteratedDeriv 3 f x| ≤ c) :
    |deriv (fun y => Real.exp (f y)) x| ≤ Real.exp (f x) * a ∧
    |iteratedDeriv 2 (fun y => Real.exp (f y)) x| ≤ Real.exp (f x) * (b + a ^ 2) ∧
    |iteratedDeriv 3 (fun y => Real.exp (f y)) x| ≤
      Real.exp (f x) * (c + 3 * b * a + a ^ 3) := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans h₂
  have hp := Real.exp_pos (f x)
  have ha₂ : |deriv f x| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have ha₃ : |deriv f x| ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
  have hf₂ : ContDiffAt ℝ 2 f x := hf.of_le (by decide)
  have he₂ : ContDiffAt ℝ 2 Real.exp (f x) := Real.contDiff_exp.contDiffAt
  have he₃ : ContDiffAt ℝ 3 Real.exp (f x) := Real.contDiff_exp.contDiffAt
  refine ⟨?_, ?_, ?_⟩
  · rw [(hf.differentiableAt (by norm_num)).hasDerivAt.exp.deriv, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left h₁ hp.le
  · change |iteratedDeriv 2 (Real.exp ∘ f) x| ≤ _
    rw [iteratedDeriv_comp_two he₂ hf₂, iteratedDeriv_exp_eq, Real.deriv_exp]
    have heq : Real.exp (f x) * deriv f x ^ 2 + Real.exp (f x) * iteratedDeriv 2 f x =
        Real.exp (f x) * (iteratedDeriv 2 f x + deriv f x ^ 2) := by ring
    rw [heq, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left ((abs_add _ _).trans (by
      rw [abs_pow]
      exact add_le_add h₂ ha₂)) hp.le
  · change |iteratedDeriv 3 (Real.exp ∘ f) x| ≤ _
    rw [iteratedDeriv_comp_three he₃ hf, iteratedDeriv_exp_eq, iteratedDeriv_exp_eq, Real.deriv_exp]
    have heq : Real.exp (f x) * deriv f x ^ 3 +
        3 * Real.exp (f x) * iteratedDeriv 2 f x * deriv f x + Real.exp (f x) * iteratedDeriv 3 f x =
        Real.exp (f x) *
          (iteratedDeriv 3 f x + 3 * iteratedDeriv 2 f x * deriv f x + deriv f x ^ 3) := by ring
    rw [heq, abs_mul, abs_of_pos hp]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc
      _ ≤ |iteratedDeriv 3 f x| + |3 * iteratedDeriv 2 f x * deriv f x| + |deriv f x ^ 3| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ ≤ _ := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact add_le_add (add_le_add h₃
          (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
            h₁ (abs_nonneg _) (mul_nonneg (by norm_num) hb₀))) ha₃

private theorem outerIteratedDeriv_zero (m : ℕ) :
    iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction m with
  | zero => rw [iteratedDeriv_zero]
  | succ m ihm =>
      rw [iteratedDeriv_succ, ihm, deriv_const']

private theorem outerIteratedDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {m : ℕ} {x : ℝ} (hf : ∀ j ∈ s, ContDiffAt ℝ m (f j) x) :
    iteratedDeriv m (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, iteratedDeriv m (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, outerIteratedDeriv_zero]
  | insert j s hj ih =>
      have hf' (k) (hk : k ∈ s) := hf k (Finset.mem_insert_of_mem hk)
      have hfs : ContDiffAt ℝ m (fun y => ∑ k ∈ s, f k y) x := ContDiffAt.sum hf'
      simp only [Finset.sum_insert hj]
      change iteratedDeriv m (f j + fun y => ∑ k ∈ s, f k y) x =
        iteratedDeriv m (f j) x + ∑ k ∈ s, iteratedDeriv m (f k) x
      rw [iteratedDeriv_add (hf j (Finset.mem_insert_self _ _)) hfs, ih hf']

/-- Relative derivative bounds on the summands pass to their sum. -/
theorem outerFiniteSum_relative_deriv_le {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) {m : ℕ} {x D : ℝ} (hf : ∀ j, ContDiffAt ℝ m (f j) x)
    (hBound : ∀ j, |iteratedDeriv m (f j) x| ≤ D * f j x) :
    |iteratedDeriv m (fun y => ∑ j, f j y) x| ≤ D * ∑ j, f j x := by
  rw [outerIteratedDeriv_finset_sum Finset.univ f (fun j _ => hf j), Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hBound j))

private theorem outerIteratedDeriv_div_const
    {f : ℝ → ℝ} {m : ℕ} {x : ℝ} (hf : ContDiffAt ℝ m f x) (v : ℝ) :
    iteratedDeriv m (fun y => f y / v) x = iteratedDeriv m f x / v := by
  simpa only [div_eq_mul_inv, mul_comm v⁻¹] using iteratedDeriv_const_mul hf v⁻¹

private theorem outerScaled_deriv_le {f : ℝ → ℝ} {m : ℕ} {x τ D d : ℝ}
    (hm : m ≠ 0) (hf : ContDiffAt ℝ m f x) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hD : 0 ≤ D) (hd : 0 ≤ d) (hBound : |iteratedDeriv m f x| ≤ D * d ^ m) :
    |iteratedDeriv m (fun y => f y / τ) x| ≤ D * (d / τ) ^ m := by
  have hinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ₁
  rw [outerIteratedDeriv_div_const hf, abs_div, abs_of_pos hτ]
  calc
    _ ≤ (D * d ^ m) / τ := div_le_div_of_nonneg_right hBound hτ.le
    _ = τ⁻¹ * (D * d ^ m) := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ τ⁻¹ ^ m * (D * d ^ m) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hinv hm) (mul_nonneg hD (pow_nonneg hd _))
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring

/-- The smooth maximum of one family of logarithmically updated scores. -/
def groupedOuterRay {ι : Type*} [Fintype ι] (τ : ℝ)
    (offset gain base slope : ι → ℝ) (x : ℝ) : ℝ :=
  τ * Real.log (∑ j, Real.exp (outerLogRay (offset j) (gain j) (base j) (slope j) x / τ))

/-- The actual grouped smooth maximum has derivative bounds in the affine
ray direction with the required powers of the outer smoothing scale.
They are independent of the offsets and the group size. -/
theorem groupedOuterRay_deriv_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (offset gain base slope : ι → ℝ) {τ x d : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hd : 0 ≤ d) (hgain : ∀ j, 0 ≤ gain j) (hgain₁ : ∀ j, gain j ≤ 1)
    (hSlope : ∀ j, |slope j| ≤ d) (hBase : ∀ j, 1 / 2 ≤ base j + slope j * x) :
    |deriv (groupedOuterRay τ offset gain base slope) x| ≤ 2 * d ∧
    |iteratedDeriv 2 (groupedOuterRay τ offset gain base slope) x| ≤ 12 * d ^ 2 / τ ∧
    |iteratedDeriv 3 (groupedOuterRay τ offset gain base slope) x| ≤ 112 * d ^ 3 / τ ^ 2 := by
  let r := d / τ
  let g := fun j => outerLogRay (offset j) (gain j) (base j) (slope j)
  let f : ι → ℝ → ℝ := fun j y => g j y / τ
  let E : ι → ℝ → ℝ := fun j y => Real.exp (f j y)
  let N : ℝ → ℝ := fun y => ∑ j, E j y
  have hg (j : ι) {m : WithTop ℕ∞} : ContDiffAt ℝ m (g j) x :=
    outerLogRay_contDiffAt (ne_of_gt (by linarith [hBase j]))
  have hf (j : ι) {m : WithTop ℕ∞} : ContDiffAt ℝ m (f j) x := (hg j).div_const τ
  have hE (j : ι) {m : WithTop ℕ∞} : ContDiffAt ℝ m (E j) x :=
    Real.contDiff_exp.contDiffAt.comp x (hf j)
  have hN : ContDiffAt ℝ 3 N x := ContDiffAt.sum (fun j _ => hE j)
  have hNpos : 0 < N x := Finset.sum_pos (fun j _ => Real.exp_pos (f j x)) Finset.univ_nonempty
  have hEbound (j : ι) :
      |deriv (E j) x| ≤ E j x * (2 * r) ∧
      |iteratedDeriv 2 (E j) x| ≤ E j x * (8 * r ^ 2) ∧
      |iteratedDeriv 3 (E j) x| ≤ E j x * (48 * r ^ 3) := by
    obtain ⟨hg₁, hg₂, hg₃⟩ :=
      outerLogRay_deriv_bounds (offset := offset j) (hgain j) (hgain₁ j) (hSlope j) (hBase j)
    have hf₁ : |deriv (f j) x| ≤ 2 * r := by
      simpa only [iteratedDeriv_one, pow_one, r, f] using
        outerScaled_deriv_le (m := 1) (f := g j) (by decide) (hg j) hτ hτ₁
          (by norm_num) hd (by rw [iteratedDeriv_one, pow_one]; exact hg₁)
    have hf₂ : |iteratedDeriv 2 (f j) x| ≤ 4 * r ^ 2 :=
      outerScaled_deriv_le (f := g j) (by decide) (hg j) hτ hτ₁ (by norm_num) hd hg₂
    have hf₃ : |iteratedDeriv 3 (f j) x| ≤ 16 * r ^ 3 :=
      outerScaled_deriv_le (f := g j) (by decide) (hg j) hτ hτ₁ (by norm_num) hd hg₃
    obtain ⟨he₁, he₂, he₃⟩ := outerExp_deriv_bounds_of_abs (hf j) hf₁ hf₂ hf₃
    exact ⟨he₁, he₂.trans_eq (by ring), he₃.trans_eq (by ring)⟩
  have hn₁ : |deriv N x| ≤ (2 * r) * N x := by
    rw [← iteratedDeriv_one (f := N)]
    change |iteratedDeriv 1 (fun y => ∑ j, E j y) x| ≤ _
    apply outerFiniteSum_relative_deriv_le E (fun j => hE j)
    intro j
    rw [iteratedDeriv_one, mul_comm]
    exact (hEbound j).1
  have hn₂ : |iteratedDeriv 2 N x| ≤ (8 * r ^ 2) * N x := by
    apply outerFiniteSum_relative_deriv_le E (fun j => hE j)
    intro j
    rw [mul_comm]
    exact (hEbound j).2.1
  have hn₃ : |iteratedDeriv 3 N x| ≤ (48 * r ^ 3) * N x := by
    apply outerFiniteSum_relative_deriv_le E (fun j => hE j)
    intro j
    rw [mul_comm]
    exact (hEbound j).2.2
  obtain ⟨h₁, h₂, h₃⟩ := scaledOuterLog_deriv_bounds_of_relative hN hNpos hτ.le hn₁ hn₂ hn₃
  refine ⟨h₁.trans_eq ?_, h₂.trans_eq ?_, h₃.trans_eq ?_⟩ <;>
    dsimp only [r] <;> field_simp [hτ.ne'] <;> ring

end ModerateDeviations
