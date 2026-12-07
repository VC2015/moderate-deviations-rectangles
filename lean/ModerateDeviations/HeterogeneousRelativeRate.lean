import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The marginal moment rate and the logarithmic modulus in Theorem 2.8. -/

namespace ModerateDeviations

open Filter
open scoped Topology

noncomputable section

/-- The marginal moment rate at confidence logarithm `H`. -/
def heterogeneousMomentRate (n : ℕ) (q H : ℝ) : ℝ :=
  (n : ℝ) ^ (1 - q / 2) * H ^ (q / 2)

/-- The logarithmic modulus from Theorem 2.8, extended by zero at
nonpositive arguments. -/
def heterogeneousRelativeModulus (r : ℝ) : ℝ :=
  if 0 < r then (Real.sqrt (Real.log (Real.exp 1 + 1 / r)))⁻¹ else 0

@[simp] theorem heterogeneousRelativeModulus_zero : heterogeneousRelativeModulus 0 = 0 := by
  simp [heterogeneousRelativeModulus]

private theorem one_le_heterogeneousRelativeLog {r : ℝ} (hr : 0 < r) :
    1 ≤ Real.log (Real.exp 1 + 1 / r) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (one_div_nonneg.mpr hr.le))

theorem heterogeneousMomentRate_pos {n : ℕ} {q H : ℝ} (hn : 0 < n) (hH : 0 < H) :
    0 < heterogeneousMomentRate n q H :=
  mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (Real.rpow_pos_of_pos hH _)

theorem heterogeneousMomentRate_mono {n : ℕ} {q H J : ℝ} (hq : 0 ≤ q) (hH : 0 ≤ H)
    (hHJ : H ≤ J) :
    heterogeneousMomentRate n q H ≤ heterogeneousMomentRate n q J := by
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH hHJ (by positivity))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem heterogeneousMomentRate_mul {n : ℕ} {q H a : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ a) :
    heterogeneousMomentRate n q (a * H) = a ^ (q / 2) * heterogeneousMomentRate n q H := by
  unfold heterogeneousMomentRate
  rw [Real.mul_rpow ha hH]
  ring

theorem heterogeneousRelativeModulus_pos {r : ℝ} (hr : 0 < r) :
    0 < heterogeneousRelativeModulus r := by
  rw [heterogeneousRelativeModulus, if_pos hr]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_heterogeneousRelativeLog hr)))

theorem heterogeneousRelativeModulus_mono_pos {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    heterogeneousRelativeModulus r ≤ heterogeneousRelativeModulus s := by
  have hs := hr.trans_le hrs
  have hLog : Real.log (Real.exp 1 + 1 / s) ≤ Real.log (Real.exp 1 + 1 / r) := by
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (one_div_le_one_div_of_le hr hrs) _
  rw [heterogeneousRelativeModulus, if_pos hr, heterogeneousRelativeModulus, if_pos hs]
  exact (inv_le_inv₀
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_heterogeneousRelativeLog hr)))
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_heterogeneousRelativeLog hs)))).mpr
    (Real.sqrt_le_sqrt hLog)

/-- Increasing the input by any factor `a ≥ 1` changes the modulus by
at most the factor `sqrt (1 + log a)`. -/
theorem heterogeneousRelativeModulus_mul_le {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) :
    heterogeneousRelativeModulus (a * r) ≤
      Real.sqrt (1 + Real.log a) * heterogeneousRelativeModulus r := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have har : 0 < a * r := mul_pos ha₀ hr
  let A := Real.log (Real.exp 1 + 1 / r)
  let B := Real.log (Real.exp 1 + 1 / (a * r))
  have hA : 0 < A := zero_lt_one.trans_le (one_le_heterogeneousRelativeLog hr)
  have hB₁ : 1 ≤ B := one_le_heterogeneousRelativeLog har
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  have hLogA : 0 ≤ Real.log a := Real.log_nonneg ha
  have hCompare : A ≤ Real.log a + B := by
    dsimp [A, B]
    rw [← Real.log_mul ha₀.ne' (by positivity : Real.exp 1 + 1 / (a * r) ≠ 0)]
    apply Real.log_le_log (by positivity)
    rw [mul_add, show a * (1 / (a * r)) = 1 / r by field_simp [ha₀.ne', hr.ne']]
    exact add_le_add_right (le_mul_of_one_le_left (Real.exp_nonneg _) ha) _
  have hProd : A ≤ (1 + Real.log a) * B := by
    have := mul_nonneg hLogA (sub_nonneg.mpr hB₁)
    nlinarith
  have hSqrt : Real.sqrt A ≤ Real.sqrt (1 + Real.log a) * Real.sqrt B := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hProd
  rw [heterogeneousRelativeModulus, if_pos har, heterogeneousRelativeModulus, if_pos hr]
  change (Real.sqrt B)⁻¹ ≤ Real.sqrt (1 + Real.log a) * (Real.sqrt A)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hA)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hB)).mpr hSqrt

/-- Scaling the confidence logarithm by a fixed factor gives a uniform
multiplicative modulus bound. -/
theorem heterogeneousRelativeModulus_momentRate_mul_le {n : ℕ} {q H a : ℝ}
    (hn : 0 < n) (hq : 0 ≤ q) (hH : 0 < H) (ha : 1 ≤ a) :
    heterogeneousRelativeModulus (heterogeneousMomentRate n q (a * H)) ≤
      Real.sqrt (1 + (q / 2) * Real.log a) *
        heterogeneousRelativeModulus (heterogeneousMomentRate n q H) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  rw [heterogeneousMomentRate_mul hH.le ha₀.le]
  simpa only [Real.log_rpow ha₀] using heterogeneousRelativeModulus_mul_le
    (Real.one_le_rpow ha (by positivity : 0 ≤ q / 2)) (heterogeneousMomentRate_pos hn hH (q := q))

/-- The modulus tends to zero from the positive side. -/
theorem tendsto_heterogeneousRelativeModulus_zero :
    Tendsto heterogeneousRelativeModulus (𝓝[>] 0) (𝓝 0) := by
  have hInv : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hAdd : Tendsto (fun r : ℝ => Real.exp 1 + r⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ hInv
  have hSqrt : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ((hSqrt.comp (Real.tendsto_log_atTop.comp hAdd)).inv_tendsto_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [heterogeneousRelativeModulus, if_pos hr, one_div]
  rfl

/-- The extension by zero is continuous at zero. -/
theorem continuousAt_heterogeneousRelativeModulus_zero :
    ContinuousAt heterogeneousRelativeModulus 0 := by
  have hLeft : Tendsto heterogeneousRelativeModulus (𝓝[≤] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (if_neg (not_lt.mpr (show r ≤ 0 from hr))).symm
  have hBoth : Tendsto heterogeneousRelativeModulus (𝓝[≤] 0 ⊔ 𝓝[>] 0) (𝓝 0) :=
    tendsto_sup.mpr ⟨hLeft, tendsto_heterogeneousRelativeModulus_zero⟩
  simpa only [ContinuousAt, heterogeneousRelativeModulus_zero, nhdsLE_sup_nhdsGT] using hBoth

theorem heterogeneousRelativeModulus_comp_tendsto_zero {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => heterogeneousRelativeModulus (r i)) l (𝓝 0) := by
  simpa only [heterogeneousRelativeModulus_zero] using
    continuousAt_heterogeneousRelativeModulus_zero.tendsto.comp hr

/-- The Gaussian `n⁻²` remainder in the maxima reduction can be
absorbed into the same modulus. -/
theorem inv_sq_le_heterogeneousRelativeModulus_momentRate {n : ℕ} {q J : ℝ}
    (hn : 1 ≤ n) (hJ : 1 ≤ J) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) :
    1 / (n : ℝ) ^ 2 ≤ 2 * heterogeneousRelativeModulus (heterogeneousMomentRate n q J) := by
  let N := (n : ℝ)
  let r := heterogeneousMomentRate n q J
  let L := Real.log (Real.exp 1 + 1 / r)
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hr : 0 < r := heterogeneousMomentRate_pos hn (zero_lt_one.trans_le hJ)
  have hJexp : 1 ≤ J ^ (q / 2) := Real.one_le_rpow hJ (by linarith)
  have hRate : N⁻¹ ≤ r := by
    change N⁻¹ ≤ N ^ (1 - q / 2) * J ^ (q / 2)
    calc
      _ = N ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ N ^ (1 - q / 2) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hJexp
  have hInv : 1 / r ≤ N := by
    rw [one_div, ← inv_inv N]
    exact (inv_le_inv₀ hr (inv_pos.mpr hN)).mpr hRate
  have hEuler : 1 ≤ Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hLog : L ≤ 2 * N := by
    have hLogUpper : Real.log (1 + N / Real.exp 1) ≤ N / Real.exp 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + N / Real.exp 1 by positivity)
      linarith
    calc
      _ ≤ Real.log (Real.exp 1 + N) :=
        Real.log_le_log (by positivity) (add_le_add_left hInv _)
      _ = 1 + Real.log (1 + N / Real.exp 1) := by
        rw [show Real.exp 1 + N = Real.exp 1 * (1 + N / Real.exp 1) by
          field_simp [(Real.exp_pos 1).ne']]
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      _ ≤ 1 + N / Real.exp 1 := add_le_add_left hLogUpper _
      _ ≤ 1 + N := add_le_add_left (div_le_self hN.le hEuler) _
      _ ≤ _ := by linarith
  have hNpow : N ≤ N ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hN.le hN₁
  have hSqrt : Real.sqrt L ≤ 2 * N ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hLog.trans ?_⟩
    have hNpow₄ : N ^ 2 ≤ (N ^ 2) ^ 2 := by
      rw [pow_two (N ^ 2)]
      exact le_mul_of_one_le_right (sq_nonneg _) (hN₁.trans hNpow)
    nlinarith
  rw [heterogeneousRelativeModulus, if_pos hr]
  change 1 / N ^ 2 ≤ 2 * (Real.sqrt L)⁻¹
  rw [← div_eq_mul_inv]
  have hL : 0 < Real.sqrt L :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_heterogeneousRelativeLog hr))
  apply (div_le_div_iff₀ (by positivity : 0 < N ^ 2) hL).mpr
  simpa only [one_mul] using hSqrt

end

end ModerateDeviations
