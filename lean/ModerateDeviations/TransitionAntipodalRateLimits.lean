import ModerateDeviations.TransitionAntipodalQuantiles
import ModerateDeviations.TransitionAntipodalRademacherCalibration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Rates needed to average the antipodal sample remainder at either
printed Gaussian calibration. -/

namespace ModerateDeviations

open Asymptotics MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped Topology

noncomputable section

private theorem antipodal_log_power_over_n_power {r : ℝ} (hr : 0 < r) (p : ℝ) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ r) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop p hr).comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero

private theorem antipodal_log_power_mul_shift {q : ℝ} (hq : 2 < q) (p : ℝ) :
    Tendsto (fun n : ℕ => antipodalShiftScale n q * (Real.log (n : ℝ)) ^ p) atTop (𝓝 0) := by
  have hq₀ : 0 < q := by linarith
  have hR : 0 < 1 / 2 - 1 / q := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hq₀).2 (by linarith)
  refine (antipodal_log_power_over_n_power hR p).congr' (Eventually.of_forall fun n => ?_)
  change (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ (1 / 2 - 1 / q) =
    (n : ℝ) ^ (1 / q - 1 / 2) * (Real.log (n : ℝ)) ^ p
  rw [show 1 / q - 1 / 2 = -(1 / 2 - 1 / q) by ring, Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv, mul_comm]

private theorem antipodal_threshold_le_log_sqrt {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hSq : Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) ∧ 1 ≤ x n ∧ x n ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
  let L (n : ℕ) := Real.log (n : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_gt_atTop 0, hx.eventually_ge_atTop 1,
    hSq.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with n hLn hxn hSn
  refine ⟨hLn, hxn, ?_⟩
  have hX₂ := (div_lt_iff₀ (mul_pos two_pos hLn)).1 hSn
  have hw := Real.le_sqrt_of_sq_le (show x n ^ 2 ≤ 4 * L n by linarith)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by norm_num
  simpa only [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), h4] using hw

/-- Growth on the calibrated log scale makes the largest conditional shift
small on the derivative scale. Both the Rademacher remainder and the
additive smallness threshold vanish on that same range. -/
theorem antipodalPrinted_sample_rate_limits {q : ℝ} (hq : 2 < q) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (hSq : Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n => antipodalShiftScale n q * x n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => antipodalShiftScale n q * x n * Real.log (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => rademacherRelativeTailError n (2 * x n) /
      (antipodalShiftScale n q * x n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => moderateTailSmallConstant * ((1 / Real.sqrt (n : ℝ)) * (1 + 2 * x n))) atTop (𝓝 0) := by
  let h (n : ℕ) := antipodalShiftScale n q
  let L (n : ℕ) := Real.log (n : ℝ)
  let A (n : ℕ) := antipodalAmplitude n q
  have hxBound := antipodal_threshold_le_log_sqrt hx hSq
  have hPos : ∀ᶠ n in atTop, 0 < h n ∧ 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ⟨Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _, Nat.cast_pos.mpr hn⟩
  have hScale : Tendsto (fun n => h n * x n) atTop (𝓝 0) := by
    have ht := (antipodal_log_power_mul_shift hq (1 / 2)).const_mul 2
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [hPos, hxBound] with n hn hxₙ
      exact mul_nonneg hn.1.le (zero_le_one.trans hxₙ.2.1)
    · filter_upwards [hPos, hxBound] with n hn hxₙ
      rw [← Real.sqrt_eq_rpow]
      nlinarith [mul_le_mul_of_nonneg_left hxₙ.2.2 hn.1.le]
  have hRad : Tendsto (fun n => h n * x n * L n) atTop (𝓝 0) := by
    have ht := (antipodal_log_power_mul_shift hq (3 / 2)).const_mul 2
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [hPos, hxBound] with n hn hxₙ
      exact mul_nonneg (mul_nonneg hn.1.le (zero_le_one.trans hxₙ.2.1)) hxₙ.1.le
    · filter_upwards [hPos, hxBound] with n hn hxₙ
      change h n * x n * L n ≤ 2 * (h n * (L n) ^ (3 / 2 : ℝ))
      have hPower : (L n) ^ (3 / 2 : ℝ) = Real.sqrt (L n) * L n := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hxₙ.1,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hPower]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxₙ.2.2 hn.1.le) hxₙ.1.le
      nlinarith
  have hA : Tendsto A atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (show 0 < q by linarith))).comp tendsto_natCast_atTop_atTop
  have hLin : Tendsto (fun n : ℕ => ((1 + 2 * x n) / Real.sqrt (n : ℝ)) / (h n * x n)) atTop (𝓝 0) := by
    have hTerm := (hx.const_div_atTop (1 : ℝ)).add_const 2
    have ht := hTerm.div_atTop hA
    refine ht.congr' ?_
    filter_upwards [hPos, hx.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hxₙ hn₀
    have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn.2
    have hAEq : h n = A n / Real.sqrt (n : ℝ) := antipodalShiftScale_eq hn₀ q
    have hA₀ : 0 < A n := Real.rpow_pos_of_pos hn.2 _
    rw [hAEq]
    field_simp [hS.ne', hA₀.ne', hxₙ.ne']
    exact Or.inl (mul_comm _ _)
  have hCube : Tendsto (fun n : ℕ => x n ^ 3 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have ht := (antipodal_log_power_over_n_power (show (0 : ℝ) < 1 / 2 by norm_num) (3 / 2)).const_mul 8
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [hxBound] with n hn
      exact div_nonneg (pow_nonneg (zero_le_one.trans hn.2.1) _) (Real.sqrt_nonneg _)
    · filter_upwards [hxBound] with n hn
      have hPow : x n ^ 3 ≤ (2 * Real.sqrt (L n)) ^ 3 := pow_le_pow_left₀ (zero_le_one.trans hn.2.1) hn.2.2 _
      have hL : (Real.sqrt (L n)) ^ 3 = (L n) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (show 0 ≤ L n from hn.1.le)]
        norm_num
      change x n ^ 3 / Real.sqrt (n : ℝ) ≤ 8 * ((L n) ^ (3 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
      rw [← Real.sqrt_eq_rpow, ← mul_div_assoc, ← hL, ← show (2 : ℝ) ^ 3 = 8 by norm_num, ← mul_pow]
      exact div_le_div_of_nonneg_right hPow (Real.sqrt_nonneg _)
  have hFourth : Tendsto (fun n : ℕ => ((2 * x n) ^ 4 / (n : ℝ)) / (h n * x n)) atTop (𝓝 0) := by
    have ht := (hCube.div_atTop hA).const_mul 16
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hPos, hx.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hxₙ hn₀
    have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn.2
    have hAEq : h n = A n / Real.sqrt (n : ℝ) := antipodalShiftScale_eq hn₀ q
    have hA₀ : 0 < A n := Real.rpow_pos_of_pos hn.2 _
    have hN : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn.2.le).symm
    change 16 * (x n ^ 3 / Real.sqrt (n : ℝ) / A n) = ((2 * x n) ^ 4 / (n : ℝ)) / (h n * x n)
    rw [hAEq]
    nth_rewrite 2 [hN]
    field_simp [hS.ne', hA₀.ne', hxₙ.ne']
    nth_rewrite 1 [hN]
    ring
  have hRemainder : Tendsto (fun n => rademacherRelativeTailError n (2 * x n) / (h n * x n)) atTop (𝓝 0) := by
    have ht := (hLin.add hFourth).const_mul moderateTailRemainderConstant
    rw [add_zero, mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    unfold rademacherRelativeTailError
    ring
  have hSmall : Tendsto (fun n : ℕ => moderateTailSmallConstant * ((1 / Real.sqrt (n : ℝ)) * (1 + 2 * x n))) atTop (𝓝 0) := by
    have ht := (hLin.mul hScale).const_mul moderateTailSmallConstant
    rw [mul_zero, mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hPos, hx.eventually_gt_atTop 0] with n hn hxₙ
    rw [div_mul_cancel₀ _ (mul_ne_zero hn.1.ne' hxₙ.ne')]
    ring
  exact ⟨hScale, hRad, hRemainder, hSmall⟩

end

end ModerateDeviations
