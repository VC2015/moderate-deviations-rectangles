import ModerateDeviations.OrliczBootstrapVariants
import ModerateDeviations.UnboundedRangeRates

/-! Logarithmic rate calculations for the sub-Weibull bootstrap. -/

namespace ModerateDeviations

open Asymptotics Filter RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

theorem orliczBootstrap_clippedBridge_product (n : ℕ) (hn : 1 ≤ n)
    (K γ H : ℝ) (hH : 0 < H) :
    orliczClipThreshold K γ (16 * dimensionLog n) *
      (H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) =
      K * 16 ^ (1 / γ) *
        (H ^ (3 / 2 : ℝ) * (dimensionLog n) ^ (1 / 2 + 1 / γ) / Real.sqrt (n : ℝ)) := by
  have hℓ : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  have hHPow : H ^ (3 / 2 : ℝ) = H * Real.sqrt H := by
    calc
      _ = H ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hH, Real.rpow_one, Real.sqrt_eq_rpow]
  have hℓPow : (dimensionLog n) ^ (1 / 2 + 1 / γ) =
      Real.sqrt (dimensionLog n) * (dimensionLog n) ^ (1 / γ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hℓ]
  rw [orliczClipThreshold, Real.mul_rpow (by norm_num) hℓ.le, hHPow, hℓPow]
  ring

/-- The bridge rate tends to zero under the printed logarithmic growth condition. -/
theorem orliczBootstrap_clippedBridge_product_tendsto_zero {H : ℕ → ℝ} {γ K : ℝ}
    (hγ : 1 ≤ γ) (hH : ∀ᶠ n in atTop, 1 ≤ H n)
    (hScale : H =o[atTop] fun n => (n : ℝ) ^ (1 / 3 : ℝ) /
      (dimensionLog n) ^ ((2 + γ) / (3 * γ))) :
    Tendsto (fun n => orliczClipThreshold K γ (16 * dimensionLog n) *
      (H n * Real.sqrt (H n) * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  let b : ℝ := 1 / 2 + 1 / γ
  have hb : 0 ≤ b := add_nonneg (by norm_num) (one_div_nonneg.mpr (zero_le_one.trans hγ))
  have hExp : (2 + γ) / (3 * γ) = 2 * b / 3 := by
    unfold b
    field_simp [(zero_lt_one.trans_le hγ).ne']
    ring
  have hEll : ∀ᶠ n in atTop, 1 ≤ dimensionLog n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact log_exp_mul_nat_ge_one hn
  have hRateAll := weibullRectangleRates_tendsto_zero hγ hb hH hEll
    (hExp ▸ hScale)
  let R := fun n => H n ^ (3 / 2 : ℝ) * (dimensionLog n) ^ b / Real.sqrt (n : ℝ)
  have hRate : Tendsto R atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hRateAll
    · filter_upwards [hH, hEll] with n hHn hElln
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hHn) _)
        (Real.rpow_nonneg (zero_le_one.trans hElln) _)) (Real.sqrt_nonneg _)
    · filter_upwards [hH] with n hHn
      have hAdd : 0 ≤ H n ^ (1 + 2 / γ) / (n : ℝ) :=
        div_nonneg (Real.rpow_nonneg (zero_le_one.trans hHn) _) (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right hAdd |>.trans (le_add_of_nonneg_right (by positivity))
  have hCoeff := hRate.const_mul (K * 16 ^ (1 / γ))
  rw [mul_zero] at hCoeff
  refine hCoeff.congr' ?_
  filter_upwards [hH, eventually_ge_atTop (1 : ℕ)] with n hHn hn
  exact (orliczBootstrap_clippedBridge_product n hn K γ (H n) (zero_lt_one.trans_le hHn)).symm

/-- Halving the minimum target exit leaves the bridge in the same moderate-deviation range. -/
theorem orliczBootstrap_halfConfidence_bridge_tendsto_zero {d : ℕ → ℕ} {α : ℕ → ℝ} {γ K : ℝ}
    (hγ : 1 ≤ γ)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ))) :
    Tendsto (fun n => orliczClipThreshold K γ (16 * dimensionLog n) *
      (rectangleLogScale n (d n) (α n / 2) *
        Real.sqrt (rectangleLogScale n (d n) (α n / 2)) *
        Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
  let H (n : ℕ) := rectangleLogScale n (d n) (α n)
  let H' (n : ℕ) := rectangleLogScale n (d n) (α n / 2)
  have hH (n : ℕ) (hn : 1 ≤ n) (hd : 0 < d n) (hα : 0 < α n) (ha : α n ≤ 1) :
      1 ≤ H n := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hdR : (1 : ℝ) ≤ d n := by exact_mod_cast hd
    have hA : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) * (d n : ℝ) / α n := by
      apply (le_div_iff₀ hα).mpr
      calc
        _ ≤ Real.exp 1 := mul_le_of_le_one_right (Real.exp_nonneg _) ha
        _ ≤ _ := (le_mul_of_one_le_right (Real.exp_nonneg _) hnR).trans
          (le_mul_of_one_le_right (by positivity) hdR)
    exact Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos _) hA
  have hHalf (n : ℕ) (hn : 1 ≤ n) (hd : 0 < d n) (hα : 0 < α n) : H' n = H n + Real.log 2 := by
    unfold H H' rectangleLogScale
    have hF : 0 < Real.exp 1 * (n : ℝ) * (d n : ℝ) / α n := by positivity
    rw [show Real.exp 1 * (n : ℝ) * (d n : ℝ) / (α n / 2) =
      (Real.exp 1 * (n : ℝ) * (d n : ℝ) / α n) * 2 by ring,
      Real.log_mul hF.ne' (by norm_num)]
  have hH' : ∀ᶠ n in atTop, 1 ≤ H' n := by
    filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    obtain ⟨hd, hα, ha⟩ := hn
    rw [hHalf n hn₁ hd hα]
    exact (hH n hn₁ hd hα ha).trans (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))
  have hCompare : H' =O[atTop] H := by
    apply IsBigO.of_bound 2
    filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ), hH'] with n hn hn₁ hHN
    obtain ⟨hd, hα, ha⟩ := hn
    have hHn := hH n hn₁ hd hα ha
    simp only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hHn),
      abs_of_nonneg (zero_le_one.trans hHN)]
    rw [hHalf n hn₁ hd hα]
    have hLog : Real.log (2 : ℝ) ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [hh]
    linarith only [hLog, hHn]
  exact orliczBootstrap_clippedBridge_product_tendsto_zero hγ hH' (hCompare.trans_isLittleO hScale)

/-- The probability bound in the finite bounded-face theorem vanishes
throughout the printed logarithmic range. -/
theorem orliczBootstrap_boundedFace_failure_tendsto_zero {d : ℕ → ℕ} {α : ℕ → ℝ}
    {γ K ε : ℝ} (hγ : 1 ≤ γ)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ))) :
    Tendsto (fun n =>
      let H' := rectangleLogScale n (d n) (α n / 2)
      let τ := orliczClipThreshold K γ (16 * dimensionLog n)
      768 * (16 * intrinsicUniversalConstant * τ *
        (H' * Real.sqrt H' * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) +
        10 / (n : ℝ)) / ε ^ 2 + 20 / (n : ℝ)) atTop (𝓝 0) := by
  have hBridge := orliczBootstrap_halfConfidence_bridge_tendsto_zero (K := K) hγ hInputs hScale
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have h₁ := (hBridge.const_mul (16 * intrinsicUniversalConstant)).add (hn.const_mul 10)
  have h₂ := ((h₁.const_mul 768).div_const (ε ^ 2)).add (hn.const_mul 20)
  simp only [mul_zero, zero_add, zero_div] at h₂
  refine h₂.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

/-- At twice the prescribed logarithmic confidence, the exceptional mass
of the union event in the raw bridge is of order `1/n`. -/
theorem orliczBootstrap_rawException_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    (d : ℝ) * (6 + 4 * (n : ℝ)) * Real.exp (-(2 * rectangleLogScale n d α)) ≤ 10 / (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnP := zero_lt_one.trans_le hnR
  have hdP := zero_lt_one.trans_le hdR
  have hExpOne : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
  have hExp : Real.exp (-rectangleLogScale n d α) ≤ (1 : ℝ) / ((n : ℝ) * (d : ℝ)) := by
    unfold rectangleLogScale
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    refine div_le_div₀ zero_le_one hα₁ (by positivity) ?_
    simpa only [one_mul, mul_assoc] using
      (mul_le_mul_of_nonneg_right hExpOne (mul_nonneg hnP.le hdP.le))
  calc
    _ = (d : ℝ) * (6 + 4 * (n : ℝ)) * (Real.exp (-rectangleLogScale n d α)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 2
      ring
    _ ≤ ((d : ℝ) * (10 * (n : ℝ))) * (1 / ((n : ℝ) * (d : ℝ))) ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hnR]) hdP.le)
        (pow_le_pow_left₀ (Real.exp_nonneg _) hExp 2) (sq_nonneg _) (by positivity)
    _ = (10 / (n : ℝ)) / (d : ℝ) := by
      field_simp [hnP.ne', hdP.ne']
      ring
    _ ≤ _ := div_le_self (by positivity) hdR

end

end ModerateDeviations
