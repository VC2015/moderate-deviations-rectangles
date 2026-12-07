import ModerateDeviations.TransitionMaximum
import ModerateDeviations.RangeRates
import ModerateDeviations.MaximumCorollary
import ModerateDeviations.OrliczSelfNormalized
import ModerateDeviations.EnvelopeOneSidedMaximum
import ModerateDeviations.HeterogeneousRelativeRate

/-! The fixed-regime error rates in both panels of Table 1. -/

namespace ModerateDeviations

open Asymptotics Filter RectangleCLT
open scoped Topology

noncomputable section

private theorem transitionTable_dimensionLog_eq {n : ℕ} (hn : 0 < n) :
    dimensionLog n = 1 + Real.log (n : ℝ) := by
  unfold dimensionLog
  rw [Real.log_mul (Real.exp_pos _).ne' (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne', Real.log_exp]

private theorem transitionTable_dimensionLog_le_sample {n : ℕ} (hn : 0 < n) :
    dimensionLog n ≤ (n : ℝ) := by
  rw [transitionTable_dimensionLog_eq hn]
  linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]

private theorem transitionTable_dimensionLog_tendsto_atTop :
    Tendsto dimensionLog atTop atTop := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hNat
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLog.eventually_ge_atTop b] with n hn hb
  rw [transitionTable_dimensionLog_eq hn]
  linarith only [hb]

/-- A polynomial dimension regime gives the two logarithmic comparisons
used by the error column in both panels of Table 1. -/
theorem transitionTable_polynomialDimension_logBounds {d : ℕ → ℕ} {κ c C : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hDim : ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ^ κ ≤ (d n : ℝ) ∧
      (d n : ℝ) ≤ C * (n : ℝ) ^ κ) :
    ∀ᶠ n in atTop, (κ / 2) * dimensionLog n ≤ dimensionLog (d n) ∧
      dimensionLog (d n) ≤ (1 + |Real.log C| + κ) * dimensionLog n := by
  let L := dimensionLog
  have hLarge : ∀ᶠ n in atTop, 2 * (κ + |Real.log c|) / κ ≤ L n :=
    transitionTable_dimensionLog_tendsto_atTop.eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (0 : ℕ), hDim, hLarge] with n hn hdn hLn
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPower : 0 < (n : ℝ) ^ κ := Real.rpow_pos_of_pos hN _
  have hdR : (0 : ℝ) < d n := (mul_pos hc hPower).trans_le hdn.1
  have hd : 0 < d n := Nat.cast_pos.mp hdR
  have hℓ : 1 ≤ L n := log_exp_mul_nat_ge_one hn
  have hLogN : Real.log (n : ℝ) = L n - 1 := by
    rw [show L n = 1 + Real.log (n : ℝ) from transitionTable_dimensionLog_eq hn]; ring
  have hLo := Real.log_le_log (mul_pos hc hPower) hdn.1
  have hHi := Real.log_le_log hdR hdn.2
  rw [Real.log_mul hc.ne' hPower.ne', Real.log_rpow hN, hLogN] at hLo
  rw [Real.log_mul hC.ne' hPower.ne', Real.log_rpow hN, hLogN] at hHi
  change κ / 2 * L n ≤ dimensionLog (d n) ∧ dimensionLog (d n) ≤ (1 + |Real.log C| + κ) * L n
  rw [transitionTable_dimensionLog_eq hd]
  constructor
  · have hAbs : -|Real.log c| ≤ Real.log c := neg_abs_le _
    have hz := (div_le_iff₀ hκ).1 hLn
    nlinarith only [hLo, hAbs, hz]
  · have hAbs : Real.log C ≤ |Real.log C| := le_abs_self _
    have hz := mul_le_mul_of_nonneg_left hℓ (abs_nonneg (Real.log C))
    nlinarith only [hHi, hℓ, hAbs, hz, hκ]

/-- The power of `log(en)` divided by the stated power of sample size. -/
def transitionTableRate (n : ℕ) (logPower samplePower : ℝ) : ℝ :=
  dimensionLog n ^ logPower / (n : ℝ) ^ samplePower

private theorem transitionTable_logPower_substitution {n : ℕ} (hn : 0 < n)
    {K H p b r : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hBound : H ≤ K * dimensionLog n) :
    H ^ p * dimensionLog n ^ b / (n : ℝ) ^ r ≤ K ^ p * transitionTableRate n (p + b) r := by
  have hℓ : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  calc
    _ ≤ (K * dimensionLog n) ^ p * dimensionLog n ^ b / (n : ℝ) ^ r :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hH hBound hp) (Real.rpow_nonneg hℓ.le _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
      unfold transitionTableRate
      rw [Real.mul_rpow hK hℓ.le, mul_assoc, ← Real.rpow_add hℓ, mul_div_assoc]

private theorem transitionTable_inverseSquare_le {n : ℕ} (hn : 0 < n)
    {p r : ℝ} (hp : 0 ≤ p) (hr : r ≤ 2) :
    1 / (n : ℝ) ^ 2 ≤ transitionTableRate n p r := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  have hPow : (n : ℝ) ^ r ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hN hr
  unfold transitionTableRate
  calc
    _ ≤ 1 / (n : ℝ) ^ r :=
      div_le_div_of_nonneg_left zero_le_one
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _) hPow
    _ ≤ _ := div_le_div_of_nonneg_right (Real.one_le_rpow hℓ hp) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem transitionTable_mul_sqrt_eq_rpow {H : ℝ} (hH : 0 < H) :
    H * Real.sqrt H = H ^ (3 / 2 : ℝ) := by
  calc
    _ = H ^ (1 : ℝ) * H ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by rw [← Real.rpow_add hH]; norm_num

/-- The bounded rectangle rows use the capped Gaussian width. The
unrestricted row keeps its original factor of square root log sample size. -/
theorem transitionTable_bounded_rectangle_rates {n d : ℕ} {B g α K : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d))
    (hH : 0 < rectangleLogScale n d α) (hBound : rectangleLogScale n d α ≤ K * dimensionLog n) :
    boundedRelativeRate n d B g α ≤
        (4 * B * K ^ (3 / 2 : ℝ)) * transitionTableRate n (3 / 2) (1 / 2) ∧
      boundedRelativeRate n d B g α * Real.sqrt (dimensionLog n) ≤
        (4 * B * K ^ (3 / 2 : ℝ)) * transitionTableRate n 2 (1 / 2) := by
  let H := rectangleLogScale n d α
  have hℓ : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  have hWidth := boundedRelativeRate_le_width_cap hn hd hα hα₁ hB hg
  have hW : boundedRelativeRate n d B g α ≤
      (4 * B) * (H ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by
    refine hWidth.trans_eq ?_
    change 4 * B * H * Real.sqrt H / Real.sqrt (n : ℝ) = _
    rw [mul_assoc, transitionTable_mul_sqrt_eq_rpow hH, mul_div_assoc]
  constructor
  · calc
      _ ≤ _ := hW
      _ ≤ (4 * B) * (K ^ (3 / 2 : ℝ) * transitionTableRate n (3 / 2) (1 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Real.sqrt_eq_rpow, add_zero, Real.rpow_zero, mul_one] using
          transitionTable_logPower_substitution hn hK hH.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (b := 0) (r := 1 / 2) hBound
      _ = _ := by ring
  · calc
      _ ≤ ((4 * B) * (H ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ))) * Real.sqrt (dimensionLog n) :=
        mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg _)
      _ = (4 * B) * (H ^ (3 / 2 : ℝ) * dimensionLog n ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        ring
      _ ≤ (4 * B) * (K ^ (3 / 2 : ℝ) * transitionTableRate n 2 (1 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        convert transitionTable_logPower_substitution hn hK hH.le
          (by norm_num : (0 : ℝ) ≤ 3 / 2) (b := 1 / 2) (r := 1 / 2) hBound using 1
        norm_num
      _ = _ := by ring

/-- In the bounded maximum row the same half-power sample denominator
appears with the maximum log scale `J`. -/
theorem transitionTable_bounded_maximum_rate {n : ℕ} {K b : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hBound : maximaLogScale n b ≤ K * dimensionLog n) :
    maximaRate n b ≤ K ^ (3 / 2 : ℝ) * transitionTableRate n (3 / 2) (1 / 2) := by
  have hJ : 0 < maximaLogScale n b := zero_lt_one.trans_le
    ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b)))
  unfold maximaRate
  rw [transitionTable_mul_sqrt_eq_rpow hJ]
  simpa only [Real.sqrt_eq_rpow, add_zero, Real.rpow_zero, mul_one] using
    transitionTable_logPower_substitution hn hK hJ.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (b := 0) (r := 1 / 2) hBound


private theorem transitionTable_orlicz_rate_aux {n : ℕ} {K H γ b extra : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hH : 0 < H) (hγ : 1 ≤ γ) (hb : 1 / γ ≤ b)
    (hBound : H ≤ K * dimensionLog n)
    (hOrd : orliczOrdinaryRate n γ H extra =
      H ^ (3 / 2 : ℝ) * dimensionLog n ^ b / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹) :
    orliczSelfNormalizedRate n γ H extra ≤
      (K ^ (3 / 2 : ℝ) + 1 + K ^ (1 + 2 / γ)) * transitionTableRate n (3 / 2 + b) (1 / 2) := by
  let p := 3 / 2 + b
  let s := 1 + 2 / γ
  let L := dimensionLog n
  let N := (n : ℝ)
  let R := transitionTableRate n p (1 / 2)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hℓ₁ : 1 ≤ L := log_exp_mul_nat_ge_one hn
  have hℓ : 0 < L := zero_lt_one.trans_le hℓ₁
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hγInv₀ : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ₀.le
  have hγInv₁ : 1 / γ ≤ 1 := (div_le_one hγ₀).2 hγ
  have hp : 0 ≤ p := by unfold p; linarith only [hb, hγInv₀]
  have hs : 0 ≤ s := by unfold s; positivity
  have hsp : s ≤ p + 1 / 2 := by
    unfold s p
    rw [show 2 / γ = 2 * (1 / γ) by ring]
    linarith only [hb, hγInv₁]
  have hBase : H ^ (3 / 2 : ℝ) * L ^ b / Real.sqrt N ≤ K ^ (3 / 2 : ℝ) * R := by
    rw [Real.sqrt_eq_rpow]
    exact transitionTable_logPower_substitution hn hK hH.le (by norm_num) hBound
  have hRem : (N ^ 2)⁻¹ ≤ R := by
    rw [← one_div]
    exact transitionTable_inverseSquare_le hn hp (by norm_num)
  have hHpow : H ^ s / N ≤ K ^ s * (L ^ s / N) := by
    have h := transitionTable_logPower_substitution hn hK hH.le hs (b := 0) (r := 1) hBound
    simpa only [add_zero, Real.rpow_zero, Real.rpow_one, mul_one, transitionTableRate, L, N] using h
  have hNhalf : N ^ (1 / 2 : ℝ) / N = (N ^ (1 / 2 : ℝ))⁻¹ := by
    calc
      _ = N ^ (1 / 2 : ℝ) / N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hN _ _).symm
      _ = _ := by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hN.le]
  have hLpow : L ^ s / N ≤ R := by
    calc
      _ ≤ L ^ (p + 1 / 2) / N := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hℓ₁ hsp) hN.le
      _ = L ^ p * L ^ (1 / 2 : ℝ) / N := by rw [Real.rpow_add hℓ]
      _ ≤ L ^ p * N ^ (1 / 2 : ℝ) / N := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hℓ.le (transitionTable_dimensionLog_le_sample hn)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)) (Real.rpow_nonneg hℓ.le _)) hN.le
      _ = _ := by rw [mul_div_assoc, hNhalf]; rfl
  have hSecond : H ^ s / N ≤ K ^ s * R :=
    hHpow.trans (mul_le_mul_of_nonneg_left hLpow (Real.rpow_nonneg hK _))
  unfold orliczSelfNormalizedRate
  rw [hOrd]
  change H ^ (3 / 2 : ℝ) * L ^ b / Real.sqrt N + (N ^ 2)⁻¹ + H ^ s / N ≤ _
  calc
    _ ≤ K ^ (3 / 2 : ℝ) * R + R + K ^ s * R := add_le_add (add_le_add hBase hRem) hSecond
    _ = _ := by change _ = (K ^ (3 / 2 : ℝ) + 1 + K ^ s) * R; ring

/-- The sub-Weibull rows have the printed logarithmic power, including
the extra denominator term for self-normalization. Set the input scale
to `H` for rectangles or the controlled cutoff scale for either maximum. -/
theorem transitionTable_orlicz_rates {n : ℕ} {K H γ : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hH : 0 < H) (hγ : 1 ≤ γ)
    (hBound : H ≤ K * dimensionLog n) :
    orliczSelfNormalizedRate n γ H 1 ≤
        (K ^ (3 / 2 : ℝ) + 1 + K ^ (1 + 2 / γ)) * transitionTableRate n (3 / 2 + 1 / γ) (1 / 2) ∧
      orliczSelfNormalizedRate n γ H (Real.sqrt (dimensionLog n)) ≤
        (K ^ (3 / 2 : ℝ) + 1 + K ^ (1 + 2 / γ)) * transitionTableRate n (2 + 1 / γ) (1 / 2) := by
  constructor
  · exact transitionTable_orlicz_rate_aux hn hK hH hγ le_rfl hBound
      (orliczOrdinaryRate_one_eq_rpow n hH)
  · have h := transitionTable_orlicz_rate_aux hn hK hH hγ
      (by linarith : 1 / γ ≤ 1 / 2 + 1 / γ) hBound (orliczOrdinaryRate_eq_rpow hn hH)
    simpa only [← add_assoc, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num] using h

private theorem transitionTable_finiteEnvelopeRate_three {n : ℕ} {H : ℝ}
    (hn : 0 < n) (hH : 0 ≤ H) :
    finiteEnvelopeRate n H 3 =
      H ^ (7 / 6 : ℝ) * dimensionLog n ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ) := by
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold finiteEnvelopeRate
  rw [show (3 : ℝ) * 3 - 2 = 7 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num,
    show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one, show 2 * (3 : ℝ) = 6 by norm_num,
    Real.div_rpow (mul_nonneg (Real.rpow_nonneg hH _) (Real.rpow_nonneg hℓ _)) hN,
    Real.mul_rpow (Real.rpow_nonneg hH _) (Real.rpow_nonneg hℓ _),
    ← Real.rpow_mul hH, ← Real.rpow_mul hℓ]
  norm_num

private theorem transitionTable_finiteEnvelopeGapRate_three {n : ℕ} {H : ℝ} (hH : 0 ≤ H) :
    finiteEnvelopeGapRate n H 3 = H ^ (7 / 6 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ) := by
  unfold finiteEnvelopeGapRate
  rw [show (3 : ℝ) * 3 - 2 = 7 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one,
    show 2 * (3 : ℝ) = 6 by norm_num, Real.div_rpow (Real.rpow_nonneg hH _) (Nat.cast_nonneg n),
    ← Real.rpow_mul hH]
  norm_num

/-- At a logarithmic input scale, the third-moment envelope rows carry
logarithmic powers three halves and seven sixths, respectively. -/
theorem transitionTable_uniformEnvelope_rates {n : ℕ} {K H : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hH : 0 ≤ H) (hBound : H ≤ K * dimensionLog n) :
    finiteEnvelopeRate n H 3 + 1 / (n : ℝ) ^ 2 ≤
        (K ^ (7 / 6 : ℝ) + 1) * transitionTableRate n (3 / 2) (1 / 6) ∧
      finiteEnvelopeGapRate n H 3 + 1 / (n : ℝ) ^ 2 ≤
        (K ^ (7 / 6 : ℝ) + 1) * transitionTableRate n (7 / 6) (1 / 6) := by
  have hNoGap : finiteEnvelopeRate n H 3 ≤ K ^ (7 / 6 : ℝ) * transitionTableRate n (3 / 2) (1 / 6) := by
    rw [transitionTable_finiteEnvelopeRate_three hn hH]
    convert transitionTable_logPower_substitution hn hK hH (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (b := 1 / 3) (r := 1 / 6) hBound using 1
    norm_num
  have hGap : finiteEnvelopeGapRate n H 3 ≤ K ^ (7 / 6 : ℝ) * transitionTableRate n (7 / 6) (1 / 6) := by
    rw [transitionTable_finiteEnvelopeGapRate_three hH]
    simpa only [add_zero, Real.rpow_zero, mul_one] using transitionTable_logPower_substitution hn hK hH
      (by norm_num : (0 : ℝ) ≤ 7 / 6) (b := 0) (r := 1 / 6) hBound
  constructor
  · have hRem := transitionTable_inverseSquare_le hn (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (1 / 6 : ℝ) ≤ 2)
    exact (add_le_add hNoGap hRem).trans_eq (by ring)
  · have hRem := transitionTable_inverseSquare_le hn (by norm_num : (0 : ℝ) ≤ 7 / 6)
      (by norm_num : (1 / 6 : ℝ) ≤ 2)
    exact (add_le_add hGap hRem).trans_eq (by ring)


private theorem transitionTable_logRate_tendsto_zero {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    Tendsto (fun n : ℕ => transitionTableRate n p r) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hN
  have hRatio : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ p / (n : ℝ) ^ r) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop p hr).comp_tendsto hN).tendsto_div_nhds_zero
  apply squeeze_zero' (g := fun n : ℕ => (2 : ℝ) ^ p * (Real.log (n : ℝ) ^ p / (n : ℝ) ^ r))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans (log_exp_mul_nat_ge_one hn)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hLog.eventually_ge_atTop 1] with n hn hl
    have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
    have hBound : dimensionLog n ≤ 2 * Real.log (n : ℝ) := by
      rw [transitionTable_dimensionLog_eq hn]
      linarith only [hl]
    unfold transitionTableRate
    rw [← mul_div_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hl)]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hℓ hBound hp)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · simpa only [mul_zero] using hRatio.const_mul ((2 : ℝ) ^ p)

/-- The logarithmic marginal-moment modulus in both panels is
`O(log(en)^(-1/2))` at a fixed logarithmic input scale and third moments. -/
theorem transitionTable_marginalMoment_rate {H : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ᶠ n in atTop, 0 < H n ∧ H n ≤ K * dimensionLog n) :
    ∀ᶠ n in atTop, heterogeneousRelativeModulus (heterogeneousMomentRate n 3 (H n)) ≤
      Real.sqrt 8 * transitionTableRate n (- (1 / 2)) 0 := by
  let r n := heterogeneousMomentRate n 3 (H n)
  let C := K ^ (3 / 2 : ℝ)
  have hT : Tendsto (fun n => C * transitionTableRate n (3 / 2) (1 / 4)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (transitionTable_logRate_tendsto_zero
      (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hN
  filter_upwards [eventually_gt_atTop (0 : ℕ), hBound, hLog.eventually_ge_atTop 1,
    hT.eventually_le_const zero_lt_one] with n hn hH hLn hSmall
  have hN' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  have hr : 0 < r n := heterogeneousMomentRate_pos hn hH.1
  have hBase : r n ≤ C * transitionTableRate n (3 / 2) (1 / 2) := by
    unfold r heterogeneousMomentRate
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, Real.rpow_neg hN'.le, mul_comm, div_eq_mul_inv]
    simpa only [add_zero, Real.rpow_zero, mul_one, div_eq_mul_inv] using
      transitionTable_logPower_substitution hn hK hH.1.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (b := 0) (r := 1 / 2) hH.2
  have hQuarter : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN' _
  have hSmallr : r n ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine hBase.trans ?_
    calc
      _ = (C * transitionTableRate n (3 / 2) (1 / 4)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        unfold transitionTableRate
        simp only [← mul_div_assoc, div_div, ← Real.rpow_add hN']
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_right hSmall hQuarter.le
  have hInv : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / r n := (le_div_iff₀ hr).2
    (by simpa only [mul_comm] using (le_div_iff₀ hQuarter).1 hSmallr)
  have hLBound : dimensionLog n / 8 ≤ Real.log (Real.exp 1 + 1 / r n) := by
    have hT := Real.log_le_log hQuarter (hInv.trans (le_add_of_nonneg_left (Real.exp_nonneg 1)))
    rw [Real.log_rpow hN'] at hT
    rw [transitionTable_dimensionLog_eq hn]
    linarith only [hLn, hT]
  have hRoot : 0 < Real.sqrt (dimensionLog n / 8) := Real.sqrt_pos.mpr (by positivity)
  have hRootLe := Real.sqrt_le_sqrt hLBound
  change heterogeneousRelativeModulus (r n) ≤ _
  rw [heterogeneousRelativeModulus, if_pos hr]
  calc
    _ ≤ (Real.sqrt (dimensionLog n / 8))⁻¹ :=
      (inv_le_inv₀ (hRoot.trans_le hRootLe) hRoot).2 hRootLe
    _ = _ := by
      rw [Real.sqrt_div hL.le, inv_div, transitionTableRate, Real.rpow_zero, div_one,
        Real.rpow_neg hL.le, Real.sqrt_eq_rpow (dimensionLog n), div_eq_mul_inv]

/-- At third moments, the averaged envelope rate gives the stated
`log(en)^(3/2) / sqrt(n)` error for both maxima and nearby rectangles. -/
theorem transitionTable_averagedEnvelope_rates {n d : ℕ} {a κ M x Z : ℝ}
    (hn : 0 < n) (hd : 0 < d) (ha : 0 < a) (hκ : 0 < κ) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hx : 1 ≤ x) (hdim : a * dimensionLog d ≤ x ^ 2) (hsample : κ * dimensionLog n ≤ dimensionLog d)
    (hz : (1 + x) ^ 2 ≤ Z * dimensionLog n) :
    transitionMaximumRate n 3 M x ≤
        (M ^ (3 : ℝ) * Z ^ (3 / 2 : ℝ)) * transitionTableRate n (3 / 2) (1 / 2) ∧
      transitionRectangleRate n d 3 M x ≤
        (transitionScaleFactor a κ ^ (3 : ℝ) * M ^ (3 : ℝ) * Z ^ (3 / 2 : ℝ)) *
          transitionTableRate n (3 / 2) (1 / 2) := by
  let L := dimensionLog n
  let z := 1 + x
  have hz₀ : 0 ≤ z := by unfold z; linarith
  have hℓ : 0 ≤ L := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hPower : z ^ (3 : ℝ) = (z ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz₀]
    norm_num
  have hZpow : z ^ (3 : ℝ) ≤ Z ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
    rw [hPower, ← Real.mul_rpow hZ hℓ]
    exact Real.rpow_le_rpow (sq_nonneg _) hz (by norm_num)
  have hRate : transitionMaximumRate n 3 M x ≤
      (M ^ (3 : ℝ) * Z ^ (3 / 2 : ℝ)) * transitionTableRate n (3 / 2) (1 / 2) := by
    unfold transitionMaximumRate transitionTableRate
    change M ^ (3 : ℝ) * (n : ℝ) ^ (1 - (3 : ℝ) / 2) * z ^ (3 : ℝ) ≤ _
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, Real.rpow_neg hN]
    calc
      _ ≤ M ^ (3 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
          (Z ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hZpow (by positivity)
      _ = _ := by change _ = (M ^ (3 : ℝ) * Z ^ (3 / 2 : ℝ)) * (L ^ (3 / 2 : ℝ) / _); ring
  refine ⟨hRate, (transitionRectangleRate_comparable hn hd ha hκ
    (by norm_num : (0 : ℝ) < 3) hM hx hdim hsample).2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hRate
    (Real.rpow_nonneg (transitionScaleFactor_pos ha hκ).le _)).trans_eq (by ring)


/-- In the polynomial-dimension transition window, the cutoff scale, the
maximum log scale, and the rectangle log scale at its own exit are all
bounded by constants times `log(en)`. -/
theorem transitionTable_nearby_logScales {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
    {a A κ D c x : ℝ} (ha : 0 < a) (hA : 0 < A) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hx : 1 ≤ x)
    (hdim : a * dimensionLog d ≤ x ^ 2) (hTop : x ^ 2 ≤ A * dimensionLog d)
    (hsample : κ * dimensionLog n ≤ dimensionLog d) (hD : dimensionLog d ≤ D * dimensionLog n)
    {I : Finset (TransitionFace d)} (hI : I.Nonempty) {b : TransitionFace d → ℝ}
    (hb : TransitionNearbyThresholds c x I b) :
    let p := gaussianExitProbability (gaussianLaw F) (transitionRectangle I b)
    let C := |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
    (1 + x) ^ 2 ≤ (4 * A * D) * dimensionLog n ∧
      maximaLogScale n x ≤ (1 + A * D) * dimensionLog n ∧
      0 < rectangleLogScale n d p ∧
      rectangleLogScale n d p ≤
        ((transitionScaleFactor a κ + C + 4) * (4 * A * D)) * dimensionLog n := by
  let p := gaussianExitProbability (gaussianLaw F) (transitionRectangle I b)
  let C := |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
  let K := transitionScaleFactor a κ + C + 4
  have hK : 0 ≤ K := by
    unfold K
    exact add_nonneg (add_nonneg (transitionScaleFactor_pos ha hκ).le (abs_nonneg _)) (by norm_num)
  have hX : x ^ 2 ≤ (A * D) * dimensionLog n :=
    hTop.trans ((mul_le_mul_of_nonneg_left hD hA.le).trans_eq (by ring))
  have hZ : (1 + x) ^ 2 ≤ (4 * A * D) * dimensionLog n := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x) (show 1 + x ≤ 2 * x by linarith) 2
    nlinarith only [h, hX]
  have hJ : maximaLogScale n x ≤ (1 + A * D) * dimensionLog n := by
    unfold maximaLogScale
    nlinarith only [hX]
  obtain ⟨_, hL, hU⟩ := transitionRectangle_gaussianExit_logScale_comparable hn hd F hF
    ha hA hκ hc hc₁ hx hdim hTop hsample hI hb
  have hPos : 0 < rectangleLogScale n d p := (by positivity : 0 < (1 + x) ^ 2 / (4 * A)).trans_le hL
  exact ⟨hZ, hJ, hPos, hU.trans ((mul_le_mul_of_nonneg_left hZ hK).trans_eq (by ring))⟩

/-- The new rectangle row's sufficient range, with the optional growing
envelope absorbed into the scale condition. For fixed `M` this is the
printed `H = o(n^((q - 2) / q))`. -/
theorem transitionTable_averagedEnvelope_rectangle_range
    {d : ℕ → ℕ} {M x H : ℕ → ℝ} {a κ q Z : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hq : 2 < q)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 ≤ M n ∧ 1 ≤ x n ∧
      a * dimensionLog (d n) ≤ x n ^ 2 ∧ κ * dimensionLog n ≤ dimensionLog (d n) ∧
      (1 + x n) ^ 2 ≤ Z * H n)
    (hScale : (fun n => M n ^ 2 * H n) =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / q)) :
    Tendsto (fun n => transitionRectangleRate n (d n) q (M n) (x n)) atTop (𝓝 0) := by
  let T (n : ℕ) := transitionNormalizedThreshold n q (M n) (x n)
  let S (n : ℕ) := M n ^ 2 * H n / (n : ℝ) ^ ((q - 2) / q)
  let K := transitionScaleFactor a κ ^ q
  have hq₀ : 0 < q := by linarith
  have he : (1 / 2 - 1 / q : ℝ) * 2 = (q - 2) / q := by
    field_simp [hq₀.ne']
    ring
  have hS : Tendsto S atTop (𝓝 0) := hScale.tendsto_div_nhds_zero
  have hSq : Tendsto (fun n => T n ^ 2) atTop (𝓝 0) := by
    have hZS : Tendsto (fun n => Z * S n) atTop (𝓝 0) := by simpa using hS.const_mul Z
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ hZS
    filter_upwards [hInputs] with n hn
    unfold T transitionNormalizedThreshold S
    rw [div_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    push_cast
    rw [he, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      have h := mul_le_mul_of_nonneg_left hn.2.2.2.2.2 (sq_nonneg (M n))
      nlinarith only [h]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hT : Tendsto T atTop (𝓝 0) := by
    have hSqrt : Tendsto (fun n => Real.sqrt (T n ^ 2)) atTop (𝓝 0) := by simpa using hSq.sqrt
    refine hSqrt.congr' ?_
    filter_upwards [hInputs] with n hn
    rw [Real.sqrt_sq (transitionNormalizedThreshold_nonneg n q hn.2.1 (zero_le_one.trans hn.2.2.1))]
  have hQ : Tendsto (fun n => T n ^ q) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hq₀.ne'] using hT.rpow_const (Or.inr hq₀.le)
  have hUpper : Tendsto (fun n => K * T n ^ q) atTop (𝓝 0) := by simpa using hQ.const_mul K
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [hInputs, eventually_gt_atTop (0 : ℕ)] with n hn hN
    obtain ⟨hd, hM, hx, hdim, hsample, _⟩ := hn
    have hH : 0 ≤ transitionLogScale n (d n) (x n) :=
      (by positivity : 0 ≤ (1 + x n) ^ 2 / 4).trans
        (transitionLogScale_comparable hN hd ha hκ hx hdim hsample).1
    unfold transitionRectangleRate
    have hx₀ : 0 ≤ x n := zero_le_one.trans hx
    positivity
  · filter_upwards [hInputs, eventually_gt_atTop (0 : ℕ)] with n hn hN
    obtain ⟨hd, hM, hx, hdim, hsample, _⟩ := hn
    rw [transitionNormalizedThreshold_rpow hN hq₀ hM (zero_le_one.trans hx)]
    exact (transitionRectangleRate_comparable hN hd ha hκ hq₀ hM hx hdim hsample).2

/-- A constant envelope gives the unweighted maximum cutoff in panel B.
The uniform probability bound then follows from the transition corollary. -/
theorem transitionTable_averagedEnvelope_maximum_cutoff {b : ℕ → ℝ} {q M : ℝ}
    (hq : 2 < q) (hM : 0 < M)
    (hb : b =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    b =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / (2 * q)) / M := by
  have hq₀ : 0 < q := by linarith
  have he : (q - 2) / (2 * q) = (1 / 2 - 1 / q : ℝ) := by field_simp [hq₀.ne']
  apply (transitionCutoff_littleO_iff_product hq (M := fun _ => M) (Eventually.of_forall fun _ => hM)).2
  rw [← he]
  exact hb.const_mul_left M

/-- The growing third-envelope example in the transition paragraph uses
the exact logarithmic normalization stated there. -/
theorem transitionTable_growingThirdMoment_rate_tendsto_zero {M : ℕ → ℝ}
    (hM : M =o[atTop] fun n : ℕ => (n : ℝ) ^ (1 / 6 : ℝ) / Real.sqrt (dimensionLog n)) :
    Tendsto (fun n => M n ^ 3 * transitionTableRate n (3 / 2) (1 / 2)) atTop (𝓝 0) := by
  have hT := (hM.tendsto_div_nhds_zero).pow 3
  simp only [zero_pow (by decide : (3 : ℕ) ≠ 0)] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  unfold transitionTableRate
  rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hN, ← Real.rpow_mul_natCast hL]
  push_cast
  norm_num
  rw [mul_div_assoc]

end

end ModerateDeviations
