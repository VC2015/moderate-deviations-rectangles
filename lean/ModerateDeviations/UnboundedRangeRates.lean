import ModerateDeviations.EnvelopeTruncation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Rate substitutions for the unbounded rectangle ranges in Table 1. -/

namespace ModerateDeviations

open Asymptotics Filter RectangleCLT
open scoped Topology

noncomputable section

/-- The log-scale implication in both ψγ rows of Table 1A. The exponent
`b` is `1 / γ` under a gap and `1 / 2 + 1 / γ` without a gap. -/
theorem weibullRectangleRates_tendsto_zero {H ell : ℕ → ℝ} {γ b : ℝ}
    (hγ : 1 ≤ γ) (hb : 0 ≤ b)
    (hH : ∀ᶠ n in atTop, 1 ≤ H n) (hEll : ∀ᶠ n in atTop, 1 ≤ ell n)
    (hScale : H =o[atTop] fun n => (n : ℝ) ^ (1 / 3 : ℝ) / ell n ^ (2 * b / 3)) :
    Tendsto (fun n => H n ^ (3 / 2 : ℝ) * ell n ^ b / Real.sqrt (n : ℝ) +
      H n ^ (1 + 2 / γ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  let A (n : ℕ) := H n / ((n : ℝ) ^ (1 / 3 : ℝ) / ell n ^ (2 * b / 3))
  let rate (n : ℕ) := H n ^ (3 / 2 : ℝ) * ell n ^ b / Real.sqrt (n : ℝ)
  have hA : Tendsto A atTop (𝓝 0) := hScale.tendsto_div_nhds_zero
  have hPow : Tendsto (fun n => A n ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
      hA.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))
  have hRate : Tendsto rate atTop (𝓝 0) := by
    refine hPow.congr' ?_
    filter_upwards [hH, hEll] with n hHn hEn
    have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hE : 0 ≤ ell n := zero_le_one.trans hEn
    simp only [A, rate, Real.sqrt_eq_rpow]
    rw [Real.div_rpow (zero_le_one.trans hHn) (by positivity),
      Real.div_rpow (Real.rpow_nonneg hN _) (Real.rpow_nonneg hE _),
      ← Real.rpow_mul hN, ← Real.rpow_mul hE, div_div_eq_mul_div]
    ring_nf
  have hSq : Tendsto (fun n => rate n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hRate.pow 2
  have hExtra : Tendsto (fun n => H n ^ (1 + 2 / γ) / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun n => rate n ^ 2) _ _ hSq
    · filter_upwards [hH] with n hHn
      exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hHn) _) (Nat.cast_nonneg _)
    · filter_upwards [hH, hEll] with n hHn hEn
      have hH₀ := zero_le_one.trans hHn
      have hγPos := zero_lt_one.trans_le hγ
      have hExp : 1 + 2 / γ ≤ (3 : ℝ) := by
        have hTwo : (2 : ℝ) / γ ≤ 2 := (div_le_iff₀ hγPos).2 (by linarith)
        linarith
      have hHpow : H n ^ (1 + 2 / γ) ≤ H n ^ (3 : ℕ) := by
        have ht := Real.rpow_le_rpow_of_exponent_le hHn hExp
        exact ht.trans_eq (by simpa only [Nat.cast_ofNat] using Real.rpow_natCast (H n) 3)
      have hEpow : 1 ≤ ell n ^ b := Real.one_le_rpow hEn hb
      have hHcube : (H n ^ (3 / 2 : ℝ)) ^ 2 = H n ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH₀]
        have hexp : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
      simp only [rate, div_pow, mul_pow, hHcube, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right (hHpow.trans
        (le_mul_of_one_le_right (pow_nonneg hH₀ 3) (one_le_pow₀ hEpow))) (Nat.cast_nonneg _)
  have hRem : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hPowN : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
    simpa only [one_div] using hPowN.inv_tendsto_atTop
  simpa only [zero_add] using (hRate.add hExtra).add hRem

/-- The finite-envelope sufficient range sends the balanced leading term to
zero. This uses the exact `2q`-power identity for the cutoff from Appendix C.1. -/
theorem envelopeRectangleRate_tendsto_zero {H ell : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hH : ∀ᶠ n in atTop, 0 < H n) (hEll : ∀ᶠ n in atTop, 0 < ell n)
    (hScale : (fun n => H n ^ (3 * q - 2) * ell n ^ (q - 1)) =o[atTop]
      fun n => (n : ℝ) ^ (q - 2)) :
    Tendsto (fun n : ℕ => envelopeTruncationCutoff (n : ℝ) (H n) (ell n) q *
      H n * Real.sqrt (H n) * Real.sqrt (ell n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hq₀ : 0 < q := lt_trans (by norm_num) hq
  let A (n : ℕ) := H n ^ (3 * q - 2) * ell n ^ (q - 1) / (n : ℝ) ^ (q - 2)
  have hA : Tendsto A atTop (𝓝 0) := hScale.tendsto_div_nhds_zero
  have hp : 0 < 1 / (2 * q) := one_div_pos.mpr (mul_pos (by norm_num) hq₀)
  have hPow : Tendsto (fun n => A n ^ (1 / (2 * q))) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using hA.rpow_const (Or.inr hp.le)
  refine hPow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hH, hEll] with n hn hHn hEn
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let rate := envelopeTruncationCutoff (n : ℝ) (H n) (ell n) q *
    H n * Real.sqrt (H n) * Real.sqrt (ell n) / Real.sqrt (n : ℝ)
  have hRate : 0 ≤ rate := by
    have hT := envelopeTruncationCutoff_pos hN hHn hEn (q := q)
    dsimp only [rate]
    positivity
  have hBalanced := envelopeTruncation_balance hN hHn hEn hq₀
  have hPower := envelopeTruncation_balance_power hN hHn hEn hq₀
  dsimp only at hBalanced hPower
  rw [hBalanced] at hPower
  have hId : rate ^ (2 * q) = A n := hPower
  change (A n) ^ (1 / (2 * q)) = rate
  rw [← hId, ← Real.rpow_mul hRate, mul_one_div_cancel (mul_pos (by norm_num) hq₀).ne',
    Real.rpow_one]

/-- The marginal moment sufficient range in Table 1A sends the leading term
for the heterogeneous comparison to zero. -/
theorem marginalMomentRectangleRate_tendsto_zero {H : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hH : ∀ᶠ n in atTop, 0 ≤ H n)
    (hScale : H =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / q)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - q / 2) * H n ^ (q / 2)) atTop (𝓝 0) := by
  have hq₀ : 0 < q := lt_trans (by norm_num) hq
  have hp : 0 < q / 2 := half_pos hq₀
  let A (n : ℕ) := H n / (n : ℝ) ^ ((q - 2) / q)
  have hA : Tendsto A atTop (𝓝 0) := hScale.tendsto_div_nhds_zero
  have hPow : Tendsto (fun n => A n ^ (q / 2)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using hA.rpow_const (Or.inr hp.le)
  refine hPow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hH] with n hn hHn
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hExp : (q - 2) / q * (q / 2) = -(1 - q / 2) := by
    field_simp [hq₀.ne']
  simp only [A, Real.div_rpow hHn (Real.rpow_nonneg hN.le _)]
  rw [← Real.rpow_mul hN.le, hExp, Real.rpow_neg hN.le, div_inv_eq_mul, mul_comm]

/-- Logarithmic sample size and the square of the cutoff obey the same power
range, as required for the last two dimension-uniform rows of Table 1B. -/
theorem logPlusSquaredCutoff_isLittleO {b : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (a / 2)) :
    (fun n : ℕ => 1 + Real.log (n : ℝ) + b n ^ 2) =o[atTop] fun n => (n : ℝ) ^ a := by
  let P (n : ℕ) := (n : ℝ) ^ (a / 2)
  let Q (n : ℕ) := (n : ℝ) ^ a
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := (tendsto_rpow_atTop ha).comp hNat
  have hOne : Tendsto (fun n => 1 / Q n) atTop (𝓝 0) := by
    simpa only [one_div] using hQ.inv_tendsto_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Q n) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop ha).comp_tendsto hNat).tendsto_div_nhds_zero
  have hB : Tendsto (fun n => (b n / P n) ^ 2) atTop (𝓝 0) := by
    have hRatio : Tendsto (fun n => b n / P n) atTop (𝓝 0) := hb.tendsto_div_nhds_zero
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hRatio.pow 2
  apply isLittleO_of_tendsto' ?_
  · have hSum : Tendsto (fun n => 1 / Q n + Real.log (n : ℝ) / Q n + (b n / P n) ^ 2)
        atTop (𝓝 0) := by
      simpa only [zero_add] using (hOne.add hLog).add hB
    apply hSum.congr
    intro n
    have hSq : P n ^ 2 = Q n := by
      dsimp only [P, Q]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      push_cast
      ring
    rw [div_pow, hSq, ← add_div, ← add_div]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hz
    exact ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) _).ne' hz).elim

/-- The marginal moment uniform maximum rate vanishes at the cutoff printed
in Table 1B. -/
theorem marginalMomentMaximumRate_tendsto_zero {b : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - q / 2) *
      (1 + Real.log (n : ℝ) + b n ^ 2) ^ (q / 2)) atTop (𝓝 0) := by
  apply marginalMomentRectangleRate_tendsto_zero hq
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · have hIdentity : (q - 2) / q / 2 = (q - 2) / (2 * q) := by ring
    have hPositive : 0 < (q - 2) / q := div_pos (sub_pos.mpr hq) (by linarith)
    exact logPlusSquaredCutoff_isLittleO hPositive (by simpa only [hIdentity] using hb)

/-- The finite-envelope maximum rate at the one-sided cutoff in Table 1B,
with the unrestricted logarithmic loss set to one. -/
theorem envelopeMaximumRate_tendsto_zero {b : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (6 * q - 4))) :
    Tendsto (fun n : ℕ =>
      let J := 1 + Real.log (n : ℝ) + b n ^ 2
      envelopeTruncationCutoff (n : ℝ) J 1 q * J * Real.sqrt J /
        Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  let J (n : ℕ) := 1 + Real.log (n : ℝ) + b n ^ 2
  have hJPos : ∀ᶠ n in atTop, 0 < J n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    dsimp only [J]
    positivity
  have hqPos : 0 < 3 * q - 2 := by linarith
  let a := (q - 2) / (3 * q - 2)
  have hId : a / 2 = (q - 2) / (6 * q - 4) := by
    dsimp only [a]
    rw [div_div, show (3 * q - 2) * 2 = 6 * q - 4 by ring]
  have hJ : J =o[atTop] fun n => (n : ℝ) ^ a :=
    logPlusSquaredCutoff_isLittleO (div_pos (sub_pos.mpr hq) hqPos) (by
      simpa only [hId] using hb)
  have hF : (fun n => J n ^ (3 * q - 2)) =o[atTop] fun n => (n : ℝ) ^ (q - 2) := by
    have hO := hJ.rpow hqPos (Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg n) a)
    exact hO.congr' EventuallyEq.rfl (Eventually.of_forall fun n => by
      change ((n : ℝ) ^ a) ^ (3 * q - 2) = (n : ℝ) ^ (q - 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg n), show a * (3 * q - 2) = q - 2 from
        (div_mul_cancel₀ _ hqPos.ne')])
  simpa only [Real.one_rpow, mul_one, Real.sqrt_one, J] using
    envelopeRectangleRate_tendsto_zero hq hJPos (Eventually.of_forall fun _ => zero_lt_one)
      (by simpa only [Real.one_rpow, mul_one] using hF)

/-- The fixed-gap Weibull maximum scale in Table 1B sends both printed rates
to zero. The same bound covers the ordinary rate by dropping the square term. -/
theorem weibullMaximumRates_tendsto_zero {b : ℕ → ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ) / dimensionLog n ^ (1 / (3 * γ))) :
    Tendsto (fun n : ℕ =>
      let J := dimensionLog n + b n ^ 2
      J ^ (3 / 2 : ℝ) * dimensionLog n ^ (1 / γ) / Real.sqrt (n : ℝ) +
        J ^ (1 + 2 / γ) / (n : ℝ) + 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  let a := 1 / (3 * γ)
  let P (n : ℕ) := (n : ℝ) ^ (1 / 6 : ℝ) / dimensionLog n ^ a
  let Q (n : ℕ) := (n : ℝ) ^ (1 / 3 : ℝ) / dimensionLog n ^ (2 * a)
  let J (n : ℕ) := dimensionLog n + b n ^ 2
  have hγPos : 0 < γ := zero_lt_one.trans_le hγ
  have ha : 0 < a := one_div_pos.mpr (mul_pos (by norm_num) hγPos)
  have hEll : ∀ᶠ n in atTop, 1 ≤ dimensionLog n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact log_exp_mul_nat_ge_one hn
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNat
  have hEllO : (fun n => dimensionLog n ^ (1 + 2 * a)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hMaj : (fun n => dimensionLog n ^ (1 + 2 * a)) =O[atTop]
        fun n : ℕ => Real.log (n : ℝ) ^ (1 + 2 * a) := by
      apply IsBigO.of_bound ((2 : ℝ) ^ (1 + 2 * a))
      filter_upwards [hLog.eventually_ge_atTop 1, hEll, eventually_gt_atTop (0 : ℕ)] with n hl he hn
      have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hLe : dimensionLog n ≤ 2 * Real.log (n : ℝ) := by
        rw [dimensionLog, Real.log_mul (Real.exp_pos _).ne' hN.ne', Real.log_exp]
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans he) _),
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) _),
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hl)]
      exact Real.rpow_le_rpow (zero_le_one.trans he) hLe (by linarith only [ha])
    exact hMaj.trans_isLittleO
      ((isLittleO_log_rpow_rpow_atTop (1 + 2 * a) (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto hNat)
  have hEllRatio : Tendsto (fun n => dimensionLog n / Q n) atTop (𝓝 0) := by
    refine hEllO.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hEll] with n he
    dsimp only [Q]
    have hExpSum := Real.rpow_add (zero_lt_one.trans_le he) 1 (2 * a)
    rw [Real.rpow_one] at hExpSum
    rw [div_div_eq_mul_div, hExpSum]
  have hB : Tendsto (fun n => (b n / P n) ^ 2) atTop (𝓝 0) := by
    have hRatio : Tendsto (fun n => b n / P n) atTop (𝓝 0) := hb.tendsto_div_nhds_zero
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hRatio.pow 2
  have hJ : J =o[atTop] Q := by
    apply isLittleO_of_tendsto' ?_
    · have hSum : Tendsto (fun n => dimensionLog n / Q n + (b n / P n) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_add] using hEllRatio.add hB
      refine hSum.congr' ?_
      filter_upwards [hEll] with n he
      have hSq : P n ^ 2 = Q n := by
        dsimp only [P, Q]
        rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (zero_le_one.trans he)]
        norm_num
        ring_nf
      rw [div_pow, hSq, ← add_div]
    · filter_upwards [hEll, eventually_gt_atTop (0 : ℕ)] with n he hn hz
      have hQ : 0 < Q n := div_pos
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le he) _)
      exact (hQ.ne' hz).elim
  have hJ₁ : ∀ᶠ n in atTop, 1 ≤ J n := hEll.mono fun n hn =>
    hn.trans (le_add_of_nonneg_right (sq_nonneg (b n)))
  have hExp : 2 * a = 2 * (1 / γ) / 3 := by
    dsimp only [a]
    ring
  exact weibullRectangleRates_tendsto_zero hγ (one_div_nonneg.mpr hγPos.le) hJ₁ hEll
    (by simpa only [Q, hExp] using hJ)

end

end ModerateDeviations
