import ModerateDeviations.OrliczAdditive

namespace ModerateDeviations

open RectangleCLT

noncomputable section

def orliczClipExponent (n : ℕ) : ℝ := 4 * dimensionLog n

def orliczCouplingTailExponent (n d : ℕ) : ℝ := Real.log (3 * (d : ℝ) * (n : ℝ) ^ 2)

def orliczBoundaryRateConstant (K : ℝ) : ℝ :=
  12 * Real.exp (3 / 2 : ℝ) * K * (4 + 4 * Real.exp 1 + 6 * Real.sqrt (Real.exp 1))

theorem orliczClipThreshold_le {n : ℕ} (hn : 1 ≤ n) {K γ : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ) :
    orliczClipThreshold K γ (orliczClipExponent n) ≤ 4 * K * (dimensionLog n) ^ (1 / γ) := by
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hγPos := zero_lt_one.trans_le hγ
  have hExp : 1 / γ ≤ 1 := (div_le_iff₀ hγPos).2 (by simpa)
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hExp
  rw [Real.rpow_one] at hPow
  unfold orliczClipThreshold orliczClipExponent
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hℓ]
  calc
    _ ≤ K * (4 * (dimensionLog n) ^ (1 / γ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hℓ _)) hK
    _ = _ := by ring

private theorem exp_neg_orliczClipExponent_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-orliczClipExponent n) ≤ ((n : ℝ) ^ 4)⁻¹ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  unfold orliczClipExponent dimensionLog
  rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ hnPos.le (le_mul_of_one_le_left hnPos.le he) 4

theorem orliczResidualDeviation_le {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    orliczResidualDeviation K (orliczClipExponent n) ≤ 2 * Real.sqrt (Real.exp 1) * K / (n : ℝ) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  unfold orliczResidualDeviation
  apply (Real.sqrt_le_left (by positivity)).2
  have hExp := exp_neg_orliczClipExponent_le hn
  apply (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 4 * Real.exp 1 * K ^ 2)).trans_eq
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_nonneg _), ← pow_mul]
  ring

theorem orliczCouplingTailExponent_nonneg {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 ≤ orliczCouplingTailExponent n d := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hnR
  exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hdR) hN)

private theorem orliczCouplingTailExponent_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {H : ℝ} (hH : dimensionLog (n * d) ≤ H) : orliczCouplingTailExponent n d ≤ 4 * H := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnPos := zero_lt_one.trans_le hnR
  have hdPos := zero_lt_one.trans_le hdR
  have hExp : Real.exp 1 * (n : ℝ) * (d : ℝ) ≤ Real.exp H := by
    have he := Real.exp_le_exp.mpr hH
    unfold dimensionLog at he
    rw [Nat.cast_mul, Real.exp_log (by positivity)] at he
    simpa only [mul_assoc] using he
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hLower : 2 * (n : ℝ) * (d : ℝ) ≤ Real.exp H :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hnPos.le) hdPos.le).trans hExp
  apply Real.log_le_iff_le_exp (by positivity : 0 < 3 * (d : ℝ) * (n : ℝ) ^ 2) |>.2
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
  apply (show 3 * (d : ℝ) * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) * (d : ℝ)) ^ 4 from ?_).trans
    (pow_le_pow_left₀ (by positivity) hLower 4)
  have hdPow : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hdR (by decide : 1 ≤ 4)
  have hnPow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hnR (by decide)
  calc
    _ ≤ 16 * (d : ℝ) ^ 4 * (n : ℝ) ^ 4 := by
      gcongr
      norm_num
    _ = _ := by ring

/-- The manuscript cutoff gives the required additive displacement error at
the log scale of the replicated dimension, with total exceptional mass `n⁻²`. -/
theorem orliczClippingError_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {K H : ℝ}
    (hK : 0 ≤ K) (hH : dimensionLog (n * d) ≤ H) :
    orliczClippingError n d K (orliczClipExponent n) (orliczCouplingTailExponent n d) ≤
      orliczBoundaryRateConstant K * (H * Real.sqrt H / Real.sqrt (n : ℝ)) + ((n : ℝ) ^ 2)⁻¹ := by
  let a := orliczClipExponent n
  let s := orliczCouplingTailExponent n d
  let r₁ := K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ)
  let r₂ := orliczResidualDeviation K a * Real.sqrt (2 * s)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnPos := zero_lt_one.trans_le hnR
  have hdPos := zero_lt_one.trans_le hdR
  have hH1 : 1 ≤ H := (log_exp_mul_nat_ge_one (Nat.mul_pos hn hd)).trans hH
  have hH0 := zero_le_one.trans hH1
  have hDsqrt : Real.sqrt (dimensionLog d) ≤ Real.sqrt H := by
    apply Real.sqrt_le_sqrt
    apply le_trans _ hH
    unfold dimensionLog
    rw [Nat.cast_mul]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hdPos.le hnR) (Real.exp_nonneg _))
  have hs0 : 0 ≤ s := orliczCouplingTailExponent_nonneg hn hd
  have hs4 : s ≤ 4 * H := orliczCouplingTailExponent_le hn hd hH
  have hCenter : (n : ℝ) * Real.exp (-a) ≤ 1 := by
    have hN4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hnR (by decide : 1 ≤ 4)
    exact (mul_le_mul_of_nonneg_left (exp_neg_orliczClipExponent_le hn) hnPos.le).trans
      ((mul_inv_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 4)).2 (by simpa using hN4))
  have hR1 : r₁ ≤ K * (4 + 4 * Real.exp 1) * H / Real.sqrt (n : ℝ) := by
    dsimp only [r₁]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [mul_assoc K]
    apply mul_le_mul_of_nonneg_left _ hK
    have hE := mul_le_mul_of_nonneg_left hCenter (show 0 ≤ 4 * Real.exp 1 by positivity)
    have hE' := mul_le_mul_of_nonneg_left hH1 (show 0 ≤ 4 * Real.exp 1 by positivity)
    linarith
  have hR2 : r₂ ≤ 2 * Real.sqrt (Real.exp 1) * K / (n : ℝ) ^ 2 * (3 * Real.sqrt H) := by
    have hSqrt : Real.sqrt (2 * s) ≤ 3 * Real.sqrt H := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, Real.sq_sqrt hH0]
      linarith
    exact mul_le_mul (orliczResidualDeviation_le hn hK) hSqrt (Real.sqrt_nonneg _) (by positivity)
  have hnSqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [← pow_mul]
    simpa only [pow_one] using pow_le_pow_right₀ hnR (by decide : 1 ≤ 2 * 2)
  have hHSqrt : (1 : ℝ) ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH1
  have hMid : (r₁ + r₂) * Real.sqrt (dimensionLog d) ≤
      K * (4 + 4 * Real.exp 1 + 6 * Real.sqrt (Real.exp 1)) * (H * Real.sqrt H / Real.sqrt (n : ℝ)) := by
    have hr₁0 : 0 ≤ r₁ := by dsimp [r₁]; positivity
    have hr₂0 : 0 ≤ r₂ := by dsimp [r₂, orliczResidualDeviation]; positivity
    have hterm : 6 * Real.sqrt (Real.exp 1) * K * H / (n : ℝ) ^ 2 ≤
        6 * Real.sqrt (Real.exp 1) * K * (H * Real.sqrt H / Real.sqrt (n : ℝ)) := by
      calc
        _ ≤ 6 * Real.sqrt (Real.exp 1) * K * H / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hnPos) hnSqrt
        _ ≤ _ := by
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hHSqrt) (Real.sqrt_nonneg _)
    calc
      _ ≤ (r₁ + r₂) * Real.sqrt H := mul_le_mul_of_nonneg_left hDsqrt (add_nonneg hr₁0 hr₂0)
      _ ≤ (K * (4 + 4 * Real.exp 1) * H / Real.sqrt (n : ℝ) +
          2 * Real.sqrt (Real.exp 1) * K / (n : ℝ) ^ 2 * (3 * Real.sqrt H)) * Real.sqrt H :=
        mul_le_mul_of_nonneg_right (add_le_add hR1 hR2) (Real.sqrt_nonneg _)
      _ = K * (4 + 4 * Real.exp 1) * (H * Real.sqrt H / Real.sqrt (n : ℝ)) +
          6 * Real.sqrt (Real.exp 1) * K * H / (n : ℝ) ^ 2 := by
        ring_nf
        rw [Real.sq_sqrt hH0]
        ring
      _ ≤ _ := (add_le_add_left hterm _).trans_eq (by ring)
  have hBad : 3 * (d : ℝ) * Real.exp (-s) = ((n : ℝ) ^ 2)⁻¹ := by
    dsimp [s, orliczCouplingTailExponent]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  change 12 * Real.exp (3 / 2 : ℝ) * (r₁ + r₂) * Real.sqrt (dimensionLog d) + _ ≤ _
  rw [hBad, mul_assoc]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hMid (by positivity)).trans_eq (by unfold orliczBoundaryRateConstant; ring)

/-- The manuscript's leading term in square-root notation. The final factor is
`√ℓ` for unrestricted correlation and `1` for a fixed one-sided gap. -/
def orliczOrdinaryRate (n : ℕ) (γ H extra : ℝ) : ℝ :=
  H * Real.sqrt H * (dimensionLog n) ^ (1 / γ) * extra / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹

private theorem mul_sqrt_eq_rpow_three_halves {H : ℝ} (hH : 0 < H) :
    H * Real.sqrt H = H ^ (3 / 2 : ℝ) := by
  calc
    _ = H ^ (1 : ℝ) * H ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by rw [← Real.rpow_add hH]; norm_num

theorem orliczOrdinaryRate_eq_rpow {n : ℕ} (hn : 1 ≤ n) {γ H : ℝ} (hH : 0 < H) :
    orliczOrdinaryRate n γ H (Real.sqrt (dimensionLog n)) =
      H ^ (3 / 2 : ℝ) * (dimensionLog n) ^ (1 / 2 + 1 / γ) / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹ := by
  have hℓ : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  unfold orliczOrdinaryRate
  rw [mul_sqrt_eq_rpow_three_halves hH, mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hℓ, add_comm (1 / γ)]

theorem orliczOrdinaryRate_one_eq_rpow (n : ℕ) {γ H : ℝ} (hH : 0 < H) :
    orliczOrdinaryRate n γ H 1 =
      H ^ (3 / 2 : ℝ) * (dimensionLog n) ^ (1 / γ) / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹ := by
  simp only [orliczOrdinaryRate, mul_sqrt_eq_rpow_three_halves hH, mul_one]

def orliczComparisonConstant (K C c : ℝ) : ℝ :=
  32 * C * K + orliczBoundaryRateConstant K + 1 + 16 * Real.sqrt (Real.exp 1) * K / c

theorem orliczComparisonConstant_pos {K C c : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) :
    0 < orliczComparisonConstant K C c := by
  unfold orliczComparisonConstant orliczBoundaryRateConstant
  positivity

/-- Lower dimensions reduce the bounded contribution and the coupling error. -/
theorem orliczAdditiveRate_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {K γ H extra C c : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hH : dimensionLog (n * d) ≤ H)
    (hExtra : 1 ≤ extra) (hC : 0 ≤ C) (hc : 0 < c) :
    8 * C * (orliczClipThreshold K γ (orliczClipExponent n) *
      (dimensionLog d * Real.sqrt (dimensionLog d)) * extra / Real.sqrt (n : ℝ)) +
      orliczClippingError n d K (orliczClipExponent n) (orliczCouplingTailExponent n d) ≤
      orliczComparisonConstant K C c * orliczOrdinaryRate n γ H extra := by
  have ha : 0 ≤ orliczClipExponent n := mul_nonneg (by norm_num)
    (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hL : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  have hLpow : 1 ≤ (dimensionLog n) ^ (1 / γ) :=
    Real.one_le_rpow hL (div_nonneg zero_le_one (zero_le_one.trans hγ))
  have hD0 : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one hd)
  have hD : dimensionLog d ≤ H := by
    apply le_trans _ hH
    unfold dimensionLog
    rw [Nat.cast_mul]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    exact Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hdR.le hnR) (Real.exp_nonneg _))
  let lead := H * Real.sqrt H * (dimensionLog n) ^ (1 / γ) * extra / Real.sqrt (n : ℝ)
  have hH0 := hD0.trans hD
  have hj : 0 ≤ H * Real.sqrt H := by positivity
  have hClassic : H * Real.sqrt H / Real.sqrt (n : ℝ) ≤ lead := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (le_mul_of_one_le_right hj hLpow).trans
      (le_mul_of_one_le_right (mul_nonneg hj (zero_le_one.trans hLpow)) hExtra)
  have hT := orliczClipThreshold_le hn hK hγ
  have hT0 : 0 ≤ orliczClipThreshold K γ (orliczClipExponent n) := orliczClipThreshold_nonneg hK ha
  have hCore : orliczClipThreshold K γ (orliczClipExponent n) *
      (dimensionLog d * Real.sqrt (dimensionLog d)) * extra / Real.sqrt (n : ℝ) ≤ 4 * K * lead := by
    have hDim := mul_le_mul hD (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _) hH0
    have hFit := mul_le_mul hT hDim (mul_nonneg hD0 (Real.sqrt_nonneg _)) (hT0.trans hT)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFit (zero_le_one.trans hExtra)) (Real.sqrt_nonneg _)).trans_eq (by
        dsimp [lead]; ring)
  have hBoundary : 0 ≤ orliczBoundaryRateConstant K := by unfold orliczBoundaryRateConstant; positivity
  have hLead : 0 ≤ lead := by dsimp [lead]; positivity
  have hN2 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  have hCoefficient : 0 ≤ 32 * C * K + orliczBoundaryRateConstant K := by positivity
  have hR : lead + ((n : ℝ) ^ 2)⁻¹ = orliczOrdinaryRate n γ H extra := rfl
  calc
    _ ≤ 8 * C * (4 * K * lead) +
        (orliczBoundaryRateConstant K * (H * Real.sqrt H / Real.sqrt (n : ℝ)) + ((n : ℝ) ^ 2)⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_left hCore (by positivity)) (orliczClippingError_le hn hd hK hH)
    _ ≤ 8 * C * (4 * K * lead) + (orliczBoundaryRateConstant K * lead + ((n : ℝ) ^ 2)⁻¹) :=
      add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hClassic hBoundary) _) _
    _ = (32 * C * K + orliczBoundaryRateConstant K) * lead + ((n : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ (32 * C * K + orliczBoundaryRateConstant K) * orliczOrdinaryRate n γ H extra +
        orliczOrdinaryRate n γ H extra := by
      rw [← hR]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN2) hCoefficient)
        (le_add_of_nonneg_left hLead)
    _ ≤ _ := by
      rw [← add_one_mul, orliczComparisonConstant]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hR ▸ add_nonneg hLead hN2)

/-- The `n⁻²` term in the approximation rate guarantees the small residual
condition needed for clipping and, when requested, for half-gap preservation. -/
theorem orliczResidualDeviation_small_of_rate {n : ℕ} (hn : 1 ≤ n) {K γ H extra C c : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hH : 0 ≤ H) (hExtra : 0 ≤ extra) (hc : 0 < c)
    (hSmall : orliczComparisonConstant K C c * orliczOrdinaryRate n γ H extra ≤ 1 / 8) :
    4 * orliczResidualDeviation K (orliczClipExponent n) ≤ c / 2 := by
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hb : 0 ≤ orliczBoundaryRateConstant K := by unfold orliczBoundaryRateConstant; positivity
  have hN2 : ((n : ℝ) ^ 2)⁻¹ ≤ orliczOrdinaryRate n γ H extra := by
    unfold orliczOrdinaryRate
    exact le_add_of_nonneg_left (by positivity)
  have hBase := (mul_le_mul_of_nonneg_left hN2 (orliczComparisonConstant_pos hK hC hc).le).trans hSmall
  have hTerm : (16 * Real.sqrt (Real.exp 1) * K / c) * ((n : ℝ) ^ 2)⁻¹ ≤ 1 / 8 := by
    apply le_trans _ hBase
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold orliczComparisonConstant
    exact le_add_of_nonneg_left (by positivity)
  have hTerm' := mul_le_mul_of_nonneg_right hTerm hc.le
  have hTerm'' : (16 * Real.sqrt (Real.exp 1) * K) * ((n : ℝ) ^ 2)⁻¹ ≤ (1 / 8) * c := by
    calc
      _ = (16 * Real.sqrt (Real.exp 1) * K / c) * ((n : ℝ) ^ 2)⁻¹ * c := by
        field_simp [hc.ne']
        ring
      _ ≤ _ := hTerm'
  have hτ := orliczResidualDeviation_le hn hK
  rw [div_eq_mul_inv] at hτ
  linarith only [hτ, hTerm'', hc]

end

end ModerateDeviations
