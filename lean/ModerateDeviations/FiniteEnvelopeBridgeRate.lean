import ModerateDeviations.BoundedBridgeRate

/-! The truncation balance for the finite-envelope multiplier rate in Appendix E. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The whole-row cutoff for the prescribed-rectangle multiplier. -/
def finiteEnvelopeBridgeCutoff (N H ell q : ℝ) : ℝ :=
  (N / (H * ell)) ^ (1 / q)

/-- The leading finite-envelope rate, followed by the Gaussian exception scale. -/
def finiteEnvelopeBridgeRate (n d : ℕ) (α q : ℝ) : ℝ :=
  let H := rectangleLogScale n d α
  let ell := dimensionLog n
  (H ^ (3 * q - 2) * ell ^ (q - 2) / (n : ℝ) ^ (q - 2)) ^ (1 / (2 * q)) +
    1 / (n : ℝ) ^ 2

theorem finiteEnvelopeBridgeCutoff_pos {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) : 0 < finiteEnvelopeBridgeCutoff N H ell q :=
  Real.rpow_pos_of_pos (div_pos hN (mul_pos hH hell)) _

theorem finiteEnvelopeBridgeCutoff_pow {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) (hq : 0 < q) :
    finiteEnvelopeBridgeCutoff N H ell q ^ q = N / (H * ell) := by
  unfold finiteEnvelopeBridgeCutoff
  rw [← Real.rpow_mul (div_nonneg hN.le (mul_nonneg hH.le hell.le)),
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Both costs in the cutoff balance equal the printed leading rate. -/
theorem finiteEnvelopeBridge_balance {N H ell q : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) (hq : 0 < q) :
    let τ := finiteEnvelopeBridgeCutoff N H ell q
    τ * H * Real.sqrt H * Real.sqrt ell / Real.sqrt N = H * τ ^ (1 - q / 2) ∧
      H * τ ^ (1 - q / 2) = (H ^ (3 * q - 2) * ell ^ (q - 2) / N ^ (q - 2)) ^ (1 / (2 * q)) := by
  let τ := finiteEnvelopeBridgeCutoff N H ell q
  have hτ := finiteEnvelopeBridgeCutoff_pos (q := q) hN hH hell
  have hBase := div_pos hN (mul_pos hH hell)
  have hPow := finiteEnvelopeBridgeCutoff_pow hN hH hell hq
  have hRoot : τ ^ (q / 2) = Real.sqrt N / (Real.sqrt H * Real.sqrt ell) := by
    rw [show q / 2 = q * (1 / 2) by ring, Real.rpow_mul hτ.le, hPow, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hN.le, Real.sqrt_mul hH.le]
  constructor
  · rw [Real.rpow_sub hτ, Real.rpow_one, hRoot, div_div_eq_mul_div]
    ring
  · let a := (q - 2) * (1 / (2 * q))
    have ha : (1 / q) * (1 - q / 2) = -a := by
      dsimp only [a]
      field_simp [hq.ne', two_ne_zero]
      ring
      simp
    have hExp : 1 + a = (3 * q - 2) * (1 / (2 * q)) := by
      dsimp only [a]
      field_simp [hq.ne']
      ring
    change H * τ ^ (1 - q / 2) = _
    calc
      _ = H * (N / (H * ell)) ^ (-a) := by
        dsimp only [τ, finiteEnvelopeBridgeCutoff]
        rw [← Real.rpow_mul hBase.le, ha]
      _ = H * (H ^ a * ell ^ a / N ^ a) := by
        rw [Real.rpow_neg hBase.le, Real.div_rpow hN.le (mul_nonneg hH.le hell.le),
          inv_div, Real.mul_rpow hH.le hell.le]
      _ = H ^ (1 + a) * ell ^ a / N ^ a := by
        rw [Real.rpow_add hH, Real.rpow_one]
        ring
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hH.le, ← Real.rpow_mul hell.le, ← Real.rpow_mul hN.le, ← hExp]

/-- Logs and Gaussian copy counts at a prescribed probability level. -/
theorem finiteEnvelopeBridge_copy_costs {n d m : ℕ} {α : ℝ} (hn : 2 ≤ n) (hd : 0 < d)
    (hm : 0 < m) (hα : 0 < α) (hα₁ : α ≤ 1) (hM : (m : ℝ) ≤ 2 / α) :
    let H := rectangleLogScale n d α
    1 ≤ H ∧ dimensionLog (m * d) ≤ H ∧
      2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ)) ≤ 4 * Real.sqrt H ∧
      2 * (m : ℝ) * (d : ℝ) * Real.exp (-(2 * H)) ≤ 4 / (n : ℝ) ^ 2 := by
  let H := rectangleLogScale n d α
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmd : dimensionLog (m * d) ≤ H := by
    unfold dimensionLog H rectangleLogScale
    rw [Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ Real.exp 1 * (((n : ℝ) / α) * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hM.trans (div_le_div_of_nonneg_right hn₂ hα.le)) hd0.le) (Real.exp_nonneg _)
      _ = _ := by ring
  have hdmd : dimensionLog d ≤ dimensionLog (m * d) := by
    unfold dimensionLog
    rw [Nat.cast_mul]
    exact Real.log_le_log (by positivity) <| mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hd0.le hm₁) (Real.exp_nonneg _)
  have hH : 1 ≤ H := (log_exp_mul_nat_ge_one hd).trans (hdmd.trans hmd)
  have hH0 := zero_le_one.trans hH
  have hmH : Real.log (m : ℝ) ≤ H := by
    apply le_trans _ hmd
    unfold dimensionLog
    rw [Nat.cast_mul]
    exact Real.log_le_log hm0 <| (le_mul_of_one_le_right hm0.le hd₁).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num)))
  have hs : Real.sqrt (2 * Real.log (m : ℝ)) ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hH0]
    linarith only [hmH, hH0]
  have hCap : 2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ)) ≤
      4 * Real.sqrt H := by
    linarith only [hs, Real.sqrt_le_sqrt (hdmd.trans hmd)]
  refine ⟨hH, hmd, hCap, ?_⟩
  let D := (d : ℝ) / α
  have hD : 1 ≤ D := (le_div_iff₀ hα).2 (by simpa only [one_mul] using hα₁.trans hd₁)
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have he : Real.exp H = Real.exp 1 * ((n : ℝ) * D) := by
    dsimp [H, rectangleLogScale, D]
    rw [Real.exp_log (by positivity)]
    ring
  have hExp : Real.exp (-(2 * H)) ≤ (((n : ℝ) * D) ^ 2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, he]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))) _)
  change 2 * (m : ℝ) * (d : ℝ) * Real.exp (-(2 * H)) ≤ _
  calc
    _ ≤ (4 * D) * (((n : ℝ) * D) ^ 2)⁻¹ := by
      apply mul_le_mul _ hExp (Real.exp_nonneg _) (by positivity)
      calc
        _ ≤ 2 * (2 / α) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) hd0.le
        _ = _ := by dsimp [D]; ring
    _ = (4 / (n : ℝ) ^ 2) * D⁻¹ := by
      field_simp [hn0.ne', hD0.ne']
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hD)

/-- The discarded energy and Bernstein radii fit in the balanced rate.
The same smallness condition gives the empirical variance floor. -/
theorem finiteEnvelopeBridge_radius_costs {n : ℕ} {H q K a₁ a₂ : ℝ} (hn : 0 < n)
    (hH : 1 ≤ H) (hq : 2 < q) (hK : 0 ≤ K) (ha₂ : 0 ≤ a₂)
    (hMom₁ : a₁ ≤ K * (finiteEnvelopeBridgeCutoff n H (dimensionLog n) q) ^ (1 - q))
    (hMom₂ : a₂ ≤ K * (finiteEnvelopeBridgeCutoff n H (dimensionLog n) q) ^ (2 - q))
    (hSmall : H * (finiteEnvelopeBridgeCutoff n H (dimensionLog n) q) ^ (1 - q / 2) ≤
      1 / (2 * (8 + K))) :
    let τ := finiteEnvelopeBridgeCutoff n H (dimensionLog n) q
    let L := H * τ ^ (1 - q / 2)
    let mean := ordinarySumRadius (2 * τ) n (2 * H) / Real.sqrt (n : ℝ)
    let var := empiricalSecondMomentRadius τ n (2 * H)
    var + a₂ ≤ 1 / 2 ∧
      τ * H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ) = L ∧
      H * Real.sqrt a₂ ≤ Real.sqrt K * L ∧
      H * (2 * Real.sqrt a₂ + 2 * (mean + a₁) + (var + a₂)) ≤
        (24 + 3 * K + 2 * Real.sqrt K) * L := by
  let ell := dimensionLog n
  let τ := finiteEnvelopeBridgeCutoff n H ell q
  let r := τ ^ (1 - q / 2)
  let L := H * r
  let z := Real.sqrt H / Real.sqrt (n : ℝ)
  let x := τ * z
  let u := 2 * H
  let w := τ * Real.sqrt u / Real.sqrt (n : ℝ)
  let mean := ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ)
  let var := empiricalSecondMomentRadius τ n u
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hell : 1 ≤ ell := log_exp_mul_nat_ge_one hn
  have hell0 : 0 < ell := zero_lt_one.trans_le hell
  have hτ := finiteEnvelopeBridgeCutoff_pos (q := q) hn0 hH0 hell0
  have hq0 : 0 < q := by linarith
  have hBal := (finiteEnvelopeBridge_balance hn0 hH0 hell0 hq0).1
  have hr0 : 0 ≤ r := Real.rpow_nonneg hτ.le _
  have hSmall' : L ≤ 1 / (2 * (8 + K)) := hSmall
  have hL16 : L ≤ 1 / 16 := hSmall'.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [hK]))
  have hrL : r ≤ L := le_mul_of_one_le_left hr0 hH
  have hr1 : r ≤ 1 := hrL.trans (hL16.trans (by norm_num))
  have hτ1 : 1 ≤ τ := by
    by_contra! hc
    have hgt := Real.rpow_lt_rpow_of_neg hτ hc (show 1 - q / 2 < 0 by linarith)
    exact (not_lt_of_ge hr1) (by simpa only [Real.one_rpow] using hgt)
  have hx0 : 0 ≤ x := by dsimp [x, z]; positivity
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hzx : z ≤ x := le_mul_of_one_le_left hz0 hτ1
  have hHx : H * x ≤ L := by
    calc
      _ ≤ (H * x) * Real.sqrt ell :=
        le_mul_of_one_le_right (mul_nonneg hH0.le hx0) (Real.one_le_sqrt.mpr hell)
      _ = _ := by
        change H * x * Real.sqrt ell = H * τ ^ (1 - q / 2)
        rw [← hBal]
        dsimp [x, z]
        ring
  have hxL : x ≤ L := (le_mul_of_one_le_left hx0 hH).trans hHx
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hs : Real.sqrt u ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hH0.le]
    dsimp only [u]
    linarith only [hH0]
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw : w ≤ 2 * x := by
    dsimp only [w, x, z]
    calc
      _ ≤ τ * (2 * Real.sqrt H) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hτ.le) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hw1 : w ≤ 1 / 2 := by linarith only [hw, hxL, hL16]
  have hMean : mean ≤ 8 * z := by
    dsimp only [mean]
    rw [ordinarySumRadius_eq hn0 _ hu]
    have hT : 1 + (2 * τ) * Real.sqrt u / Real.sqrt (n : ℝ) ≤ 2 := by
      rw [mul_assoc, mul_div_assoc]
      change 1 + 2 * w ≤ 2
      linarith only [hw1]
    calc
      _ ≤ (2 * (2 * Real.sqrt H) * 2) / Real.sqrt (n : ℝ) := by
        exact div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hs (by norm_num)) hT (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
      _ = _ := by dsimp [z]; ring
  have hVar : var ≤ 8 * x := by
    dsimp only [var]
    rw [empiricalSecondMomentRadius_eq hn0 τ hu]
    change 2 * w * (1 + w) ≤ _
    calc
      _ ≤ 2 * (2 * x) * 2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hw (by norm_num)) (by linarith only [hw1])
        (by positivity) (by positivity)
      _ = _ := by ring
  have hrSq : τ ^ (2 - q) = r ^ 2 := by
    rw [← Real.rpow_two]
    unfold r
    rw [← Real.rpow_mul hτ.le]
    congr 1
    ring
  have hFirst : a₁ ≤ K * r ^ 2 := by
    rw [← hrSq]
    exact hMom₁.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith : 1 - q ≤ 2 - q)) hK)
  have hSecond : a₂ ≤ K * r ^ 2 := by simpa only [← hrSq] using hMom₂
  have hr₂ : r ^ 2 ≤ r := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hr1 hr0
  have hA {a : ℝ} (ha : a ≤ K * r ^ 2) : H * a ≤ K * L := by
    rw [show K * L = H * (K * r) by dsimp [L]; ring]
    exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hr₂ hK)) hH0.le
  have hAroot : H * Real.sqrt a₂ ≤ Real.sqrt K * L := by
    rw [show Real.sqrt K * L = H * (Real.sqrt K * r) by dsimp [L]; ring]
    apply mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hSecond).trans_eq ?_) hH0.le
    rw [Real.sqrt_mul hK, Real.sqrt_sq hr0]
  have hSmallVar : var + a₂ ≤ 1 / 2 := by
    have hV := hVar.trans (mul_le_mul_of_nonneg_left hxL (by norm_num))
    have hA := (le_mul_of_one_le_left ha₂ hH).trans (hA hSecond)
    have hp : 0 < 8 + K := by linarith only [hK]
    have hmul := mul_le_mul_of_nonneg_right hSmall' hp.le
    have he : 1 / (2 * (8 + K)) * (8 + K) = 1 / 2 := by
      field_simp
      ring
    rw [he] at hmul
    nlinarith only [hV, hA, hmul]
  have hMeanH : H * mean ≤ 8 * L := by
    have h := mul_le_mul_of_nonneg_left
      (hMean.trans (mul_le_mul_of_nonneg_left hzx (by norm_num))) hH0.le
    nlinarith only [h, hHx]
  have hVarH : H * var ≤ 8 * L := by
    have h := mul_le_mul_of_nonneg_left hVar hH0.le
    nlinarith only [h, hHx]
  refine ⟨hSmallVar, hBal, hAroot, ?_⟩
  change H * (2 * Real.sqrt a₂ + 2 * (mean + a₁) + (var + a₂)) ≤
    (24 + 3 * K + 2 * Real.sqrt K) * L
  nlinarith only [hAroot, hMeanH, hA hFirst, hVarH, hA hSecond]

end

end ModerateDeviations
