import ModerateDeviations.FiniteEnvelopeBridgeRate
import ModerateDeviationsV2.BoundedBridgeRate

namespace ModerateDeviations.V2

open RectangleCLT RectangleCLTArxivV1

noncomputable section

def finiteEnvelopeBridgeRate (n d : ℕ) (α q : ℝ) : ℝ :=
  let H := rectangleLogScale n d α
  let ell := (1 : ℝ)
  (H ^ (3 * q - 2) * ell ^ (q - 2) / (n : ℝ) ^ (q - 2)) ^ (1 / (2 * q)) +
    1 / (n : ℝ) ^ 2

theorem finiteEnvelopeBridge_radius_costs {n : ℕ} {H q K a₁ a₂ : ℝ} (hn : 0 < n)
    (hH : 1 ≤ H) (hq : 2 < q) (hK : 0 ≤ K) (ha₂ : 0 ≤ a₂)
    (hMom₁ : a₁ ≤ K * (finiteEnvelopeBridgeCutoff n H ((1 : ℝ)) q) ^ (1 - q))
    (hMom₂ : a₂ ≤ K * (finiteEnvelopeBridgeCutoff n H ((1 : ℝ)) q) ^ (2 - q))
    (hSmall : H * (finiteEnvelopeBridgeCutoff n H ((1 : ℝ)) q) ^ (1 - q / 2) ≤
      1 / (2 * (8 + K))) :
    let τ := finiteEnvelopeBridgeCutoff n H ((1 : ℝ)) q
    let L := H * τ ^ (1 - q / 2)
    let mean := ordinarySumRadius (2 * τ) n (2 * H) / Real.sqrt (n : ℝ)
    let var := empiricalSecondMomentRadius τ n (2 * H)
    var + a₂ ≤ 1 / 2 ∧
      τ * H * Real.sqrt H * Real.sqrt ((1 : ℝ)) / Real.sqrt (n : ℝ) = L ∧
      H * Real.sqrt a₂ ≤ Real.sqrt K * L ∧
      H * (2 * Real.sqrt a₂ + 2 * (mean + a₁) + (var + a₂)) ≤
        (24 + 3 * K + 2 * Real.sqrt K) * L := by
  let ell := (1 : ℝ)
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
  have hell : 1 ≤ ell := le_rfl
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
end ModerateDeviations.V2
