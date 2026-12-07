import ModerateDeviations.HeterogeneousEndpointBandCount
import Mathlib.Data.Nat.Log

/-! Partitioning high Gaussian faces by their physical thresholds. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Matrix

noncomputable section

/-- Band index of a physical threshold in units of the low-band cutoff. -/
def gaussianHighFaceBand (b W : ℝ) : ℕ :=
  Nat.log 2 ⌊b / (4 * W)⌋₊

theorem gaussianHighFaceBand_bounds {b W : ℝ} (hW : 0 < W) (hb : 4 * W ≤ b) :
    let k := gaussianHighFaceBand b W
    4 * (2 : ℝ) ^ k * W ≤ b ∧ b < 8 * (2 : ℝ) ^ k * W := by
  let x := b / (4 * W)
  let k := gaussianHighFaceBand b W
  have hPos : 0 < 4 * W := by positivity
  have h₁ : 1 ≤ x := (le_div_iff₀ hPos).mpr (by simpa only [one_mul] using hb)
  have hx : 0 ≤ x := zero_le_one.trans h₁
  have hFloor : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr h₁
  have hlo : (2 : ℝ) ^ k ≤ x := by
    have h := Nat.pow_log_le_self 2 hFloor.ne'
    change 2 ^ k ≤ ⌊x⌋₊ at h
    exact (show (2 : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast h).trans (Nat.floor_le hx)
  have hhi : x < (2 : ℝ) ^ (k + 1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
    have hN : ⌊x⌋₊ + 1 ≤ 2 ^ (k + 1) := h
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN)
  refine ⟨?_, ?_⟩
  · nlinarith only [(le_div_iff₀ hPos).mp hlo]
  · rw [pow_succ] at hhi
    nlinarith only [(div_lt_iff₀ hPos).mp hhi]

/-- The number of possible occupied bands is bounded by an index depending
only on an upper bound for the finite physical thresholds. -/
theorem gaussianHighFaceBand_lt_of_upperBound {b W : ℝ} (hW : 1 ≤ W)
    (hb : 4 * W ≤ b) {N : ℕ} (hN : b < 4 * (2 : ℝ) ^ N) :
    gaussianHighFaceBand b W < N := by
  let k := gaussianHighFaceBand b W
  have hLo := (gaussianHighFaceBand_bounds (zero_lt_one.trans_le hW) hb).1
  by_contra! h
  have hp : (2 : ℝ) ^ N ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  have hSmall : 4 * (2 : ℝ) ^ N ≤ 4 * 2 ^ k * W :=
    (mul_le_mul_of_nonneg_left hp (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hW)
  exact (not_lt_of_ge (hSmall.trans hLo)) hN

private theorem log_two_le_three_fourths : Real.log 2 ≤ (3 / 4 : ℝ) :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr
    ((by norm_num : (2 : ℝ) ≤ 1 + 3 / 4 + (3 / 4) ^ 2 / 2).trans
      (Real.quadratic_le_exp_of_nonneg (by norm_num)))

/-- One universal constant covers both the low-band estimate and both
bounds for the high bands. -/
def gaussianFaceCountingConstant : ℝ :=
  max 1 (max gaussianLowBandCountConstant
    (max (144 + |Real.log (gaussianTailLowerConstant / 2)|)
      (216 * max 64 (4 / gaussianTailLowerConstant))))

theorem gaussianFaceCountingConstant_ge_one : 1 ≤ gaussianFaceCountingConstant := le_max_left _ _

theorem gaussianFaceCountingConstant_ge_low :
    gaussianLowBandCountConstant ≤ gaussianFaceCountingConstant :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Rewriting the one-band bound in the form needed for the sum over
occupied bands. Each band uses three fourths of its pointwise energy. -/
theorem gaussianHighBand_card_cost_three_fourths
    {a W E : ℝ} {n : ℕ} (ha : 0 < a) (ha₁ : a ≤ 1) (hw : 1 ≤ W) (hE : 0 ≤ E) (hn : 0 < n)
    (hCost : (gaussianTailLowerConstant / 2) * Real.exp (-(144 * W)) ≤ Real.log 2 * E)
    (hCount : Real.log (n : ℝ) ≤ maximumCutoffConstant a * (216 * W + 32 * (Real.log 2 * E))) :
    Real.exp (-(gaussianFaceCountingConstant * W)) ≤ (3 / 4 : ℝ) * E ∧
      (n : ℝ) ≤ Real.exp ((gaussianFaceCountingConstant / a) * (W + (3 / 4 : ℝ) * E)) := by
  let D := gaussianFaceCountingConstant
  let C := max 64 (4 / gaussianTailLowerConstant)
  let c := gaussianTailLowerConstant / 2
  let V := (3 / 4 : ℝ) * E
  have hc : 0 < c := div_pos gaussianTailLowerConstant_pos (by norm_num)
  have h144 : 144 + |Real.log c| ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 216 * C ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hV : 0 ≤ V := by positivity
  have hLog : Real.log 2 * E ≤ V := mul_le_mul_of_nonneg_right log_two_le_three_fourths hE
  constructor
  · calc
      _ ≤ Real.exp (Real.log c - 144 * W) := by
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_right h144 (zero_le_one.trans hw)
        have h₂ : |Real.log c| ≤ |Real.log c| * W := le_mul_of_one_le_right (abs_nonneg _) hw
        linarith only [h₁, h₂, neg_le_abs (Real.log c)]
      _ = c * Real.exp (-(144 * W)) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc]
      _ ≤ _ := hCost.trans hLog
  · have hCut : maximumCutoffConstant a ≤ C / a := by
      unfold maximumCutoffConstant
      apply max_le
      · exact div_le_div_of_nonneg_right (le_max_left _ _) ha.le
      · have hC₀ : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 64).trans (le_max_left _ _)
        exact (le_max_right _ _).trans ((le_div_iff₀ ha).mpr
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ hC₀))
    have hWV : 0 ≤ 216 * W + 32 * (Real.log 2 * E) := by
      have hLog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hW : 0 ≤ W := zero_le_one.trans hw
      positivity
    have hCW : 0 ≤ C / a := div_nonneg ((by norm_num : (0 : ℝ) ≤ 64).trans (le_max_left _ _)) ha.le
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [← Real.exp_log hnR]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (C / a) * (216 * W + 32 * (Real.log 2 * E)) :=
        hCount.trans (mul_le_mul_of_nonneg_right hCut hWV)
      _ ≤ (C / a) * (216 * (W + V)) := mul_le_mul_of_nonneg_left (by linarith) hCW
      _ = (216 * C / a) * (W + V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC ha.le)
        (add_nonneg (zero_le_one.trans hw) hV)

end

end ModerateDeviations
