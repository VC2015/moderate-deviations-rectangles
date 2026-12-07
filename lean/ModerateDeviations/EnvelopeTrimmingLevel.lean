import ModerateDeviations.MaximumReduction
import ModerateDeviations.EnvelopeTruncation
import ModerateDeviations.BoundedRelative
import Mathlib.Probability.Moments.SubGaussian

/-! Calibration of the single Gaussian tails used for threshold trimming. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped NNReal

noncomputable section

private theorem scalarGaussian_upperTail_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real (Set.Ioi x) ≤ Real.exp (-x ^ 2 / 2) := by
  have h : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    constructor
    · intro t
      apply mgf_pos_iff.mp
      rw [standardRealGaussian_mgf]
      positivity
    · intro t
      rw [standardRealGaussian_mgf]
      norm_num
  have hTail : (gaussianReal 0 1).real {z | x ≤ z} ≤ Real.exp (-x ^ 2 / 2) := by
    simpa only [NNReal.coe_one, mul_one, id_eq] using h.measure_ge_le hx
  exact (measureReal_mono (fun z hz => (show x < z from hz).le)
    (measure_ne_top (gaussianReal 0 1) _)).trans hTail

/-- At the trimming threshold, the one-face Gaussian level is below the
original nominal level, while its rectangle log scale is within a universal
factor of the original log scale. Its contribution after a union over the
original coordinates is at most α/n². -/
theorem envelopeTrimming_oneFace_level {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    let H := rectangleLogScale n d α
    let v := Real.sqrt (8 * H)
    let p := (gaussianReal 0 1).real (Set.Ioi v)
    let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
    0 < p ∧ p ≤ α ∧ (d : ℝ) * p ≤ α / (n : ℝ) ^ 2 ∧
      H ≤ rectangleLogScale n d p ∧
      rectangleLogScale n d p ≤ (19 + |Real.log C|) * H := by
  let H := rectangleLogScale n d α
  let v := Real.sqrt (8 * H)
  let p := (gaussianReal 0 1).real (Set.Ioi v)
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  let E := Real.exp 1 * (n : ℝ) * (d : ℝ)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hd₀ : (0 : ℝ) < d := zero_lt_one.trans_le hd₁
  have hE : 0 < E := by dsimp [E]; positivity
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hEH : Real.log E ≤ H := Real.log_le_log hE
    (by exact (le_div_iff₀ hα).mpr (mul_le_of_le_one_right hE.le hα₁))
  have hH : 1 ≤ H := by
    have h1 : Real.exp 1 ≤ E := by
      dsimp only [E]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hn₁ (Real.exp_nonneg 1)).trans
          (le_mul_of_one_le_right (by positivity) hd₁)
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos 1) h1).trans hEH
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv₂ : v ^ 2 = 8 * H := Real.sq_sqrt (by positivity)
  have hp : 0 < p := by
    have hLower := GenericChaining.standardGaussian_upper_tail_exp_lower_bound
      (show 0 ≤ v + 1 by positivity)
    have hC : 0 < C := by dsimp [C]; positivity
    exact (mul_pos hC (Real.exp_pos _)).trans_le (hLower.trans
      (measureReal_mono (Set.Ici_subset_Ioi.mpr (by linarith)) (measure_ne_top _ _)))
  have hpUpper : p ≤ Real.exp (-4 * H) := by
    have ht := scalarGaussian_upperTail_le_exp hv
    rw [hv₂, show -(8 * H) / 2 = -4 * H by ring] at ht
    exact ht
  have hRho : Real.exp (-H) ≤ α / ((n : ℝ) * d) := by
    dsimp only [H, rectangleLogScale]
    rw [Real.exp_neg, Real.exp_log (div_pos hE hα), inv_div]
    exact div_le_div_of_nonneg_left hα.le (by positivity : 0 < (n : ℝ) * d)
      (by dsimp [E]; rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) he)
  have hpSq : p ≤ (α / ((n : ℝ) * d)) ^ 2 := by
    calc
      p ≤ Real.exp (-4 * H) := hpUpper
      _ ≤ Real.exp (-H + -H) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-H) ^ 2 := by rw [Real.exp_add, pow_two]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hRho 2
  have hMass : (d : ℝ) * p ≤ α / (n : ℝ) ^ 2 := by
    calc
      _ ≤ (d : ℝ) * (α / ((n : ℝ) * d)) ^ 2 :=
        mul_le_mul_of_nonneg_left hpSq hd₀.le
      _ = α ^ 2 / ((n : ℝ) ^ 2 * d) := by
        field_simp [hn₀.ne', hd₀.ne']
        ring
      _ ≤ _ := by
        rw [mul_comm ((n : ℝ) ^ 2), ← div_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply (div_le_iff₀ hd₀).mpr
        exact (pow_two α ▸ (mul_le_mul_of_nonneg_left hα₁ hα.le :
          α * α ≤ α * 1)).trans (mul_le_mul_of_nonneg_left hd₁ hα.le)
  have hpα : p ≤ α :=
    (le_mul_of_one_le_left hp.le hd₁).trans (hMass.trans
      (div_le_self hα.le (one_le_pow₀ hn₁)))
  have hLower : H ≤ rectangleLogScale n d p := Real.log_le_log (div_pos hE hα)
    (div_le_div_of_nonneg_left hE.le hp hpα)
  have hTailCost := log_inv_standardUpperTail_le hv
  change Real.log (1 / p) ≤ -Real.log C + (v + 1) ^ 2 at hTailCost
  have hAbs : -Real.log C ≤ |Real.log C| * H :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) hH)
  have hV : (v + 1) ^ 2 ≤ 18 * H := by nlinarith only [hv₂, sq_nonneg (v - 1), hH]
  have hLogP : rectangleLogScale n d p = Real.log E + Real.log (1 / p) := by
    dsimp only [rectangleLogScale, E]
    rw [Real.log_div hE.ne' hp.ne', one_div, Real.log_inv, sub_eq_add_neg]
  refine ⟨hp, hpα, hMass, hLower, ?_⟩
  rw [hLogP]
  nlinarith only [hEH, hTailCost, hAbs, hV]

/-- A bounded change of the logarithmic level preserves the balanced
truncation rate, with an explicit factor. -/
theorem envelopeTruncation_balance_le_of_logScale {N H H' ell q M : ℝ}
    (hN : 0 < N) (hH : 0 < H) (hell : 0 < ell) (hq : 0 < q)
    (hM : 1 ≤ M) (hHH' : H ≤ H') (hBound : H' ≤ M * H) :
    Real.sqrt (N * H') * envelopeTruncationCutoff N H' ell q ^ (1 - q) ≤
      M ^ 2 * (Real.sqrt (N * H) * envelopeTruncationCutoff N H ell q ^ (1 - q)) := by
  have hH' : 0 < H' := hH.trans_le hHH'
  have hℓ : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
  have hT : 0 < envelopeTruncationCutoff N H ell q := envelopeTruncationCutoff_pos hN hH hell
  have hT' : 0 < envelopeTruncationCutoff N H' ell q := envelopeTruncationCutoff_pos hN hH' hell
  have hCutoff : envelopeTruncationCutoff N H' ell q ≤ envelopeTruncationCutoff N H ell q := by
    unfold envelopeTruncationCutoff
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hN.le
      (mul_pos hH hℓ) (mul_le_mul_of_nonneg_right hHH' hℓ.le)) (by positivity)
  have hSqrt : Real.sqrt H' ≤ M * Real.sqrt H := by
    calc
      _ ≤ Real.sqrt (M * H) := Real.sqrt_le_sqrt hBound
      _ ≤ _ := by
        rw [Real.sqrt_mul (zero_le_one.trans hM)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hM,
          by nlinarith [mul_nonneg (zero_le_one.trans hM) (sub_nonneg.mpr hM)]⟩)
          (Real.sqrt_nonneg _)
  rw [envelopeTruncation_balance hN hH' hell hq, envelopeTruncation_balance hN hH hell hq]
  calc
    _ ≤ envelopeTruncationCutoff N H ell q * (M * H) * (M * Real.sqrt H) *
        Real.sqrt ell / Real.sqrt N := by gcongr
    _ = _ := by ring

end

end ModerateDeviations
