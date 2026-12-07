import ModerateDeviations.BoundedSameSampleEntrywise
import ModerateDeviations.RangeRates

/-! Logarithmic rate substitutions for the bounded same-sample calibration. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1

noncomputable section

/-- Halving the nominal level costs at most a factor two in the logarithmic
scale. Both coordinate and sample-size logarithms are bounded by the original scale. -/
theorem boundedCalibrationLog_bounds {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    let H := rectangleLogScale n d α
    1 ≤ H ∧ dimensionLog d ≤ H ∧ dimensionLog n ≤ H ∧ rectangleLogScale n d (α / 2) ≤ 2 * H := by
  let H := rectangleLogScale n d α
  let z := Real.exp 1 * (n : ℝ) * (d : ℝ)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hz : 0 < z := by unfold z; positivity
  have hInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).mpr (by simpa using hα₁)
  have hLogD : dimensionLog d ≤ H := by
    simpa only [Nat.one_mul, Nat.cast_one] using copied_dimensionLog_le (k := 1) hn hd Nat.one_pos
      hα (by simpa using hInv)
  have hH : 1 ≤ H := (log_exp_mul_nat_ge_one hd).trans hLogD
  have hLogN : dimensionLog n ≤ H := by
    change Real.log (Real.exp 1 * (n : ℝ)) ≤ Real.log (z / α)
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ z := le_mul_of_one_le_right (by positivity) hD
      _ ≤ _ := (le_div_iff₀ hα).mpr (mul_le_of_le_one_right hz.le hα₁)
  refine ⟨hH, hLogD, hLogN, ?_⟩
  have hLogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    norm_num at h
    exact h
  change Real.log (z / (α / 2)) ≤ 2 * H
  rw [show z / (α / 2) = (z / α) * 2 by ring, Real.log_mul (div_pos hz hα).ne' (by norm_num)]
  change H + Real.log 2 ≤ 2 * H
  linarith

/-- The entrywise relative multiplier error is controlled by the fourth
root of the fifth logarithmic power, as in the first regime of Theorem 3.4. -/
theorem boundedCalibrationBootstrapRate_le {n d : ℕ} {B α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α ≤ 1) :
    let H := rectangleLogScale n d α
    let C := (8 * B + 304 * B ^ 2) * (2 * B + 1)
    unrestrictedGaussianComparisonConstant * (rectangleLogScale n d (α / 2) *
      Real.sqrt (4 * boundedMultiplierEntrywiseRadius B n d (4 * H))) ≤
        (4 * unrestrictedGaussianComparisonConstant * Real.sqrt C * Real.sqrt (Real.sqrt 5)) *
          Real.sqrt (Real.sqrt (H ^ 5 / (n : ℝ))) := by
  let H := rectangleLogScale n d α
  let C := (8 * B + 304 * B ^ 2) * (2 * B + 1)
  let L := signedContrastLogScale d (4 * H)
  let v := H / (n : ℝ)
  let M := unrestrictedGaussianComparisonConstant
  obtain ⟨hH, hDim, _, hHalf⟩ := boundedCalibrationLog_bounds hn hd hα hα₁
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hC : 0 ≤ C := by unfold C; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hM : 0 ≤ M := zero_le_one.trans one_le_unrestrictedGaussianComparisonConstant
  have hL : L ≤ 5 * H := by
    change dimensionLog d + 4 * H ≤ 5 * H
    linarith only [hDim]
  have hDiv : L / (n : ℝ) ≤ 5 * v := by
    unfold v
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hL (Nat.cast_nonneg _)
  have hCount : Real.sqrt (4 * boundedMultiplierEntrywiseRadius B n d (4 * H)) ≤
      Real.sqrt (4 * C * Real.sqrt (5 * v)) := by
    apply Real.sqrt_le_sqrt
    unfold boundedMultiplierEntrywiseRadius
    change 4 * (C * Real.sqrt (L / (n : ℝ))) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDiv) (by positivity)
  have hSplit : Real.sqrt (4 * C * Real.sqrt (5 * v)) =
      (2 * Real.sqrt C * Real.sqrt (Real.sqrt 5)) * Real.sqrt (Real.sqrt v) := by
    rw [Real.sqrt_mul (show 0 ≤ 5 by norm_num), Real.sqrt_mul (show 0 ≤ 4 * C by positivity),
      Real.sqrt_mul (show 0 ≤ 4 by norm_num), Real.sqrt_mul (Real.sqrt_nonneg 5)]
    norm_num
    ring
  have hGroup : H * Real.sqrt (Real.sqrt v) = Real.sqrt (Real.sqrt (H ^ 5 / (n : ℝ))) := by
    rw [show H ^ 5 / (n : ℝ) = H ^ 4 * v by unfold v; ring, Real.sqrt_mul (pow_nonneg hH₀ 4),
      show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hH₀]
  calc
    _ ≤ M * ((2 * H) * Real.sqrt (4 * C * Real.sqrt (5 * v))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hHalf hCount (Real.sqrt_nonneg _) (by positivity)) hM
    _ = _ := by
      rw [hSplit, ← hGroup]
      change M * (2 * H * (2 * Real.sqrt C * Real.sqrt (Real.sqrt 5) * Real.sqrt (Real.sqrt v))) =
        4 * M * Real.sqrt C * Real.sqrt (Real.sqrt 5) * (H * Real.sqrt (Real.sqrt v))
      ring

/-- At half the nominal level the bounded sampling rate is controlled by
the same fifth-power condition used for the conditional comparison. -/
theorem boundedCalibrationSamplingRate_le {n d : ℕ} {B α g : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d)) :
    let H := rectangleLogScale n d α
    boundedRelativeRate n d B g (α / 2) * Real.sqrt (dimensionLog n) ≤
      (4 * B * Real.sqrt 8) * Real.sqrt (H ^ 5 / (n : ℝ)) := by
  let H := rectangleLogScale n d α
  let H₂ := rectangleLogScale n d (α / 2)
  let ℓ := dimensionLog n
  obtain ⟨hH, _, hℓle, hH₂⟩ := boundedCalibrationLog_bounds hn hd hα hα₁
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hHalf : 0 < α / 2 := by positivity
  have hHalf₁ : α / 2 ≤ 1 := by linarith
  have hH₂₀ : 0 ≤ H₂ := zero_le_one.trans (boundedCalibrationLog_bounds hn hd hHalf hHalf₁).1
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hPow : H₂ ^ 3 * ℓ ≤ 8 * H ^ 5 := calc
    _ ≤ (2 * H) ^ 3 * H := mul_le_mul (pow_le_pow_left₀ hH₂₀ hH₂ 3) hℓle hℓ (by positivity)
    _ = 8 * H ^ 4 := by ring
    _ ≤ _ := by
      rw [show H ^ 5 = H ^ 4 * H by ring]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hH) (by norm_num)
  calc
    _ ≤ 4 * B * Real.sqrt (H₂ ^ 3 * ℓ / (n : ℝ)) :=
      boundedRelativeRate_mul_sqrt_le hn hd hHalf hHalf₁ hB hℓ hg
    _ ≤ 4 * B * Real.sqrt (8 * H ^ 5 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hPow (Nat.cast_nonneg _)))
        (by positivity)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_mul (show 0 ≤ (8 : ℝ) by norm_num)]
      ring

/-- Choosing confidence exponent four times the original logarithmic scale
makes the exceptional probability negligible after division by the nominal level. -/
theorem boundedCalibration_exception_relative_le {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    2 * Real.exp (-(4 * rectangleLogScale n d α)) / α ≤ 2 / (n : ℝ) ^ 2 := by
  let H := rectangleLogScale n d α
  let z := Real.exp 1 * (n : ℝ) * (d : ℝ)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hN
  have hz : 0 < z := by unfold z; positivity
  have hNz : (n : ℝ) ≤ z := calc
    _ ≤ Real.exp 1 * (n : ℝ) := le_mul_of_one_le_left hN₀.le (Real.one_le_exp zero_le_one)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hD
  have hexp : Real.exp (-H) ≤ α / (n : ℝ) := by
    change Real.exp (-Real.log (z / α)) ≤ _
    rw [Real.exp_neg, Real.exp_log (div_pos hz hα), inv_div]
    exact div_le_div_of_nonneg_left hα.le hN₀ hNz
  have hPow : Real.exp (-(4 * H)) ≤ (α / (n : ℝ)) ^ 4 := by
    rw [show -(4 * H) = (4 : ℕ) * (-H) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp 4
  have hα3 : α ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hα.le hα₁ 3
  calc
    _ ≤ 2 * (α / (n : ℝ)) ^ 4 / α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) hα.le
    _ = 2 * α ^ 3 / ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) := by field_simp [hα.ne', hN₀.ne']; ring
    _ ≤ _ := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hN₀)).mpr
        (mul_le_mul_of_nonneg_left (hα3.trans (one_le_pow₀ hN)) (by norm_num))) (sq_nonneg _)

/-- Both sample-covariance smallness conditions follow from the fifth-power
logarithmic rate. -/
theorem boundedCalibrationConfidence_le {n d : ℕ} {B α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α ≤ 1) :
    let H := rectangleLogScale n d α
    let C := (8 * B + 304 * B ^ 2) * (2 * B + 1)
    signedContrastLogScale d (4 * H) ≤ 5 * H ^ 5 ∧
      boundedMultiplierEntrywiseRadius B n d (4 * H) ≤ C * Real.sqrt (5 * (H ^ 5 / (n : ℝ))) := by
  let H := rectangleLogScale n d α
  let C := (8 * B + 304 * B ^ 2) * (2 * B + 1)
  obtain ⟨hH, hD, _, _⟩ := boundedCalibrationLog_bounds hn hd hα hα₁
  have hL : signedContrastLogScale d (4 * H) ≤ 5 * H := by
    change dimensionLog d + 4 * H ≤ 5 * H
    linarith only [hD]
  have hPow : H ≤ H ^ 5 := by
    rw [show H ^ 5 = H * H ^ 4 by ring]
    exact le_mul_of_one_le_right (zero_le_one.trans hH) (one_le_pow₀ hH)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left hPow (by norm_num : (0 : ℝ) ≤ 5))
  refine ⟨hL', ?_⟩
  change C * Real.sqrt (signedContrastLogScale d (4 * H) / (n : ℝ)) ≤ _
  rw [← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL' (Nat.cast_nonneg _))) (by unfold C; positivity)

end

end ModerateDeviations
