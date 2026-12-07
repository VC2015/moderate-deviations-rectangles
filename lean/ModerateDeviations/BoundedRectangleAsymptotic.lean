import ModerateDeviations.FixedGapRelative
import ModerateDeviations.RangeRates

/-! The bounded rectangle ranges in Table 1A for the actual sampling laws. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

universe u

noncomputable section

private theorem cubicRectangleRate_tendsto_zero
    {H L : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < L n)
    (hScale : H =o[atTop] fun n => ((n : ℝ) / L n) ^ (1 / 3 : ℝ)) :
    Tendsto (fun n => H n ^ 3 * L n / (n : ℝ)) atTop (𝓝 0) := by
  have h := hScale.tendsto_div_nhds_zero.pow 3
  rw [zero_pow (by decide : 3 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [hL, eventually_gt_atTop (0 : ℕ)] with n hLn hn
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDenom : (((n : ℝ) / L n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) / L n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hnReal.le hLn.le)]
    norm_num
  rw [div_pow, hDenom, div_div_eq_mul_div]

private theorem boundedRectangle_inverseSquare_tendsto_zero :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0)] using hInv.pow 2

/-- Under the unrestricted bounded rectangle range in Table 1A, both relative
errors vanish uniformly over the bounded laws and eligible rectangles. -/
theorem eventually_bounded_rectangle_relative {d : ℕ → ℕ} {α : ℕ → ℝ} {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => ((n : ℝ) / dimensionLog n) ^ (1 / 3 : ℝ)) :
    ∀ᶠ n in atTop, ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
        |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε ∧
        |exitProbability μ (selfNormalizedSum X) A /
          gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  let r (n : ℕ) := 4 * B *
    Real.sqrt (rectangleLogScale n (d n) (α n) ^ 3 * dimensionLog n / (n : ℝ))
  have hL : ∀ᶠ n : ℕ in atTop, 0 < dimensionLog n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun _ hn => zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (cubicRectangleRate_tendsto_zero hL hScale).sqrt.const_mul (4 * B)
  have hOrd : Tendsto (fun n => intrinsicUniversalConstant * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul intrinsicUniversalConstant
  have hSelf : Tendsto (fun n => selfNormalizedComparisonConstant * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul selfNormalizedComparisonConstant
  have hSelfError : Tendsto (fun n => (16 * selfNormalizedComparisonConstant) *
      (r n + ((n : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (hr.add boundedRectangle_inverseSquare_tendsto_zero).const_mul
        (16 * selfNormalizedComparisonConstant)
  filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ),
    hr.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32),
    hOrd.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hSelf.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    (hOrd.const_mul 16).eventually_le_const (by simpa only [mul_zero] using hε),
    hSelfError.eventually_le_const hε] with n hInput hn hSmall hOrdSmall hSelfSmall hErrW hErrT
  intro Ω _ μ _ X h hEnv A hTail
  obtain ⟨hd, hα, hα₁⟩ := hInput
  have hBound := boundedRelativeRate_mul_sqrt_le hn hd hα hα₁ hB
    (zero_le_one.trans (log_exp_mul_nat_ge_one hn)) h.gaussianWidth_le_dimension_cap
  have hOrdBound := mul_le_mul_of_nonneg_left hBound intrinsicUniversalConstant_pos.le
  have hSelfPos : 0 ≤ selfNormalizedComparisonConstant :=
    add_nonneg intrinsicUniversalConstant_pos.le (by norm_num)
  have hSelfBound := mul_le_mul_of_nonneg_left hBound hSelfPos
  refine ⟨(boundedOrdinary_relative h hEnv A hα hTail (hOrdBound.trans hOrdSmall)).trans ?_,
    (boundedSelfNormalized_relative h hEnv A hα hTail
      ⟨hBound.trans hSmall, hSelfBound.trans hSelfSmall⟩).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hOrdBound (by norm_num)).trans hErrW
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right hBound _) (by positivity)).trans hErrT

/-- Under the fixed-gap bounded rectangle range in Table 1A, both relative
errors vanish uniformly over the bounded laws and eligible rectangles. -/
theorem eventually_bounded_rectangle_relative_of_oneSidedGap {d : ℕ → ℕ} {α : ℕ → ℝ}
    {B c ε : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ)) :
    ∀ᶠ n in atTop, ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      c ≤ oneSidedGap (correlation μ X) →
      ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
        |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε ∧
        |exitProbability μ (selfNormalizedSum X) A /
          gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  let r (n : ℕ) := 4 * B * Real.sqrt (rectangleLogScale n (d n) (α n) ^ 3 / (n : ℝ))
  have hL : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) < 1 := Eventually.of_forall fun _ => zero_lt_one
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [div_one, mul_one, Real.sqrt_zero, mul_zero] using
      (cubicRectangleRate_tendsto_zero hL (by simpa only [div_one] using hScale)).sqrt.const_mul (4 * B)
  let C := oneSidedAdditiveConstant c
  have hOrd : Tendsto (fun n => C * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul C
  have hSelf : Tendsto (fun n => (C + 65) * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul (C + 65)
  have hSelfError : Tendsto (fun n => (16 * (C + 65)) *
      (r n + ((n : ℝ) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (hr.add boundedRectangle_inverseSquare_tendsto_zero).const_mul (16 * (C + 65))
  filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ),
    hr.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32),
    hOrd.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hSelf.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    (hOrd.const_mul 16).eventually_le_const (by simpa only [mul_zero] using hε),
    hSelfError.eventually_le_const hε] with n hInput hn hSmall hOrdSmall hSelfSmall hErrW hErrT
  intro Ω _ μ _ X h hEnv hGap A hTail
  obtain ⟨hd, hα, hα₁⟩ := hInput
  have hBound : boundedRelativeRate n (d n) B h.gaussianWidth (α n) ≤ r n := by
    simpa only [Real.sqrt_one, mul_one, r] using boundedRelativeRate_mul_sqrt_le
      hn hd hα hα₁ hB (L := 1) zero_le_one h.gaussianWidth_le_dimension_cap
  have hC : 0 ≤ C := (oneSidedAdditiveConstant_pos c).le
  have hOrdBound := mul_le_mul_of_nonneg_left hBound hC
  have hSelfBound := mul_le_mul_of_nonneg_left hBound (show 0 ≤ C + 65 by positivity)
  refine ⟨(boundedOrdinary_relative_of_oneSidedGap h hc hGap hEnv hα
      (hOrdBound.trans hOrdSmall) A hTail).trans ?_,
    (boundedSelfNormalized_relative_of_oneSidedGap h hc hGap hEnv hα
      ⟨hBound.trans hSmall, hSelfBound.trans hSelfSmall⟩ A hTail).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hOrdBound (by norm_num)).trans hErrW
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right hBound _) (by positivity)).trans hErrT

end

end ModerateDeviations
