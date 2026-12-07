import ModerateDeviations.BoundedBridgeVariants
import ModerateDeviations.MaximumReduction
import ModerateDeviations.RangeRates
import ModerateDeviations.SelfNormalizedRelative

/-! The bounded prescribed-tail multiplier range. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

open Filter
open scoped Topology

/-- The bounded radius tends to zero under the printed cubic logarithmic criterion. -/
theorem boundedBridgeRate_tendsto_zero {d : ℕ → ℕ} {α : ℕ → ℝ}
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hCube : Tendsto (fun n => rectangleLogScale n (d n) (α n) ^ 3 * dimensionLog n / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => boundedBridgeRate n (d n) (α n)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hPow : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
    simpa only [one_div] using hPow.inv_tendsto_atTop
  have hSum := hCube.sqrt.add hInv
  rw [Real.sqrt_zero, zero_add] at hSum
  refine hSum.congr' ?_
  filter_upwards [hInputs, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  obtain ⟨hd, hα, hα₁⟩ := hn
  have hOne : (1 : ℝ) ≤ 1 / α n := (le_div_iff₀ hα).2 (by simpa only [one_mul] using hα₁)
  let H := rectangleLogScale n (d n) (α n)
  have hH : 0 ≤ H := zero_le_one.trans
    (replicated_log_confidence_bounds hn₂ hd (k := 1) (by decide) hα hα₁
      (by simpa only [Nat.cast_one] using hOne)).1
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans
    (log_exp_mul_nat_ge_one ((by decide : 0 < (2 : ℕ)).trans_le hn₂))
  change Real.sqrt (H ^ 3 * dimensionLog n / (n : ℝ)) + 1 / (n : ℝ) ^ 2 =
    H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ) + 1 / (n : ℝ) ^ 2
  rw [Real.sqrt_div (mul_nonneg (pow_nonneg hH _) hℓ), Real.sqrt_mul (pow_nonneg hH 3),
    show H ^ 3 = H ^ 2 * H by ring, Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]

/-- The convergence in probability is uniform over the laws, prescribed
rectangles and multiplier variants at each sample size and tail level. -/
theorem eventually_boundedMultiplier_bridge_relative {D : ℕ → ℕ} {α : ℕ → ℝ}
    {B ε β : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hβ : 0 < β)
    (hInputs : ∀ᶠ n in atTop, 0 < D n ∧ 0 < α n ∧ α n ≤ 1)
    (hCube : Tendsto (fun n => rectangleLogScale n (D n) (α n) ^ 3 * dimensionLog n / (n : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (D n)) (h : Observations μ X),
        (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
        ∀ (c s : Bool) (A : ClosedRectangle (D n)),
          α n ≤ gaussianExitProbability h.gaussianTarget A →
          μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
            gaussianExitProbability h.gaussianTarget A - 1|} ≤ β := by
  let C := 768 * (12 * intrinsicUniversalConstant * B + 268 + 128 * B)
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hRate := boundedBridgeRate_tendsto_zero hInputs hCube
  have hSmall : 0 < 1 / (128 * (B + 1)) := by positivity
  have hErr : Tendsto (fun n => C * boundedBridgeRate n (D n) (α n) / δ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hRate.const_mul C).div_const (δ ^ 2)
  filter_upwards [hInputs, hRate.eventually_le_const hSmall, hErr.eventually_le_const hβ] with n hn hS hE
  intro Ω _ μ _ X h hBound c s A hTail
  have hEvent : {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ⊆
      {ω | δ < |multiplierConditionalExit c s X A.carrier ω /
        gaussianExitProbability h.gaussianTarget A - 1|} := by
    intro ω hω
    change ε < _ at hω
    change δ < _
    exact lt_of_le_of_lt (show δ ≤ ε from min_le_left _ _) hω
  refine (measureReal_mono (μ := μ) hEvent).trans
    ((boundedMultiplier_bridge_paper_rate h hBound c s hn.2.1 hn.2.2 hTail hδ (min_le_right _ _) hS).trans ?_)
  rw [← mul_assoc]
  exact hE

/-- The bounded multiplier estimates the actual ordinary or self-normalized
sampling exit, uniformly in probability at prescribed rectangles. -/
theorem eventually_boundedMultiplier_bridge_sampling_relative {D : ℕ → ℕ} {α : ℕ → ℝ}
    {B ε β : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hβ : 0 < β)
    (hInputs : ∀ᶠ n in atTop, 0 < D n ∧ 0 < α n ∧ α n ≤ 1)
    (hCube : Tendsto (fun n => rectangleLogScale n (D n) (α n) ^ 3 * dimensionLog n / (n : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (D n)) (h : Observations μ X),
        (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
        ∀ (c s : Bool) (statistic : MaximumStatistic) (A : ClosedRectangle (D n)),
          α n ≤ gaussianExitProbability h.gaussianTarget A →
          0 < exitProbability μ (statistic.vector X) A ∧
          μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
            exitProbability μ (statistic.vector X) A - 1|} ≤ β := by
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hSmall : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : 4 * δ ≤ ε := by linarith only [min_le_left (ε / 4) (1 / 2)]
  let V (n : ℕ) := 4 * B * Real.sqrt (rectangleLogScale n (D n) (α n) ^ 3 * dimensionLog n / (n : ℝ))
  let J (n : ℕ) := ((n : ℝ) ^ 2)⁻¹
  let C := selfNormalizedComparisonConstant
  have hC : 0 < C := by
    dsimp [C, selfNormalizedComparisonConstant]
    linarith only [intrinsicUniversalConstant_pos]
  have hI : intrinsicUniversalConstant ≤ C := by dsimp [C, selfNormalizedComparisonConstant]; linarith
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa only [V, Real.sqrt_zero, mul_zero] using hCube.sqrt.const_mul (4 * B)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop (𝓝 0) := by
    exact ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat).inv_tendsto_atTop
  have hCJ : Tendsto (fun n => (16 * C) * (V n + J n)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hV.add hJ).const_mul (16 * C)
  have hCV : Tendsto (fun n => C * V n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hV.const_mul C
  filter_upwards [hInputs, eventually_boundedMultiplier_bridge_relative hB hδ hβ hInputs hCube,
    hV.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32),
    hCV.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hCJ.eventually_le_const hδ] with n hn hBoot hVsmall hCVsmall hErr
  intro Ω _ μ _ X h hBound c s statistic A hTail
  let p := gaussianExitProbability h.gaussianTarget A
  let b := exitProbability μ (statistic.vector X) A
  let ρ := boundedRelativeRate n (D n) B h.gaussianWidth (α n) * Real.sqrt (dimensionLog n)
  have hp : 0 < p := hn.2.1.trans_le hTail
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hρ := boundedRelativeRate_mul_sqrt_le hn₁ hn.1 hn.2.1 hn.2.2 hB
    (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.pos_of_ne_zero (by omega : n ≠ 0))))
    h.gaussianWidth_le_dimension_cap
  have hρC : C * ρ ≤ C * V n := mul_le_mul_of_nonneg_left hρ hC.le
  have hρ₀ : 0 ≤ ρ := by
    have hg : 0 ≤ h.gaussianWidth := gaussianMaximumMean_nonneg _
    have hH : 0 ≤ rectangleLogScale n (D n) (α n) := by
      have hOne : (1 : ℝ) ≤ 1 / α n := (le_div_iff₀ hn.2.1).2 (by simpa using hn.2.2)
      exact zero_le_one.trans (replicated_log_confidence_bounds h.sampleSize hn.1 (k := 1)
        (by decide) hn.2.1 hn.2.2 (by simpa only [Nat.cast_one] using hOne)).1
    dsimp [ρ, boundedRelativeRate, tailAdjustedWidth]
    positivity
  have hDet : |b / p - 1| ≤ δ := by
    cases statistic with
    | ordinary =>
      have hSmall' : intrinsicUniversalConstant * ρ ≤ 1 / 8 :=
        (mul_le_mul_of_nonneg_right hI hρ₀).trans (hρC.trans hCVsmall)
      have ho := boundedOrdinary_relative h hBound A hn.2.1 hTail hSmall'
      change |exitProbability μ (ordinarySum X) A / p - 1| ≤ δ
      refine ho.trans ?_
      calc
        _ ≤ 16 * (C * V n) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hI hρ₀).trans hρC) (by norm_num)
        _ ≤ (16 * C) * (V n + J n) := by
          have h := mul_nonneg hC.le (show 0 ≤ J n by dsimp [J]; positivity)
          nlinarith only [h]
        _ ≤ _ := hErr
    | selfNormalized =>
      have hSn := boundedSelfNormalized_relative h hBound A hn.2.1 hTail
        ⟨hρ.trans hVsmall, hρC.trans hCVsmall⟩
      change |exitProbability μ (selfNormalizedSum X) A / p - 1| ≤ δ
      exact hSn.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hρ _)
        (by positivity : 0 ≤ 16 * C)).trans hErr)
  have hb : 0 < b := (abs_div_sub_one_le_of_common_tail hp hSmall
    (show |p / p - 1| ≤ δ by simpa [hp.ne'] using hδ.le) hDet).1
  have hEvent : {ω | ε < |multiplierConditionalExit c s X A.carrier ω / b - 1|} ⊆
      {ω | δ < |multiplierConditionalExit c s X A.carrier ω / p - 1|} := by
    intro ω hω
    change ε < _ at hω
    change δ < _
    exact lt_of_not_ge fun hGood =>
      (not_le_of_gt hω) ((abs_div_sub_one_le_of_common_tail hp hSmall hGood hDet).2.trans hδε)
  exact ⟨hb, (measureReal_mono (μ := μ) hEvent).trans (hBoot Ω μ X h hBound c s A hTail)⟩

end

end ModerateDeviations
