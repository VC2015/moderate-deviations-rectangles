import ModerateDeviations.BoundedCalibrationRange
import ModerateDeviations.BoundedMultiplierRelative
import ModerateDeviations.BoundedRectangleAsymptotic
import ModerateDeviations.MultiplierQuantileDomain

/-! Same-sample relative size at a fixed one-sided correlation gap. -/

namespace ModerateDeviations

open MeasureTheory Filter RectangleCLT RectangleCLTArxivV1
open scoped Asymptotics Topology

noncomputable section

private theorem fixedGapCalibration_rate_bound {n d : ℕ} {α g : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d)) :
    let H := rectangleLogScale n d α
    let u := 2 * rectangleLogScale n 1 α
    1 ≤ u ∧ multiplierOneSidedRate n d g (α / 2) u ≤
      8 * Real.sqrt 3 * Real.sqrt (H ^ 3 / (n : ℝ)) + ((n : ℝ) ^ 2)⁻¹ := by
  intro H u
  let H' := rectangleLogScale n d (α / 2)
  let L := signedContrastLogScale d u
  obtain ⟨hH, hD, _, hHalf⟩ := boundedCalibrationLog_bounds hn hd hα hα₁
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hα' : 0 < α / 2 := by positivity
  have hα'₁ : α / 2 ≤ 1 := by linarith only [hα₁]
  have hH'₀ : 0 ≤ H' := zero_le_one.trans (boundedCalibrationLog_bounds hn hd hα' hα'₁).1
  have hu : 1 ≤ u := by
    have h := (boundedCalibrationLog_bounds (d := 1) hn Nat.one_pos hα hα₁).1
    dsimp only [u]
    linarith only [h]
  have hU : rectangleLogScale n 1 α ≤ H := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [rectangleLogScale, Nat.cast_one, mul_one, H]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hd₁) hα.le)
  have hL : L ≤ 3 * H := by
    change dimensionLog d + 2 * rectangleLogScale n 1 α ≤ 3 * H
    linarith only [hU, hD]
  have hWidth := tailAdjustedWidth_le_width_cap hn hd hα' hα'₁ hg
  refine ⟨hu, ?_⟩
  unfold multiplierOneSidedRate
  change tailAdjustedWidth g (α / 2) * Real.sqrt (H' * L / (n : ℝ)) + _ ≤ _
  rw [mul_div_assoc, Real.sqrt_mul hH'₀, one_div]
  refine add_le_add_right ((mul_le_mul_of_nonneg_right hWidth (by positivity)).trans ?_) _
  calc
    _ = 4 * (Real.sqrt H') ^ 2 * Real.sqrt (L / (n : ℝ)) := by ring
    _ = 4 * H' * Real.sqrt (L / (n : ℝ)) := by rw [Real.sq_sqrt hH'₀]
    _ ≤ (4 * (2 * H)) * Real.sqrt ((3 * H) / (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hHalf (by norm_num))
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL (Nat.cast_nonneg _)))
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
        show H ^ 3 = H ^ 2 * H by ring, mul_div_assoc, Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH₀]
      ring

/-- The confidence choice used in the same-sample proof makes the exceptional
probability divided by the nominal level at most twice the inverse sample square. -/
theorem sameSample_confidence_exception_bound {n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hα₁ : α ≤ 1) :
    2 * Real.exp (-(2 * rectangleLogScale n 1 α)) / α ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := by
  let D := Real.exp 1 * (n : ℝ)
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD : 0 < D := by dsimp only [D]; positivity
  have hNle : (n : ℝ) ≤ D := by
    have hExp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    simpa only [one_mul, D] using mul_le_mul_of_nonneg_right hExp hN.le
  have hEq : Real.exp (-(2 * rectangleLogScale n 1 α)) = (α / D) ^ 2 := by
    have hExp : Real.exp (2 * rectangleLogScale n 1 α) = (D / α) ^ 2 := by
      simpa only [rectangleLogScale, Nat.cast_one, mul_one, Nat.cast_ofNat, D,
        Real.exp_log (div_pos hD hα)] using Real.exp_nat_mul (Real.log (D / α)) 2
    rw [Real.exp_neg, hExp, ← inv_pow, inv_div]
  rw [hEq]
  calc
    _ = 2 * α / D ^ 2 := by field_simp [hα.ne', hD.ne']; ring
    _ ≤ 2 * α / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hN.le hNle _)
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith only [hα₁]) (by positivity)

set_option maxHeartbeats 1200000 in
/-- The second regime of Theorem 3.4 for the ordinary real-line conditional
quantile. The same event controls each covered bootstrap rectangle. -/
theorem eventually_bounded_same_sample_relative_real_quantile_of_oneSidedGap
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      c ≤ oneSidedGap (correlation μ X) →
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ (statistic : MaximumStatistic) (kind : MaximumKind),
        let standardized := match statistic with
          | .ordinary => false
          | .selfNormalized => true
        let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
        |μ.real {ω | sInf {x | tail ω x ≤ α n} <
          kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε := by
  let H (n : ℕ) := rectangleLogScale n (d n) (α n)
  let u (n : ℕ) := 2 * rectangleLogScale n 1 (α n)
  let Λ := multiplierOneSidedConstant B c (fixedGapSignedContrastGaussianConstant c)
  have hΛ : 0 ≤ Λ := by
    have hC := fixedGapSignedContrastGaussianConstant_nonneg c
    unfold Λ multiplierOneSidedConstant
    positivity
  let slack := min (ε / 8) (1 / 8)
  have hSlack : 0 < slack := lt_min (by positivity) (by norm_num)
  have hHalfInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n / 2 ∧ α n / 2 ≤ 1 :=
    hInputs.mono fun _ ⟨hd, hα, hα₁⟩ => ⟨hd, by positivity, by linarith only [hα₁]⟩
  have hHalfGrowth : (fun n => rectangleLogScale n (d n) (α n / 2)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro e he
    filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ), hGrowth.bound
      (show 0 < e / 2 by positivity)] with n hInput hn hBound
    obtain ⟨hd, hα, hα₁⟩ := hInput
    have hαOne : α n ≤ 1 := hα₁.trans (by norm_num)
    obtain ⟨hH, _, _, hHalf⟩ := boundedCalibrationLog_bounds hn hd hα hαOne
    have hHalf₀ := zero_le_one.trans (boundedCalibrationLog_bounds
      hn hd (show 0 < α n / 2 by positivity) (show α n / 2 ≤ 1 by linarith only [hαOne])).1
    rw [Real.norm_of_nonneg hHalf₀]
    have h := mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.norm_of_nonneg (zero_le_one.trans hH)] at h
    exact hHalf.trans (h.trans_eq (by ring))
  have hSampling := eventually_bounded_rectangle_relative_of_oneSidedGap
    hB hc (show 0 < ε / 8 by positivity) hHalfInputs hHalfGrowth
  have hCube : Tendsto (fun n => H n ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    have h := hGrowth.tendsto_div_nhds_zero.pow 3
    rw [zero_pow (by decide : 3 ≠ 0)] at h
    refine h.congr (fun n => ?_)
    have hPow : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    change (H n / ((n : ℝ) ^ (1 / 3 : ℝ))) ^ (3 : ℕ) = _
    rw [div_pow, hPow]
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0)] using h.pow 2
  let R n := 8 * Real.sqrt 3 * Real.sqrt (H n ^ 3 / (n : ℝ)) + ((n : ℝ) ^ 2)⁻¹
  have hRate : Tendsto R atTop (𝓝 0) := by
    simpa only [R, Real.sqrt_zero, mul_zero, add_zero] using
      (hCube.sqrt.const_mul (8 * Real.sqrt 3)).add hInv
  have hBootstrapRate : Tendsto (fun n => 16 * Λ * R n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul (16 * Λ)
  have hExceptionRate : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul (2 : ℝ)
  filter_upwards [hInputs, hSampling, eventually_ge_atTop (1 : ℕ),
    hBootstrapRate.eventually_lt_const hSlack,
    hExceptionRate.eventually_le_const (show 0 < ε / 2 by positivity)]
    with n hInput hSamp hn hBoot hLeak
  intro Ω _ μ _ X h hGap hEnv statistic kind
  obtain ⟨hd, hα, hα₁⟩ := hInput
  have hαOne : α n ≤ 1 := hα₁.trans (by norm_num)
  obtain ⟨hu, hBound⟩ := fixedGapCalibration_rate_bound hn hd hα hαOne
    h.gaussianWidth_le_dimension_cap
  let rate := multiplierOneSidedRate n (d n) h.gaussianWidth (α n / 2) (u n)
  have hErr : 16 * Λ * rate < slack := (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_lt hBoot
  have hSmall : Λ * rate ≤ 1 / 8 := by
    have hT : slack ≤ 1 / 8 := min_le_right _ _
    rw [mul_assoc] at hErr
    linarith only [hErr, hT]
  have hαHalf : 0 < α n / 2 := by positivity
  obtain ⟨E, hE, hProb, hOn⟩ := h.boundedMultiplier_relative_oneSidedGap hc hGap hu hEnv
  let standardized := match statistic with
    | .ordinary => false
    | .selfNormalized => true
  let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
  let β := 2 * Real.exp (-u n)
  have hBad : μ.real Eᶜ ≤ β := by
    have hCompl := measureReal_add_measureReal_compl (μ := μ) hE
    rw [measureReal_univ_eq_one] at hCompl
    change 1 - β ≤ μ.real E at hProb
    linarith only [hCompl, hProb]
  have hRate₀ : 0 ≤ rate := by
    have hWidth := h.one_half_le_tailAdjustedWidth (α n / 2)
    unfold rate multiplierOneSidedRate
    positivity
  have hSize := same_sample_maximum_relative_of_rectangle_errors h (statistic.vector X) kind true
    standardized Eᶜ hα hα₁ (show 0 ≤ 16 * Λ * rate by positivity) hErr
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1 / 8 : ℝ) < 1 / 4))
    (show 0 ≤ ε / 8 by positivity) hBad (fun A hTail => by
      obtain ⟨hw, ht⟩ := hSamp Ω μ X h hEnv hGap A hTail
      cases statistic
      · exact hw
      · exact ht) (fun ω hω A hTail => by
        exact hOn ω (by simpa only [Set.mem_compl_iff, not_not] using hω) true standardized
          (α n / 2) hαHalf (by linarith only [hα₁]) hSmall A hTail)
  have hQ (ω : Ω) : positiveConditionalQuantile tail (α n) ω = sInf {x | tail ω x ≤ α n} :=
    positiveConditionalQuantile_multiplierMax_eq_real_inf h.dimension kind true standardized X
      (hα₁.trans_lt (by norm_num)) ω
  change |μ.real {ω | sInf {x | tail ω x ≤ α n} <
    kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε
  change |μ.real {ω | positiveConditionalQuantile tail (α n) ω <
    kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤
      (4 / 3) * (ε / 8 + slack) + β / α n at hSize
  simp only [hQ] at hSize
  refine hSize.trans ?_
  have hExc := (sameSample_confidence_exception_bound hn hα hαOne).trans hLeak
  change β / α n ≤ ε / 2 at hExc
  have hSlackε : slack ≤ ε / 8 := min_le_left _ _
  linarith only [hExc, hSlackε, hε]

end

end ModerateDeviations
