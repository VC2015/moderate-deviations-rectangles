import ModerateDeviations.BoundedCalibrationRange

/-! Uniform relative size in the bounded arbitrary-covariance regime. -/

namespace ModerateDeviations

open MeasureTheory Filter RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped Asymptotics Topology

noncomputable section

/-- The first regime of Theorem 3.4 for both maxima and both scores. The
conditional law uses the actual sample that supplies the score. -/
theorem eventually_bounded_same_sample_relative_of_entrywise
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ (statistic : MaximumStatistic) (kind : MaximumKind),
        let standardized := match statistic with
          | .ordinary => false
          | .selfNormalized => true
        let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
        |μ.real {ω | positiveConditionalQuantile tail (α n) ω <
          kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε := by
  let H (n : ℕ) := rectangleLogScale n (d n) (α n)
  let w (n : ℕ) := H n ^ 5 / (n : ℝ)
  let C := (8 * B + 304 * B ^ 2) * (2 * B + 1)
  let K := 16 * selfNormalizedComparisonConstant
  let slack := min (ε / 8) (1 / 8)
  let sampling (n : ℕ) := (4 * B * Real.sqrt 8) * Real.sqrt (w n)
  let boot (n : ℕ) :=
    16 * ((4 * unrestrictedGaussianComparisonConstant * Real.sqrt C * Real.sqrt (Real.sqrt 5)) *
      Real.sqrt (Real.sqrt (w n)))
  let variance (n : ℕ) := C * Real.sqrt (5 * w n)
  let invSq (n : ℕ) := ((n : ℝ) ^ 2)⁻¹
  have hK : 0 < K := by
    unfold K selfNormalizedComparisonConstant
    have hI := intrinsicUniversalConstant_pos
    positivity
  have hSC : 0 < selfNormalizedComparisonConstant := by
    unfold selfNormalizedComparisonConstant
    have hI := intrinsicUniversalConstant_pos
    positivity
  have hSlack : 0 < slack := lt_min (by positivity) (by norm_num)
  have hW : Tendsto w atTop (𝓝 0) := by
    have hPow := hGrowth.tendsto_div_nhds_zero.pow 5
    rw [zero_pow (by decide : (5 : ℕ) ≠ 0)] at hPow
    apply hPow.congr
    intro n
    have hRoot : ((n : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    change (H n / ((n : ℝ) ^ (1 / 5 : ℝ))) ^ (5 : ℕ) = w n
    rw [div_pow, hRoot]
  have hSamp : Tendsto sampling atTop (𝓝 0) := by
    simpa only [sampling, Real.sqrt_zero, mul_zero] using
      hW.sqrt.const_mul (4 * B * Real.sqrt 8)
  have hBoot : Tendsto boot atTop (𝓝 0) := by
    simpa only [boot, Real.sqrt_zero, mul_zero] using
      ((hW.sqrt.sqrt).const_mul
        (4 * unrestrictedGaussianComparisonConstant * Real.sqrt C * Real.sqrt (Real.sqrt 5))).const_mul 16
  have hVar : Tendsto variance atTop (𝓝 0) := by
    simpa only [variance, Real.sqrt_zero, mul_zero] using ((hW.const_mul 5).sqrt).const_mul C
  have hInv : Tendsto invSq atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat).inv_tendsto_atTop
  have hSamplingError : Tendsto (fun n => K * (sampling n + invSq n)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hSamp.add hInv).const_mul K
  have hSamplingThreshold : 0 < min (1 / 32 : ℝ) (1 / (8 * selfNormalizedComparisonConstant)) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ),
    hW.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 5),
    hVar.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hSamp.eventually_le_const hSamplingThreshold,
    hBoot.eventually_lt_const hSlack,
    hSamplingError.eventually_le_const (show (0 : ℝ) < ε / 8 by positivity),
    (by simpa only [mul_zero] using hInv.const_mul (2 : ℝ) :
      Tendsto (fun n => 2 * invSq n) atTop (𝓝 0)).eventually_le_const
        (show (0 : ℝ) < ε / 2 by positivity)] with n hInput hn hw hv hs hb hr hLeak
  obtain ⟨hd, hα, hα₁⟩ := hInput
  have hαle : α n ≤ 1 := by linarith
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog := boundedCalibrationLog_bounds hn hd hα hαle
  have hu : 1 ≤ 4 * H n := by linarith only [hLog.1]
  have hConf := boundedCalibrationConfidence_le hn hd hB hα hαle
  have hL : signedContrastLogScale (d n) (4 * H n) ≤ n := by
    have hw' : H n ^ 5 ≤ (1 / 5) * (n : ℝ) := (div_le_iff₀ hN).mp hw
    exact hConf.1.trans (by linarith only [hw'])
  have hVariance : boundedMultiplierEntrywiseRadius B n (d n) (4 * H n) ≤ 1 / 2 := hConf.2.trans hv
  have hBootRate := boundedCalibrationBootstrapRate_le hn hd hB hα hαle
  have hSlackHalf : slack < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  intro Ω _ μ _ X h hBound statistic kind
  let ρ := boundedRelativeRate n (d n) B h.gaussianWidth (α n / 2) * Real.sqrt (dimensionLog n)
  have hSampRate : ρ ≤ sampling n :=
    boundedCalibrationSamplingRate_le hn hd hB hα hαle h.gaussianWidth_le_dimension_cap
  have hSampleSmall : ρ ≤ 1 / 32 ∧ selfNormalizedComparisonConstant * ρ ≤ 1 / 8 := by
    refine ⟨hSampRate.trans (hs.trans (min_le_left _ _)), ?_⟩
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hSC)).mp
      (hSampRate.trans (hs.trans (min_le_right _ _)))
    linarith only [hh]
  have hSlackBoot :
      16 * (unrestrictedGaussianComparisonConstant *
        (rectangleLogScale n (d n) (α n / 2) *
          Real.sqrt (4 * boundedMultiplierEntrywiseRadius B n (d n) (4 * H n)))) < slack :=
    (mul_le_mul_of_nonneg_left hBootRate (by norm_num)).trans_lt hb
  have hMain := h.bounded_same_sample_relative_of_entrywise hu hα hα₁ hL hBound hVariance
    hSampleSmall hSlackBoot hSlackHalf statistic kind
  have hExc : 2 * Real.exp (-(4 * H n)) / α n ≤ ε / 2 :=
    (boundedCalibration_exception_relative_le hn hd hα hαle).trans (by simpa [invSq, div_eq_mul_inv] using hLeak)
  have hSamplingSmall : K * (ρ + invSq n) ≤ ε / 8 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hSampRate _) hK.le).trans hr
  exact hMain.trans (by
    change (4 / 3) * (K * (ρ + invSq n) + slack) +
      2 * Real.exp (-(4 * H n)) / α n ≤ ε
    linarith only [hSamplingSmall, hExc, min_le_left (ε / 8) (1 / 8), hε])

end

end ModerateDeviations
