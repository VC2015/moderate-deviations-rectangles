import ModerateDeviations.BoundedGapCalibration
import ModerateDeviations.MultiplierPairedStdDevRelative
import ModerateDeviations.OrliczRectangleRanges
import ModerateDeviations.SubWeibullPairedStdDev

/-! Relative calibration in the sub-Weibull signed-contrast regime. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

/-- The joint empirical signed-contrast and paired-deviation event needed
for the sub-Weibull same-sample comparison. -/
def SubWeibullPairedEventInput (K γ D M : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (_h : Observations μ X) {u : ℝ},
    1 ≤ u → signedContrastLogScale d u ≤ (n : ℝ) →
    (∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
      orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) →
    let L := signedContrastLogScale d u
    let δ := D * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ))
    δ ≤ 1 / 2 → μ.real (multiplierPairedStdDevEvent μ X δ)ᶜ ≤ M * Real.exp (-u)

private theorem pairedCalibrationLog_bounds {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    let H := rectangleLogScale n d α
    let u := 2 * rectangleLogScale n 1 α
    1 ≤ u ∧ 1 ≤ signedContrastLogScale d u ∧ signedContrastLogScale d u ≤ 3 * H ∧
    1 ≤ multiplierPairedStdDevLog d (α / 2) ∧ multiplierPairedStdDevLog d (α / 2) ≤ 2 * H := by
  intro H u
  obtain ⟨_, hD, _, hHalf⟩ := boundedCalibrationLog_bounds hn hd hα hα₁
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ u := by
    have h := (boundedCalibrationLog_bounds (d := 1) hn Nat.one_pos hα hα₁).1
    dsimp only [u]
    linarith only [h]
  have hU : rectangleLogScale n 1 α ≤ H := by
    simp only [rectangleLogScale, Nat.cast_one, mul_one, H]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hdR) hα.le)
  have hLt : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one hd
  have hαHalf : 0 < α / 2 := by positivity
  have hInv : 1 ≤ 1 / (α / 2) :=
    (le_div_iff₀ hαHalf).mpr (by linarith only [hα₁])
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ dimensionLog d + u
    exact hLt.trans (le_add_of_nonneg_right (zero_le_one.trans hu))
  · change dimensionLog d + 2 * rectangleLogScale n 1 α ≤ 3 * H
    linarith only [hD, hU]
  · unfold multiplierPairedStdDevLog
    linarith only [hLt, Real.log_nonneg hInv]
  · refine le_trans ?_ hHalf
    unfold multiplierPairedStdDevLog dimensionLog rectangleLogScale
    rw [← Real.log_mul (by positivity : Real.exp 1 * (d : ℝ) ≠ 0) (by positivity : 1 / (α / 2) ≠ 0),
      mul_one_div]
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.exp_pos _).le hnR) (Nat.cast_nonneg _)) hαHalf.le

private theorem pairedCalibration_rate_bound {n : ℕ} {H L γ : ℝ}
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hLH : L ≤ 3 * H) (hγ : 1 ≤ γ) :
    H * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ)) ≤
      Real.sqrt 3 * (H ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) +
        (3 : ℝ) ^ (2 / γ) * (H ^ (1 + 2 / γ) / (n : ℝ)) := by
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ H * Real.sqrt ((3 * H) / (n : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hLH (Nat.cast_nonneg _))) hH₀
      _ = _ := by
        rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_div hH₀,
          Real.sqrt_eq_rpow H, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add_of_nonneg hH₀ (by norm_num) (by norm_num), Real.rpow_one]
        ring
  · calc
      _ ≤ H * ((3 * H) ^ (2 / γ) / (n : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hL hLH (by have := zero_le_one.trans hγ; positivity))
          (Nat.cast_nonneg _)) hH₀
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hH₀,
          Real.rpow_add_of_nonneg hH₀ zero_le_one (by have := zero_le_one.trans hγ; positivity),
          Real.rpow_one]
        ring

set_option maxHeartbeats 1500000 in
/-- The third regime of Theorem 3.4 follows from the covariance event
with the paired standard-deviation bound, for both maxima and statistics. -/
theorem eventually_subWeibullContrast_same_sample_relative_real_quantile_of_pairedEvent
    {d : ℕ → ℕ} {α : ℕ → ℝ} {K γ D M : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hInput : SubWeibullPairedEventInput K γ D M)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      (∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
        orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) →
      ∀ (statistic : MaximumStatistic) (kind : MaximumKind),
        let standardized := match statistic with
          | .ordinary => false
          | .selfNormalized => true
        let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
        |μ.real {ω | sInf {x | tail ω x ≤ α n} <
          kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε := by
  let H (n : ℕ) := rectangleLogScale n (d n) (α n)
  let u (n : ℕ) := 2 * rectangleLogScale n 1 (α n)
  let C := multiplierPairedStdDevComparisonConstant 1
  let b : ℝ := 1 / 2 + 1 / γ
  let B := max (Real.sqrt 3) ((3 : ℝ) ^ (2 / γ))
  let R n := H n ^ (3 / 2 : ℝ) * dimensionLog n ^ b / Real.sqrt (n : ℝ) +
    H n ^ (1 + 2 / γ) / (n : ℝ) + 1 / (n : ℝ) ^ 2
  let slack := min (ε / 8) (1 / 8)
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hC : 0 ≤ C := by
    unfold C multiplierPairedStdDevComparisonConstant signedContrastPairComparisonConstant
      gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
    positivity
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hSlack : 0 < slack := lt_min (by positivity) (by norm_num)
  have hScale : (2 + γ) / (3 * γ) = 2 * b / 3 := by
    dsimp only [b]
    field_simp [hγ₀.ne']
    ring
  have hH : ∀ᶠ n in atTop, 1 ≤ H n := by
    filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ)] with n hInput hn
    exact (boundedCalibrationLog_bounds hn hInput.1 hInput.2.1 (hInput.2.2.trans (by norm_num))).1
  have hEll : ∀ᶠ n in atTop, 1 ≤ dimensionLog n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun _ hn => log_exp_mul_nat_ge_one hn
  have hRate : Tendsto R atTop (𝓝 0) :=
    weibullRectangleRates_tendsto_zero hγ hb hH hEll (hScale ▸ hGrowth)
  have hHalfInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n / 2 ∧ α n / 2 ≤ 1 :=
    hInputs.mono fun _ ⟨hd, hα, hα₁⟩ => ⟨hd, by positivity, by linarith only [hα₁]⟩
  have hHalfGrowth :
      (fun n => rectangleLogScale n (d n) (α n / 2)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ)) := by
    apply isLittleO_iff.mpr
    intro e he
    filter_upwards [hInputs, hHalfInputs, eventually_ge_atTop (1 : ℕ),
      hGrowth.bound (show 0 < e / 2 by positivity)] with n hInput hHalfInput hn hBound
    have hαOne : α n ≤ 1 := hInput.2.2.trans (by norm_num)
    obtain ⟨hOne, _, _, hHalf⟩ := boundedCalibrationLog_bounds hn hInput.1 hInput.2.1 hαOne
    have hHalf₀ := zero_le_one.trans (boundedCalibrationLog_bounds
      hn hHalfInput.1 hHalfInput.2.1 hHalfInput.2.2).1
    rw [Real.norm_of_nonneg hHalf₀]
    have h := mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.norm_of_nonneg (zero_le_one.trans hOne)] at h
    exact hHalf.trans (h.trans_eq (by ring))
  have hSampling := eventually_orliczRectangle_relative hK hγ
    (show 0 < ε / 8 by positivity) hHalfInputs hHalfGrowth
  have hWeakGrowth : H =o[atTop] fun n => (n : ℝ) ^ (1 / 3 : ℝ) := by
    apply hGrowth.trans_isBigO
    refine (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [hEll] with n hElln
    have he : 0 ≤ (2 + γ) / (3 * γ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact div_le_self (by positivity) (Real.one_le_rpow hElln he)
  have hCube : Tendsto (fun n => H n ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    have h := hWeakGrowth.tendsto_div_nhds_zero.pow 3
    rw [zero_pow (by decide : 3 ≠ 0)] at h
    refine h.congr (fun n => ?_)
    have hPow : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    change (H n / ((n : ℝ) ^ (1 / 3 : ℝ))) ^ (3 : ℕ) = _
    rw [div_pow, hPow]
  have hInv : Tendsto (fun n : ℕ => M * ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hInvN : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using (hInvN.pow 2).const_mul M
  have hSmallδ : Tendsto (fun n => D * B * R n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul (D * B)
  have hSmallBoot : Tendsto (fun n => 32 * C * (D * B * R n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSmallδ.const_mul (32 * C)
  filter_upwards [hInputs, hH, hEll, hSampling, eventually_ge_atTop (1 : ℕ),
    hCube.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3),
    hSmallδ.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hSmallBoot.eventually_lt_const hSlack, hInv.eventually_le_const (show 0 < ε / 2 by positivity)]
    with n hLevel hHn hElln hSamp hn hCubeSmall hδSmall hBoot hLeak
  intro Ω _ μ _ X h hNorm statistic kind
  obtain ⟨hd, hα, hα₁⟩ := hLevel
  have hαOne : α n ≤ 1 := hα₁.trans (by norm_num)
  obtain ⟨hu, hL, hLH, hJ, hJH⟩ := pairedCalibrationLog_bounds hn hd hα hαOne
  let L := signedContrastLogScale (d n) (u n)
  let δ := D * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ))
  let J := multiplierPairedStdDevLog (d n) (α n / 2)
  have hδ : 0 ≤ δ := by
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    dsimp only [δ]
    positivity
  have hLn : L ≤ (n : ℝ) := by
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hHcube : H n ≤ H n ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hHn (show 1 ≤ (3 : ℕ) by decide)
    have hCube := (div_le_iff₀ hnR).mp hCubeSmall
    have hLH' : L ≤ 3 * H n := hLH
    linarith only [hLH', hHcube, hCube]
  have hPower : H n * δ ≤ D * B * R n := by
    have hRate := pairedCalibration_rate_bound (n := n) hHn (zero_le_one.trans hL) hLH hγ
    have hA : 0 ≤ H n ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ) := by
      have := zero_le_one.trans hHn
      positivity
    have hE : 0 ≤ H n ^ (1 + 2 / γ) / (n : ℝ) := by
      have := zero_le_one.trans hHn
      positivity
    have hSquare : H n ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ) ≤
        H n ^ (3 / 2 : ℝ) * dimensionLog n ^ b / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right
        (Real.rpow_nonneg (zero_le_one.trans hHn) _) (Real.one_le_rpow hElln hb)) (Real.sqrt_nonneg _)
    calc
      _ = D * (H n * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ))) := by unfold δ; ring
      _ ≤ D * (Real.sqrt 3 * (H n ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) +
          (3 : ℝ) ^ (2 / γ) * (H n ^ (1 + 2 / γ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hRate hD
      _ ≤ D * (B * ((H n ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) + H n ^ (1 + 2 / γ) / (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hD
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
      _ ≤ D * B * R n := by
        rw [← mul_assoc]
        have hR : H n ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ) + H n ^ (1 + 2 / γ) / (n : ℝ) ≤ R n :=
          (add_le_add_right hSquare _).trans (le_add_of_nonneg_right (by positivity))
        exact mul_le_mul_of_nonneg_left hR (mul_nonneg hD hB)
  have hδ₁ : δ ≤ 1 / 2 :=
    (le_mul_of_one_le_left hδ hHn).trans (hPower.trans hδSmall)
  have hErr : 16 * (C * J * δ) < slack := by
    have hCost : J * δ ≤ 2 * (H n * δ) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hJH hδ
    have h := mul_le_mul_of_nonneg_left (hCost.trans (mul_le_mul_of_nonneg_left hPower
      (by norm_num : (0 : ℝ) ≤ 2))) (show 0 ≤ 16 * C by positivity)
    exact (by simpa only [← mul_assoc, show (16 : ℝ) * C * 2 = 32 * C by ring] using h :
      16 * (C * J * δ) ≤ 32 * C * (D * B * R n)).trans_lt hBoot
  have hSmall : C * J * δ ≤ 1 / 8 := by
    have hSl : slack ≤ 1 / 8 := min_le_right _ _
    linarith only [hErr, hSl]
  have hMom (i : Fin n) (j : Fin (d n)) :
      orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K := by
    have hV : sampleContrastVariance (correlation μ X) (j, j) = 1 := by
      simp [sampleContrastVariance, h.correlation_diagonal]
    have hStd : standardizedSampleContrast μ X (j, j) i = fun ω => X i ω j := by
      funext ω
      simp [standardizedSampleContrast, sampleContrast, hV]
    simpa only [hStd] using hNorm (j, j) (hV ▸ zero_lt_one) i
  let β := M * Real.exp (-u n)
  have hEvent : μ.real (multiplierPairedStdDevEvent μ X δ)ᶜ ≤ β := hInput h hu hLn hNorm hδ₁
  obtain ⟨E, hE, hProb, hOn⟩ := h.multiplier_relative_event_of_pairedStdDev hδ hδ₁ hEvent
  have hBad : μ.real Eᶜ ≤ β := by
    have hCompl := measureReal_add_measureReal_compl (μ := μ) hE
    rw [measureReal_univ_eq_one] at hCompl
    linarith only [hCompl, hProb]
  let standardized := match statistic with
    | .ordinary => false
    | .selfNormalized => true
  let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
  have hCost₀ : 0 ≤ 16 * (C * J * δ) := by
    have : 0 ≤ J := zero_le_one.trans hJ
    positivity
  have hSize := same_sample_maximum_relative_of_rectangle_errors h (statistic.vector X) kind true
    standardized Eᶜ hα hα₁ hCost₀ hErr
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1 / 8 : ℝ) < 1 / 4))
    (show 0 ≤ ε / 8 by positivity) hBad (fun A hTail => by
      obtain ⟨hw, ht⟩ := hSamp Ω μ X h hMom A hTail
      cases statistic
      · exact hw
      · exact ht) (fun ω hω A hTail =>
        hOn ω (by simpa only [Set.mem_compl_iff, not_not] using hω)
          (α n / 2) (by positivity) hSmall A hTail true standardized)
  have hQ (ω : Ω) : positiveConditionalQuantile tail (α n) ω = sInf {x | tail ω x ≤ α n} :=
    positiveConditionalQuantile_multiplierMax_eq_real_inf h.dimension kind true standardized X
      (hα₁.trans_lt (by norm_num)) ω
  change |μ.real {ω | positiveConditionalQuantile tail (α n) ω <
    kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤
      (4 / 3) * (ε / 8 + slack) + β / α n at hSize
  simp only [hQ] at hSize
  refine hSize.trans ?_
  have hException := mul_le_mul_of_nonneg_left (sameSample_confidence_exception_bound hn hα hαOne)
    (div_nonneg hM (by norm_num : (0 : ℝ) ≤ 2))
  have hExc : β / α n ≤ ε / 2 := by
    have hOne : β / α n ≤ M * ((n : ℝ) ^ 2)⁻¹ := by
      dsimp only [β, u]
      convert hException using 1 <;> ring
    exact hOne.trans hLeak
  have hSlackε : slack ≤ ε / 8 := min_le_left _ _
  linarith only [hExc, hSlackε, hε]

/-- The third regime of Theorem 3.4 for both maxima and statistics, with the
matching conditional law on the same sample. -/
theorem eventually_subWeibullContrast_same_sample_relative_real_quantile
    {d : ℕ → ℕ} {α : ℕ → ℝ} {K γ : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      (∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
        orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) →
      ∀ (statistic : MaximumStatistic) (kind : MaximumKind),
        let standardized := match statistic with
          | .ordinary => false
          | .selfNormalized => true
        let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
        |μ.real {ω | sInf {x | tail ω x ≤ α n} <
          kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε := by
  let D := max (4 * subWeibullContrastConstant (K + 1))
    (8 * subWeibullContrastConstant (Real.sqrt 2 * (K + 1)))
  have hD : 0 ≤ D := by
    unfold D subWeibullContrastConstant subWeibullSumConstant
    positivity
  have hInput : SubWeibullPairedEventInput K γ D 6 := by
    intro Ω _ μ _ n d X h u hu hL hNorm L δ hSmall
    have hLn : 0 ≤ signedContrastLogScale d u := by
      unfold signedContrastLogScale
      exact add_nonneg (zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension)) (zero_le_one.trans hu)
    have hδ : subWeibullPairedStdDevRadius K γ n d u = δ :=
      subWeibullPairedStdDevRadius_eq_mul hLn
    rw [← hδ]
    exact h.multiplier_pairedStdDev_tail_subWeibull hK hγ hu hL hNorm (hδ ▸ hSmall)
  exact eventually_subWeibullContrast_same_sample_relative_real_quantile_of_pairedEvent
    hK hγ hD (by norm_num) hInput hInputs hGrowth hε

end

end ModerateDeviations
