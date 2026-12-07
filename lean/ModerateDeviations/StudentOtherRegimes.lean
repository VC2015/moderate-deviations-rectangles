import ModerateDeviations.StudentCalibration
import ModerateDeviations.SubWeibullSameSampleCalibration

/-! Same-sample Student intervals and maximal penalties in the other two regimes. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped Topology

noncomputable section

private theorem eventually_studentCutoff_log_lt_of_rate
    {d : ℕ → ℕ} {α H : ℕ → ℝ}
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop] H)
    (hRate : ∀ᶠ n in atTop, 0 ≤ H n ∧ H n ≤ (n : ℝ)) :
    ∀ᶠ n in atTop, 2 * Real.log (2 * (d n : ℝ) / α n) < (n : ℝ) := by
  have hBig : H =O[atTop] fun n => (n : ℝ) :=
    IsBigO.of_bound' (hRate.mono fun n h => by
      simpa only [Real.norm_of_nonneg h.1, Real.norm_of_nonneg (Nat.cast_nonneg n)] using h.2)
  have hSmall := (hGrowth.trans_isBigO hBig).tendsto_div_nhds_zero.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hInputs, hSmall, eventually_ge_atTop (1 : ℕ)] with n hInputs hSmall hn
  obtain ⟨hd, hα⟩ := hInputs
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hExp : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.log (2 * (d n : ℝ) / α n) ≤ rectangleLogScale n (d n) (α n) := by
    unfold rectangleLogScale
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hα.le)
    exact mul_le_mul_of_nonneg_right
      (hExp.trans (le_mul_of_one_le_right (Real.exp_pos _).le hn₁)) (Nat.cast_nonneg _)
  have hBound := (div_lt_iff₀ (zero_lt_one.trans_le hn₁)).mp hSmall
  linarith only [hH, hBound]

private theorem rpow_third_le_sampleSize {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 3 : ℝ) ≤ 1))

/-- Calibration of an absolute self-normalized maximum transfers to both the
actual Student penalty and the simultaneous intervals on the same sample. -/
theorem student_penalty_and_intervals_relative_of_selfNormalized
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {α ε : ℝ}
    (hα : 0 < α) (hHalf : α < 1 / 2)
    (hLog : 2 * Real.log (2 * (d : ℝ) / α) < (n : ℝ))
    (hRelative : |μ.real {ω | sInf {x | maximumExit .absolute
      (multiplierLaw true true (fun i => X i ω)) id x ≤ α} <
        absoluteMaximum (selfNormalizedSum X ω)} / α - 1| ≤ ε)
    (m σ : Vector d) (hσ : ∀ j, 0 < σ j) :
    let Y := fun ω i j => σ j * X i ω j + m j
    let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ α}
    let t := fun ω => Real.sqrt ((n : ℝ) - 1) * q ω / Real.sqrt ((n : ℝ) - (q ω) ^ 2)
    (∀ ω, 0 ≤ q ω ∧ (q ω) ^ 2 < (n : ℝ)) ∧
    |μ.real {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
      columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} / α - 1| ≤ ε ∧
    |μ.real {ω | ∃ j,
      let col := fun i => Y ω i j
      let radius := t ω * Real.sqrt (columnSampleVariance col) / Real.sqrt (n : ℝ)
      m j ∉ Set.Icc (columnMean col - radius) (columnMean col + radius)} / α - 1| ≤ ε := by
  intro Y q t
  have hn : 1 < n := by have hn := h.sampleSize; omega
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hLaw (ω : Ω) : multiplierLaw true true (Y ω) = multiplierLaw true true (fun i => X i ω) :=
    centeredStandardized_multiplierLaw_affine hn₀ (fun i => X i ω) m σ hσ
  have hQ (ω : Ω) :
      q ω = sInf {x | maximumExit .absolute (multiplierLaw true true (fun i => X i ω)) id x ≤ α} := by
    simp only [q, ← maximumExit_centeredAbsoluteMultiplier_eq h.dimension, hLaw]
  have hCutoff (ω : Ω) : 0 ≤ q ω ∧ (q ω) ^ 2 < (n : ℝ) :=
    centeredAbsoluteMultiplierRealQuantile_sq_lt h.dimension (Y ω) hα hHalf hLog
  have hRatio (ω : Ω) :
      (fun j => columnRatioAbout (fun i => Y ω i j) (m j)) = selfNormalizedSum X ω :=
    funext fun j => columnRatioAbout_affine_eq_selfNormalizedSum hn₀ X m σ ω j (hσ j)
  have hPenalty :
      |μ.real {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
        columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} / α - 1| ≤ ε := by
    rw [student_maxScore_failure_eq hn Y m q (fun ω => ⟨(hCutoff ω).1, (hCutoff ω).2.le⟩)]
    simpa only [hRatio, hQ] using hRelative
  refine ⟨hCutoff, hPenalty, ?_⟩
  have hTransform (ω : Ω) : studentTransform n (q ω) = (t ω : EReal) := if_pos (hCutoff ω).2
  have hT (ω : Ω) : 0 ≤ t ω :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hCutoff ω).1) (Real.sqrt_nonneg _)
  have hEvent : {ω | ∃ j,
      let col := fun i => Y ω i j
      let radius := t ω * Real.sqrt (columnSampleVariance col) / Real.sqrt (n : ℝ)
      m j ∉ Set.Icc (columnMean col - radius) (columnMean col + radius)} =
      {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
        columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, hTransform, columnStudent_interval_failure_iff hn _ _ (hT ω)]
  rwa [hEvent]

/-- Bounded observations with a fixed one-sided gap admit relative calibration
of the joint Student intervals and of the maximal Student score penalty. -/
theorem eventually_bounded_student_penalty_and_intervals_relative_of_oneSidedGap
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)), Observations μ X →
      c ≤ oneSidedGap (correlation μ X) →
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ (m σ : Vector (d n)), (∀ j, 0 < σ j) →
        let Y := fun ω i j => σ j * X i ω j + m j
        let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ α n}
        let t := fun ω => Real.sqrt ((n : ℝ) - 1) * q ω / Real.sqrt ((n : ℝ) - (q ω) ^ 2)
        (∀ ω, 0 ≤ q ω ∧ (q ω) ^ 2 < (n : ℝ)) ∧
        |μ.real {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
          columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} / α n - 1| ≤ ε ∧
        |μ.real {ω | ∃ j,
          let col := fun i => Y ω i j
          let radius := t ω * Real.sqrt (columnSampleVariance col) / Real.sqrt (n : ℝ)
          m j ∉ Set.Icc (columnMean col - radius) (columnMean col + radius)} / α n - 1| ≤ ε := by
  have hRate : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) :=
    (eventually_ge_atTop (1 : ℕ)).mono fun n hn =>
      ⟨Real.rpow_nonneg (Nat.cast_nonneg n) _, rpow_third_le_sampleSize hn⟩
  have hLog := eventually_studentCutoff_log_lt_of_rate
    (hInputs.mono fun _ h => ⟨h.1, h.2.1⟩) hGrowth hRate
  filter_upwards [hInputs, hLog,
    eventually_bounded_same_sample_relative_real_quantile_of_oneSidedGap hB hc hInputs hGrowth hε]
    with n hInput hLog hRelative
  intro Ω _ μ _ X h hGap hEnvelope m σ hσ
  exact student_penalty_and_intervals_relative_of_selfNormalized h hInput.2.1
    (hInput.2.2.trans_lt (by norm_num)) hLog
    (hRelative Ω μ X h hGap hEnvelope .selfNormalized .absolute) m σ hσ

/-- The sub-Weibull signed-contrast regime also calibrates the actual Student
intervals and maximal-score penalty using the same sample. -/
theorem eventually_subWeibullContrast_student_penalty_and_intervals_relative
    {d : ℕ → ℕ} {α : ℕ → ℝ} {K γ : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)), Observations μ X →
      (∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
        orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) →
      ∀ (m σ : Vector (d n)), (∀ j, 0 < σ j) →
        let Y := fun ω i j => σ j * X i ω j + m j
        let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ α n}
        let t := fun ω => Real.sqrt ((n : ℝ) - 1) * q ω / Real.sqrt ((n : ℝ) - (q ω) ^ 2)
        (∀ ω, 0 ≤ q ω ∧ (q ω) ^ 2 < (n : ℝ)) ∧
        |μ.real {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
          columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} / α n - 1| ≤ ε ∧
        |μ.real {ω | ∃ j,
          let col := fun i => Y ω i j
          let radius := t ω * Real.sqrt (columnSampleVariance col) / Real.sqrt (n : ℝ)
          m j ∉ Set.Icc (columnMean col - radius) (columnMean col + radius)} / α n - 1| ≤ ε := by
  have hγ₀ := zero_le_one.trans hγ
  have hRate : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ)) ∧
        (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ)) ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hLog : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
    have hDen := Real.one_le_rpow hLog (show 0 ≤ (2 + γ) / (3 * γ) by positivity)
    refine ⟨by positivity, ?_⟩
    exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hDen).trans
      (rpow_third_le_sampleSize hn)
  have hLog := eventually_studentCutoff_log_lt_of_rate
    (hInputs.mono fun _ h => ⟨h.1, h.2.1⟩) hGrowth hRate
  filter_upwards [hInputs, hLog,
    eventually_subWeibullContrast_same_sample_relative_real_quantile hK hγ hInputs hGrowth hε]
    with n hInput hLog hRelative
  intro Ω _ μ _ X h hNorm m σ hσ
  exact student_penalty_and_intervals_relative_of_selfNormalized h hInput.2.1
    (hInput.2.2.trans_lt (by norm_num)) hLog
    (hRelative Ω μ X h hNorm .selfNormalized .absolute) m σ hσ

end

end ModerateDeviations
