import ModerateDeviations.MultiplierQuantileDomain
import ModerateDeviations.StudentIntervals
import ModerateDeviations.StudentPairs

/-! Same-sample calibration of the maximal Student score in the bounded regime. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1 Filter
open scoped Asymptotics BigOperators Topology

noncomputable section

/-- A common positive scale in each column preserves the centered,
standardized conditional multiplier law, including zero sample variance. -/
theorem centeredStandardized_multiplierLaw_scale {n d : ℕ}
    (sample : Fin n → Vector d) (σ : Vector d) (hσ : ∀ j, 0 < σ j) :
    multiplierLaw true true (fun i j => σ j * sample i j) =
      multiplierLaw true true sample := by
  have hResidual (i : Fin n) (j : Fin d) :
      multiplierResidual true (fun i j => σ j * sample i j) i j =
        σ j * multiplierResidual true sample i j := by
    simp only [multiplierResidual, if_true, multiplierSampleMean, ← Finset.mul_sum]
    ring
  have hCoefficients : multiplierCoefficients true true (fun i j => σ j * sample i j) =
      multiplierCoefficients true true sample := by
    ext j i
    simp only [multiplierCoefficients, multiplierDenominator, if_true, hResidual, mul_pow,
      ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg (σ j)), Real.sqrt_sq (hσ j).le]
    rw [mul_div_mul_left _ _ (hσ j).ne']
  have hDraw : multiplierDraw true true (fun i j => σ j * sample i j) =
      multiplierDraw true true sample := by
    funext e
    simp only [multiplierDraw, hCoefficients]
  simp only [multiplierLaw, hDraw]

/-- The centered, standardized multiplier uses the same conditional law
on the raw observations and on their centered, positively rescaled columns. -/
theorem centeredStandardized_multiplierLaw_affine {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (m σ : Vector d) (hσ : ∀ j, 0 < σ j) :
    multiplierLaw true true (fun i j => σ j * sample i j + m j) =
      multiplierLaw true true sample :=
  (centered_multiplierLaw_add hn true (fun i j => σ j * sample i j) m).trans
    (centeredStandardized_multiplierLaw_scale sample σ hσ)

/-- The tail used in the Student application is the actual multiplier tail
of the absolute maximum. -/
theorem maximumExit_centeredAbsoluteMultiplier_eq {n d : ℕ} (hd : 0 < d)
    (sample : Fin n → Vector d) (x : ℝ) :
    maximumExit .absolute (multiplierLaw true true sample) id x =
      centeredAbsoluteMultiplierTail sample x := by
  rw [maximumExit_eq_tail _ hd]
  rfl

/-- The usual real-line conditional quantile is in the finite Student domain
under the same logarithmic condition as the positive-domain cutoff. -/
theorem centeredAbsoluteMultiplierRealQuantile_sq_lt {n d : ℕ} (hd : 0 < d)
    (sample : Fin n → Vector d) {α : ℝ} (hα : 0 < α) (hHalf : α < 1 / 2)
    (hFinite : 2 * Real.log (2 * (d : ℝ) / α) < (n : ℝ)) :
    let q := sInf {x | centeredAbsoluteMultiplierTail sample x ≤ α}
    0 ≤ q ∧ q ^ 2 < (n : ℝ) := by
  have hCutoff := centeredAbsoluteMultiplierQuantile_sq_lt hd sample hα
    (hHalf.le.trans (by norm_num)) hFinite
  have hEq := positiveConditionalQuantile_multiplierMax_eq_real_inf hd .absolute true true
    (fun i (_ : Unit) => sample i) hHalf ()
  simp only [maximumExit_centeredAbsoluteMultiplier_eq hd] at hEq
  rwa [hEq] at hCutoff

/-- The Student ratio about a location agrees with the self-normalized sum
of the centered and positively rescaled observations. -/
theorem columnRatioAbout_affine_eq_selfNormalizedSum {Ω : Type*} {n d : ℕ}
    (hn : 0 < n) (X : Fin n → Ω → Vector d) (m σ : Vector d)
    (ω : Ω) (j : Fin d) (hσ : 0 < σ j) :
    columnRatioAbout (fun i => σ j * X i ω j + m j) (m j) = selfNormalizedSum X ω j := by
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hc₀ : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hc : 1 / (n : ℝ) = c ^ 2 := by
    rw [show c = (Real.sqrt (n : ℝ))⁻¹ from rfl, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [columnRatioAbout, add_sub_cancel_right, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg (σ j)), Real.sqrt_sq hσ.le, mul_div_mul_left _ _ hσ.ne',
    selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment]
  change _ = (c * ∑ i, X i ω j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, X i ω j ^ 2)
  rw [hc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc₀.le,
    mul_div_mul_left _ _ hc₀.ne']

private theorem eventually_studentCutoff_log_lt {d : ℕ → ℕ} {α : ℕ → ℝ}
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 5 : ℝ)) :
    ∀ᶠ n in atTop, 2 * Real.log (2 * (d n : ℝ) / α n) < (n : ℝ) := by
  have hSmall := hGrowth.tendsto_div_nhds_zero.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hInputs, hSmall, eventually_ge_atTop (1 : ℕ)] with n hInputs hSmall hn
  obtain ⟨hd, hα, _⟩ := hInputs
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hD : 0 < (d n : ℝ) := Nat.cast_pos.mpr hd
  have hExp : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.log (2 * (d n : ℝ) / α n) ≤ rectangleLogScale n (d n) (α n) := by
    unfold rectangleLogScale
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hα.le)
    exact mul_le_mul_of_nonneg_right
      (hExp.trans (le_mul_of_one_le_right (Real.exp_pos _).le hn₁)) hD.le
  have hPow : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 / 5 : ℝ) ≤ 1))
  have hRate := (div_lt_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mp hSmall
  linarith only [hH, hRate, hPow]

/-- The actual centered and standardized multiplier quantile calibrates the
maximal Student score in the bounded arbitrary-covariance regime. The cutoff
is in the finite part of the Student transformation for every sample. -/
theorem eventually_bounded_student_penalty_relative_real_quantile
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 5 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (_h : Observations μ X),
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ (m σ : Vector (d n)), (∀ j, 0 < σ j) →
        let Y := fun ω i j => σ j * X i ω j + m j
        let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ α n}
        (∀ ω, 0 ≤ q ω ∧ (q ω) ^ 2 < (n : ℝ)) ∧
        |μ.real {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
          columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} / α n - 1| ≤ ε := by
  filter_upwards [hInputs, eventually_studentCutoff_log_lt hInputs hGrowth,
    eventually_bounded_same_sample_relative_real_quantile_of_entrywise hB hInputs hGrowth hε]
    with n hInput hLog hRelative
  intro Ω _ μ _ X h hEnvelope m σ hσ Y q
  obtain ⟨hd, hα, hα₁⟩ := hInput
  have hn : 0 < n := by have hn := h.sampleSize; omega
  have hLaw (ω : Ω) : multiplierLaw true true (Y ω) = multiplierLaw true true (fun i => X i ω) := by
    exact centeredStandardized_multiplierLaw_affine hn (fun i => X i ω) m σ hσ
  have hQ (ω : Ω) :
      q ω = sInf {x | maximumExit .absolute (multiplierLaw true true (fun i => X i ω)) id x ≤ α n} := by
    simp only [q, ← maximumExit_centeredAbsoluteMultiplier_eq hd, hLaw]
  have hCutoff (ω : Ω) : 0 ≤ q ω ∧ (q ω) ^ 2 < (n : ℝ) :=
    centeredAbsoluteMultiplierRealQuantile_sq_lt hd (Y ω) hα (hα₁.trans_lt (by norm_num)) hLog
  refine ⟨hCutoff, ?_⟩
  have hRatio (ω : Ω) :
      (fun j => columnRatioAbout (fun i => Y ω i j) (m j)) = selfNormalizedSum X ω :=
    funext fun j => columnRatioAbout_affine_eq_selfNormalizedSum hn X m σ ω j (hσ j)
  rw [student_maxScore_failure_eq (by have hn := h.sampleSize; omega) Y m q
    (fun ω => ⟨(hCutoff ω).1, (hCutoff ω).2.le⟩)]
  simp only [hRatio, hQ]
  exact hRelative Ω μ X h hEnvelope .selfNormalized .absolute

/-- The printed simultaneous Student intervals have relative joint
noncoverage error tending to zero in the bounded arbitrary-covariance regime. -/
theorem eventually_bounded_student_intervals_relative
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 5 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (_h : Observations μ X),
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ (m σ : Vector (d n)), (∀ j, 0 < σ j) →
        let Y := fun ω i j => σ j * X i ω j + m j
        let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ α n}
        let t := fun ω => Real.sqrt ((n : ℝ) - 1) * q ω / Real.sqrt ((n : ℝ) - (q ω) ^ 2)
        |μ.real {ω | ∃ j,
          let col := fun i => Y ω i j
          let radius := t ω * Real.sqrt (columnSampleVariance col) / Real.sqrt (n : ℝ)
          m j ∉ Set.Icc (columnMean col - radius) (columnMean col + radius)} / α n - 1| ≤ ε := by
  filter_upwards [eventually_bounded_student_penalty_relative_real_quantile hB hInputs hGrowth hε]
    with n hPenalty
  intro Ω _ μ _ X h hEnvelope m σ hσ Y q t
  obtain ⟨hCutoff, hRelative⟩ := hPenalty Ω μ X h hEnvelope m σ hσ
  have hn : 1 < n := by have hn := h.sampleSize; omega
  have hTransform (ω : Ω) : studentTransform n (q ω) = (t ω : EReal) :=
    if_pos (hCutoff ω).2
  have hT (ω : Ω) : 0 ≤ t ω :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hCutoff ω).1) (Real.sqrt_nonneg _)
  have hEvent : {ω | ∃ j,
      let col := fun i => Y ω i j
      let radius := t ω * Real.sqrt (columnSampleVariance col) / Real.sqrt (n : ℝ)
      m j ∉ Set.Icc (columnMean col - radius) (columnMean col + radius)} =
      {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
        columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, hTransform,
      columnStudent_interval_failure_iff hn _ _ (hT ω)]
  rw [hEvent]
  exact hRelative

/-- The event of any zero sample variance has probability (o(α)) under
the marginal moment bound and the log-dimension and nominal-level condition
in Section 5.1. The bound holds uniformly over admissible product laws. -/
theorem eventually_zero_sampleVariance_error_relative {d : ℕ → ℕ} {α : ℕ → ℝ}
    {q K ε : ℝ} (hq : 2 < q) (hK : 0 ≤ K) (hε : 0 < ε)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n)
    (hScale : (fun n => Real.log ((d n : ℝ) / α n)) =o[atTop] fun n => (n : ℝ)) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)), Observations μ X →
      (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
      (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
      μ.real {ω | ∃ j, columnSampleVariance (fun i => X i ω j) = 0} / α n ≤ ε := by
  obtain ⟨c, hc, hRate⟩ := exists_zero_sampleVariance_exp_rate hq hK
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(c / 2) * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hN.const_mul_atTop_of_neg (by linarith only [hc]))
  filter_upwards [hInputs, eventually_gt_atTop (0 : ℕ), hN.eventually_ge_atTop (4 * (1 + K)),
    hScale.tendsto_div_nhds_zero.eventually_le_const (by positivity : 0 < c / 2),
    hExp.eventually_le_const hε] with n hInput hn hSize hScale hSmall
  intro Ω _ μ _ X h hInt hMoment
  have hD : 0 < (d n : ℝ) := Nat.cast_pos.mpr hInput.1
  have hα := hInput.2
  have hLog := (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hScale
  calc
    _ ≤ (d n : ℝ) * Real.exp (-c * (n : ℝ)) / α n :=
      div_le_div_of_nonneg_right (hRate h hSize hInt hMoment) hα.le
    _ = Real.exp (Real.log ((d n : ℝ) / α n) - c * (n : ℝ)) := by
      rw [sub_eq_add_neg, ← neg_mul c, Real.exp_add, Real.exp_log (div_pos hD hα)]
      ring
    _ ≤ Real.exp (-(c / 2) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hLog])
    _ ≤ ε := hSmall

end

end ModerateDeviations
