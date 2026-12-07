import ModerateDeviations.TransitionAntipodal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The printed amplitude, activation probability, and limiting count
coefficient in the nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Filter
open scoped BigOperators ENNReal Topology

noncomputable section

def antipodalActivationProbability (n : ℕ) (ν : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ν / (n : ℝ))

def antipodalAmplitude (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) ^ (1 / q)

def antipodalShiftScale (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) ^ (1 / q - 1 / 2)

def antipodalCountVariance (n : ℕ) (ν : ℝ) : ℝ :=
  ν * (1 - ν / (n : ℝ))

theorem antipodalActivationProbability_le_one {n : ℕ} {ν : ℝ} (hn : 0 < n) (hν : ν ≤ 1) :
    antipodalActivationProbability n ν ≤ 1 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ENNReal.ofReal_le_one.2 ((div_le_one (zero_lt_one.trans_le hn₁)).2 (hν.trans hn₁))

theorem antipodalActivationProbability_toReal (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    (antipodalActivationProbability n ν).toReal = ν / (n : ℝ) :=
  ENNReal.toReal_ofReal (div_nonneg hν (Nat.cast_nonneg _))

theorem antipodalShiftScale_eq {n : ℕ} (hn : 0 < n) (q : ℝ) :
    antipodalShiftScale n q = antipodalAmplitude n q / Real.sqrt (n : ℝ) := by
  rw [antipodalShiftScale, antipodalAmplitude, Real.rpow_sub (Nat.cast_pos.mpr hn), Real.sqrt_eq_rpow]

theorem antipodalAmplitude_rpow {n : ℕ} {q : ℝ} (hq : 0 < q) :
    antipodalAmplitude n q ^ q = (n : ℝ) := by
  rw [antipodalAmplitude, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hq.ne', Real.rpow_one]

theorem antipodalAmplitude_ge_one {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) :
    1 ≤ antipodalAmplitude n q := by
  exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

theorem antipodalCommonVariance_eq_shiftScale {n : ℕ} {q ν : ℝ}
    (hn : 0 < n) (hν : 0 ≤ ν) :
    antipodalCommonVariance (antipodalActivationProbability n ν) (antipodalAmplitude n q) =
      antipodalShiftScale n q ^ 2 * antipodalCountVariance n ν := by
  unfold antipodalCommonVariance antipodalCountVariance
  rw [antipodalActivationProbability_toReal n hν, antipodalShiftScale_eq hn, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem antipodalCommonVariance_le_ν {n : ℕ} {q ν : ℝ} (hn : 0 < n) (hq : 2 ≤ q)
    (hν : 0 ≤ ν) :
    antipodalCommonVariance (antipodalActivationProbability n ν) (antipodalAmplitude n q) ≤ ν := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq₀ : 0 < q := by linarith
  have ha : antipodalAmplitude n q ^ 2 ≤ (n : ℝ) := by
    unfold antipodalAmplitude
    rw [← Real.rpow_mul_natCast hN.le]
    have he : (1 / q) * ((2 : ℕ) : ℝ) ≤ 1 := by
      simp only [Nat.cast_ofNat]
      rw [show 1 / q * 2 = 2 / q by ring]
      exact (div_le_one hq₀).2 hq
    exact (Real.rpow_le_rpow_of_exponent_le hN₁ he).trans_eq (Real.rpow_one _)
  have hP : 0 ≤ ν / (n : ℝ) := by positivity
  have hBound : antipodalAmplitude n q ^ 2 * (ν / (n : ℝ)) ≤ ν := by
    calc
      _ ≤ (n : ℝ) * (ν / (n : ℝ)) := mul_le_mul_of_nonneg_right ha hP
      _ = _ := by field_simp [hN.ne']
  unfold antipodalCommonVariance
  rw [antipodalActivationProbability_toReal n hν]
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self 1 hP)).trans hBound

/-- The paper's calibration has an upper correlation gap of at least one
half even though the two correlations within each pair tend to negative one. -/
theorem antipodalSample_oneSidedGap {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) {q ν : ℝ}
    (hq : 2 ≤ q) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    let p := antipodalActivationProbability n ν
    let hp := antipodalActivationProbability_le_one ((by decide : 0 < 2).trans_le hn) hν₁
    (1 / 2 : ℝ) ≤ oneSidedGap
      (correlation (activationSampleLaw n m p hp) (antipodalSampleRows p (antipodalAmplitude n q))) := by
  intro p hp
  let a := antipodalAmplitude n q
  let V := antipodalCommonVariance p a
  have hV₀ : 0 ≤ V := antipodalCommonVariance_nonneg hp a
  have hV₁ : V ≤ 1 := (antipodalCommonVariance_le_ν ((by decide : 0 < 2).trans_le hn) hq hν).trans hν₁
  have hV : 0 < 1 + V := by positivity
  apply (le_oneSidedGap_iff _ _).2
  refine ⟨by norm_num, fun j k hne => ?_⟩
  by_cases hk : antipodalPairIndex j = antipodalPairIndex k
  · rw [antipodalSample_correlation_same_pair hn hm p hp a hne hk]
    exact (div_le_iff₀ hV).2 (by change V - 1 ≤ _; linarith only [hV₁])
  · rw [antipodalSample_correlation_distinct_pairs hn hm p hp a hk]
    exact (div_le_iff₀ hV).2 (by change V ≤ _; linarith only [hV₁])

private theorem antipodalRawRow_norm_le {m : ℕ} (p : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a)
    (s : ActivationRowState m) :
    ‖antipodalRawRow p a s‖ ≤ 1 + a * |antipodalIndicator s.1 - p.toReal| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  rw [Real.norm_eq_abs, antipodalRawRow]
  calc
    _ ≤ |antipodalPairSign j * activationSign (s.2 (antipodalPairIndex j).succ)| +
        |a * (antipodalIndicator s.1 - p.toReal)| := abs_add_le _ _
    _ = _ := by
      have hSign (b : Bool) : |activationSign b| = 1 := by cases b <;> norm_num [activationSign]
      rw [abs_mul, antipodalPairSign_abs, hSign, one_mul, abs_mul, abs_of_nonneg ha]

/-- The raw (and hence the standardized) row envelopes have a uniform
third or higher-than-second moment bound in the printed construction. -/
theorem antipodalRawRow_moment_le {n m : ℕ} {q ν : ℝ} (hn : 0 < n)
    (hq : 2 < q) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    let p := antipodalActivationProbability n ν
    let hp := antipodalActivationProbability_le_one hn hν₁
    (∫ s : ActivationRowState m, ‖antipodalRawRow p (antipodalAmplitude n q) s‖ ^ q
      ∂activationRowLaw m p hp) ≤ (2 : ℝ) ^ q * (1 + ν) := by
  intro p hp
  let a := antipodalAmplitude n q
  have hq₀ : 0 < q := by linarith
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha₁ : 1 ≤ a := antipodalAmplitude_ge_one hn hq₀
  have ha : 0 ≤ a := zero_le_one.trans ha₁
  have hP : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hP₁ : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hPN : (n : ℝ) * p.toReal = ν := by
    change (n : ℝ) * (antipodalActivationProbability n ν).toReal = ν
    rw [antipodalActivationProbability_toReal n hν]
    field_simp [hN.ne']
  have hAP : a * p.toReal ≤ ν := by
    have hA : a ≤ (n : ℝ) := by
      have hN₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      unfold a antipodalAmplitude
      exact (Real.rpow_le_rpow_of_exponent_le hN₁ ((div_le_one hq₀).2 (by linarith))).trans_eq
        (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_right hA hP).trans_eq hPN
  have hPoint (s : ActivationRowState m) : ‖antipodalRawRow p a s‖ ^ q ≤
      if s.1 then (2 * a) ^ q else (2 : ℝ) ^ q := by
    have h := antipodalRawRow_norm_le p ha s
    apply (le_trans (Real.rpow_le_rpow (norm_nonneg _) h hq₀.le))
    cases hs : s.1
    · simp only [hs, antipodalIndicator, Bool.false_eq_true, if_false, zero_sub, abs_neg, abs_of_nonneg hP]
      exact Real.rpow_le_rpow (by positivity) (by linarith only [hAP, hν₁]) hq₀.le
    · simp only [hs, antipodalIndicator, if_true, abs_of_nonneg (sub_nonneg.mpr hP₁)]
      have hA := mul_le_mul_of_nonneg_left (sub_le_self 1 hP) ha
      exact Real.rpow_le_rpow (add_nonneg zero_le_one (mul_nonneg ha (sub_nonneg.mpr hP₁)))
        (by nlinarith only [hA, ha₁]) hq₀.le
  calc
    _ ≤ ∫ s : ActivationRowState m, (if s.1 then (2 * a) ^ q else (2 : ℝ) ^ q) ∂activationRowLaw m p hp :=
      integral_mono Integrable.of_finite Integrable.of_finite hPoint
    _ = (1 - p.toReal) * (2 : ℝ) ^ q + p.toReal * (2 * a) ^ q := by
      rw [integral_activationRowLaw_split (fun _ => (2 * a) ^ q) (fun _ => (2 : ℝ) ^ q)]
      simp
    _ ≤ (2 : ℝ) ^ q * (1 + ν) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha, antipodalAmplitude_rpow (n := n) hq₀]
      calc
        _ ≤ (2 : ℝ) ^ q + p.toReal * ((2 : ℝ) ^ q * (n : ℝ)) := by
          have h := mul_le_mul_of_nonneg_right (sub_le_self 1 hP)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
          exact add_le_add_right (by simpa only [one_mul] using h) _
        _ = _ := by rw [← hPN]; ring

/-- The exponential limit of the zero-count probability used in the
sample's nearly antipodal transition coefficient. -/
theorem antipodalZeroCount_tendsto (ν : ℝ) :
    Tendsto (fun n : ℕ => (1 - ν / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-ν))) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_mul_log_one_plus_div_atTop (-ν)).comp hNat
  have hExp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (1 + -ν / (n : ℝ))))
      atTop (𝓝 (Real.exp (-ν))) := Real.continuous_exp.continuousAt.tendsto.comp hLog
  refine hExp.congr' ?_
  filter_upwards [hNat.eventually_gt_atTop (max 0 ν)] with n hn
  rw [neg_div, ← sub_eq_add_neg, mul_comm]
  exact (Real.rpow_def_of_pos (sub_pos.mpr ((div_lt_one (lt_of_le_of_lt (le_max_left _ _) hn)).2
    ((lt_of_le_of_lt (le_max_right _ _) hn)))) _).symm.trans (Real.rpow_natCast _ _)

end

end ModerateDeviations
