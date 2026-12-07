import ModerateDeviations.SharpnessActivationPatterns
import ModerateDeviations.TransitionModel
import ModerateDeviations.MaximumReduction

/-! The actual fair-sign and Bernoulli perturbation in the nearly opposite
coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators ENNReal

noncomputable section

def antipodalPairIndex {m : ℕ} : Fin (m + m) → Fin m :=
  Fin.addCases (fun j => j) (fun j => j)

def antipodalPairSign {m : ℕ} : Fin (m + m) → ℝ :=
  Fin.addCases (fun _ => 1) (fun _ => -1)

@[simp] theorem antipodalPairIndex_left {m : ℕ} (j : Fin m) :
    antipodalPairIndex (Fin.castAdd m j) = j := by simp [antipodalPairIndex]

@[simp] theorem antipodalPairIndex_right {m : ℕ} (j : Fin m) :
    antipodalPairIndex (Fin.natAdd m j) = j := by simp only [antipodalPairIndex, Fin.addCases_right]

@[simp] theorem antipodalPairSign_left {m : ℕ} (j : Fin m) :
    antipodalPairSign (Fin.castAdd m j) = 1 := by simp [antipodalPairSign]

@[simp] theorem antipodalPairSign_right {m : ℕ} (j : Fin m) :
    antipodalPairSign (Fin.natAdd m j) = -1 := by simp only [antipodalPairSign, Fin.addCases_right]

theorem antipodalPairSign_sq {m : ℕ} (j : Fin (m + m)) : antipodalPairSign j ^ 2 = 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [antipodalPairSign_left]; norm_num
  · rw [antipodalPairSign_right]; norm_num

theorem antipodalPairSign_abs {m : ℕ} (j : Fin (m + m)) : |antipodalPairSign j| = 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [antipodalPairSign_left]; norm_num
  · rw [antipodalPairSign_right]; norm_num

theorem antipodalPairSign_mul_of_same_pair {m : ℕ} {j k : Fin (m + m)}
    (hjk : j ≠ k) (h : antipodalPairIndex j = antipodalPairIndex k) :
    antipodalPairSign j * antipodalPairSign k = -1 := by
  revert hjk h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [antipodalPairIndex_left]
    exact fun hne h => (hne (congrArg (Fin.castAdd m) h)).elim
  · intro _ _
    rw [antipodalPairSign_left, antipodalPairSign_right, one_mul]
  · intro _ _
    rw [antipodalPairSign_right, antipodalPairSign_left, mul_one]
  · simp only [antipodalPairIndex_right]
    exact fun hne h => (hne (congrArg (Fin.natAdd m) h)).elim

def antipodalIndicator (b : Bool) : ℝ := if b then 1 else 0

/-- The two raw coordinates in pair `j` share one Rademacher sign with
opposite coefficients, and receive the same centered Bernoulli increment. -/
def antipodalRawRow {m : ℕ} (p : ℝ≥0∞) (a : ℝ) (s : ActivationRowState m) : Vector (m + m) :=
  fun j => antipodalPairSign j * activationSign (s.2 (antipodalPairIndex j).succ) +
    a * (antipodalIndicator s.1 - p.toReal)

def antipodalCommonVariance (p : ℝ≥0∞) (a : ℝ) : ℝ :=
  a ^ 2 * p.toReal * (1 - p.toReal)

def antipodalRowSigma (p : ℝ≥0∞) (a : ℝ) : ℝ :=
  Real.sqrt (1 + antipodalCommonVariance p a)

def antipodalNormalizedRow {m : ℕ} (p : ℝ≥0∞) (a : ℝ) (s : ActivationRowState m) :
    Vector (m + m) :=
  (antipodalRowSigma p a)⁻¹ • antipodalRawRow p a s

def antipodalSampleRows {n m : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n)
    (s : Fin n → ActivationRowState m) : Vector (m + m) :=
  antipodalNormalizedRow p a (s i)

theorem antipodalCommonVariance_nonneg {p : ℝ≥0∞} (hp : p ≤ 1) (a : ℝ) :
    0 ≤ antipodalCommonVariance p a := by
  have h : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  exact mul_nonneg (mul_nonneg (sq_nonneg a) ENNReal.toReal_nonneg) (sub_nonneg.mpr h)

theorem antipodalRowSigma_pos {p : ℝ≥0∞} (hp : p ≤ 1) (a : ℝ) :
    0 < antipodalRowSigma p a :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (antipodalCommonVariance_nonneg hp a))

private theorem antipodalSignShift_mean {k : ℕ} (j : Fin k) (s u : ℝ) :
    (∫ e : Fin k → Bool, s * activationSign (e j) + u ∂activationPatternLaw k) = u := by
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_fairActivationSign, mul_zero, zero_add]
  simp

private theorem antipodalSignShift_cross {k : ℕ} (j l : Fin k) (s t u : ℝ) :
    (∫ e : Fin k → Bool,
      (s * activationSign (e j) + u) * (t * activationSign (e l) + u) ∂activationPatternLaw k) =
      s * t * (if j = l then 1 else 0) + u ^ 2 := by
  have h (e : Fin k → Bool) :
      (s * activationSign (e j) + u) * (t * activationSign (e l) + u) =
        ((s * t) * (activationSign (e j) * activationSign (e l)) +
          (s * u) * activationSign (e j)) + ((t * u) * activationSign (e l) + u ^ 2) := by ring
  simp_rw [h]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite]
  simp only [integral_const_mul, integral_fairActivationSign_mul, integral_fairActivationSign,
    mul_zero, add_zero, zero_add]
  simp

theorem antipodalRawRow_centered {m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (j : Fin (m + m)) :
    (∫ s, antipodalRawRow p a s j ∂activationRowLaw m p hp) = 0 := by
  have h (s : ActivationRowState m) : antipodalRawRow p a s j =
      if s.1 then
        antipodalPairSign j * activationSign (s.2 (antipodalPairIndex j).succ) + a * (1 - p.toReal)
      else
        antipodalPairSign j * activationSign (s.2 (antipodalPairIndex j).succ) + a * (0 - p.toReal) := by
    cases hs : s.1 <;> simp [antipodalRawRow, antipodalIndicator, hs]
  simp_rw [h]
  rw [integral_activationRowLaw_split
    (fun e => antipodalPairSign j * activationSign (e (antipodalPairIndex j).succ) + a * (1 - p.toReal))
    (fun e => antipodalPairSign j * activationSign (e (antipodalPairIndex j).succ) + a * (0 - p.toReal)),
    antipodalSignShift_mean, antipodalSignShift_mean]
  ring

theorem antipodalRawRow_crossMoment {m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ)
    (j k : Fin (m + m)) :
    (∫ s, antipodalRawRow p a s j * antipodalRawRow p a s k ∂activationRowLaw m p hp) =
      antipodalPairSign j * antipodalPairSign k * (if antipodalPairIndex j = antipodalPairIndex k then 1 else 0) +
        antipodalCommonVariance p a := by
  let e (s : Fin (m + 1) → Bool) (l : Fin (m + m)) := antipodalPairSign l * activationSign (s (antipodalPairIndex l).succ)
  let u := a * (1 - p.toReal)
  let v := a * (0 - p.toReal)
  have h (s : ActivationRowState m) : antipodalRawRow p a s j * antipodalRawRow p a s k =
      if s.1 then (e s.2 j + u) * (e s.2 k + u) else (e s.2 j + v) * (e s.2 k + v) := by
    cases hs : s.1 <;> simp [antipodalRawRow, antipodalIndicator, hs, e, u, v]
  simp_rw [h]
  rw [integral_activationRowLaw_split (fun s => (e s j + u) * (e s k + u))
    (fun s => (e s j + v) * (e s k + v))]
  dsimp only [e]
  rw [antipodalSignShift_cross, antipodalSignShift_cross]
  simp only [Fin.succ_inj]
  unfold u v antipodalCommonVariance
  ring

theorem antipodalNormalizedRow_centered {m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ)
    (j : Fin (m + m)) :
    (∫ s, antipodalNormalizedRow p a s j ∂activationRowLaw m p hp) = 0 := by
  simp only [antipodalNormalizedRow, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    antipodalRawRow_centered p hp, mul_zero]

theorem antipodalNormalizedRow_crossMoment {m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ)
    (j k : Fin (m + m)) :
    (∫ s, antipodalNormalizedRow p a s j * antipodalNormalizedRow p a s k ∂activationRowLaw m p hp) =
      (antipodalPairSign j * antipodalPairSign k * (if antipodalPairIndex j = antipodalPairIndex k then 1 else 0) +
        antipodalCommonVariance p a) / (1 + antipodalCommonVariance p a) := by
  have h (s : ActivationRowState m) :
      antipodalNormalizedRow p a s j * antipodalNormalizedRow p a s k =
        ((antipodalRowSigma p a)⁻¹) ^ 2 *
          (antipodalRawRow p a s j * antipodalRawRow p a s k) := by
    simp only [antipodalNormalizedRow, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h]
  rw [integral_const_mul, antipodalRawRow_crossMoment p hp, inv_pow, antipodalRowSigma,
    Real.sq_sqrt (add_nonneg zero_le_one (antipodalCommonVariance_nonneg hp a)), div_eq_inv_mul]

theorem antipodalSample_observations {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) :
    Observations (activationSampleLaw n m p hp) (antipodalSampleRows p a) := by
  have hMeas (i : Fin n) : Measurable (antipodalSampleRows (m := m) p a i) :=
    measurable_of_finite _
  refine ⟨hn, by omega, hMeas, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_copy_eval n (activationRowLaw m p hp)).comp
      (fun _ => antipodalNormalizedRow p a) (fun _ => measurable_of_finite _)
  · intro i j
    exact (integral_copy_eval n (activationRowLaw m p hp) i
      (f := fun s : ActivationRowState m => antipodalNormalizedRow p a s j)
      (measurable_of_finite _)).trans (antipodalNormalizedRow_centered p hp a j)
  · intro i j
    exact (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp
      (hMeas i)).aestronglyMeasurable).mpr Integrable.of_finite
  · intro j
    have hR (i : Fin n) :
        (∫ s, antipodalSampleRows p a i s j ^ 2 ∂activationSampleLaw n m p hp) = 1 := by
      rw [show (∫ s, antipodalSampleRows p a i s j ^ 2 ∂activationSampleLaw n m p hp) =
        ∫ s, antipodalNormalizedRow p a s j ^ 2 ∂activationRowLaw m p hp from
        integral_copy_eval n (activationRowLaw m p hp) i
          (f := fun s : ActivationRowState m => antipodalNormalizedRow p a s j ^ 2) (measurable_of_finite _)]
      simp_rw [pow_two]
      rw [antipodalNormalizedRow_crossMoment p hp, if_pos rfl, mul_one,
        ← pow_two (antipodalPairSign j), antipodalPairSign_sq]
      exact div_self (add_pos_of_pos_of_nonneg zero_lt_one (antipodalCommonVariance_nonneg hp a)).ne'
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hR, hn₀]

/-- The actual population correlation of the normalized sums recovers the
common Bernoulli contribution and the signed local Rademacher contribution. -/
theorem antipodalSample_correlation {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (j k : Fin (m + m)) :
    correlation (activationSampleLaw n m p hp) (antipodalSampleRows p a) j k =
      (antipodalPairSign j * antipodalPairSign k * (if antipodalPairIndex j = antipodalPairIndex k then 1 else 0) +
        antipodalCommonVariance p a) / (1 + antipodalCommonVariance p a) := by
  have h := antipodalSample_observations hn hm p hp a
  have hR (i : Fin n) :
      (∫ s, antipodalSampleRows p a i s j * antipodalSampleRows p a i s k ∂activationSampleLaw n m p hp) =
      (∫ s, antipodalNormalizedRow p a s j * antipodalNormalizedRow p a s k ∂activationRowLaw m p hp) :=
    integral_copy_eval n (activationRowLaw m p hp) i
      (f := fun s : ActivationRowState m => antipodalNormalizedRow p a s j * antipodalNormalizedRow p a s k)
      (measurable_of_finite _)
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [h.correlation_apply]
  simp only [hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, ← mul_assoc, inv_mul_cancel₀ hn₀, one_mul, antipodalNormalizedRow_crossMoment p hp]

theorem antipodalSample_correlation_same_pair {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) {j k : Fin (m + m)} (hj : j ≠ k)
    (hk : antipodalPairIndex j = antipodalPairIndex k) :
    correlation (activationSampleLaw n m p hp) (antipodalSampleRows p a) j k =
      (antipodalCommonVariance p a - 1) / (1 + antipodalCommonVariance p a) := by
  rw [antipodalSample_correlation hn hm p hp, if_pos hk, mul_one, antipodalPairSign_mul_of_same_pair hj hk]
  ring

theorem antipodalSample_correlation_distinct_pairs {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) {j k : Fin (m + m)} (hk : antipodalPairIndex j ≠ antipodalPairIndex k) :
    correlation (activationSampleLaw n m p hp) (antipodalSampleRows p a) j k =
      antipodalCommonVariance p a / (1 + antipodalCommonVariance p a) := by
  rw [antipodalSample_correlation hn hm p hp, if_neg hk, mul_zero, zero_add]

/-- If the Bernoulli mean count is at most one, the centered count's
mean absolute value is exactly twice its negative contribution at zero. -/
theorem antipodalCenteredCount_integral_abs {n m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    {ν : ℝ} (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hMean : (n : ℝ) * p.toReal = ν) :
    (∫ s : Fin n → ActivationRowState m, |(activationSampleCount s : ℝ) - ν|
      ∂activationSampleLaw n m p hp) = 2 * ν * (1 - p.toReal) ^ n := by
  let law := activationSampleLaw n m p hp
  let E : Set (Fin n → ActivationRowState m) := {s | activationSampleCount s = 0}
  let X (s : Fin n → ActivationRowState m) := (activationSampleCount s : ℝ) - ν
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hPt (s : Fin n → ActivationRowState m) :
      |X s| = X s + E.indicator (fun _ => 2 * ν) s := by
    by_cases hs : s ∈ E
    · have hCount : activationSampleCount s = 0 := hs
      rw [Set.indicator_of_mem hs]
      simp only [X, hCount, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hν]
      ring
    · have hCount : 1 ≤ (activationSampleCount s : ℝ) := by
        have hNat : 1 ≤ activationSampleCount s := by
          have hNe : activationSampleCount s ≠ 0 := hs
          omega
        exact_mod_cast hNat
      rw [Set.indicator_of_not_mem hs, add_zero, abs_of_nonneg (sub_nonneg.mpr (hν₁.trans hCount))]
  have hI : (∫ s, X s ∂law) = 0 := by
    unfold X law
    rw [integral_sub Integrable.of_finite (integrable_const _), activationSampleCount_mean p hp, hMean]
    simp
  change (∫ s, |X s| ∂law) = _
  simp_rw [hPt]
  rw [integral_add Integrable.of_finite Integrable.of_finite, hI, zero_add, integral_indicator_const _ hE]
  have hMass : law.real E = (1 - p.toReal) ^ n := by
    simpa only [law, E, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] using
      activationSampleCount_probability (n := n) (d := m) p hp 0
  rw [hMass, smul_eq_mul]
  ring

theorem antipodalCenteredCount_limitCoefficient_lt_gaussian {ν : ℝ} (hν : 0 < ν) (hν₀ : ν < 1 / 16) :
    2 * ν * Real.exp (-ν) < Real.sqrt (2 * ν / Real.pi) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hνBound : (2 * ν) ^ 2 < ν / 2 := by
    nlinarith only [mul_pos hν (sub_pos.mpr (show ν < (1 / 8 : ℝ) by linarith))]
  have hπBound : ν / 2 ≤ 2 * ν / Real.pi := (le_div_iff₀ hπ).2 (by
    nlinarith only [mul_le_mul_of_nonneg_left Real.pi_lt_four.le hν.le])
  have hSqrt : 2 * ν < Real.sqrt (2 * ν / Real.pi) := by
    apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    exact hνBound.trans_le hπBound
  exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hν.le))).trans_lt hSqrt

end

end ModerateDeviations
