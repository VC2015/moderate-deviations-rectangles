import ModerateDeviations.HeterogeneousScalarSharpnessModel
import ModerateDeviations.HeterogeneousScalarSharpnessCount
import ModerateDeviations.SharpnessGaussianTail
import ModerateDeviations.SharpnessRademacherTail

/-!
# Scalar shock tails

The reflected statistic has an upper-tail lower bound from any fixed
activation count. This uses the same fair signs that enter the shock sample.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology
open Asymptotics Filter

noncomputable section

/-- The reflected fair sign in each shock row. -/
def scalarShockReflectedSign (s : ActivationRowState 1) : ℝ := -activationSign (s.2 0)

/-- The normalized sum of the reflected signs. -/
def scalarShockSignSum {n : ℕ} (s : Fin n → ActivationRowState 1) : ℝ :=
  (1 / Real.sqrt n) * ∑ i, scalarShockReflectedSign (s i)

private theorem abs_scalarShockReflectedSign (s : ActivationRowState 1) :
    |scalarShockReflectedSign s| = 1 := by
  cases h : s.2 0 <;> norm_num [scalarShockReflectedSign, activationSign, h]

/-- The normalized squared denominator before population standardization. -/
def scalarShockRawSecond {n : ℕ} (p A : ℝ) (s : Fin n → ActivationRowState 1) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, scalarShock p A (s i) ^ 2

private def markedShockSignSum {n : ℕ} (s : Fin n → ActivationRowState 1) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = true), scalarShockReflectedSign (s i)

private theorem abs_markedShockSignSum_le {n : ℕ} (s : Fin n → ActivationRowState 1) :
    |markedShockSignSum s| ≤ activationSampleCount s := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_scalarShockReflectedSign,
    activationSampleCount])

private theorem abs_sum_scalarShockReflectedSign_le {n : ℕ}
    (s : Fin n → ActivationRowState 1) :
    |∑ i, scalarShockReflectedSign (s i)| ≤ n := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_scalarShockReflectedSign])

private theorem sum_scalarShock_indicator {n : ℕ} (s : Fin n → ActivationRowState 1) :
    (∑ i, (if (s i).1 then 1 else 0 : ℝ)) = activationSampleCount s := by
  rw [← Finset.sum_filter]
  simp [activationSampleCount]

theorem scalarShock_reflected_unscaled_sum {n : ℕ} (p A : ℝ)
    (s : Fin n → ActivationRowState 1) :
    (∑ i, -scalarShock p A (s i)) =
      (∑ i, scalarShockReflectedSign (s i)) + A * ((n : ℝ) * p - activationSampleCount s) := by
  have h (i : Fin n) : -scalarShock p A (s i) =
      scalarShockReflectedSign (s i) + A * (p - (if (s i).1 then 1 else 0)) := by
    unfold scalarShock scalarShockReflectedSign
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, markedShockSignSum, sum_scalarShock_indicator]
  simp [activationSampleCount]

/-- Expand the squared denominator using the total sign sum and the
signs at the marked rows. -/
theorem scalarShock_unscaled_sum_squares {n : ℕ} (p A : ℝ)
    (s : Fin n → ActivationRowState 1) :
    (∑ i, scalarShock p A (s i) ^ 2) =
      (n : ℝ) + 2 * A * (p * (∑ i, scalarShockReflectedSign (s i)) -
        markedShockSignSum s) +
        A ^ 2 * ((activationSampleCount s : ℝ) * (1 - 2 * p) + (n : ℝ) * p ^ 2) := by
  have h (i : Fin n) :
      scalarShock p A (s i) ^ 2 =
        1 + 2 * A * (p * scalarShockReflectedSign (s i) -
          (if (s i).1 then scalarShockReflectedSign (s i) else 0)) +
          A ^ 2 * ((if (s i).1 then 1 else 0) * (1 - 2 * p) + p ^ 2) := by
    cases h₁ : (s i).1 <;> cases h₂ : (s i).2 0 <;>
      norm_num [scalarShock, scalarShockReflectedSign, activationSign, h₁, h₂] <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, markedShockSignSum, sum_scalarShock_indicator]
  simp [activationSampleCount]

/-- Uniform quadratic error at count k for the reflected tail lower bound. -/
def scalarShockQuadraticError (n k : ℕ) (p t : ℝ) : ℝ :=
  2 * (t / Real.sqrt n) * ((k : ℝ) + n * p) + n * p ^ 2

private theorem scalarShockQuadraticError_nonneg {n k : ℕ} {p t : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t) : 0 ≤ scalarShockQuadraticError n k p t := by
  unfold scalarShockQuadraticError
  positivity

theorem scalarShockRawSecond_le {n : ℕ} (hn : 0 < n) {p A t : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (hAt : A * t = Real.sqrt n)
    (s : Fin n → ActivationRowState 1) :
    scalarShockRawSecond p A s ≤
      1 + ((activationSampleCount s : ℝ) +
        scalarShockQuadraticError n (activationSampleCount s) p t) / t ^ 2 := by
  let k : ℝ := activationSampleCount s
  let S := ∑ i, scalarShockReflectedSign (s i)
  let H := markedShockSignSum s
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn₀
  have hA : A = Real.sqrt n / t := (eq_div_iff ht.ne').mpr hAt
  have hSq := Real.sq_sqrt hn₀.le
  have hCross : p * S - H ≤ k + n * p := by
    have hH : -H ≤ k := (neg_le_abs _).trans (abs_markedShockSignSum_le s)
    have hS := mul_le_mul_of_nonneg_left
      ((le_abs_self S).trans (abs_sum_scalarShockReflectedSign_le s)) hp
    simpa only [mul_comm p (n : ℝ)] using sub_le_iff_le_add.mpr (by linarith)
  have hVar : k * (1 - 2 * p) + n * p ^ 2 ≤ k + n * p ^ 2 := by
    linarith only [mul_nonneg (show 0 ≤ k by positivity) hp]
  have hId : scalarShockRawSecond p A s =
      1 + (2 * (t / Real.sqrt n) * (p * S - H) +
        (k * (1 - 2 * p) + n * p ^ 2)) / t ^ 2 := by
    rw [scalarShockRawSecond, scalarShock_unscaled_sum_squares]
    change (1 / (n : ℝ)) * ((n : ℝ) + 2 * A * (p * S - H) +
      A ^ 2 * (k * (1 - 2 * p) + n * p ^ 2)) = _
    rw [hA, ← hSq]
    field_simp
    ring_nf
    rw [hSq]
    ring
  rw [hId, scalarShockQuadraticError]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  have hMul := mul_le_mul_of_nonneg_left hCross
    (show 0 ≤ 2 * (t / Real.sqrt (n : ℝ)) by positivity)
  linarith only [hMul, hVar]

/-- The common positive population standardization cancels exactly
from the self-normalized statistic, including at a zero denominator. -/
theorem selfNormalizedSum_scalarShockRows_reflected {n : ℕ} {p : ℝ≥0∞} (hp : p ≤ 1)
    (A : ℝ) (s : Fin n → ActivationRowState 1) :
    selfNormalizedSum (scalarShockRows p A (-1)) s 0 =
      ((1 / Real.sqrt n) * ∑ i, -scalarShock p.toReal A (s i)) /
        Real.sqrt (scalarShockRawSecond p.toReal A s) := by
  let sigma := scalarShockSigma p.toReal A
  have hp₀ : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hp₁ : p.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hSigma : 0 < sigma := zero_lt_one.trans_le (one_le_scalarShockSigma hp₀ hp₁)
  have hRaw : 0 ≤ scalarShockRawSecond p.toReal A s := by
    unfold scalarShockRawSecond
    positivity
  have hDen : empiricalSecondMoment (scalarShockRows p A (-1)) s 0 =
      scalarShockRawSecond p.toReal A s / sigma ^ 2 := by
    unfold empiricalSecondMoment
    simp only [scalarShockRows, neg_mul, one_mul, div_pow, neg_sq, ← Finset.sum_div,
      ← mul_div_assoc, scalarShockRawSecond, sigma]
  have hNum : ordinarySum (scalarShockRows p A (-1)) s 0 =
      ((1 / Real.sqrt n) * ∑ i, -scalarShock p.toReal A (s i)) / sigma := by
    simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, scalarShockRows, neg_mul, one_mul, ← Finset.sum_div, ← mul_div_assoc,
      one_div, sigma]
  rw [selfNormalizedSum, hNum, hDen, Real.sqrt_div hRaw,
    Real.sqrt_sq hSigma.le, div_div_div_cancel_right₀ hSigma.ne']

/-- The fair-sign cutoff which guarantees a reflected shock exceedance at
a fixed number of marked observations. -/
def scalarShockReflectedCutoff (n k : ℕ) (p t : ℝ) : ℝ :=
  t + (3 * (k : ℝ) / 2 - n * p + scalarShockQuadraticError n k p t / 2) / t

theorem scalarShock_reflectedCutoff_lt_imp {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : p ≤ 1)
    {A t : ℝ} (ht : 0 < t) (hAt : A * t = Real.sqrt n) (s : Fin n → ActivationRowState 1)
    (hCut : scalarShockReflectedCutoff n (activationSampleCount s) p.toReal t < scalarShockSignSum s) :
    t < selfNormalizedSum (scalarShockRows p A (-1)) s 0 := by
  let k : ℝ := activationSampleCount s
  let Q := scalarShockRawSecond p.toReal A s
  let e := scalarShockQuadraticError n (activationSampleCount s) p.toReal t
  let N := (1 / Real.sqrt n) * ∑ i, -scalarShock p.toReal A (s i)
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRoot : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn₀
  have he : 0 ≤ e := scalarShockQuadraticError_nonneg ENNReal.toReal_nonneg ht.le
  have hk : 0 ≤ k := by positivity
  have hQ : Q ≤ 1 + (k + e) / t ^ 2 :=
    scalarShockRawSecond_le hn ENNReal.toReal_nonneg ht hAt s
  have hN : N = scalarShockSignSum s + (n * p.toReal - k) / t := by
    dsimp only [N]
    rw [scalarShock_reflected_unscaled_sum, mul_add]
    change scalarShockSignSum s +
      (1 / Real.sqrt n) * (A * (n * p.toReal - k)) = _
    rw [show A = Real.sqrt n / t from (eq_div_iff ht.ne').mpr hAt]
    field_simp
  have hShift : t + (k + e) / (2 * t) < N := by
    change t + (3 * k / 2 - n * p.toReal + e / 2) / t < scalarShockSignSum s at hCut
    rw [hN]
    calc
      _ = (t + (3 * k / 2 - n * p.toReal + e / 2) / t) + (n * p.toReal - k) / t := by
        field_simp
        ring
      _ < _ := add_lt_add_right hCut _
  have hSqrtQ : Real.sqrt Q ≤ 1 + (k + e) / (2 * t ^ 2) := by
    have hU : 0 ≤ (k + e) / (2 * t ^ 2) := by positivity
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [hQ, sq_nonneg ((k + e) / (2 * t ^ 2)),
        show (k + e) / t ^ 2 = 2 * ((k + e) / (2 * t ^ 2)) by ring]
  have hNorm : t * Real.sqrt Q < N := by
    have hMul := mul_le_mul_of_nonneg_left hSqrtQ ht.le
    apply hMul.trans_lt
    convert hShift using 1
    field_simp
    ring
  have hQ₀ : 0 < Q := by
    have hQNonneg : 0 ≤ Q := by
      unfold Q scalarShockRawSecond
      positivity
    rcases hQNonneg.eq_or_lt with hQZero | hQPos
    · exfalso
      have hSum : (∑ i, scalarShock p.toReal A (s i) ^ 2) = 0 :=
        (mul_eq_zero.mp hQZero.symm).resolve_left (by positivity)
      have hz (i : Fin n) : scalarShock p.toReal A (s i) = 0 := by
        have hSq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hSum i
          (Finset.mem_univ i)
        exact (pow_eq_zero hSq)
      have hN₀ : N = 0 := by simp only [N, hz, neg_zero, Finset.sum_const_zero, mul_zero]
      rw [hN₀] at hNorm
      exact (not_lt_of_ge (by positivity)) hNorm
    · exact hQPos
  rw [selfNormalizedSum_scalarShockRows_reflected hp]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr hQ₀)).mpr hNorm

theorem tendsto_scalarShockLevel_atTop {κ ρ q : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hq : 2 < q) : Tendsto (scalarShockLevel κ ρ q) atTop atTop :=
  ((tendsto_rpow_atTop (div_pos (sub_pos.mpr hq) (by positivity : 0 < 2 * q))).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)

/-- The fair-sign lower bound has its exact Gaussian tail ratio at
each fixed activation count. -/
theorem tendsto_scalarShockReflectedCutoff_rademacher_ratio {κ ρ q : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : 2 < q) (hq₁ : q ≤ 3) (k : ℕ) :
    let t := scalarShockLevel κ ρ q
    let y n := scalarShockReflectedCutoff n k (scalarShockProbability κ n).toReal (t n)
    Tendsto (fun n => familyRademacherUpperTail n (y n) / normalSurvival (t n))
      atTop (𝓝 (Real.exp (κ - 3 * (k : ℝ) / 2))) := by
  let t := scalarShockLevel κ ρ q
  let p n := (scalarShockProbability κ n).toReal
  let e n := scalarShockQuadraticError n k (p n) (t n)
  let delta n := 3 * (k : ℝ) / 2 - n * p n + e n / 2
  let y n := scalarShockReflectedCutoff n k (p n) (t n)
  let c := (κ / ρ) ^ (1 / q)
  let b := (q - 2) / (2 * q)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge := hN.eventually_ge_atTop κ
  have ht : Tendsto t atTop atTop := tendsto_scalarShockLevel_atTop hκ hρ hq
  have hb : b ≤ 1 / 6 := by
    dsimp [b]
    rw [div_le_iff₀ (show 0 < 2 * q by positivity)]
    linarith only [hq₁]
  have hLin : Tendsto (fun n : ℕ => t n / Real.sqrt n) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1 / 2 - b by linarith only [hb])).comp hN).const_mul c
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hLarge] with n hn
    have hn₀ := hκ.trans_le hn
    change c * (n : ℝ) ^ (-(1 / 2 - b)) = c * (n : ℝ) ^ b / Real.sqrt n
    rw [show -(1 / 2 - b) = b - 1 / 2 by ring, Real.rpow_sub hn₀, Real.sqrt_eq_rpow,
      ← mul_div_assoc]
  have hQuartic : Tendsto (fun n : ℕ => t n ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1 - b * 4 by linarith only [hb])).comp hN).const_mul
      (c ^ 4)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hLarge] with n hn
    have hn₀ := hκ.trans_le hn
    change c ^ 4 * (n : ℝ) ^ (-(1 - b * 4)) = (c * (n : ℝ) ^ b) ^ 4 / (n : ℝ)
    rw [show -(1 - b * 4) = b * ((4 : ℕ) : ℝ) - 1 by
      push_cast
      ring,
      Real.rpow_sub hn₀, Real.rpow_one, Real.rpow_mul_natCast hn₀.le, mul_pow, mul_div_assoc]
  have hpN : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 κ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hLarge] with n hn
    dsimp only [p]
    rw [scalarShockProbability_toReal hκ.le hn]
    field_simp [(hκ.trans_le hn).ne']
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := (hN.inv_tendsto_atTop.const_mul κ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hLarge] with n hn
    exact (scalarShockProbability_toReal hκ.le hn).symm
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (hLin.const_mul 2).mul (hpN.const_add (k : ℝ))
    have h' := h.add (hpN.mul hp)
    simp only [mul_zero, zero_mul, add_zero] at h'
    apply h'.congr
    intro n
    change _ = scalarShockQuadraticError n k (p n) (t n)
    unfold scalarShockQuadraticError
    ring
  have hDelta : Tendsto delta atTop (𝓝 (3 * (k : ℝ) / 2 - κ)) := by
    simpa [delta] using (hpN.const_sub (3 * (k : ℝ) / 2)).add (he.div_const 2)
  have hShift : Tendsto (fun n => t n * (t n - y n)) atTop
      (𝓝 (κ - 3 * (k : ℝ) / 2)) := by
    rw [show κ - 3 * (k : ℝ) / 2 = -(3 * (k : ℝ) / 2 - κ) by ring]
    refine hDelta.neg.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    change -delta n = t n * (t n - (t n + delta n / t n))
    field_simp
    ring
  have hYRatio : Tendsto (fun n => y n / t n) atTop (𝓝 1) := by
    have h := (hDelta.mul (ht.inv_tendsto_atTop.pow 2)).const_add 1
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    change 1 + delta n * (t n)⁻¹ ^ 2 = (t n + delta n / t n) / t n
    field_simp
    ring
  have hy : Tendsto y atTop atTop := by
    refine (ht.atTop_mul_pos zero_lt_one hYRatio).congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    exact mul_div_cancel₀ (y n) htn.ne'
  have hYSqrt : Tendsto (fun n : ℕ => (1 + y n) / Real.sqrt n) atTop (𝓝 0) := by
    have hSqrt := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN).inv_tendsto_atTop
    have h := hSqrt.add (hYRatio.mul hLin)
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    change ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ + y n / t n * (t n / Real.sqrt n) =
      (1 + y n) / Real.sqrt n
    rw [← Real.sqrt_eq_rpow, add_div, one_div, div_mul_div_cancel₀ htn.ne']
  have hYQuartic : Tendsto (fun n => y n ^ 4 / n) atTop (𝓝 0) := by
    have h := (hYRatio.pow 4).mul hQuartic
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ htn.ne')]
  have hRad := tendsto_familyRademacherUpperTail_ratio (eventually_ge_atTop 1)
    (hy.eventually_ge_atTop 0) hYSqrt hYQuartic
  have hGauss := tendsto_normalSurvival_ratio_of_scaled_displacement ht hShift
  have h := hRad.mul hGauss
  rw [one_mul] at h
  refine h.congr ?_
  intro n
  change familyRademacherUpperTail n (y n) / standardNormalUpperTail (y n) *
    (standardNormalUpperTail (y n) / standardNormalUpperTail (t n)) = _
  exact div_mul_div_cancel₀ (standardNormalUpperTail_pos _).ne'

/-- The reflected scalar shock statistic has a nonvanishing relative
Gaussian error at the critical moderate-deviation threshold. Only samples
with zero or one marks are needed for the lower bound. -/
theorem eventually_scalarShock_reflected_tail_ratio_gt {κ ρ q r : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : 2 < q) (hq₁ : q ≤ 3)
    (hr : r < 1 + κ * Real.exp (-(3 / 2))) :
    ∀ᶠ n in atTop,
      let p := scalarShockProbability κ n
      let t := scalarShockLevel κ ρ q n
      let X := scalarShockRows p (scalarShockAmplitude κ ρ q n) (-1)
      r < (activationSampleLaw n 1 p (scalarShockProbability_le_one κ n)).real
        {s | t < selfNormalizedSum X s 0} / normalSurvival t := by
  let p := scalarShockProbability κ
  let t := scalarShockLevel κ ρ q
  let A := scalarShockAmplitude κ ρ q
  let X (n : ℕ) : Fin n → (Fin n → ActivationRowState 1) → Vector 1 :=
    scalarShockRows (p n) (A n) (-1)
  let E (n : ℕ) := {s | t n < selfNormalizedSum (X n) s 0}
  let y (k n : ℕ) := scalarShockReflectedCutoff n k (p n).toReal (t n)
  have hIncl (k : ℕ) : ∀ᶠ n in atTop,
      {s : Fin n → ActivationRowState 1 | activationSampleCount s = k ∧
        y k n < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)} ⊆ E n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      (tendsto_scalarShockLevel_atTop hκ hρ hq).eventually_gt_atTop 0]
      with n hn ht s hs
    change activationSampleCount s = k ∧ y k n < scalarShockSignSum s at hs
    apply scalarShock_reflectedCutoff_lt_imp hn (scalarShockProbability_le_one κ n) ht
      (scalarShockAmplitude_mul_level hκ hρ (by linarith) hn)
    rw [hs.1]
    exact hs.2
  apply eventually_scalarShock_tail_ratio_gt_of_count_inclusions hκ.le E (y 0) (y 1)
    (fun n => normalSurvival (t n)) (Eventually.of_forall fun _ => normalSurvival_pos _)
    (hIncl 0) (hIncl 1)
    (tendsto_scalarShockReflectedCutoff_rademacher_ratio hκ hρ hq hq₁ 0)
    (tendsto_scalarShockReflectedCutoff_rademacher_ratio hκ hρ hq hq₁ 1)
  norm_num only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, sub_zero, mul_one]
  rwa [scalarShock_two_count_limit_eq]

/-- The critical construction lies in the little-o range of every
strictly larger scalar power. -/
theorem scalarShockLevel_isLittleO_of_exponent_lt {κ ρ q exponent : ℝ}
    (hExponent : (q - 2) / (2 * q) < exponent) :
    scalarShockLevel κ ρ q =o[atTop] fun n => (n : ℝ) ^ exponent := by
  let c := (κ / ρ) ^ (1 / q)
  let b := (q - 2) / (2 * q)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN₀ := hN.eventually_gt_atTop 0
  refine isLittleO_of_tendsto' (hN₀.mono fun n hn h => (Real.rpow_pos_of_pos hn _).ne' h |>.elim) ?_
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hExponent)).comp hN).const_mul c
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hN₀] with n hn
  change c * (n : ℝ) ^ (-(exponent - b)) = c * (n : ℝ) ^ b / (n : ℝ) ^ exponent
  rw [show -(exponent - b) = b - exponent by ring, Real.rpow_sub hn, ← mul_div_assoc]

end
end ModerateDeviations
