import ModerateDeviations.TransitionAntipodalTails
import RectangleCLTCompanion.LowerMaxCDFLimits
import RectangleCLTCompanion.SplitV4.GaussianExtremeCalibration
import Mathlib.Algebra.GeomSum

/-! The base Gaussian maximum density at vanishing and fixed tail levels. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped BigOperators Topology

noncomputable section

private theorem antipodal_binomial_tail_ratio_bounds {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (1 - p) ^ (n - 1) ≤ (1 - (1 - p) ^ n) / ((n : ℝ) * p) ∧
      (1 - (1 - p) ^ n) / ((n : ℝ) * p) ≤ 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₀ : 0 ≤ 1 - p := by linarith
  have h₁ : 1 - p ≤ 1 := sub_le_self _ hp.le
  have hGeom : 1 - (1 - p) ^ n = (∑ j ∈ Finset.range n, (1 - p) ^ j) * p := by
    simpa only [sub_sub_cancel] using (geom_sum_mul_neg (1 - p) n).symm
  have hLower : (n : ℝ) * (1 - p) ^ (n - 1) ≤ ∑ j ∈ Finset.range n, (1 - p) ^ j := by
    calc
      _ = ∑ _j ∈ Finset.range n, (1 - p) ^ (n - 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one h₀ h₁ (by
        have hk := Finset.mem_range.mp hj
        omega)
  have hUpper : (∑ j ∈ Finset.range n, (1 - p) ^ j) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => pow_le_one₀ h₀ h₁
      _ = _ := by simp
  rw [hGeom]
  constructor
  · apply (le_div_iff₀ (mul_pos hn' hp)).2
    exact (by simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hLower hp.le)
  · apply (div_le_iff₀ (mul_pos hn' hp)).2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hUpper hp.le

def antipodalDerivativeLimit (s : ℝ) : ℝ :=
  if s = 0 then 1 else s / (Real.exp s - 1)

theorem antipodalDerivativeLimit_pos {s : ℝ} (hs : 0 ≤ s) : 0 < antipodalDerivativeLimit s := by
  unfold antipodalDerivativeLimit
  split_ifs with h
  · norm_num
  · have h₀ : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    exact div_pos h₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr h₀))

/-- The normalized density of the independent absolute Gaussian maximum
has the printed limit at vanishing as well as positive tail levels. -/
theorem antipodalGaussianBaseDensity_tendsto {x : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hx : Tendsto x atTop atTop)
    (hScale : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s)) :
    Tendsto (fun n => antipodalGaussianBaseDensity n (x n) /
      (x n * antipodalGaussianBaseTailFormula n (x n))) atTop (𝓝 (antipodalDerivativeLimit s)) := by
  let q (n : ℕ) := 2 * normalSurvival (x n)
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let A (n : ℕ) := (1 - q n) ^ (n - 1)
  have hTail : Tendsto (fun n => normalSurvival (x n)) atTop (𝓝 0) :=
    normalUpperTail_tendsto_zero.comp hx
  have hq : Tendsto q atTop (𝓝 0) := by simpa only [mul_zero] using hTail.const_mul 2
  have hq₀ (n : ℕ) : 0 < q n := mul_pos (by norm_num) (normalSurvival_pos _)
  have hq₁ : ∀ᶠ n in atTop, q n < 1 := hq.eventually_lt_const zero_lt_one
  have hNq : Tendsto (fun n : ℕ => (n : ℝ) * q n) atTop (𝓝 s) := by
    convert hScale using 1
    funext n
    unfold q
    ring
  have hA : Tendsto A atTop (𝓝 (Real.exp (-s))) := by
    apply tendsto_one_sub_pow_of_tail hq
    have hSub := hNq.sub hq
    rw [sub_zero] at hSub
    refine hSub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_mul, one_mul]
  have hP : Tendsto P atTop (𝓝 (1 - Real.exp (-s))) := by
    exact tendsto_const_nhds.sub (tendsto_one_sub_pow_of_tail hq hNq)
  have hP₀ : ∀ᶠ n in atTop, 0 < P n := by
    filter_upwards [hq₁, eventually_gt_atTop (0 : ℕ)] with n hn hnn
    change 0 < 1 - (1 - q n) ^ n
    have hB := pow_lt_one₀ (by linarith : 0 ≤ 1 - q n)
      (sub_lt_self 1 (hq₀ n)) hnn.ne'
    exact sub_pos.mpr hB
  have hMills : Tendsto (fun n => gaussianPDFReal 0 1 (x n) /
      (x n * normalSurvival (x n))) atTop (𝓝 1) :=
    tendsto_normal_mills_density_ratio.comp hx
  have hProduct : Tendsto (fun n : ℕ => ((n : ℝ) * q n / P n) * A n) atTop
      (𝓝 (antipodalDerivativeLimit s)) := by
    by_cases hzero : s = 0
    · subst s
      have hA₁ : Tendsto A atTop (𝓝 1) := by simpa using hA
      have hRatio : Tendsto (fun n : ℕ => P n / ((n : ℝ) * q n)) atTop (𝓝 1) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hA₁ tendsto_const_nhds
        · filter_upwards [hq₁, eventually_gt_atTop (0 : ℕ)] with n hqn hnn
          exact (antipodal_binomial_tail_ratio_bounds hnn (hq₀ n) hqn).1
        · filter_upwards [hq₁, eventually_gt_atTop (0 : ℕ)] with n hqn hnn
          exact (antipodal_binomial_tail_ratio_bounds hnn (hq₀ n) hqn).2
      have hInv : Tendsto (fun n : ℕ => (n : ℝ) * q n / P n) atTop (𝓝 1) := by
        simpa only [inv_div, inv_one] using hRatio.inv₀ one_ne_zero
      simpa only [antipodalDerivativeLimit, if_pos rfl, mul_one] using hInv.mul hA₁
    · have hs₀ : 0 < s := lt_of_le_of_ne hs (Ne.symm hzero)
      have hDen : 0 < 1 - Real.exp (-s) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs₀))
      have hC : s / (1 - Real.exp (-s)) * Real.exp (-s) = antipodalDerivativeLimit s := by
        rw [antipodalDerivativeLimit, if_neg hzero, Real.exp_neg]
        rw [Real.exp_neg] at hDen
        have hExp := Real.exp_pos s
        have hExp₁ : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs₀)
        field_simp [hDen.ne', hExp.ne', hExp₁.ne']
        ring
      rw [← hC]
      exact (hNq.div hP hDen.ne').mul hA
  have hBoth := hMills.mul hProduct
  simp only [one_mul] at hBoth
  refine hBoth.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hP₀] with n hn hp
  have hTailPos := normalSurvival_pos (x n)
  unfold antipodalGaussianBaseDensity
  change gaussianPDFReal 0 1 (x n) / (x n * normalSurvival (x n)) *
      (((n : ℝ) * (2 * normalSurvival (x n)) / P n) * A n) =
    2 * (n : ℝ) * gaussianPDFReal 0 1 (x n) * A n / (x n * P n)
  field_simp [hn.ne', hp.ne', hTailPos.ne']
  ring

end

end ModerateDeviations
