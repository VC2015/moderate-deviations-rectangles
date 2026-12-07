import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! Smooth scalar saturations for the clipped comparison. -/

namespace ModerateDeviations

open Metric Set
open scoped Topology

noncomputable section

private def transitionSaturationBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def transitionSaturationUnit (t : ℝ) : ℝ := t * transitionSaturationBump t

private theorem transitionSaturationUnit_contDiff {k : ℕ∞} :
    ContDiff ℝ k transitionSaturationUnit :=
  contDiff_id.mul transitionSaturationBump.contDiff

private theorem transitionSaturationUnit_eq {t : ℝ} (ht : |t| ≤ 1) :
    transitionSaturationUnit t = t := by
  have h := transitionSaturationBump.one_of_mem_closedBall (x := t)
    (by simpa [mem_closedBall, Real.dist_eq, transitionSaturationBump] using ht)
  simp [transitionSaturationUnit, h]

private theorem transitionSaturationUnit_zero {t : ℝ} (ht : 2 ≤ |t|) :
    transitionSaturationUnit t = 0 := by
  have h := transitionSaturationBump.zero_of_le_dist (x := t)
    (by simpa [Real.dist_eq, transitionSaturationBump] using ht)
  simp [transitionSaturationUnit, h]

private theorem transitionSaturationUnit_abs_le (t : ℝ) : |transitionSaturationUnit t| ≤ 2 := by
  by_cases ht : 2 ≤ |t|
  · simp [transitionSaturationUnit_zero ht]
  · rw [transitionSaturationUnit, abs_mul, abs_of_nonneg (transitionSaturationBump.nonneg' _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) transitionSaturationBump.le_one).trans
      (le_of_not_ge ht)

/-- A smooth cutoff times the identity gives exact identity at thresholds
in the inner interval and a bounded range everywhere. -/
def transitionSaturation (r t : ℝ) : ℝ :=
  r * transitionSaturationUnit (r⁻¹ * t)

theorem transitionSaturation_contDiff (r : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (transitionSaturation r) :=
  contDiff_const.mul (transitionSaturationUnit_contDiff.comp (contDiff_const.mul contDiff_id))

theorem transitionSaturation_eq {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) :
    transitionSaturation r t = t := by
  rw [transitionSaturation, transitionSaturationUnit_eq]
  · rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (div_le_one₀ hr).mpr ht

theorem transitionSaturation_zero {r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ |t|) :
    transitionSaturation r t = 0 := by
  rw [transitionSaturation, transitionSaturationUnit_zero]
  · rw [mul_zero]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (le_div_iff₀ hr).mpr ht

theorem transitionSaturation_abs_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    |transitionSaturation r t| ≤ 2 * r := by
  rw [transitionSaturation, abs_mul, abs_of_nonneg hr, mul_comm 2 r]
  exact mul_le_mul_of_nonneg_left (transitionSaturationUnit_abs_le _) hr

theorem transitionSaturation_rescale {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (t : ℝ) :
    transitionSaturation (r * z) t = z * transitionSaturation r (t / z) := by
  unfold transitionSaturation
  rw [show (r * z)⁻¹ * t = r⁻¹ * (t / z) by field_simp [hr.ne', hz.ne']]
  ring

private theorem transitionSaturation_hasCompactSupport {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (transitionSaturation r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 * r))
  intro t ht
  rw [mem_closedBall, Real.dist_eq, sub_zero]
  exact le_of_lt (lt_of_not_ge (fun h => ht (transitionSaturation_zero hr h)))

private theorem transition_iteratedDeriv_hasCompactSupport (f : ℝ → ℝ)
    (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem transition_iteratedDeriv_bound_of_compactSupport (f : ℝ → ℝ) (k : ℕ)
    (hf : ContDiff ℝ k f) (hS : HasCompactSupport f) :
    ∃ C ≥ 0, ∀ t, |iteratedDeriv k f t| ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedDeriv k le_rfl).bounded_above_of_compact_support
    (transition_iteratedDeriv_hasCompactSupport f hS k)
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro t
  simpa only [Real.norm_eq_abs] using hC t

private theorem transitionSaturationUnit_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ t, |iteratedDeriv k transitionSaturationUnit t| ≤ C := by
  apply transition_iteratedDeriv_bound_of_compactSupport _ k transitionSaturationUnit_contDiff
  exact transitionSaturationBump.hasCompactSupport.mul_left

/-- The first, second and third derivatives have the scaling
bounds used in the threshold saturation argument. -/
theorem transitionSaturation_deriv_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r → ∀ t,
      |iteratedDeriv (k + 1) (transitionSaturation r) t| ≤ C / r ^ k := by
  obtain ⟨C, hC, h⟩ := transitionSaturationUnit_bound (k + 1)
  refine ⟨C, hC, ?_⟩
  intro r hr t
  have hs : ContDiff ℝ (k + 1 : ℕ) (fun t => transitionSaturationUnit (r⁻¹ * t)) :=
    transitionSaturationUnit_contDiff.comp (contDiff_const.mul contDiff_id)
  rw [show transitionSaturation r = (fun t => r * transitionSaturationUnit (r⁻¹ * t)) from rfl,
    iteratedDeriv_const_mul hs.contDiffAt,
    iteratedDeriv_comp_const_mul transitionSaturationUnit_contDiff, abs_mul, abs_mul,
    abs_of_pos hr, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _), pow_succ]
  calc
    _ = (r * r⁻¹) * (r⁻¹ ^ k *
        |iteratedDeriv (k + 1) transitionSaturationUnit (r⁻¹ * t)|) := by ring
    _ ≤ C / r ^ k := by
      rw [mul_inv_cancel₀ hr.ne', one_mul, inv_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (h _) (inv_nonneg.mpr (pow_nonneg hr.le _))

/-- The variance saturation has positive radicand in the entire domain. -/
def transitionVarianceSaturation (r t : ℝ) : ℝ :=
  Real.sqrt (1 + transitionSaturation r t)

theorem transitionVarianceSaturation_radicand_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2)
    (t : ℝ) : 0 < 1 + transitionSaturation r t := by
  have h := (abs_le.mp (transitionSaturation_abs_le hr t)).1
  linarith only [h, hr']

theorem transitionVarianceSaturation_contDiff {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2)
    {k : ℕ∞} : ContDiff ℝ k (transitionVarianceSaturation r) :=
  (contDiff_const.add (transitionSaturation_contDiff r)).sqrt
    (fun t => (transitionVarianceSaturation_radicand_pos hr hr' t).ne')

/-- The square-root transform has bounded derivatives of all positive
orders. It differs from the constant one only inside the saturation window. -/
theorem transitionVarianceSaturation_deriv_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (k : ℕ) :
    ∃ C ≥ 0, ∀ t, |iteratedDeriv (k + 1) (transitionVarianceSaturation r) t| ≤ C := by
  let W := fun t => transitionVarianceSaturation r t - 1
  have hW : ContDiff ℝ (k + 1 : ℕ) W :=
    (transitionVarianceSaturation_contDiff hr.le hr').sub contDiff_const
  have hS : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 * r))
    intro t ht
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    refine le_of_lt (lt_of_not_ge (fun h => ht ?_))
    simp [W, transitionVarianceSaturation, transitionSaturation_zero hr h]
  obtain ⟨C, hC, h⟩ := transition_iteratedDeriv_bound_of_compactSupport W (k+1) hW hS
  refine ⟨C, hC, fun t => ?_⟩
  rw [show transitionVarianceSaturation r = fun t => 1 + W t by funext t; dsimp [W]; ring,
    iteratedDeriv_const_add (Nat.succ_pos k)]
  exact h t

end

end ModerateDeviations
