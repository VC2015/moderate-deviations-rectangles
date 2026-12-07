import ModerateDeviations.Denominator
import ModerateDeviations.BoundedRelative
import Mathlib.Data.Real.Pi.Bounds

/-! The logarithmic scales and constants for the replicated bounded denominator transfer. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- Factor the ordinary Bernstein radius into its Gaussian scale and the
dimensionless bounded-observation term. -/
theorem ordinarySumRadius_eq {n : ℕ} (hn : 0 < (n : ℝ)) (B : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    ordinarySumRadius B n u =
      2 * Real.sqrt u * (1 + B * Real.sqrt u / Real.sqrt (n : ℝ)) := by
  let p := Real.sqrt (n : ℝ)
  let w := Real.sqrt u
  have hp : p ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hw : w ^ 2 = u := Real.sq_sqrt hu
  change (w * (2 * p) + u * (2 * B)) / p = 2 * w * (1 + B * w / p)
  rw [← hw]
  field_simp [hp] <;> ring

/-- The denominator radius is small when the dimensionless bounded-observation
term is small. -/
theorem empiricalSecondMomentRadius_eq {n : ℕ} (hn : 0 < (n : ℝ)) (B : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    let t := B * Real.sqrt u / Real.sqrt (n : ℝ)
    empiricalSecondMomentRadius B n u = 2 * t * (1 + t) := by
  let p := Real.sqrt (n : ℝ)
  let w := Real.sqrt u
  have hp : p ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hp2 : p ^ 2 = (n : ℝ) := Real.sq_sqrt hn.le
  have hw : w ^ 2 = u := Real.sq_sqrt hu
  change (w * (2 * (B * p)) + u * (2 * B ^ 2)) / (n : ℝ) =
    2 * (B * w / p) * (1 + B * w / p)
  rw [← hp2, ← hw]
  field_simp [hp] <;> ring

/-- Quantitative radius algebra for the bounded self-normalized comparison.
Here H is the paper's logarithmic scale and g is its tail-adjusted width. -/
theorem selfNormalized_radii_bound {n : ℕ} {B u H g : ℝ}
    (hn : 0 < (n : ℝ)) (hB : 0 < B) (hu : 0 < u)
    (hH : 1 ≤ H) (huH : u ≤ 2 * H) (hg : 1 / 2 ≤ g)
    (hrate : B * g * H / Real.sqrt (n : ℝ) ≤ 1 / 32) :
    empiricalSecondMomentRadius B n u ≤ 1 / 2 ∧
      0 < 2 * ordinarySumRadius B n u * empiricalSecondMomentRadius B n u ∧
      2 * ordinarySumRadius B n u * empiricalSecondMomentRadius B n u ≤
        32 * B * H / Real.sqrt (n : ℝ) := by
  let p := Real.sqrt (n : ℝ)
  let w := Real.sqrt u
  let t := B * w / p
  have hp : 0 < p := Real.sqrt_pos.mpr hn
  have hw : 0 < w := Real.sqrt_pos.mpr hu
  have ht : 0 < t := div_pos (mul_pos hB hw) hp
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hwH : w ≤ 2 * H := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · exact huH.trans (by nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hH)])
  have htR : t ≤ 4 * (B * g * H / p) := by
    calc
      _ ≤ B * (2 * H) / p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwH hB.le) hp.le
      _ ≤ B * (4 * g * H) / p := by
        apply div_le_div_of_nonneg_right _ hp.le
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact mul_le_mul_of_nonneg_right (by linarith) hH0
      _ = _ := by ring
  have ht8 : t ≤ 1 / 8 :=
    htR.trans (by linarith [hrate])
  have hq : ordinarySumRadius B n u = 2 * w * (1 + t) := ordinarySumRadius_eq hn B hu.le
  have hr : empiricalSecondMomentRadius B n u = 2 * t * (1 + t) :=
    empiricalSecondMomentRadius_eq hn B hu.le
  have hwt : w * t = B * u / p := by
    calc
      _ = B * w ^ 2 / p := by dsimp [t]; ring
      _ = _ := by rw [show w ^ 2 = u from Real.sq_sqrt hu.le]
  rw [hq, hr]
  refine ⟨?_, by positivity, ?_⟩
  · calc
      _ ≤ (2 * (1 / 8 : ℝ)) * (1 + 1 / 8) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  · calc
      _ = 8 * (w * t) * (1 + t) ^ 2 := by ring
      _ = 8 * (B * u / p) * (1 + t) ^ 2 := by rw [hwt]
      _ ≤ 8 * (B * u / p) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + t ≤ 1 + 1 / 8) 2).trans
          (by norm_num)
      _ = 16 * B * u / p := by ring
      _ ≤ 32 * B * H / p := by
        apply div_le_div_of_nonneg_right _ hp.le
        have hh := mul_le_mul_of_nonneg_left huH (by positivity : 0 ≤ 16 * B)
        linarith only [hh]


/-- The Bernstein confidence parameter on k copies is positive and at most
twice the paper's logarithmic scale. -/
theorem replicated_log_confidence_bounds {n d k : ℕ} {α : ℝ} (hn : 2 ≤ n) (hd : 0 < d)
    (hk : 0 < k) (hα : 0 < α) (hα1 : α ≤ 1) (hK : (k : ℝ) ≤ 1 / α) :
    1 ≤ rectangleLogScale n d α ∧
      0 < (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ∧
      (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 2 * rectangleLogScale n d α := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn)
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hD0 : 0 < ((k * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hd)
  have hD1 : 1 ≤ ((k * d : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hk hd))
  have hH : 1 ≤ rectangleLogScale n d α := by
    unfold rectangleLogScale
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (n : ℝ) * (d : ℝ) / α) := by
        apply Real.log_le_log (Real.exp_pos _)
        apply (le_div_iff₀ hα).mpr
        calc
          Real.exp 1 * α ≤ Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hα1 (Real.exp_pos _).le
          _ ≤ Real.exp 1 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1.le (Real.exp_pos _).le
          _ = (Real.exp 1 * (n : ℝ)) * 1 := by ring
          _ ≤ Real.exp 1 * (n : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
  have hsum : Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ) ≤ rectangleLogScale n d α := by
    rw [← Real.log_mul hn0.ne' hD0.ne', rectangleLogScale]
    apply Real.log_le_log (mul_pos hn0 hD0)
    have hExp : 1 ≤ Real.exp 1 := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
    push_cast
    calc
      (n : ℝ) * ((k : ℝ) * (d : ℝ)) = (n : ℝ) * (d : ℝ) * (k : ℝ) := by ring
      _ ≤ (n : ℝ) * (d : ℝ) * (1 / α) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = ((n : ℝ) * (d : ℝ) / α) * 1 := by ring
      _ ≤ ((n : ℝ) * (d : ℝ) / α) * Real.exp 1 := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by ring
  exact ⟨hH, by linarith [Real.log_pos hn1, Real.log_nonneg hD1],
    by linarith [Real.log_nonneg hD1]⟩

theorem Observations.one_half_le_tailAdjustedWidth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (α : ℝ) :
    1 / 2 ≤ tailAdjustedWidth h.gaussianWidth α := by
  have hmin : (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_lt_four]
  have hwidth : Real.sqrt (2 / Real.pi) ≤ h.gaussianWidth :=
    sqrt_two_div_pi_le_gaussianMaximumMean (Nat.succ_le_of_lt h.dimension) h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal])
  exact hmin.trans (hwidth.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

/-- In the small-rate regime, the absolute exceptional probability can be
absorbed into the additive error used by the root lemma. -/
theorem selfNormalized_bad_event_bound_le_rate {n : ℕ} {B H g : ℝ}
    (hn : 0 < (n : ℝ)) (hB : 1 ≤ B) (hH : 1 ≤ H) (hg : 1 / 2 ≤ g)
    (hrate : B * g * H / Real.sqrt (n : ℝ) ≤ 1 / 32) :
    4 / (n : ℝ) ^ 2 ≤ B * g * H / Real.sqrt (n : ℝ) := by
  let p := Real.sqrt (n : ℝ)
  let r := B * g * H / p
  have hp : 0 < p := Real.sqrt_pos.mpr hn
  have hg0 : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hg
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (mul_nonneg hB0 hg0) hH0) hp.le
  have hSmall : r ≤ 1 / 32 := hrate
  have hprod : (1 / 2 : ℝ) ≤ B * g * H := by
    calc
      (1 / 2 : ℝ) ≤ g := hg
      _ = 1 * g := by ring
      _ ≤ B * g := mul_le_mul_of_nonneg_right hB hg0
      _ = (B * g) * 1 := by ring
      _ ≤ (B * g) * H := mul_le_mul_of_nonneg_left hH (mul_nonneg hB0 hg0)
  have hInv : p⁻¹ ≤ 2 * r := by
    calc
      p⁻¹ = 2 * ((1 / 2 : ℝ) / p) := by ring
      _ ≤ 2 * r := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hprod hp.le) (by norm_num)
  have hp4 : p ^ 4 = (n : ℝ) ^ 2 := by
    calc
      _ = (p ^ 2) ^ 2 := by ring
      _ = _ := by rw [show p ^ 2 = (n : ℝ) from Real.sq_sqrt hn.le]
  have hsmall3 : 64 * r ^ 3 ≤ 1 := by
    calc
      _ ≤ 64 * (1 / 32 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hSmall 3) (by norm_num)
      _ ≤ _ := by norm_num
  calc
    4 / (n : ℝ) ^ 2 = 4 * (p⁻¹) ^ 4 := by rw [← hp4, inv_pow, div_eq_mul_inv]
    _ ≤ 4 * (2 * r) ^ 4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hInv 4) (by norm_num)
    _ = r * (64 * r ^ 3) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left hsmall3 hr0
    _ = _ := mul_one _

end

end ModerateDeviations
