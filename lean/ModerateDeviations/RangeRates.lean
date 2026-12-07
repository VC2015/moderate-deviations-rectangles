import ModerateDeviations.BoundedRelative
import RectangleCLTArxivV1.GaussianMaximumCap

/-! Width and rate substitutions for the bounded rectangle ranges in Table 1. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

/-- Unit Gaussian marginal variances bound the width by the dimension cap. -/
theorem Observations.gaussianWidth_le_dimension_cap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) :
    h.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog d) := by
  simpa only [Observations.gaussianWidth, one_mul] using
    gaussianMaximumMean_le_of_diagonal_le h.dimension h.gaussianFactor zero_le_one
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j])

private theorem dimensionLog_le_rectangleLogScale {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    dimensionLog d ≤ rectangleLogScale n d α := by
  have hInv : 1 ≤ 1 / α := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hα₁)
  simpa only [Nat.one_mul] using copied_dimensionLog_le (k := 1) hn hd
    (by decide : 0 < (1 : ℕ)) hα (by simpa only [Nat.cast_one] using hInv)

/-- The Gaussian width at tail level α is at most four times the square root
of the rectangle log scale. -/
theorem tailAdjustedWidth_le_width_cap {n d : ℕ} {g α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d)) :
    tailAdjustedWidth g α ≤ 4 * Real.sqrt (rectangleLogScale n d α) := by
  let H := rectangleLogScale n d α
  have hD : dimensionLog d ≤ H := dimensionLog_le_rectangleLogScale hn hd hα hα₁
  have hH : 0 ≤ H := (zero_le_one.trans (log_exp_mul_nat_ge_one hd)).trans hD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hExp : (1 : ℝ) ≤ Real.exp 1 := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
  have hLog : Real.log (1 / α) ≤ H := by
    apply Real.log_le_log (by positivity)
    have hExpN : (1 : ℝ) ≤ Real.exp 1 * n := by
      simpa only [one_mul] using mul_le_mul hExp hn' zero_le_one (Real.exp_pos 1).le
    have hNumerator : (1 : ℝ) ≤ Real.exp 1 * n * d := by
      simpa only [one_mul] using mul_le_mul hExpN hd' zero_le_one (zero_le_one.trans hExpN)
    exact div_le_div_of_nonneg_right hNumerator hα.le
  have hTail : Real.sqrt (2 * Real.log (1 / α)) ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [show (2 * Real.sqrt H) ^ 2 = 4 * (Real.sqrt H) ^ 2 by ring, Real.sq_sqrt hH]
    linarith only [hLog, hH]
  unfold tailAdjustedWidth
  calc
    _ ≤ 2 * Real.sqrt H + 2 * Real.sqrt H :=
      add_le_add (hg.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (by norm_num))) hTail
    _ = _ := by ring

/-- Direct substitution of the width cap into the bounded table rate. -/
theorem boundedRelativeRate_le_width_cap {n d : ℕ} {B g α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d)) :
    boundedRelativeRate n d B g α ≤
      4 * B * rectangleLogScale n d α * Real.sqrt (rectangleLogScale n d α) /
        Real.sqrt (n : ℝ) := by
  let H := rectangleLogScale n d α
  have hH : 0 ≤ H := zero_le_one.trans
    ((log_exp_mul_nat_ge_one hd).trans (dimensionLog_le_rectangleLogScale hn hd hα hα₁))
  calc
    boundedRelativeRate n d B g α ≤ B * (4 * Real.sqrt H) * H / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (tailAdjustedWidth_le_width_cap hn hd hα hα₁ hg) hB) hH)
        (Real.sqrt_nonneg _)
    _ = _ := by change _ = 4 * B * H * Real.sqrt H / Real.sqrt (n : ℝ); ring

/-- Squared log scales control both bounded table ranges. Take L equal to one
for the fixed gap and log(en) for the unrestricted comparison. -/
theorem boundedRelativeRate_mul_sqrt_le {n d : ℕ} {B g α L : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d)) :
    boundedRelativeRate n d B g α * Real.sqrt L ≤
      4 * B * Real.sqrt (rectangleLogScale n d α ^ 3 * L / (n : ℝ)) := by
  let H := rectangleLogScale n d α
  have hH : 0 ≤ H := zero_le_one.trans
    ((log_exp_mul_nat_ge_one hd).trans (dimensionLog_le_rectangleLogScale hn hd hα hα₁))
  calc
    boundedRelativeRate n d B g α * Real.sqrt L ≤
        (4 * B * H * Real.sqrt H / Real.sqrt (n : ℝ)) * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (boundedRelativeRate_le_width_cap hn hd hα hα₁ hB hg)
        (Real.sqrt_nonneg _)
    _ = _ := by
      change _ = 4 * B * Real.sqrt (H ^ 3 * L / (n : ℝ))
      rw [Real.sqrt_div (mul_nonneg (pow_nonneg hH _) hL), Real.sqrt_mul (pow_nonneg hH 3),
        show H ^ 3 = H ^ 2 * H by ring, Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]
      ring

/-- The two vanishing bounded rectangle rates in Table 1, expressed in terms
of the cubic log criterion for the corresponding choice of L. -/
theorem boundedRelativeRate_tendsto_zero {ι : Type*} {l : Filter ι}
    {n d : ι → ℕ} {g α L : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hInputs : ∀ᶠ i in l, 1 ≤ n i ∧ 0 < d i ∧ 0 < α i ∧ α i ≤ 1 ∧
      0 ≤ g i ∧ g i ≤ 2 * Real.sqrt (dimensionLog (d i)) ∧ 0 ≤ L i)
    (hRate : Tendsto (fun i => rectangleLogScale (n i) (d i) (α i) ^ 3 * L i / (n i : ℝ))
      l (𝓝 0)) :
    Tendsto (fun i => boundedRelativeRate (n i) (d i) B (g i) (α i) * Real.sqrt (L i)) l (𝓝 0) := by
  apply squeeze_zero' (g := fun i =>
    (4 * B) * Real.sqrt (rectangleLogScale (n i) (d i) (α i) ^ 3 * L i / (n i : ℝ)))
  · filter_upwards [hInputs] with i hi
    obtain ⟨hn, hd, hα, hα₁, hg, _, _⟩ := hi
    have hH : 0 ≤ rectangleLogScale (n i) (d i) (α i) := zero_le_one.trans
      ((log_exp_mul_nat_ge_one hd).trans (dimensionLog_le_rectangleLogScale hn hd hα hα₁))
    unfold boundedRelativeRate tailAdjustedWidth
    positivity
  · filter_upwards [hInputs] with i hi
    obtain ⟨hn, hd, hα, hα₁, _, hg, hL⟩ := hi
    exact boundedRelativeRate_mul_sqrt_le hn hd hα hα₁ hB hL hg
  · simpa only [Real.sqrt_zero, mul_zero] using hRate.sqrt.const_mul (4 * B)

end

end ModerateDeviations
