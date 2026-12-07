import ModerateDeviations.MaximumCorollary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The prescribed moderate-deviation range for Corollary 2.4. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT
open scoped Topology

noncomputable section

/-- The scale J√J/√n tends to zero on the paper's range b = o(n^(1/6)). -/
theorem maximaRate_tendsto_zero {b : ℕ → ℝ}
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ)) :
    Tendsto (fun n => maximaRate n (b n)) atTop (𝓝 0) := by
  let Q (n : ℕ) := (n : ℝ) ^ (1 / 3 : ℝ)
  let P (n : ℕ) := (n : ℝ) ^ (1 / 6 : ℝ)
  have hnCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnCast
  have hOne : Tendsto (fun n => 1 / Q n) atTop (𝓝 0) := by
    simpa only [one_div] using hQ.inv_tendsto_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Q n) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto hnCast).tendsto_div_nhds_zero
  have hbScaled : Tendsto (fun n => b n / P n) atTop (𝓝 0) := hb.tendsto_div_nhds_zero
  have hBSq : Tendsto (fun n => (b n / P n) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hbScaled.pow 2
  have hSum : Tendsto (fun n => 1 / Q n + Real.log (n : ℝ) / Q n + (b n / P n) ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (hOne.add hLog).add hBSq
  have hJ : Tendsto (fun n => maximaLogScale n (b n) / Q n) atTop (𝓝 0) := by
    refine hSum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hP2 : P n ^ 2 = Q n := by
      dsimp only [P, Q]
      rw [← Real.rpow_mul_natCast hnr.le]
      norm_num
    rw [div_pow, hP2, maximaLogScale, dimensionLog,
      Real.log_mul (Real.exp_pos _).ne' hnr.ne', Real.log_exp]
    ring
  have hCube : Tendsto (fun n => (maximaLogScale n (b n) / Q n) ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using hJ.pow 3
  have hRoot : Tendsto (fun n => Real.sqrt ((maximaLogScale n (b n) / Q n) ^ 3)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hCube.sqrt
  refine hRoot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let J := maximaLogScale n (b n)
  have hJ₀ : 0 ≤ J := zero_le_one.trans
    ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have hQ3 : Q n ^ 3 = (n : ℝ) := by
    dsimp only [Q]
    rw [← Real.rpow_mul_natCast hnr.le]
    norm_num
  change Real.sqrt ((J / Q n) ^ 3) = J * Real.sqrt J / Real.sqrt (n : ℝ)
  rw [div_pow, hQ3, Real.sqrt_div (pow_nonneg hJ₀ 3),
    show J ^ 3 = J ^ 2 * J by ring, Real.sqrt_mul (sq_nonneg J), Real.sqrt_sq hJ₀]

/-- The finite smallness conditions of Corollary 2.4 hold eventually with
fixed envelope and gap constants. Their choice is independent of dimension. -/
theorem eventually_maxima_smallness {b : ℕ → ℝ}
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ)) (B c : ℝ) :
    ∀ᶠ n in atTop,
      let ρ := maximumRateCoefficient B c * maximaRate n (b n)
      ρ ≤ 1 / 32 ∧ (oneSidedAdditiveConstant c + 65) * ρ ≤ 1 / 8 := by
  have h := maximaRate_tendsto_zero hb
  have hρ : Tendsto (fun n => maximumRateCoefficient B c * maximaRate n (b n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (maximumRateCoefficient B c)
  have hCρ : Tendsto (fun n => (oneSidedAdditiveConstant c + 65) *
      (maximumRateCoefficient B c * maximaRate n (b n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hρ.const_mul (oneSidedAdditiveConstant c + 65)
  filter_upwards [hρ.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32),
    hCρ.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)] with n h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Corollary 2.4. The sample-size threshold is uniform over dimension,
all observation arrays, both maxima, both statistics, and every cutoff in
the prescribed range. -/
theorem eventually_boundedMaximum_relative {b : ℕ → ℝ}
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ))
    {B c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        c ≤ oneSidedGap (correlation μ X) →
        (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
        ∀ (kind : MaximumKind) (statistic : MaximumStatistic) (x : ℝ),
          0 ≤ x → x ≤ b n →
          |maximumExit kind μ (statistic.vector X) x /
            maximumExit kind h.gaussianTarget id x - 1| ≤
            2 * (1 + 16 * (oneSidedAdditiveConstant c + 65) * (maximumRateCoefficient B c + 1)) *
              maximaRate n (b n) := by
  filter_upwards [eventually_maxima_smallness hb B c] with n hn
  intro d Ω _ μ _ X h hGap hEnvelope kind statistic x _ hxb
  exact boundedMaximum_relative h kind statistic (hb₀ n) hc hGap hEnvelope hxb hn

end

end ModerateDeviations
