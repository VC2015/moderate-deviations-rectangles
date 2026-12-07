import ModerateDeviations.EnvelopeOneSidedMaximum
import ModerateDeviations.UnboundedRangeRates

/-! Uniform relative convergence over the full threshold regime in Corollary 2.9. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

/-- The printed one-sided maximum rate vanishes at its little-o threshold scale. -/
theorem finiteEnvelopeGapMaximumRate_tendsto_zero {b : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (6 * q - 4))) :
    Tendsto (fun n => finiteEnvelopeGapRate n (maximaLogScale n (b n)) q) atTop (𝓝 0) := by
  have hq₀ : 0 < q := by linarith
  refine (envelopeMaximumRate_tendsto_zero hq hb).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let J := maximaLogScale n (b n)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hJ : 0 < J := zero_lt_one.trans_le
    ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg (b n))))
  have hLog : 1 + Real.log (n : ℝ) + (b n) ^ 2 = J := by
    unfold J maximaLogScale dimensionLog
    rw [Real.log_mul (Real.exp_ne_zero 1) hN.ne', Real.log_exp]
  rw [hLog, finiteEnvelopeGapRate_eq_balance hn hJ hq₀,
    envelopeTruncation_balance hN hJ zero_lt_one hq₀, Real.sqrt_one, mul_one]

/-- The comparison is eventually uniform over the whole moment class,
both choices of maximum and every threshold up to the specified cutoff. -/
theorem eventually_finiteEnvelopeGap_maximum_relative_of_input
    {d : ℕ → ℕ} {b : ℕ → ℝ} {B q c J : ℝ} (hB : 1 ≤ B) (hq : 2 < q)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hCutoff : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (6 * q - 4)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q) →
        ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  have hRate := finiteEnvelopeGapMaximumRate_tendsto_zero hq hCutoff
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRemainder : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hPow := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
    simpa only [one_div] using hPow.inv_tendsto_atTop
  have hAll : Tendsto (fun n => finiteEnvelopeGapMaximumComparisonConstant B q c J *
      (finiteEnvelopeGapRate n (maximaLogScale n (b n)) q + 1 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hRate.add hRemainder).const_mul
      (finiteEnvelopeGapMaximumComparisonConstant B q c J)
  have hSmall := finiteEnvelopeGapMaximumSmallConstant_pos (q := q) (zero_lt_one.trans_le hB) hc hJ
  filter_upwards [hb, hRate.eventually_le_const hSmall, hAll.eventually_le_const hε] with n hn hRateSmall hAllSmall
  intro Ω _ μ _ X h hGap hMom hBudget kind x hx hxb
  exact (finiteEnvelope_maximum_relative_of_oneSidedGapInput h hB hq hn hc hc₁ hJ hInput
    hGap hMom hBudget hRateSmall kind x hx hxb).trans hAllSmall

end

end ModerateDeviations
