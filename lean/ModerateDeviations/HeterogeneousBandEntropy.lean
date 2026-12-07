import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Entropy of the Gaussian terminal conditioning event

The terminal density of the conditioned process is the normalized indicator
of the score sublevel set. Its relative entropy is the logarithm of the
inverse probability of that event.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- The log-likelihood ratio of the conditioned law is constant on the
conditioning event. -/
theorem llr_cond_eq_log_inv_event_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set Ω} (hK : MeasurableSet K)
    (hp : 0 < μ.real K) :
    llr (μ[|K]) μ =ᵐ[μ[|K]] (fun _ => Real.log (1 / μ.real K)) := by
  have hp₀ : μ K ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hSmul := Measure.rnDeriv_smul_left_of_ne_top (μ.restrict K) μ (ENNReal.inv_ne_top.mpr hp₀)
  have hRestrict := Measure.rnDeriv_restrict_self μ hK
  have hAC : μ[|K] ≪ μ := cond_absolutelyContinuous
  filter_upwards [hAC.ae_le hSmul, hAC.ae_le hRestrict, ae_cond_mem (μ := μ) hK] with ω hsmul hr hω
  change Real.log (((μ K)⁻¹ • μ.restrict K).rnDeriv μ ω).toReal = _
  rw [hsmul]
  change Real.log (((μ K)⁻¹ * (μ.restrict K).rnDeriv μ ω).toReal) = _
  rw [hr, Set.indicator_of_mem hω, Pi.one_apply, mul_one, ENNReal.toReal_inv, one_div]
  rfl

/-- The terminal conditional law has entropy `log (1/p)` relative to the
original law. In Appendix C.3 the original law is standard Gaussian on
factor space and `p` is the probability of the score sublevel set. -/
theorem klDiv_cond_eq_log_inv_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set Ω} (hK : MeasurableSet K)
    (hp : 0 < μ.real K) :
    klDiv (μ[|K]) μ = ENNReal.ofReal (Real.log (1 / μ.real K)) := by
  haveI : IsProbabilityMeasure μ[|K] := cond_isProbabilityMeasure ((ENNReal.toReal_pos_iff.mp hp).1.ne')
  have hLlr := llr_cond_eq_log_inv_event_ae μ hK hp
  rw [klDiv_of_ac_of_integrable cond_absolutelyContinuous ((integrable_const _).congr hLlr.symm),
    integral_congr_ae hLlr]
  simp

/-- The weighted terminal entropy equals the right-hand side of the
entropy-energy identity. -/
theorem weighted_klDiv_cond_eq_entropy_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set Ω} (hK : MeasurableSet K)
    (hp : 0 < μ.real K) :
    2 * μ.real K * (klDiv (μ[|K]) μ).toReal = 2 * μ.real K * Real.log (1 / μ.real K) := by
  have hp₁ : μ.real K ≤ 1 := measureReal_le_one
  have hLog : 0 ≤ Real.log (1 / μ.real K) :=
    Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa only [one_mul] using hp₁))
  rw [klDiv_cond_eq_log_inv_event μ hK hp, ENNReal.toReal_ofReal hLog]

end ModerateDeviations
