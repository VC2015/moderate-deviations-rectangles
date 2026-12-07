import ModerateDeviations.MixtureIidNormMoment
import ModerateDeviations.MixturePrussLabels
import ModerateDeviations.MixtureRegularCoverContraction

/-! The mixture comparison used in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory

universe u v

/-- Pruss (1997), Proposition 1, for the finite-dimensional maximum norm. -/
theorem prussSymmetricMixtureInput : PrussSymmetricMixtureInput := by
  intro n m hn P hP hSym t _
  obtain ⟨ν, hProb, hFst, hSnd, hCover⟩ := uniform_label_pruss_coupling_half (n := n)
  letI : IsProbabilityMeasure ν := hProb
  exact symmetric_mixture_sum_tail_of_coupling P hSym t ν hFst hSnd hCover

/-- The Montgomery--Smith--Pruss comparison for independent vector sums. -/
theorem montgomerySmithPrussComparison : ∃ C : ℝ, MontgomerySmithPrussInput.{u, v} C :=
  montgomerySmithPrussInput_of_pruss prussSymmetricMixtureInput

/-- Equation (E.1) with one universal constant for all independent samples
and finite classes of measurable functions. -/
theorem empiricalClassDiscrepancy_mixture_transfer_exists :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [MeasurableSpace E]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} [NeZero n]
        {X : Fin n → Ω → E}, (∀ i, Measurable (X i)) → iIndepFun X μ →
        ∀ (F : Fin m → E → ℝ), (∀ a, Measurable (F a)) → ∀ {t : ℝ}, 0 < t →
        let P := equalWeightMixture (fun i => μ.map (X i))
        μ.real {ω | C * t ≤ empiricalClassDiscrepancy P F (fun i => X i ω)} ≤
          C * (copyMeasure n P).real {y | t ≤ empiricalClassDiscrepancy P F y} := by
  obtain ⟨C, hC⟩ := montgomerySmithPrussComparison.{u, v}
  exact ⟨C, hC.1, fun hX hIndep F hF _ ht =>
    empiricalClassDiscrepancy_mixture_transfer hX hIndep F hF hC ht⟩

end ModerateDeviations
