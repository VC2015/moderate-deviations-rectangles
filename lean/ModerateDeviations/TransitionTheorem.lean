import ModerateDeviations.TransitionRectangle
import ModerateDeviations.TransitionBandCovariance
import ModerateDeviations.TransitionClippedProof

/-! The nearby-threshold rectangle and maximum comparisons. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT Filter
open scoped Asymptotics Topology

universe u

/-- The nearby-threshold theorem follows from the clipped comparison in
Appendix D.3. Its Gaussian covariance and restoration estimates are proved. -/
theorem transitionRectangleTheorem_of_clippedInput
    (hClipped : ∀ {a c m : ℝ}, 0 < a → 0 < c → c ≤ 1 → 0 < m →
      ∃ ε D θ₀ : ℝ, 0 < ε ∧ 0 < D ∧ 0 < θ₀ ∧ TransitionClippedComparisonInput.{0} a c ε m D θ₀) :
    TransitionRectangleTheorem.{u} :=
  transitionRectangleTheorem_of_clipped_and_covariance hClipped
    (fun {a _} _ hc hc₁ => transitionBandCovarianceInput_proved a hc hc₁)

/-- Theorem 2.12 on the original independent observation laws. -/
theorem transitionRectangleTheorem_proved : TransitionRectangleTheorem.{u} :=
  transitionRectangleTheorem_of_clippedInput (fun ha hc hc₁ hm =>
    transitionClippedComparisonInput_proved ha hc hc₁ hm)

/-- Corollary 2.13 at the actual positive and absolute maximum thresholds. -/
theorem transitionMaximum_relative {a κ c q : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
        transitionTwoSidedGap (correlation μ X) c →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        ∀ {x : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 → κ * dimensionLog n ≤ dimensionLog d →
          transitionNormalizedThreshold n q (transitionAverageEnvelopeMoment μ X q) x ≤ s →
          ∀ kind : MaximumKind,
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
            C * transitionMaximumRate n q (transitionAverageEnvelopeMoment μ X q) x :=
  transitionMaximum_relative_of_rectangleTheorem transitionRectangleTheorem_proved ha hκ hc hc₁ hq hq₃

/-- The cutoff comparison in Corollary 2.13 holds over the original model
with a sample-size threshold uniform in eligible dimensions and laws. -/
theorem eventually_transitionMaximum_relative {a κ c q : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3)
    {M b : ℕ → ℝ} (hM : ∀ᶠ n in atTop, 0 ≤ M n)
    (hb : b =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / (2 * q)) / M n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        transitionTwoSidedGap (correlation μ X) c →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        transitionAverageEnvelopeMoment μ X q ≤ M n →
        ∀ (kind : MaximumKind) (x : ℝ), 1 ≤ x → x ≤ b n →
          a * dimensionLog d ≤ x ^ 2 → κ * dimensionLog n ≤ dimensionLog d →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  obtain ⟨C, η₀, hC, hη, hCmp⟩ := transitionRectangleTheorem_proved.{u} ha hc hc₁ hq hq₃
  exact eventually_transitionMaximum_relative_of_rectangleInput hCmp ha hκ hc hq hC.le hη hM hb hε

end ModerateDeviations
