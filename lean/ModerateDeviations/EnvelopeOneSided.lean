import ModerateDeviations.EnvelopeOneSidedAsymptotic
import ModerateDeviations.OneSidedAdditive

/-! Corollary 2.9 with its fixed-gap bounded comparison supplied. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped Topology

universe u

/-- The pinned-class fixed-gap distance bound follows from the same normalized
array comparison that supplies the manuscript's closed-rectangle bound. -/
theorem fixedGapRectangleDistanceInput_proved {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    FixedGapRectangleDistanceInput.{u} c (oneSidedAdditiveConstant c) := by
  intro Ω _ μ _ n d Y h B hBound hGap
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hBounded := boundedIndependent_of_raw hn Y B h.measurable h.independent h.centered hBound
  have hNormalized := boundedIndependent_normalizedObservationArray hBounded
  have hDiag := covariance_normalizedObservationArray_diagonal hBounded h.aggregateVariance
  have hA : h.gaussianFactor * h.gaussianFactor.transpose =
      covariance μ (sumVector (normalizedObservationArray Y)) := by
    rw [sum_normalizedObservationArray]
    exact h.gaussianFactor_covariance
  have hGap' (j k : Fin d) (hjk : j ≠ k) :
      covariance μ (sumVector (normalizedObservationArray Y)) j k ≤ 1 - c := by
    rw [sum_normalizedObservationArray]
    exact hGap j k hjk
  have hDist := oneSided_bounded_rectangleDistance hNormalized h.dimension hDiag
    h.gaussianFactor hA hc hc₁ hGap'
  rw [sum_normalizedObservationArray] at hDist
  exact hDist.trans_eq (by unfold Observations.gaussianWidth; ring)

/-- The constants in the dimension-uniform bound depend only on the finite
envelope-moment budget, its exponent, and the original one-sided gap. -/
theorem finiteEnvelopeGap_maximum_relative {K q c : ℝ}
    (hK : 0 ≤ K) (hq : 2 < q) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {b : ℝ},
        0 ≤ b →
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) →
        finiteEnvelopeGapRate n (maximaLogScale n b) q ≤ s →
        ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
            C * (finiteEnvelopeGapRate n (maximaLogScale n b) q + 1 / (n : ℝ) ^ 2) := by
  have hHalf : 0 < c / 2 := by positivity
  have hHalf₁ : c / 2 ≤ 1 := by linarith only [hc₁]
  exact finiteEnvelopeGap_maximum_relative_of_input hK hq hc hc₁
    (oneSidedAdditiveConstant_pos (c / 2)).le (fixedGapRectangleDistanceInput_proved hHalf hHalf₁)

/-- The comparison is eventually uniform over the whole moment class,
both choices of maximum and every threshold up to the specified cutoff. -/
theorem eventually_finiteEnvelopeGap_maximum_relative
    {d : ℕ → ℕ} {b : ℕ → ℝ} {B q c : ℝ} (hB : 1 ≤ B) (hq : 2 < q)
    (hc : 0 < c) (hc₁ : c ≤ 1)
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
  have hHalf : 0 < c / 2 := by positivity
  have hHalf₁ : c / 2 ≤ 1 := by linarith only [hc₁]
  exact eventually_finiteEnvelopeGap_maximum_relative_of_input hB hq hc hc₁
    (oneSidedAdditiveConstant_pos (c / 2)).le (fixedGapRectangleDistanceInput_proved hHalf hHalf₁)
    hb hCutoff hε

end ModerateDeviations
