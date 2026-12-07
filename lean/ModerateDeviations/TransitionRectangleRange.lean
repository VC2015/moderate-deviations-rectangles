import ModerateDeviations.TransitionTheorem
import ModerateDeviations.TransitionTableRates

/-! Probability consequences of the nearby-threshold rates in Table 1. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT Filter
open scoped Asymptotics Topology

universe u

/-- Theorem 2.12 at the transition scale, expressed in units of the
averaged envelope moment and the actual signed thresholds. -/
theorem transitionRectangle_relative_at_transition {a κ c q : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
        transitionTwoSidedGap (correlation μ X) c →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        ∀ {x : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 → κ * dimensionLog n ≤ dimensionLog d →
        ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ),
          I.Nonempty → TransitionNearbyThresholds c x I b →
          transitionMaximumRate n q (transitionAverageEnvelopeMoment μ X q) x ≤ s →
          |exitProbability μ (selfNormalizedSum X) (transitionRectangle I b) /
            gaussianExitProbability h.gaussianTarget (transitionRectangle I b) - 1| ≤
            C * transitionMaximumRate n q (transitionAverageEnvelopeMoment μ X q) x := by
  obtain ⟨C, η₀, hC, hη, hCmp⟩ := transitionRectangleTheorem_proved.{u} ha hc hc₁ hq hq₃
  let K := transitionScaleFactor a κ ^ q
  have hK : 0 < K := Real.rpow_pos_of_pos (transitionScaleFactor_pos ha hκ) _
  refine ⟨C * K, η₀ / K, mul_pos hC hK, div_pos hη hK, ?_⟩
  intro Ω _ μ _ n d X h hGap hMom x hx hdX hnD I b hI hb hSmall
  have hn : 0 < n := by have := h.sampleSize; omega
  have hq₀ : 0 < q := by linarith
  have hRate := (transitionRectangleRate_comparable hn h.dimension ha hκ hq₀
    (transitionAverageEnvelopeMoment_nonneg μ X q) hx hdX hnD).2
  have hBudget := hRate.trans ((mul_le_mul_of_nonneg_left hSmall hK.le).trans_eq
    (mul_div_cancel₀ η₀ hK.ne'))
  exact (hCmp h hGap hMom hx hdX I b hI hb hBudget).trans
    ((mul_le_mul_of_nonneg_left hRate hC.le).trans_eq (mul_assoc _ _ _).symm)

/-- Table 1's nearby-rectangle range gives uniform convergence over the
eligible independent arrays and signed rectangles at the chosen scales. -/
theorem eventually_transitionRectangle_relative_of_tableRange
    {d : ℕ → ℕ} {M x H : ℕ → ℝ} {a κ c q Z ε : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3)
    (hε : 0 < ε)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 ≤ M n ∧ 1 ≤ x n ∧
      a * dimensionLog (d n) ≤ x n ^ 2 ∧ κ * dimensionLog n ≤ dimensionLog (d n) ∧
      (1 + x n) ^ 2 ≤ Z * H n)
    (hScale : (fun n => M n ^ 2 * H n) =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / q)) :
    ∀ᶠ n in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : Fin n → Ω → Vector (d n)} (h : Observations μ X), transitionTwoSidedGap (correlation μ X) c →
      (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) → transitionAverageEnvelopeMoment μ X q ≤ M n →
      ∀ (I : Finset (TransitionFace (d n))) (b : TransitionFace (d n) → ℝ),
        I.Nonempty → TransitionNearbyThresholds c (x n) I b →
        |exitProbability μ (selfNormalizedSum X) (transitionRectangle I b) /
          gaussianExitProbability h.gaussianTarget (transitionRectangle I b) - 1| ≤ ε := by
  obtain ⟨C, η₀, hC, hη, hCmp⟩ := transitionRectangleTheorem_proved.{u} ha hc hc₁ hq hq₃
  have hRate := transitionTable_averagedEnvelope_rectangle_range ha hκ hq hInputs hScale
  have hScaled : Tendsto (fun n => C * transitionRectangleRate n (d n) q (M n) (x n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul C
  filter_upwards [hInputs, hRate.eventually_le_const hη, hScaled.eventually_le_const hε] with n hn hSmall hError
  intro Ω _ μ _ X h hGap hMom hM I b hI hb
  obtain ⟨hd, _, hx, hDim, _, _⟩ := hn
  have hn₀ : 0 < n := by have := h.sampleSize; omega
  have hH : 0 ≤ transitionLogScale n (d n) (x n) :=
    (by linarith only [hx] : 0 ≤ 1 + x n).trans (transitionLogScale_lower_bounds hn₀ hd hx).2.1
  have hx₀ : 0 ≤ 1 + x n := by linarith
  have hM₀ := transitionAverageEnvelopeMoment_nonneg μ X q
  have hRateMono : transitionRectangleRate n (d n) q (transitionAverageEnvelopeMoment μ X q) (x n) ≤
      transitionRectangleRate n (d n) q (M n) (x n) := by
    unfold transitionRectangleRate
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (mul_nonneg hM₀ hH) hx₀)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM hH) hx₀) (by linarith)) (by positivity)
  exact (hCmp h hGap hMom hx hDim I b hI hb (hRateMono.trans hSmall)).trans
    ((mul_le_mul_of_nonneg_left hRateMono hC.le).trans hError)

end ModerateDeviations
