import ModerateDeviations.TransitionRestorationCount
import ModerateDeviations.EnvelopeRestorationRelative

/-! Averaging the conditional exit estimates in the transition theorem. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- Average a conditional exit estimate that is relative on the zero-count
event, exponentially weighted at moderate counts, and bounded by one on the
large-count event. The large-count probability is charged in units of `p`. -/
theorem transition_relative_of_discard_count_brackets (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) {t T a budget p ε K : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hBudget : budget ≤ 1) (hMean : (∑ i, μ.real {ω | T < ‖X i ω‖}) ≤ budget)
    (hp : 0 < p) (hpFloor : Real.exp (-(t * a)) ≤ p) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    {F : Ω → ℝ} (hF : Measurable F) (hBounds : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hZero : ∀ ω, discardedEnvelopeCount X T ω = 0 → |F ω / p - 1| ≤ ε)
    (hFew : ∀ ω, 0 < discardedEnvelopeCount X T ω → discardedEnvelopeCount X T ω ≤ a →
      F ω ≤ K * p * Real.exp (t * discardedEnvelopeCount X T ω)) :
    |(∫ ω, F ω ∂μ) / p - 1| ≤ ε + (K + 1) * (transitionDiscardWeightConstant t * budget) := by
  let N := discardedEnvelopeCount X T
  let positive : Set Ω := {ω | 0 < N ω}
  let large : Set Ω := {ω | a < N ω}
  let W := positive.indicator (fun ω => Real.exp (t * N ω))
  let B := transitionDiscardWeightConstant t * budget
  have hN : Measurable N := measurable_discardedEnvelopeCount hMeas T
  have hPositive : MeasurableSet positive := measurableSet_lt measurable_const hN
  have hLarge : MeasurableSet large := measurableSet_lt measurable_const hN
  have hSumBound : (∫ ω, W ω ∂μ) ≤ B := by
    change (∫ ω, positive.indicator (fun ω => Real.exp (t * N ω)) ω ∂μ) ≤ B
    rw [integral_indicator hPositive]
    exact integral_exp_discardedEnvelopeCount_pos_le hMeas hIndep ht hBudget hMean
  have hLargeBound : μ.real large ≤ B * p :=
    discardedEnvelopeCount_large_le_relative hMeas hIndep ht ha hBudget hMean hpFloor
  have hW : Integrable W μ :=
    (discardedEnvelopeCount_mgf_bound hMeas hIndep t T).1.indicator hPositive
  have hFInt : Integrable F μ :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all μ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hBounds ω).1]
      exact (hBounds ω).2)
  have hPositiveMass : μ.real positive ≤ B := by
    have hDom (ω : Ω) : positive.indicator (fun _ => (1 : ℝ)) ω ≤ W ω := by
      change positive.indicator (fun _ => (1 : ℝ)) ω ≤
        positive.indicator (fun ω => Real.exp (t * N ω)) ω
      by_cases hw : ω ∈ positive
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        exact Real.one_le_exp (mul_nonneg ht (show 0 < N ω from hw).le)
      · rw [Set.indicator_of_not_mem hw, Set.indicator_of_not_mem hw]
    have hMass := integral_mono ((integrable_const (1 : ℝ)).indicator hPositive) hW hDom
    rw [integral_indicator_const _ hPositive, smul_eq_mul, mul_one] at hMass
    exact hMass.trans hSumBound
  have hB : 0 ≤ B := measureReal_nonneg.trans hPositiveMass
  have hLower (ω : Ω) : p * (1 - ε) - positive.indicator (fun _ => p) ω ≤ F ω := by
    rcases discardedEnvelopeCount_zero_or_one_le X T ω with hw | hw
    · have hOutside : ω ∉ positive := (not_lt_of_ge hw.le : ¬ 0 < N ω)
      rw [Set.indicator_of_not_mem hOutside, sub_zero, mul_comm p]
      exact (le_div_iff₀ hp).mp (by linarith only [(abs_le.mp (hZero ω hw)).1])
    · have hInside : ω ∈ positive := zero_lt_one.trans_le hw
      rw [Set.indicator_of_mem hInside]
      nlinarith only [(hBounds ω).1, mul_nonneg hp.le hε]
  have hUpper (ω : Ω) :
      F ω ≤ p * (1 + ε) + (K * p) * W ω + large.indicator (fun _ => (1 : ℝ)) ω := by
    rcases discardedEnvelopeCount_zero_or_one_le X T ω with hw | hw
    · have hOutside : ω ∉ positive := (not_lt_of_ge hw.le : ¬ 0 < N ω)
      have hNotLarge : ω ∉ large := by
        change ¬ a < discardedEnvelopeCount X T ω
        rw [hw]
        exact not_lt_of_ge ha
      change F ω ≤ p * (1 + ε) +
        (K * p) * positive.indicator (fun ω => Real.exp (t * N ω)) ω +
          large.indicator (fun _ => (1 : ℝ)) ω
      rw [Set.indicator_of_not_mem hOutside, Set.indicator_of_not_mem hNotLarge,
        mul_zero, add_zero, add_zero, mul_comm p]
      exact (div_le_iff₀ hp).mp (by linarith only [(abs_le.mp (hZero ω hw)).2])
    · have hInside : ω ∈ positive := zero_lt_one.trans_le hw
      change F ω ≤ p * (1 + ε) +
        (K * p) * positive.indicator (fun ω => Real.exp (t * N ω)) ω +
          large.indicator (fun _ => (1 : ℝ)) ω
      rw [Set.indicator_of_mem hInside]
      by_cases hCount : N ω ≤ a
      · have hOutside : ω ∉ large := not_lt_of_ge hCount
        rw [Set.indicator_of_not_mem hOutside, add_zero]
        exact (hFew ω (zero_lt_one.trans_le hw) hCount).trans
          (le_add_of_nonneg_left (by positivity))
      · have hInsideLarge : ω ∈ large := lt_of_not_ge hCount
        rw [Set.indicator_of_mem hInsideLarge]
        exact (hBounds ω).2.trans (le_add_of_nonneg_left (by positivity))
  have hLo := integral_mono
    ((integrable_const (p * (1 - ε))).sub ((integrable_const p).indicator hPositive)) hFInt hLower
  simp only [Pi.sub_apply, integral_sub (integrable_const (p * (1 - ε)))
    ((integrable_const p).indicator hPositive), integral_const, measureReal_univ_eq_one, one_smul,
    integral_indicator_const _ hPositive, smul_eq_mul, one_mul] at hLo
  have hHiPart : Integrable (fun ω => p * (1 + ε) + (K * p) * W ω) μ :=
    (integrable_const _).add (hW.const_mul (K * p))
  have hLargeInt : Integrable (large.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hLarge
  have hHi := integral_mono hFInt (hHiPart.add hLargeInt) hUpper
  simp only [Pi.add_apply] at hHi
  rw [integral_add hHiPart hLargeInt,
    integral_add (integrable_const (p * (1 + ε))) (hW.const_mul (K * p)),
    integral_const, integral_const_mul, integral_indicator_const _ hLarge] at hHi
  simp only [measureReal_univ_eq_one, one_smul, smul_eq_mul, one_mul, mul_one] at hHi
  have hLo' : p * (1 - ε) - B * p ≤ ∫ ω, F ω ∂μ :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hPositiveMass hp.le) _).trans hLo
  have hHi' : (∫ ω, F ω ∂μ) ≤ p * (1 + ε) + (K * p) * B + B * p :=
    hHi.trans (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hSumBound
      (mul_nonneg hK hp.le)) _) hLargeBound)
  have hLoRatio : 1 - ε - B ≤ (∫ ω, F ω ∂μ) / p := by
    apply (le_div_iff₀ hp).mpr
    convert hLo' using 1 <;> ring
  have hHiRatio : (∫ ω, F ω ∂μ) / p ≤ 1 + ε + (K + 1) * B := by
    apply (div_le_iff₀ hp).mpr
    convert hHi' using 1 <;> ring
  change |(∫ ω, F ω ∂μ) / p - 1| ≤ ε + (K + 1) * B
  have hSmall : B ≤ (K + 1) * B := by nlinarith only [mul_nonneg hK hB]
  exact abs_le.mpr ⟨by linarith only [hLoRatio, hSmall], by linarith only [hHiRatio]⟩

/-- Apply the discard-count averaging to the actual independent-row
conditional kernel and the original self-normalized exit probability. -/
theorem transition_rectangle_relative_of_conditional_brackets
    (h : Observations μ X) (Q : ClosedRectangle d) {t T a budget ε K : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hBudget : budget ≤ 1)
    (hMean : (∑ i, μ.real {ω | T < ‖X i ω‖}) ≤ budget)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    let p := gaussianExitProbability h.gaussianTarget Q
    Real.exp (-(t * a)) ≤ p →
    (∀ ω, discardedEnvelopeCount X T ω = 0 →
      |restoredEnvelopeConditionalExit h T Q ω / p - 1| ≤ ε) →
    (∀ ω, 0 < discardedEnvelopeCount X T ω → discardedEnvelopeCount X T ω ≤ a →
      restoredEnvelopeConditionalExit h T Q ω ≤ K * p * Real.exp (t * discardedEnvelopeCount X T ω)) →
    |exitProbability μ (selfNormalizedSum X) Q / p - 1| ≤
      ε + (K + 1) * (transitionDiscardWeightConstant t * budget) := by
  intro p hpFloor hZero hFew
  rw [selfNormalized_exit_eq_integral_restorationKernel h T Q]
  have hBounds (ω : Ω) :
      0 ≤ restoredEnvelopeConditionalExit h T Q ω ∧ restoredEnvelopeConditionalExit h T Q ω ≤ 1 := by
    unfold restoredEnvelopeConditionalExit envelopeRestorationKernelProbability
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact transition_relative_of_discard_count_brackets h.measurable h.independent ht ha hBudget hMean
    ((Real.exp_pos _).trans_le hpFloor) hpFloor hε hK
    (measurable_restoredEnvelopeConditionalExit h T Q) hBounds hZero hFew

end

end ModerateDeviations
