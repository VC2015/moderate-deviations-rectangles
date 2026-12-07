import ModerateDeviations.EnvelopeCount
import ModerateDeviations.EnvelopeDenominatorFloor
import ModerateDeviations.EnvelopeRestorationRare

/-! The finite-envelope relative comparison for the trimmed signed faces. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private def envelopeTrimmedRetainedConstant (B q : ℝ) : ℝ :=
  retainedEnvelopeComparisonConstant B q (discardedEnvelopeCountConstant (B ^ q)) *
    retainedEnvelopeLevelFactor (Real.exp (-envelopeRestorationHazardConstant / 2)) ^ 2

/-- An explicit sufficient smallness constant for the trimmed comparison. -/
def envelopeTrimmedSmallConstant (B q : ℝ) : ℝ :=
  min (retainedEnvelopeSmallConstant B q (discardedEnvelopeCountConstant (B ^ q))
    (Real.exp (-envelopeRestorationHazardConstant / 2)))
    (min (Real.sqrt (retainedDenominatorExponent B q / 2)) (1 / (16 * (envelopeTrimmedRetainedConstant B q + 3))))

/-- The leading finite-envelope constant after restoring the discarded observations. -/
def envelopeTrimmedComparisonConstant (B q : ℝ) : ℝ :=
  let c := (1 / 8 : ℝ)
  let t := envelopeRestorationHazardConstant
  let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * B ^ q)
  16 * envelopeTrimmedRetainedConstant B q +
    (t + 4 * (Real.exp (t / 2) - 1)) * (4 * B ^ q / Real.sqrt c) +
    3 * ((Real.exp C - 1) / (1 - Real.exp (-(t / 2))))

private theorem discardedEnvelopeCountConstant_nonneg {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ discardedEnvelopeCountConstant K := by
  unfold discardedEnvelopeCountConstant
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)) hK) (by norm_num)

private theorem envelopeTrimmedRetainedConstant_nonneg {B q : ℝ} (hB : 0 ≤ B) :
    0 ≤ envelopeTrimmedRetainedConstant B q := by
  have hI := intrinsicUniversalConstant_pos
  have hL := discardedEnvelopeCountConstant_nonneg (Real.rpow_nonneg hB q)
  unfold envelopeTrimmedRetainedConstant retainedEnvelopeComparisonConstant
  positivity

theorem envelopeTrimmedSmallConstant_pos {B q : ℝ} (hB : 0 < B) :
    0 < envelopeTrimmedSmallConstant B q := by
  have hC := envelopeTrimmedRetainedConstant_nonneg (q := q) hB.le
  have hD := retainedDenominatorExponent_pos B q
  unfold envelopeTrimmedSmallConstant
  exact lt_min (retainedEnvelopeSmallConstant_pos hB
    (discardedEnvelopeCountConstant_nonneg (Real.rpow_nonneg hB.le q)) (Real.exp_pos _))
    (lt_min (by positivity) (by positivity))

/-- The leading finite-envelope constant after restoring the discarded observations. -/
def envelopeRestorationComparisonConstant (B q E : ℝ) : ℝ :=
  let c := (1 / 8 : ℝ)
  let t := envelopeRestorationHazardConstant
  let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * B ^ q)
  16 * E +
    (t + 4 * (Real.exp (t / 2) - 1)) * (4 * B ^ q / Real.sqrt c) +
    3 * ((Real.exp C - 1) / (1 - Real.exp (-(t / 2))))

/-- Restore the discarded observations at a balanced cutoff, given
uniform relative comparison for the retained product law. -/
theorem finiteEnvelope_trimmed_relative_of_retained
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q α ell C : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hell : 1 ≤ ell) (hC : 0 ≤ C)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ell q
      let D := 4 * B ^ q + 2 * discardedEnvelopeCountConstant (B ^ q)
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤
        min ((2 * B) ^ (1 - q / 2)) (min (1 / (2 * D))
          (min (Real.sqrt (retainedDenominatorExponent B q / 2)) (1 / (16 * (C + 3))))))
    (hRetained :
      let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
      let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ell q
      let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
      let L := discardedEnvelopeCountConstant (B ^ q)
      let c₀ := Real.exp (-envelopeRestorationHazardConstant / 2)
      ∀ (mask : Fin n → Bool), exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q) →
        ∀ Q : ClosedRectangle d, c₀ * α ≤ gaussianExitProbability h.gaussianTarget Q →
          |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) Q /
            gaussianExitProbability h.gaussianTarget Q - 1| ≤ 16 * (C * A + 6 / (n : ℝ) ^ 2))
    (b : Vector (d + d)) (hb : ∀ j, |b j| ≤ Real.sqrt (8 * rectangleLogScale n d α))
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b)) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H ell q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let Q := envelopeSignedRectangle b
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      envelopeRestorationComparisonConstant B q C * A + 98 / (n : ℝ) ^ 2 := by
  let H := rectangleLogScale n d α
  let T := envelopeTruncationCutoff (n : ℝ) H ell q
  let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
  let Q := envelopeSignedRectangle b
  let p := gaussianExitProbability h.gaussianTarget Q
  let K := B ^ q
  let L := discardedEnvelopeCountConstant K
  let c := (1 / 8 : ℝ)
  let t := envelopeRestorationHazardConstant
  let c₀ := Real.exp (-t / 2)
  let v := Real.sqrt (8 * H)
  let ε := 16 * (C * A + 6 / (n : ℝ) ^ 2)
  let β := α / (n : ℝ) ^ 2
  let η := 1 / (n : ℝ) ^ 2
  let Δ := envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c
  let S : Set Ω := {ω | L * (n : ℝ) * T ^ (-q) < discardedEnvelopeCount X T ω}
  have hp : 0 < p := hα.trans_le hTail
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 < q := by linarith
  have hK : 0 ≤ K := Real.rpow_nonneg hB₀.le _
  have hL := discardedEnvelopeCountConstant_nonneg hK
  have ht : 0 < t := by unfold t envelopeRestorationHazardConstant; positivity
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hn₀ : 0 < n := hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ := zero_lt_one.trans_le hN
  have hαInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa only [one_mul] using hα₁)
  have hH : 1 ≤ H := (replicated_log_confidence_bounds (k := 1) h.sampleSize h.dimension
    Nat.one_pos hα hα₁ (by simpa only [Nat.cast_one] using hαInv)).1
  have hH₀ := zero_lt_one.trans_le hH
  have hT : 0 < T := envelopeTruncationCutoff_pos hN₀ hH₀ (zero_lt_one.trans_le hell)
  have hA : 0 ≤ A := by unfold A; positivity
  change A ≤ min ((2 * B) ^ (1 - q / 2)) (min (1 / (2 * (4 * B ^ q + 2 * L)))
    (min (Real.sqrt (retainedDenominatorExponent B q / 2)) (1 / (16 * (C + 3))))) at hSmall
  have hScaleT := hSmall.trans (min_le_left _ _)
  have hScaleRest := hSmall.trans (min_le_right _ _)
  have hScaleCov := hScaleRest.trans (min_le_left _ _)
  have hScaleDen := hScaleRest.trans (min_le_right _ _)
  have hScaleD := hScaleDen.trans (min_le_left _ _)
  have hScaleε := hScaleDen.trans (min_le_right _ _)
  have hDecay : T ^ (1 - q / 2) ≤ A := (le_mul_of_one_le_left (Real.rpow_nonneg hT.le _) hH).trans
    (envelopeTruncation_gaussianScale_le_rate hN₀ hH₀ hell hq₀)
  have hThreshold : 2 * B ≤ T := by
    apply le_of_not_gt
    intro hNeg
    exact (not_lt_of_ge (hDecay.trans hScaleT))
      (Real.rpow_lt_rpow_of_neg hT hNeg (by linarith : 1 - q / 2 < 0))
  have hT₂ : 2 ≤ T := (by linarith only [hB] : (2 : ℝ) ≤ 2 * B).trans hThreshold
  have hScaleε' := (le_div_iff₀ (show 0 < 16 * (C + 3) by positivity)).mp hScaleε
  have hA₁ : A ≤ 1 := by
    nlinarith only [hScaleε', mul_nonneg hA hC]
  have hCovSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2 := by
    let D := 4 * B ^ q + 2 * L
    have hD : 0 < D := by unfold D; positivity
    have hh : T ^ (2 - q) = (T ^ (1 - q / 2)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hT.le]
      congr 1
      ring
    have hSq := pow_le_pow_left₀ (Real.rpow_nonneg hT.le (1 - q / 2)) hDecay 2
    have hD₁ := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hScaleCov
    change D * T ^ (2 - q) ≤ _
    rw [hh]
    calc
      _ ≤ D * A ^ 2 := mul_le_mul_of_nonneg_left hSq hD.le
      _ ≤ D * A := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hA (sub_nonneg.mpr hA₁)]) hD.le
      _ = (A * (2 * D)) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hD₁ (by norm_num)
  have hε₁ : ε ≤ 1 := by
    have hALower : 2 / Real.sqrt (n : ℝ) ≤ A := by
      rw [show A = T * H * Real.sqrt H * Real.sqrt ell / Real.sqrt (n : ℝ) from
        envelopeTruncation_balance hN₀ hH₀ (zero_lt_one.trans_le hell) hq₀]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      calc
        _ ≤ T := hT₂
        _ ≤ T * H := le_mul_of_one_le_right hT.le hH
        _ ≤ T * H * Real.sqrt H := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hH)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hell)
    have hN₂ : 1 / (n : ℝ) ^ 2 ≤ 1 / Real.sqrt (n : ℝ) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN₀)
      have hh : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [mul_nonneg hN₀.le (sub_nonneg.mpr hN)]
      exact ((Real.sqrt_le_left hN₀.le).2 hh).trans hh
    have hSix : 6 / (n : ℝ) ^ 2 ≤ 3 * A := by
      calc
        _ ≤ 6 * (1 / Real.sqrt (n : ℝ)) := by
          simpa only [mul_one_div] using
            mul_le_mul_of_nonneg_left hN₂ (show (0 : ℝ) ≤ 6 by norm_num)
        _ = 3 * (2 / Real.sqrt (n : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hALower (by norm_num)
    unfold ε
    nlinarith only [hSix, hScaleε']
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hSM : MeasurableSet S := measurableSet_lt measurable_const (measurable_discardedEnvelopeCount h.measurable T)
  have hBad : μ.real S ≤ p * η := by
    have hbnd := discardedEnvelopeCount_at_balanced_cutoff h hα hα₁ hq₀ hell hMom hBudget
    refine (hbnd.1.trans hbnd.2).trans ?_
    simpa only [η, mul_one_div] using div_le_div_of_nonneg_right hTail (sq_nonneg (n : ℝ))
  have hSize : 2 * H ≤ (n : ℝ) * retainedDenominatorExponent B q :=
    retainedDenominator_size_of_balance hq₀ hN₀ hH hell (by linarith only [hT₂]) hScaleD
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  have hContract (i : Fin n) : ConditionalTruncationMomentHypotheses (laws i) B T q :=
    conditionalTruncationMomentHypotheses_marginal μ X h.measurable hB hThreshold hq hMom hBudget h.centered i
  have hCov : originalAverageCovariance laws = correlation μ X := originalAverageCovariance_marginals h
  have hDiag (j : Fin d) : originalAverageCovariance laws j j = 1 := by rw [hCov, h.correlation_diagonal]
  have hCount (ω : Ω) (hω : ω ∉ S) : exceptionalCount (observedTruncationMask T (fun i => X i ω)) ≤
      L * (n : ℝ) * T ^ (-q) := le_of_not_gt hω
  have hDen (ω : Ω) (hω : ω ∉ S) :
      (conditionalGoodProductLaw laws T).real {g | ∃ j, c * (n : ℝ) > ∑ i,
        rawRetainedEnvelope (observedTruncationMask T (fun i => X i ω)) i g j ^ 2} ≤ β := by
    let mask := observedTruncationMask T (fun i => X i ω)
    have hGood := (conditionalEnvelope_covarianceBound laws mask hContract hn hT (hCount ω hω)).trans hCovSmall
    have hh := retainedEnvelope_denominator_lower_tail_relativeBudget laws hContract hn₀ h.dimension hα hα₁
      mask (originalAverageCovariance laws) hDiag hGood hSize
    have hSet :
      {g : Fin n → Vector d | ∃ j, c * (n : ℝ) > ∑ i, rawRetainedEnvelope mask i g j ^ 2} =
      {g : Fin n → Vector d | ∃ j, empiricalSecondMoment (rawRetainedEnvelope mask) g j < 1 / 8} := by
      ext g
      simp only [Set.mem_setOf_eq, empiricalSecondMoment, one_div (n : ℝ), ← div_eq_inv_mul,
        div_lt_iff₀ hN₀, c]
    change (conditionalGoodProductLaw laws T).real {g | ∃ j, c * (n : ℝ) > ∑ i,
      rawRetainedEnvelope mask i g j ^ 2} ≤ β
    rw [hSet]
    exact hh
  have hCompare (ω : Ω) (hω : ω ∉ S) (a : Vector (d + d))
      (ha : c₀ * p ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle a)) :
      |exitProbability (conditionalGoodProductLaw laws T)
          (selfNormalizedSum (rawRetainedEnvelope (observedTruncationMask T (fun i => X i ω))))
          (envelopeSignedRectangle a) /
        gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle a) - 1| ≤ ε := by
    exact hRetained _ (hCount ω hω) _ ((mul_le_mul_of_nonneg_left hTail (Real.exp_nonneg _)).trans ha)
  have hTypical (ω : Ω) (hω : ω ∉ S) (hδ : Δ ω ≤ 1 / 2) :
      (1 - ε) * Real.exp (-(t * Δ ω)) * p - β ≤ restoredEnvelopeConditionalExit h T Q ω ∧
        restoredEnvelopeConditionalExit h T Q ω ≤ (1 + ε) * Real.exp (t * Δ ω) * p + β :=
    restoredEnvelopeConditionalExit_typical h ω T b (by norm_num) (Real.sqrt_nonneg _) hb hδ hε hε₁
      hp (hDen ω hω) (hCompare ω hω)
  have hRare (ω : Ω) (hω : ω ∉ S) (hδ : 1 / 2 < Δ ω) :
      restoredEnvelopeConditionalExit h T Q ω ≤ (1 + ε) * Real.exp (t * Δ ω) * p + β := by
    refine restoredEnvelopeConditionalExit_rare h ω T b (by norm_num) (Real.sqrt_nonneg _) hb hδ hε
      hp (hDen ω hω) fun a ha => ?_
    apply hCompare ω hω a
    have hM : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hp.le : _ ≤ p).trans ha
  have hRestore := restoredEnvelope_relative_from_conditional_brackets h hH (show 0 < c by norm_num)
    (show c ≤ 1 by norm_num) hT hq₁ hK ht hε hε₁ hβ hMom hBudget hA₁ Q hp hSM hBad hTypical hRare
  have hRatio : β / p ≤ η := by
    apply (div_le_iff₀ hp).2
    rw [show η * p = p / (n : ℝ) ^ 2 by rw [mul_comm]; exact mul_one_div _ _]
    exact div_le_div_of_nonneg_right hTail (sq_nonneg (n : ℝ))
  refine hRestore.trans ?_
  let m := (t + 4 * (Real.exp (t / 2) - 1)) * (4 * K / Real.sqrt c) + 3 *
    ((Real.exp ((Real.exp (t / Real.sqrt c) - 1) * (4 * K)) - 1) / (1 - Real.exp (-(t / 2))))
  change ε + β / p + η + m * A ≤ envelopeRestorationComparisonConstant B q C * A + 98 / (n : ℝ) ^ 2
  calc
    _ ≤ ε + η + η + m * A := add_le_add_right (add_le_add_right (add_le_add_left hRatio ε) η) _
    _ = _ := by unfold ε η m envelopeRestorationComparisonConstant t c K; ring


/-- Theorem 2.7 for finite signed thresholds inside the manuscript trimming
window. This includes the actual conditional comparison, denominator and
discarded-count budgets, and the typical and rare restoration. -/
theorem finiteEnvelope_trimmed_relative
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q α : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ envelopeTrimmedSmallConstant B q)
    (b : Vector (d + d)) (hb : ∀ j, |b j| ≤ Real.sqrt (8 * rectangleLogScale n d α))
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b)) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let Q := envelopeSignedRectangle b
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      envelopeTrimmedComparisonConstant B q * A + 98 / (n : ℝ) ^ 2 := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hC := envelopeTrimmedRetainedConstant_nonneg (q := q) hB₀.le
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hE := log_exp_mul_nat_ge_one hn
  have hL := discardedEnvelopeCountConstant_nonneg (Real.rpow_nonneg hB₀.le q)
  have hRet := hSmall.trans (min_le_left _ _)
  have hFinal := hSmall.trans (min_le_right _ _)
  have hRest := hRet.trans (min_le_right _ _)
  have hTh := hRest.trans (min_le_left _ _)
  have hCov := (hRest.trans (min_le_right _ _)).trans (min_le_left _ _)
  apply finiteEnvelope_trimmed_relative_of_retained h hB hq hα hα₁ hE hC hMom hBudget
    (le_min hTh (le_min hCov hFinal)) ?_ b hb hTail
  dsimp only
  intro mask hCount Q hFloor
  exact retainedEnvelope_relative_paper_cutoff h hB hq hL hα hα₁ (Real.exp_pos _) hMom hBudget
    mask hCount hRet Q hFloor

end

end ModerateDeviations
