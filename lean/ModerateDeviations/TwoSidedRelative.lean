import ModerateDeviations.SelfNormalizedRelative
import RectangleCLTArxivV1.ActualCorollaries

/-! The two-sided correlation gap refinement of the bounded relative bounds. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

/-- Use the smaller logarithmic factor when the two-sided gap is positive. -/
def twoSidedGapFactor (n : ℕ) (c : ℝ) : ℝ :=
  if 0 < c then min (Real.sqrt (dimensionLog n)) (Real.sqrt (positiveGapGain c))
  else Real.sqrt (dimensionLog n)

theorem twoSidedGapFactor_one_le {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≤ 1) :
    1 ≤ twoSidedGapFactor n c := by
  have hn' : 1 ≤ Real.sqrt (dimensionLog n) :=
    Real.one_le_sqrt.mpr (log_exp_mul_nat_ge_one hn)
  unfold twoSidedGapFactor
  split_ifs with hpos
  · exact le_min hn' (Real.one_le_sqrt.mpr (one_le_positiveGapGain hpos hc))
  · exact hn'

def twoSidedGapComparisonConstant : ℝ := max intrinsicUniversalConstant corollary4Constant

private theorem twoSidedGapComparisonConstant_nonneg : 0 ≤ twoSidedGapComparisonConstant :=
  intrinsicUniversalConstant_pos.le.trans (le_max_left _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- Between different copies correlations are zero, so a lower bound of at
most one on every within-copy two-sided gap survives replication. -/
theorem correlation_copyArray_twoSidedGap (h : Observations μ X) {k : ℕ} {c : ℝ}
    (hc : c ≤ 1) (hGap : ∀ j l, j ≠ l → c ≤ 1 - |correlation μ X j l|)
    (j l : Fin (k * d)) (hjl : j ≠ l) :
    c ≤ 1 - |correlation (copyMeasure k μ) (copyArray (k := k) X) j l| := by
  let e : (Fin k × Fin d) ≃ Fin (k * d) := finProdFinEquiv
  let a := e.symm j
  let b := e.symm l
  have hentry : correlation (copyMeasure k μ) (copyArray (k := k) X) j l =
      blockDiagonal k (correlation μ X) a b := by
    have he₁ : finProdFinEquiv a = j := e.apply_symm_apply j
    have he₂ : finProdFinEquiv b = l := e.apply_symm_apply l
    simpa only [he₁, he₂] using correlation_copyArray (k := k) h a b
  rw [hentry]
  by_cases hab : a.1 = b.1
  · simp only [blockDiagonal, if_pos hab]
    apply hGap
    intro hCoords
    exact hjl (e.symm.injective (Prod.ext hab hCoords))
  · simpa only [blockDiagonal, if_neg hab, abs_zero, sub_zero] using hc

private theorem boundedOrdinary_additive_of_positiveTwoSidedGap (h : Observations μ X)
    {B c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hGap : ∀ j l, j ≠ l → c ≤ 1 - |correlation μ X j l|)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (Q : ClosedRectangle d) :
    |exitProbability μ (ordinarySum X) Q - gaussianExitProbability h.gaussianTarget Q| ≤
      corollary4Constant *
        ((B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) *
          Real.sqrt (positiveGapGain c)) := by
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hξ := boundedIndependent_normalizedObservationArray (h.boundedIndependent hB hEnvelope)
  have hunit : ∀ j, covariance μ (sumVector (normalizedObservationArray X)) j j = 1 := by
    intro j
    rw [sum_normalizedObservationArray]
    exact h.correlation_diagonal j
  have hgram : h.gaussianFactor * h.gaussianFactor.transpose =
      covariance μ (sumVector (normalizedObservationArray X)) := by
    rw [sum_normalizedObservationArray]
    exact h.gaussianFactor_covariance
  have hPair : ∀ j l, j ≠ l →
      c ≤ 1 - |covariance μ (sumVector (normalizedObservationArray X)) j l| := by
    intro j l hjl
    rw [sum_normalizedObservationArray]
    exact hGap j l hjl
  have hCLT := corollary4_positive_correlation_gap μ (normalizedObservationArray X)
    hξ h.dimension hunit h.gaussianFactor hgram hc hc₁ hPair
  rw [sum_normalizedObservationArray] at hCLT
  have hRate : positiveGapRate (gaussianMaximumMean h.gaussianFactor)
      (B / Real.sqrt (n : ℝ)) (dimensionLog d) c =
      (B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) *
        Real.sqrt (positiveGapGain c) := by
    simp only [positiveGapRate, Observations.gaussianWidth, div_eq_mul_inv]
    ring
  have hrect := rectangleError_le_rectangleDistance μ (ordinarySum X) h.gaussianFactor Q.toRect
  have hErr := hrect.trans (hCLT.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans_eq hRate) corollary4Constant_pos.le))
  rw [exitProbability_eq_one_sub μ _ h.measurable_ordinarySum Q,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id Q]
  simp only [Set.preimage_id, sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  exact hErr

/-- The same two-sided lower bound gives the additive comparison on any
shifted rectangle, with a universal constant for both logarithmic branches. -/
theorem boundedOrdinary_additive_twoSidedGap (h : Observations μ X) {B c : ℝ}
    (hc : c ≤ 1) (hGap : ∀ j l, j ≠ l → c ≤ 1 - |correlation μ X j l|)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (Q : ClosedRectangle d) :
    |exitProbability μ (ordinarySum X) Q - gaussianExitProbability h.gaussianTarget Q| ≤
      twoSidedGapComparisonConstant *
        ((B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) * twoSidedGapFactor n c) := by
  let base := B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hg : 0 ≤ h.gaussianWidth := gaussianMaximumMean_nonneg h.gaussianFactor
  have hd : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension)
  have hBase : 0 ≤ base := div_nonneg (mul_nonneg (mul_nonneg hB hg) hd) (Real.sqrt_nonneg _)
  have hAll := (boundedOrdinary_additive h hEnvelope Q).trans (mul_le_mul_of_nonneg_right
    (show intrinsicUniversalConstant ≤ twoSidedGapComparisonConstant from le_max_left _ _)
    (mul_nonneg hBase (Real.sqrt_nonneg (dimensionLog n))))
  unfold twoSidedGapFactor
  split_ifs with hpos
  · by_cases hless : Real.sqrt (dimensionLog n) ≤ Real.sqrt (positiveGapGain c)
    · rw [min_eq_left hless]
      exact hAll
    · rw [min_eq_right (le_of_not_ge hless)]
      exact (boundedOrdinary_additive_of_positiveTwoSidedGap h hpos hc hGap hEnvelope Q).trans
        (mul_le_mul_of_nonneg_right
          (show corollary4Constant ≤ twoSidedGapComparisonConstant from le_max_right _ _)
          (mul_nonneg hBase (Real.sqrt_nonneg (positiveGapGain c))))
  · exact hAll

private theorem pairGap_is_lower_bound {R : Matrix (Fin d) (Fin d) ℝ}
    (j l : Fin d) (hjl : j ≠ l) : pairGap R ≤ 1 - |R j l| := by
  linarith only [abs_offDiagonal_le R j l hjl]

/-- Section 2.1's two-sided-gap refinement for ordinary bounded sums. The
unrestricted logarithmic factor is used when the gap vanishes. -/
theorem boundedOrdinary_relative_twoSidedGap (h : Observations μ X) {B α : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : twoSidedGapComparisonConstant *
      (boundedRelativeRate n d B h.gaussianWidth α * twoSidedGapFactor n (pairGap (correlation μ X))) ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (twoSidedGapComparisonConstant *
        (boundedRelativeRate n d B h.gaussianWidth α * twoSidedGapFactor n (pairGap (correlation μ X)))) := by
  have hc := pairGap_le_one (correlation μ X)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hFactor := twoSidedGapFactor_one_le hn hc
  apply boundedOrdinary_relative_from_additive h twoSidedGapComparisonConstant_nonneg
    (zero_le_one.trans hFactor) hEnvelope A hα hTail hSmall
  intro k hk
  exact boundedOrdinary_additive_twoSidedGap (observations_copyArray (k := k) h hk)
    hc (correlation_copyArray_twoSidedGap (k := k) h hc pairGap_is_lower_bound)
    (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)) hEnvelope)
    (copyRectangle (k := k) A)

/-- Section 2.1's two-sided-gap refinement for self-normalized bounded sums. -/
theorem boundedSelfNormalized_relative_twoSidedGap (h : Observations μ X) {B α : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let ρ := boundedRelativeRate n d B h.gaussianWidth α * twoSidedGapFactor n (pairGap (correlation μ X))
      ρ ≤ 1 / 32 ∧ (twoSidedGapComparisonConstant + 65) * ρ ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      (16 * (twoSidedGapComparisonConstant + 65)) *
        (boundedRelativeRate n d B h.gaussianWidth α * twoSidedGapFactor n (pairGap (correlation μ X)) +
          ((n : ℝ) ^ 2)⁻¹) := by
  have hc := pairGap_le_one (correlation μ X)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  apply boundedSelfNormalized_relative_from_additive h twoSidedGapComparisonConstant_nonneg
    (twoSidedGapFactor_one_le hn hc) hEnvelope A hα hTail hSmall
  intro k hk Q
  exact boundedOrdinary_additive_twoSidedGap (observations_copyArray (k := k) h hk)
    hc (correlation_copyArray_twoSidedGap (k := k) h hc pairGap_is_lower_bound)
    (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)) hEnvelope) Q

end

end ModerateDeviations
