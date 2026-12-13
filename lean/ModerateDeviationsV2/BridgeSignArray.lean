import ModerateDeviations.BridgeSignArray
import ModerateDeviationsV2.Comparison

/-! For the signed copies we use the new comparison on the actual concatenated array. The scalar factor in the v1 estimates is now the square root of one. -/

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Y : Fin n → Ω → Vector d}

/-- The unconditional bounded rectangle CLT for the shared-data signed draws in Appendix E. -/
theorem sharedRademacherNoExitProbability_additive (hm : 0 < m)
    (h : Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = bridgeSecondMoment μ Y)
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ Y A.carrier -
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
      cltConstant *
        ((B * (gaussianMaximumMean F + Real.sqrt (2 * Real.log (m : ℝ))) *
          dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (1 : ℝ)) := by
  let Q := copyRectangle (k := m) A
  have hCLT := (rectangleError_le_rectangleDistance _ (ordinarySum (bridgeSignedArray Y))
    h.gaussianFactor Q.toRect).trans
    (boundedOrdinary_rectangleDistance h (ae_norm_bridgeSignedArray_le hB hBound))
  change |(μ.prod (bridgeSignLaw m n)).real (ordinarySum (bridgeSignedArray Y) ⁻¹' Q.carrier) -
    h.gaussianTarget.real Q.carrier| ≤ _ at hCLT
  rw [← sharedRademacherNoExitProbability_eq_signedArray Y A,
    gaussianTarget_bridgeSignedArray h F hF, gaussianBlockFactor_survival] at hCLT
  rw [Real.sqrt_one, mul_one]
  exact hCLT.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (gaussianWidth_bridgeSignedArray_le hm h F hF) hB)
        (zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension))) (Real.sqrt_nonneg _)) cltConstant_pos.le)

/-- The population comparison for the bounded observations of Theorem 3.2. -/
theorem sharedRademacherNoExitProbability_additive_of_bounded (hm : 0 < m)
    (h : Observations μ Y) {B : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B)
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ Y A.carrier -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      cltConstant *
        ((B * (h.gaussianWidth + Real.sqrt (2 * Real.log (m : ℝ))) *
          dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (1 : ℝ)) := by
  have hB := zero_le_one.trans (boundedEnvelope_one_le h hBound)
  exact sharedRademacherNoExitProbability_additive hm
    (observations_bridgeSignedArray hm h.sampleSize h.dimension h.measurable h.independent
      h.aggregateVariance hB hBound) hB hBound h.gaussianFactor
    (h.gaussianFactor_covariance.trans (bridgeSecondMoment_eq_correlation h).symm) A

end
end ModerateDeviations.V2
