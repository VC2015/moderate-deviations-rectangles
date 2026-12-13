import ModerateDeviations.OrliczAdditive
import ModerateDeviationsV2.Comparison

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} {K γ a s : ℝ}

private theorem orliczClippingError_additive (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hSmall : orliczResidualDeviation K a ≤ 1 / 2) {B : ℝ}
    (hCompare : let T := orliczClipThreshold K γ a
      let Y := standardizedClippedRows μ X T
      ∀ hY : Observations μ Y, BoundedIndependentHypotheses μ Y (4 * T) →
        rectangleDistance μ (ordinarySum Y) hY.gaussianFactor ≤ B)
    (A : Rect d) : rectangleError μ (ordinarySum X) h.gaussianFactor A ≤
      B + orliczClippingError n d K a s := by
  let T := orliczClipThreshold K γ a
  let τ := orliczResidualDeviation K a
  let C := sumVector (normalizedClippedRows μ X T)
  let σ := clippedStandardDeviation μ X T
  let Y := standardizedClippedRows μ X T
  obtain ⟨hY, hBound, hσDist, _⟩ := orliczStandardizedClippedRows h hK.le hX hγ ha hSmall
  have hσPos (j : Fin d) : 0 < σ j := by
    have hσLow := neg_le_of_abs_le (hσDist j)
    change -τ ≤ σ j - 1 at hσLow
    linarith
  let AT := scaledFactor σ hY.gaussianFactor
  have hC : C = fun ω => diagonalScale σ (ordinarySum Y ω) := by
    funext ω
    ext j
    simp only [C, Y, standardizedClippedRows, normalizedClippedRows, ordinarySum, normalizedObservationSum,
      diagonalScale, sumVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change _ = σ j * ((Real.sqrt (n : ℝ))⁻¹ * ((σ j)⁻¹ * _))
    have hsimp : ∀ x y : ℝ, σ j * (x * ((σ j)⁻¹ * y)) = x * y := by
      intro x y
      rw [← mul_assoc, mul_comm (σ j) x, mul_assoc x, ← mul_assoc (σ j),
        mul_inv_cancel₀ (hσPos j).ne', one_mul]
    rw [hsimp]
  have hAT : AT * AT.transpose = covariance μ C := by
    ext j k
    rw [hC, covariance_diagonalScale]
    change (scaledFactor σ hY.gaussianFactor * (scaledFactor σ hY.gaussianFactor).transpose) j k = _
    rw [scaledFactor_gram, hY.gaussianFactor_covariance]
    rfl
  have hBoundedRect (Q : Rect d) : rectangleError μ C AT Q ≤ B := by
    rw [hC]
    exact rectangleError_diagonalScale_le μ (ordinarySum Y) σ (fun j => (hσPos j).le)
      hY.gaussianFactor (fun S => (rectangleError_le_rectangleDistance μ (ordinarySum Y)
        hY.gaussianFactor S).trans (hCompare hY hBound)) Q
  have hh := orlicz_clipping_reduction h hK hX hγ ha hs AT hAT hBoundedRect A
  apply hh.trans_eq
  unfold orliczClippingError
  ring

private theorem gaussianWidth_le_of_observations {Y : Fin n → Ω → Vector d} (h : Observations μ Y) :
    h.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog d) := by
  have hh := gaussianMaximumMean_le_common_variance h.dimension h.gaussianFactor zero_lt_one
    (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j])
  simpa only [one_mul] using hh

/-- General-γ additive ordinary-sum comparison, with no correlation restriction. -/
theorem orliczOrdinary_additive (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hSmall : orliczResidualDeviation K a ≤ 1 / 2) (A : Rect d) :
    rectangleError μ (ordinarySum X) h.gaussianFactor A ≤
      (8 * cltConstant) *
        (orliczClipThreshold K γ a * (dimensionLog d * Real.sqrt (dimensionLog d)) *
          1 / Real.sqrt (n : ℝ)) + orliczClippingError n d K a s := by
  apply orliczClippingError_additive h hK hX hγ ha hs hSmall _ A
  intro T Y hY hBound
  have hd : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension)
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hC := boundedOrdinary_rectangleDistance hY hBound.bounded
  have hW := mul_le_mul_of_nonneg_left (gaussianWidth_le_of_observations hY) (show 0 ≤ 4 * T by positivity)
  have hW := mul_le_mul_of_nonneg_right hW hd
  have hW := div_le_div_of_nonneg_right hW (Real.sqrt_nonneg (n : ℝ))

  exact hC.trans ((mul_le_mul_of_nonneg_left hW cltConstant_pos.le).trans_eq (by
    dsimp [T]
    ring))

end
end ModerateDeviations.V2
