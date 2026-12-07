import ModerateDeviations.OrliczClippingCoupling
import ModerateDeviations.OneSidedAdditive
import RectangleCLTArxivV1.GaussianRectangleIntrinsic

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators Matrix

noncomputable section

/-- Positive scales at which the defining sub-Weibull moment is at most two. -/
def orliczScales {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (γ : ℝ) : Set ℝ :=
  {t | 0 < t ∧ Integrable (fun ω => Real.exp (weibullEnergy t γ (X ω))) μ ∧
    (∫ ω, Real.exp (weibullEnergy t γ (X ω)) ∂μ) ≤ 2}

/-- The extended nonnegative infimum in the manuscript's marginal assumption. -/
def orliczNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (γ : ℝ) : ENNReal := by
  classical
  exact if (orliczScales μ X γ).Nonempty then ENNReal.ofReal (sInf (orliczScales μ X γ)) else ⊤

/-- Every strictly larger positive scale is admissible under a finite norm bound. -/
theorem OrliczMomentBound.of_orliczNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {K t γ : ℝ} (hK : 0 ≤ K) (ht : K < t) (hγ : 0 ≤ γ)
    (hNorm : orliczNorm μ X γ ≤ ENNReal.ofReal K) : OrliczMomentBound μ X t γ := by
  classical
  have hne : (orliczScales μ X γ).Nonempty := by
    by_contra hn
    rw [orliczNorm, if_neg hn] at hNorm
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hNorm
  rw [orliczNorm, if_pos hne, ENNReal.ofReal_le_ofReal_iff hK] at hNorm
  have hLower : BddBelow (orliczScales μ X γ) := ⟨0, fun _ hs => hs.1.le⟩
  obtain ⟨s, hs, hst⟩ := (csInf_lt_iff hLower hne).mp (hNorm.trans_lt ht)
  have hPoint (ω : Ω) : Real.exp (weibullEnergy t γ (X ω)) ≤ Real.exp (weibullEnergy s γ (X ω)) := by
    apply Real.exp_le_exp.mpr
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (hK.trans ht.le))
      (div_le_div_of_nonneg_left (abs_nonneg _) hs.1 hst.le) hγ
  have hm : Measurable (fun ω => Real.exp (weibullEnergy t γ (X ω))) :=
    ((Real.continuous_rpow_const hγ).measurable.comp ((continuous_abs.measurable.comp hX).div_const t)).exp
  have hi : Integrable (fun ω => Real.exp (weibullEnergy t γ (X ω))) μ :=
    hs.2.1.mono' hm.aestronglyMeasurable (ae_of_all μ (fun ω => by
      simpa only [Real.norm_eq_abs, Real.abs_exp] using hPoint ω))
  exact ⟨hX, hK.trans_lt ht, hi, (integral_mono hi hs.2.1 hPoint).trans hs.2.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} {K γ a s : ℝ}

/-- The terms in the rectangle error arising from sample displacement, Gaussian
displacement, and the two exceptional events at tail exponent `s`. -/
def orliczClippingError (n d : ℕ) (K a s : ℝ) : ℝ :=
  let r₁ := K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ)
  let r₂ := orliczResidualDeviation K a * Real.sqrt (2 * s)
  12 * Real.exp (3 / 2 : ℝ) * (r₁ + r₂) * Real.sqrt (dimensionLog d) +
    3 * (d : ℝ) * Real.exp (-s)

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
      (8 * intrinsicUniversalConstant) *
        (orliczClipThreshold K γ a * (dimensionLog d * Real.sqrt (dimensionLog d)) *
          Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) + orliczClippingError n d K a s := by
  apply orliczClippingError_additive h hK hX hγ ha hs hSmall _ A
  intro T Y hY hBound
  have hd : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension)
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hC := boundedOrdinary_rectangleDistance hY hBound.bounded
  have hW := mul_le_mul_of_nonneg_left (gaussianWidth_le_of_observations hY) (show 0 ≤ 4 * T by positivity)
  have hW := mul_le_mul_of_nonneg_right hW hd
  have hW := div_le_div_of_nonneg_right hW (Real.sqrt_nonneg (n : ℝ))
  have hW := mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg (dimensionLog n))
  exact hC.trans ((mul_le_mul_of_nonneg_left hW intrinsicUniversalConstant_pos.le).trans_eq (by
    dsimp [T]
    ring))

/-- Under the one-sided gap, the general-γ additive bound omits the extra
square root of the log sample size in the bounded comparison term. -/
theorem orliczOrdinary_additive_oneSidedGap (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hs : 0 ≤ s) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (hSmall : 4 * orliczResidualDeviation K a ≤ c₀ / 2)
    (hGap : ∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c₀) (A : Rect d) :
    rectangleError μ (ordinarySum X) h.gaussianFactor A ≤
      (8 * oneSidedAdditiveConstant (c₀ / 2)) *
        (orliczClipThreshold K γ a * (dimensionLog d * Real.sqrt (dimensionLog d)) /
          Real.sqrt (n : ℝ)) + orliczClippingError n d K a s := by
  have hSmall' : orliczResidualDeviation K a ≤ 1 / 2 := by linarith
  apply orliczClippingError_additive h hK hX hγ ha hs hSmall' _ A
  intro T Y hY hBound
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hNorm := boundedIndependent_normalizedObservationArray hBound
  have hDiag := covariance_normalizedObservationArray_diagonal hBound hY.aggregateVariance
  have hG : hY.gaussianFactor * hY.gaussianFactor.transpose =
      covariance μ (sumVector (normalizedObservationArray Y)) := by
    rw [sum_normalizedObservationArray]
    exact hY.gaussianFactor_covariance
  have hGapY (j k : Fin d) (hjk : j ≠ k) :
      covariance μ (sumVector (normalizedObservationArray Y)) j k ≤ 1 - c₀ / 2 := by
    rw [sum_normalizedObservationArray]
    exact orliczStandardizedClippedRows_oneSidedGap h hK.le hX hγ ha hc₁ hSmall hGap j k hjk
  have hc : 0 < c₀ / 2 := by positivity
  have hC := oneSided_bounded_rectangleDistance hNorm hY.dimension hDiag hY.gaussianFactor hG
    hc (by linarith : c₀ / 2 ≤ 1) hGapY
  rw [sum_normalizedObservationArray] at hC
  have hδ : 0 ≤ 4 * T / Real.sqrt (n : ℝ) := by positivity
  have hW := mul_le_mul_of_nonneg_left (gaussianWidth_le_of_observations hY) hδ
  have hd : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension)
  have hW := mul_le_mul_of_nonneg_right hW hd
  exact hC.trans ((mul_le_mul_of_nonneg_left hW (oneSidedAdditiveConstant_pos (c₀ / 2)).le).trans_eq (by
    dsimp [T]
    ring))

end

end ModerateDeviations
