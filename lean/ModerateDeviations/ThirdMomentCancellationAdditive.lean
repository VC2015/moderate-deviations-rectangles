import ModerateDeviations.ThirdMomentCancellation
import ModerateDeviations.ThirdMomentCancellationWidth

/-! Bandwidth optimization for the bounded comparison with cubic cancellation. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators

universe u

noncomputable section

private def zeroAggregateThirdBandwidth : ℝ :=
  max (positiveGapBandwidthConstant (actualMatrixConstant intrinsicBoundaryConstant))
    (1 / Real.sqrt (2 / Real.pi))

private def zeroAggregateThirdSmallConstant (c : ℝ) : ℝ :=
  positiveGapSmoothComparisonConstant intrinsicBoundaryConstant (actualMatrixConstant intrinsicBoundaryConstant) *
      intrinsicGaussianCoefficientConstant * positiveGapGain c / zeroAggregateThirdBandwidth +
    4 * (Real.exp 4 * (2 * expectedMaximumConstant) + 1) * zeroAggregateThirdBandwidth / c

/-- Optimization of the actual zero-cubic comparison with a Gaussian width floor. -/
theorem zeroAggregateThird_rectangleDistance_of_width_floor {c Q : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hQ : 0 < Q) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
      {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ},
      BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
      (∀ j, covariance μ (sumVector ξ) j j = 1) →
      ∀ A : Matrix (Fin p) (Fin p) ℝ, A * A.transpose = covariance μ (sumVector ξ) →
      (∀ j k, j ≠ k → c ≤ 1 - |covariance μ (sumVector ξ) j k|) →
      (∀ j k l, (∑ i, ∫ ω, ξ i ω j * (ξ i ω k * ξ i ω l) ∂μ) = 0) →
      Real.sqrt (dimensionLog p) ≤ Q * gaussianMaximumMean A →
      rectangleDistance μ (sumVector ξ) A ≤ C * (δ * gaussianMaximumMean A * Real.sqrt (dimensionLog p)) := by
  let M := zeroAggregateThirdBandwidth
  have hM₁ : 1 ≤ M := (positiveGapBandwidthConstant_ge_one _).trans (le_max_left _ _)
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  refine ⟨max (zeroAggregateThirdSmallConstant c) (2 * M * Q),
    (by positivity : 0 < 2 * M * Q).trans_le (le_max_right _ _), ?_⟩
  intro Ω _ p n μ _ ξ δ h hp hDiag A hA hGap hThird hWidth
  letI : NeZero p := ⟨by omega⟩
  let L := dimensionLog p
  let g := gaussianMaximumMean A
  let r := δ * g * Real.sqrt L
  let t := M * δ * Real.sqrt L
  let m := Real.sqrt (2 / Real.pi)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hδ := h.delta_pos hp hDiag
  have hL₁ : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hRoot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hRoot₁ : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL₁
  have ht : 0 < t := mul_pos (mul_pos hM hδ) hRoot
  have hDiag' (j : Fin p) : (A * A.transpose) j j = 1 := by rw [hA, hDiag]
  have hg : m ≤ g := sqrt_two_div_pi_le_gaussianMaximumMean hp A hDiag'
  have hg₀ : 0 < g := hm.trans_le hg
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hBand : positiveGapBandwidthConstant (actualMatrixConstant intrinsicBoundaryConstant) * δ ≤ t := by
    calc
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hM.le hδ.le) hRoot₁
  have hScale : t * Real.sqrt L = M * (δ * L) := by
    dsimp only [t]
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hL.le]
    ring
  by_cases hSmall : L * t ^ 2 ≤ 1 / 4
  · have hProd : t * Real.sqrt L ≤ 1 / 2 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      rw [mul_pow, Real.sq_sqrt hL.le, mul_comm (t ^ 2)]
      exact hSmall.trans_eq (by norm_num)
    have hMfloor : 1 / m ≤ M := le_max_right _ _
    have hProd' : M * (δ * L) ≤ 1 / 2 := hScale ▸ hProd
    have hD : δ * L ≤ g := by
      have hh : 1 ≤ M * m := (div_le_iff₀ hm).mp hMfloor
      have hd : δ * L ≤ m := by
        apply (mul_le_mul_left hM).mp
        linarith only [hProd', hh]
      exact hd.trans hg
    have hCoef := intrinsicBoundaryCoefficient_le_gaussian h hp hDiag A hA hD
    have hW : (∫ ω, ‖sumVector ξ ω‖ ∂μ) ≤ (2 * expectedMaximumConstant) * g := by
      exact (bounded_sum_expected_maximum h hp hDiag A hA).trans
        ((mul_le_mul_of_nonneg_left (add_le_add_left hD g) expectedMaximumConstant_pos.le).trans_eq (by ring))
    have hW₀ : 0 ≤ ∫ ω, ‖sumVector ξ ω‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have hδt : δ ≤ t :=
      (le_mul_of_one_le_left hδ.le hM₁).trans (le_mul_of_one_le_right (mul_nonneg hM.le hδ.le) hRoot₁)
    have hExp : Real.exp (4 * δ / t) ≤ Real.exp 4 := Real.exp_le_exp.mpr
      ((div_le_iff₀ ht).2 (mul_le_mul_of_nonneg_left hδt (by norm_num)))
    have hCov (j k : Fin p) (hjk : j ≠ k) : covariance μ (sumVector ξ) j k ≤ 1 - c :=
      by linarith only [hGap j k hjk, le_abs_self (covariance μ (sumVector ξ) j k)]
    apply rectangleDistance_le μ (sumVector ξ) A
    intro R
    apply rectangleError_le_of_closedBox hp μ (sumVector ξ) h.measurable_sum A _ R
    intro lo hi
    let s := FaceSmoother.closedBox lo hi t ht
    have hSmooth := zeroAggregateThird_gap_smooth_comparison h hp hDiag A hA hThird s rfl
      hc hc₁ hGap hBand hSmall
    have hCost : 0 ≤ δ ^ 2 * positiveGapGain c / t :=
      div_nonneg (mul_nonneg (sq_nonneg δ) (zero_le_one.trans (one_le_positiveGapGain hc hc₁))) ht.le
    have hSmoothRate := hSmooth.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoef hL.le)
        (positiveGapSmoothComparisonConstant_pos intrinsicBoundaryConstant_pos).le) hCost)
    have hs : |(∫ ω, s.F (sumVector ξ ω) ∂μ) - (∫ z, s.F z ∂gaussianLaw A)| ≤
        (positiveGapSmoothComparisonConstant intrinsicBoundaryConstant (actualMatrixConstant intrinsicBoundaryConstant) *
          intrinsicGaussianCoefficientConstant * positiveGapGain c / M) * r := by
      apply hSmoothRate.trans_eq
      change positiveGapSmoothComparisonConstant intrinsicBoundaryConstant (actualMatrixConstant intrinsicBoundaryConstant) *
        (intrinsicGaussianCoefficientConstant * g * L) * (δ ^ 2 * positiveGapGain c / t) = _
      dsimp only [t, r]
      field_simp [hM.ne', hδ.ne', hRoot.ne']
      ring_nf
      rw [Real.sq_sqrt hL.le]
      ring
    have hTail := oneSided_closedBox_error_le_smoothed h A hA hc hc₁ hDiag hCov lo hi ht
    have hEndpoint : 4 * ((Real.exp (4 * δ / t) * t / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ) +
        4 * ((t / c) * g) ≤
          (4 * (Real.exp 4 * (2 * expectedMaximumConstant) + 1) * M / c) * r := by
      have hTerm := mul_le_mul
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp ht.le) hc.le)
        hW hW₀ (by positivity)
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hTerm (by norm_num : (0 : ℝ) ≤ 4)) _).trans_eq
        (by dsimp only [t, r]; ring)
    have hResult : rectangleError μ (sumVector ξ) A (Rect.closedBox lo hi) ≤
        zeroAggregateThirdSmallConstant c * r := by
      change _ ≤ |(∫ ω, s.F (sumVector ξ ω) ∂μ) - (∫ z, s.F z ∂gaussianLaw A)| +
        4 * ((Real.exp (4 * δ / t) * t / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ) +
        4 * ((t / c) * g) at hTail
      unfold zeroAggregateThirdSmallConstant
      rw [add_mul]
      linarith only [hTail, hs, hEndpoint]
    exact hResult.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  · have hProd : (1 / 2 : ℝ) < t * Real.sqrt L := by
      apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hL.le, mul_comm (t ^ 2)]
      exact (by norm_num : (1 / 2 : ℝ) ^ 2 = 1 / 4) ▸ lt_of_not_ge hSmall
    have hFloor : L ≤ Q * g * Real.sqrt L := by
      have hh := mul_le_mul_of_nonneg_right hWidth hRoot.le
      rwa [← pow_two, Real.sq_sqrt hL.le] at hh
    have hR : 1 ≤ (2 * M * Q) * r := by
      rw [hScale] at hProd
      have hh := mul_le_mul_of_nonneg_left hFloor (by positivity : 0 ≤ 2 * M * δ)
      dsimp only [r]
      nlinarith only [hProd, hh]
    exact (rectangleDistance_le_one μ (sumVector ξ) A).trans
      (hR.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr))

/-- The fixed two-sided gap and aggregate cubic cancellation imply the
sharper additive rectangle bound of the companion Theorem 1(ii). -/
theorem zeroAggregateThird_rectangleDistance {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {p n : ℕ}
      {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ},
      BoundedIndependentHypotheses μ ξ δ → 1 ≤ p →
      (∀ j, covariance μ (sumVector ξ) j j = 1) →
      ∀ A : Matrix (Fin p) (Fin p) ℝ, A * A.transpose = covariance μ (sumVector ξ) →
      (∀ j k, j ≠ k → c ≤ 1 - |covariance μ (sumVector ξ) j k|) →
      (∀ j k l, (∑ i, ∫ ω, ξ i ω j * (ξ i ω k * ξ i ω l) ∂μ) = 0) →
      rectangleDistance μ (sumVector ξ) A ≤ C * (δ * gaussianMaximumMean A * Real.sqrt (dimensionLog p)) := by
  obtain ⟨Q, hQ, hWidth⟩ := gaussianMaximumMean_fixedGap_width_floor hc
  obtain ⟨C, hC, hAdd⟩ := zeroAggregateThird_rectangleDistance_of_width_floor hc hc₁ hQ
  refine ⟨C, hC, ?_⟩
  intro Ω _ p n μ _ ξ δ h hp hDiag A hA hGap hThird
  apply hAdd h hp hDiag A hA hGap hThird
  apply hWidth hp A
  · intro j
    rw [hA, hDiag]
  · intro j k hjk
    rw [hA]
    linarith only [hGap j k hjk, le_abs_self (covariance μ (sumVector ξ) j k)]

/-- The ordinary normalized sum in the paper obtains the sharper bound on
actual extended rectangles when its aggregate mixed cubic moments vanish. -/
theorem boundedOrdinary_additive_of_zeroAggregateThird {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B : ℝ},
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      (∀ j k, j ≠ k → c ≤ 1 - |correlation μ X j k|) →
      (∀ j k l, (∑ i, ∫ ω, X i ω j * (X i ω k * X i ω l) ∂μ) = 0) →
      ∀ R : ClosedRectangle d,
        |exitProbability μ (ordinarySum X) R - gaussianExitProbability h.gaussianTarget R| ≤
          C * (B * h.gaussianWidth * Real.sqrt (dimensionLog d) / Real.sqrt (n : ℝ)) := by
  obtain ⟨C, hC, hAdd⟩ := zeroAggregateThird_rectangleDistance.{u} hc hc₁
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ n d X h B hEnvelope hGap hThird R
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hξ := boundedIndependent_normalizedObservationArray (h.boundedIndependent hB hEnvelope)
  have hUnit (j : Fin d) : covariance μ (sumVector (normalizedObservationArray X)) j j = 1 := by
    rw [sum_normalizedObservationArray]
    exact h.correlation_diagonal j
  have hGram : h.gaussianFactor * h.gaussianFactor.transpose =
      covariance μ (sumVector (normalizedObservationArray X)) := by
    rw [sum_normalizedObservationArray]
    exact h.gaussianFactor_covariance
  have hPair (j k : Fin d) (hjk : j ≠ k) :
      c ≤ 1 - |covariance μ (sumVector (normalizedObservationArray X)) j k| := by
    rw [sum_normalizedObservationArray]
    exact hGap j k hjk
  have hThird' (j k l : Fin d) : (∑ i, ∫ ω,
      normalizedObservationArray X i ω j *
        (normalizedObservationArray X i ω k * normalizedObservationArray X i ω l) ∂μ) = 0 := by
    let a := (Real.sqrt (n : ℝ))⁻¹
    have hScale (i : Fin n) (ω : Ω) : normalizedObservationArray X i ω j *
        (normalizedObservationArray X i ω k * normalizedObservationArray X i ω l) =
        a ^ 3 * (X i ω j * (X i ω k * X i ω l)) := by
      change (a * X i ω j) * ((a * X i ω k) * (a * X i ω l)) = _
      ring
    simp_rw [hScale, integral_const_mul, ← Finset.mul_sum, hThird j k l, mul_zero]
  have hDist := hAdd hξ h.dimension hUnit h.gaussianFactor hGram hPair hThird'
  rw [sum_normalizedObservationArray] at hDist
  have hResult := (rectangleError_le_rectangleDistance μ (ordinarySum X) h.gaussianFactor R.toRect).trans hDist
  rw [exitProbability_eq_one_sub μ _ h.measurable_ordinarySum R,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id R, Set.preimage_id,
    sub_sub_sub_cancel_left, abs_sub_comm]
  exact hResult.trans_eq (by unfold Observations.gaussianWidth; ring)

end

end ModerateDeviations
