import ModerateDeviations.OneSidedAdditive
import RectangleCLTArxivV1.ActualNormalizedMatrices
import RectangleCLTArxivV1.GapMain

/-! The two-sided gap interpolation with aggregate cubic cancellation. -/

namespace ModerateDeviations

open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators Interval

noncomputable section

/-- Vanishing aggregate mixed third moments give the relative moment bound
with zero cubic coefficient. The fourth bounds are those of the envelope. -/
theorem relativeMomentBounds_of_zero_aggregateThird
    {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ)
    (hThird : ∀ j k l, (∑ i, ∫ ω, ξ i ω j * (ξ i ω k * ξ i ω l) ∂μ) = 0) :
    RelativeMomentBounds μ ξ 0 (δ ^ 2) := by
  have hmom := relativeMomentBounds_of_envelope h
  have hMat (j : Fin p) : relativeThirdMatrix μ ξ j = 0 := by
    ext k l
    exact hThird j k l
  refine ⟨hmom.measurable, hmom.second_integrable, hmom.third_integrable, hmom.fourth_integrable,
    le_rfl, hmom.s₄_nonneg, ?_, ?_, hmom.fourth_upper, hmom.fresh_fourth_upper⟩
  · intro j
    rw [hMat j, neg_zero, zero_smul]
    exact fun _ => le_rfl
  · intro j
    rw [hMat j, zero_smul]
    exact fun _ => le_rfl

/-- The smoothed comparison has only the gap-capped fourth-order cost
when the aggregate cubic moments vanish. -/
theorem zeroAggregateThird_gap_smooth_comparison
    {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} [NeZero p]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin n → Ω → Vector p} {δ : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hunit : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A * A.transpose = covariance μ (sumVector ξ))
    (hThird : ∀ j k l, (∑ i, ∫ ω, ξ i ω j * (ξ i ω k * ξ i ω l) ∂μ) = 0)
    (s : FaceSmoother p) (hfaces : s.faces = Finset.univ)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hgap : ∀ j k, j ≠ k → c ≤ 1 - |covariance μ (sumVector ξ) j k|)
    (hband : positiveGapBandwidthConstant (actualMatrixConstant intrinsicBoundaryConstant) * δ ≤ s.bandwidth)
    (hsmall : dimensionLog p * s.bandwidth ^ 2 ≤ 1 / 4) :
    |(∫ ω, s.F (sumVector ξ ω) ∂μ) - (∫ g, s.F g ∂gaussianLaw A)| ≤
      positiveGapSmoothComparisonConstant intrinsicBoundaryConstant (actualMatrixConstant intrinsicBoundaryConstant) *
        (intrinsicBoundaryCoefficient μ ξ A * dimensionLog p) *
        (δ ^ 2 * positiveGapGain c / s.bandwidth) := by
  let L := dimensionLog p
  let κ := intrinsicBoundaryCoefficient μ ξ A
  let ε := L * s.bandwidth ^ 2
  let C₀ := intrinsicBoundaryConstant
  let C := actualMatrixConstant C₀
  let K := positiveGapComparisonConstant C₀ C
  let B := δ ^ 2 * κ * L / s.bandwidth
  have hL : 0 < L := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hp)
  have hε : 0 < ε := mul_pos hL (sq_pos_of_pos s.bandwidth_pos)
  have hδ : 0 < δ := h.delta_pos hp hunit
  have hκ : 0 < κ := zero_lt_one.trans_le (one_le_intrinsicBoundaryCoefficient μ ξ A hp)
  have hC₀ : 0 < C₀ := intrinsicBoundaryConstant_pos
  have hC : 1 ≤ C := actualMatrixConstant_ge_one _
  have hrel := relativeMomentBounds_of_zero_aggregateThird h hThird
  have hRelBand : relativeDerivativeBandwidth * δ ≤ s.bandwidth :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ.le).trans hband
  have hBand := relative_derivative_bandwidth_conditions hδ.le hRelBand
  have hGapBand : restorationBandwidthConstant C * (4 * δ) ≤ s.bandwidth := by
    have hRest : 4 * restorationBandwidthConstant C ≤ positiveGapBandwidthConstant C :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [← mul_assoc, mul_comm (restorationBandwidthConstant C) 4]
    exact (mul_le_mul_of_nonneg_right hRest hδ.le).trans hband
  have hTwo : 2 * δ ≤ s.bandwidth :=
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 by norm_num) hδ.le).trans hBand.1
  have hConc (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : IntrinsicRectangleConcentration
      (seededSplitBaseDistribution μ ξ A 0 ε t) C₀ δ κ :=
    intrinsicRectangleConcentration_seededSplitBase h hp hunit A hA 0 hε.le ht.1.le ht.2.le
  have hInit := direct_initialization_intrinsic_of_envelope μ ξ h hrel hunit A hA s hfaces hBand.1
    hκ.le (fun v hv0 hv1 => integral_smallerEnvelope_directSlepian_intrinsic μ ξ h hunit A hA
      s hfaces hBand.1 hv0 hv1)
  let P := normalizedSeededExpectation s μ ξ A ε
  let D := fun t => -(t / (3 * (seededNormalization ε) ^ 3)) * normalizedSeededCubicTerm s μ ξ A ε t +
    normalizedSeededFourthRemainder s μ ξ A ε hε.le t
  let M := fun t => positiveGapMajorant B ε K c (t + ε)
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) :=
    (continuousOn_seeded_test_expectation (seededRescaledSmoother s ε hε.le) μ ξ h.measurable A ε 0).congr
      (fun t ht => normalizedSeededExpectation_eq_seeded_test s μ ξ h.measurable A hε.le ht)
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (D t) t :=
    hasDerivAt_normalizedSeededExpectation s μ ξ h hrel A hA hε.le ht
  have hM : ContinuousOn M (Icc (0 : ℝ) 1) :=
    (positiveGapMajorant_continuousOn (b := 1 + ε) hε).comp
      (continuousOn_id.add continuousOn_const)
      (fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
  have hBound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |D t| ≤ 0 + M t := by
    have hCub := (intrinsic_seeded_derivative_bounds μ ξ h hrel hp hunit A hA s hBand.2
      hC₀ hκ ht (hConc t ht)).1
    simp only [mul_zero, zero_mul, zero_div] at hCub
    have hCubic := abs_eq_zero.mp (le_antisymm hCub (abs_nonneg _))
    have hFourth := positiveGap_normalized_remainder_majorant_of_matrix_suppliers μ ξ h hp hunit
      A hA s hBand.2 hc hc₁ hgap hC hC₀ hκ ht hGapBand (hConc t ht)
      (actual_normalized_gap_matrix_estimates h hp hunit A hA s hC₀ hκ hTwo hsmall
        ⟨ht.1.le, ht.2.le⟩ hc hc₁ (hConc t ht))
    change t / (3 * (seededNormalization ε) ^ 3) * normalizedSeededCubicTerm s μ ξ A ε t = 0 at hCubic
    unfold D
    rw [neg_mul, hCubic, neg_zero, zero_add]
    simpa only [zero_add] using hFourth
  have hTime := cap_time_increment_le hP hD hM hBound
  rw [zero_add] at hTime
  have hTime' := hTime.trans (positiveGap_integral_majorant_bound hε
    (div_pos (mul_pos (mul_pos (sq_pos_of_pos hδ) hκ) hL) s.bandwidth_pos)
    (positiveGapComparisonConstant_pos hC₀).le hc hc₁)
  have hTwoStage := (smoother_gap_le_actual_two_stage_gaps s μ ξ h.measurable A hε.le).trans
    (add_le_add hInit hTime')
  have hGain : 1 ≤ positiveGapGain c := one_le_positiveGapGain hc hc₁
  have hInitGain := mul_le_mul_of_nonneg_left hGain
    (show 0 ≤ directInitializationConstant * δ ^ 2 * (L * κ) / s.bandwidth by
      exact div_nonneg (mul_nonneg (mul_nonneg directInitializationConstant_pos.le (sq_nonneg _))
        (mul_nonneg hL.le hκ.le)) s.bandwidth_pos.le)
  apply hTwoStage.trans
  simp only [mul_zero, zero_mul, zero_add]
  unfold positiveGapSmoothComparisonConstant
  dsimp only [B, K, C₀, C, κ, L] at hInitGain ⊢
  ring_nf at hInitGain ⊢
  linarith only [hInitGain]

end

end ModerateDeviations
