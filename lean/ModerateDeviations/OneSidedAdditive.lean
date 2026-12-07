import ModerateDeviations.OneSidedEndpoint
import ModerateDeviations.BoundedRelative
import RectangleCLTArxivV1.SupplementalGCapMain

namespace ModerateDeviations

open MeasureTheory Set RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1

universe u

noncomputable section

private def capLogConstant : ℝ := max 1 (1 + Real.log 4)

private def fixedGapSmoothConstant : ℝ :=
  dimensionCapComparisonConstant intrinsicBoundaryConstant *
    intrinsicGaussianCoefficientConstant * (1 + capLogConstant)

private def fixedGapEndpointConstant (c : ℝ) : ℝ :=
  4 * dimensionCapBandwidthConstant * (Real.exp 4 * (2 * expectedMaximumConstant) + 1) / c

def oneSidedAdditiveConstant (c : ℝ) : ℝ :=
  max (max (Real.pi / 2) (2 * dimensionCapBandwidthConstant / Real.sqrt (2 / Real.pi)))
    (fixedGapSmoothConstant + fixedGapEndpointConstant c)

theorem oneSidedAdditiveConstant_pos (c : ℝ) : 0 < oneSidedAdditiveConstant c := by
  unfold oneSidedAdditiveConstant
  exact (show 0 < Real.pi / 2 by positivity).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))

private theorem cappedBandwidth_log_term {M δ L : ℝ}
    (hM : 1 ≤ M) (hδ : 0 < δ) (hL : 1 ≤ L) (hCap : M * δ ≤ 1 / (2 * Real.sqrt L)) :
    let t := min (M * δ * L) (1 / (2 * Real.sqrt L))
    δ ^ 2 / t * min (1 + Real.log (1 / (L * t ^ 2))) L ≤ capLogConstant * δ := by
  let cap := 1 / (2 * Real.sqrt L)
  let t := min (M * δ * L) cap
  change δ ^ 2 / t * min (1 + Real.log (1 / (L * t ^ 2))) L ≤ capLogConstant * δ
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hMd : 0 < M * δ := mul_pos hMpos hδ
  have hMt : M * δ ≤ t :=
    le_min (le_mul_of_one_le_right hMd.le hL) hCap
  have ht : 0 < t := hMd.trans_le hMt
  have hδt : δ ≤ t := (le_mul_of_one_le_left hδ.le hM).trans hMt
  by_cases hUncapped : M * δ * L ≤ cap
  · have htEq : t = M * δ * L := min_eq_left hUncapped
    calc
      _ ≤ δ ^ 2 / t * L := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ / M := by rw [htEq]; field_simp [hMpos.ne', hδ.ne', hLpos.ne'] <;> ring
      _ ≤ δ := (div_le_iff₀ hMpos).2 (le_mul_of_one_le_right hδ.le hM)
      _ ≤ capLogConstant * δ := le_mul_of_one_le_left hδ.le (le_max_left _ _)
  · have htEq : t = cap := min_eq_right (lt_of_not_ge hUncapped).le
    have hScaled : L * t ^ 2 = 1 / 4 := by
      rw [htEq]
      dsimp [cap]
      rw [div_pow, mul_pow, Real.sq_sqrt hLpos.le]
      field_simp [hLpos.ne'] <;> ring
    have hLog : min (1 + Real.log (1 / (L * t ^ 2))) L ≤ capLogConstant := by
      rw [hScaled, show (1 : ℝ) / (1 / 4) = 4 by norm_num]
      exact (min_le_left _ _).trans (le_max_right _ _)
    have hRatio : δ ^ 2 / t ≤ δ := (div_le_iff₀ ht).2 (by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hδt hδ.le)
    calc
      _ ≤ δ ^ 2 / t * capLogConstant := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ ≤ δ * capLogConstant :=
        mul_le_mul_of_nonneg_right hRatio (zero_le_one.trans (le_max_left _ _))
      _ = _ := mul_comm _ _

/-- The fixed one-sided bounded-summand comparison. The logarithmic cap of
the pinned interpolation bounds the smoothing cost, while splitting the
endpoint into its same-sign faces uses only the one-sided covariance gap. -/
theorem oneSided_bounded_rectangleDistance
    {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Fin n → Ω → Vector p} {δ c : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ) (hp : 1 ≤ p)
    (hDiag : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A * A.transpose = covariance μ (sumVector ξ))
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hGap : ∀ j k, j ≠ k → covariance μ (sumVector ξ) j k ≤ 1 - c) :
    rectangleDistance μ (sumVector ξ) A ≤
      oneSidedAdditiveConstant c * (δ * gaussianMaximumMean A * dimensionLog p) := by
  letI : NeZero p := ⟨by omega⟩
  let L := dimensionLog p
  let g := gaussianMaximumMean A
  let M := dimensionCapBandwidthConstant
  let cap : ℝ := 1 / (2 * Real.sqrt L)
  let rate := δ * g * L
  have hδ := h.delta_pos hp hDiag
  have hL : 1 ≤ L := log_exp_mul_nat_ge_one hp
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hM : 1 ≤ M := dimensionCapBandwidthConstant_ge_one
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hGdiag (j : Fin p) : (A * A.transpose) j j = 1 := by rw [hA, hDiag]
  have hFloor : Real.sqrt (2 / Real.pi) ≤ g := sqrt_two_div_pi_le_gaussianMaximumMean hp A hGdiag
  have hFloorPos : 0 < Real.sqrt (2 / Real.pi) := by positivity
  have hg : 0 < g := hFloorPos.trans_le hFloor
  have hRate : 0 ≤ rate := mul_nonneg (mul_nonneg hδ.le hg.le) hLpos.le
  change _ ≤ oneSidedAdditiveConstant c * rate
  by_cases hSmall : δ * L ≤ g
  · by_cases hCap : M * δ ≤ cap
    · let t := min (M * δ * L) cap
      have hMd : 0 < M * δ := mul_pos hMpos hδ
      have hMt : M * δ ≤ t := le_min (le_mul_of_one_le_right hMd.le hL) hCap
      have ht : 0 < t := hMd.trans_le hMt
      have hδt : δ ≤ t := (le_mul_of_one_le_left hδ.le hM).trans hMt
      have htUpper : t ≤ M * δ * L := min_le_left _ _
      have hCapSq : L * cap ^ 2 = 1 / 4 := by
        dsimp [cap]
        rw [div_pow, mul_pow, Real.sq_sqrt hLpos.le]
        field_simp [hLpos.ne'] <;> ring
      have htSmall : L * t ^ 2 ≤ 1 / 4 := by
        rw [← hCapSq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (min_le_right _ _) 2) hLpos.le
      have hBand : relativeDerivativeBandwidth * δ ≤ t :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le).trans hMt
      have hBand16 : 16 * δ ≤ t :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le).trans hMt
      have hBand4 : 4 * δ ≤ t :=
        (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) hδ.le).trans hBand16
      have hLogCost := cappedBandwidth_log_term hM hδ hL hCap
      have hSmoothFactor : δ + δ ^ 2 / t * min (1 + Real.log (1 / (L * t ^ 2))) L ≤
          (1 + capLogConstant) * δ := by
        change δ ^ 2 / t * min (1 + Real.log (1 / (L * t ^ 2))) L ≤ capLogConstant * δ at hLogCost
        rw [add_mul, one_mul]
        exact add_le_add_left hLogCost δ
      have hκ := one_le_intrinsicBoundaryCoefficient μ ξ A hp
      have hκg := intrinsicBoundaryCoefficient_le_gaussian h hp hDiag A hA hSmall
      have hW : (∫ ω, ‖sumVector ξ ω‖ ∂μ) ≤ (2 * expectedMaximumConstant) * g := by
        have hh := bounded_sum_expected_maximum h hp hDiag A hA
        exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hSmall g)
          expectedMaximumConstant_pos.le).trans_eq (by ring))
      have hW0 : 0 ≤ ∫ ω, ‖sumVector ξ ω‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
      have hExp : Real.exp (4 * δ / t) ≤ Real.exp 4 := Real.exp_le_exp.mpr
        ((div_le_iff₀ ht).2 (mul_le_mul_of_nonneg_left hδt (by norm_num)))
      have hExpBand : (Real.exp (4 * δ / t) * t / c) ≤ Real.exp 4 * (M * δ * L) / c :=
        div_le_div_of_nonneg_right (mul_le_mul hExp htUpper ht.le (Real.exp_nonneg _)) hc.le
      have hEndpointRate : 4 * ((Real.exp (4 * δ / t) * t / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ) +
          4 * ((t / c) * g) ≤ fixedGapEndpointConstant c * rate := by
        have hW' := mul_le_mul hExpBand hW hW0
          (div_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hMd.le hLpos.le)) hc.le)
        have hG' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htUpper hc.le) hg.le
        have hh := add_le_add (mul_le_mul_of_nonneg_left hW' (by norm_num : (0 : ℝ) ≤ 4))
          (mul_le_mul_of_nonneg_left hG' (by norm_num : (0 : ℝ) ≤ 4))
        exact hh.trans_eq (by unfold fixedGapEndpointConstant rate M; ring)
      apply rectangleDistance_le μ (sumVector ξ) A
      intro R
      apply rectangleError_le_of_closedBox hp μ (sumVector ξ) h.measurable_sum A _ R
      intro lo hi
      let s := FaceSmoother.closedBox lo hi t ht
      have hSmooth := dimensionCap_smooth_comparison μ ξ h hp hDiag A hA s rfl hBand hBand16
        intrinsicBoundaryConstant_pos hκ htSmall
        (fun v hv₀ hv₁ => integral_smallerEnvelope_directSlepian_intrinsic μ ξ h hDiag A hA
          s rfl hBand4 hv₀ hv₁)
        (fun v hv => intrinsicRectangleConcentration_seededSplitBase h hp hDiag A hA 0
          (by positivity) hv.1.le hv.2.le)
      have hSmoothRate : |(∫ ω, s.F (sumVector ξ ω) ∂μ) - (∫ z, s.F z ∂gaussianLaw A)| ≤
          fixedGapSmoothConstant * rate := by
        have hCoeff0 := dimensionCapComparisonConstant_pos intrinsicBoundaryConstant_pos
        have hCoeff := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκg hLpos.le) hCoeff0.le
        have hGain : 0 ≤ min (1 + Real.log (1 / (L * t ^ 2))) L :=
          zero_le_one.trans (dimensionCap_time_gain_ge_one (mul_pos hLpos (sq_pos_of_pos ht))
            (htSmall.trans (by norm_num)) hL)
        have hFactor0 : 0 ≤ δ + δ ^ 2 / t * min (1 + Real.log (1 / (L * t ^ 2))) L :=
          add_nonneg hδ.le (mul_nonneg (div_nonneg (sq_nonneg δ) ht.le) hGain)
        have hBound := mul_le_mul hCoeff hSmoothFactor hFactor0
          (mul_nonneg hCoeff0.le (mul_nonneg (mul_nonneg intrinsicGaussianCoefficientConstant_pos.le hg.le) hLpos.le))
        exact hSmooth.trans (hBound.trans_eq (by unfold fixedGapSmoothConstant rate; ring))
      have hError := oneSided_closedBox_error_le_smoothed h A hA hc hc₁ hDiag hGap lo hi ht
      have hSum : rectangleError μ (sumVector ξ) A (Rect.closedBox lo hi) ≤
          (fixedGapSmoothConstant + fixedGapEndpointConstant c) * rate := by
        change _ ≤ |(∫ ω, s.F (sumVector ξ ω) ∂μ) - (∫ z, s.F z ∂gaussianLaw A)| +
          4 * ((Real.exp (4 * δ / t) * t / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ) + 4 * ((t / c) * g) at hError
        rw [add_mul]
        linarith only [hError, hSmoothRate, hEndpointRate]
      exact hSum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRate)
    · have hSqrt : Real.sqrt L ≤ L := (Real.sqrt_le_left hLpos.le).2
        (by nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr hL)])
      have hDen : 0 < 2 * Real.sqrt L := by positivity
      have hProduct := (div_le_iff₀ hDen).1 (lt_of_not_ge hCap).le
      have hProductL : 1 ≤ 2 * M * (δ * L) := by
        have hStep := mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ 2 * M * δ by positivity)
        change 1 ≤ M * δ * (2 * Real.sqrt L) at hProduct
        nlinarith only [hProduct, hStep]
      have hThreshold : 1 / (2 * M) ≤ δ * L := (div_le_iff₀ (by positivity)).2 (by
        linarith only [show 1 ≤ (δ * L) * (2 * M) from by simpa only [mul_comm] using hProductL])
      have hRateFloor : (1 / (2 * M)) * Real.sqrt (2 / Real.pi) ≤ rate :=
        (mul_le_mul hThreshold hFloor hFloorPos.le (mul_nonneg hδ.le hLpos.le)).trans_eq (by unfold rate; ring)
      have hC : 0 ≤ 2 * M / Real.sqrt (2 / Real.pi) := by positivity
      have hOne : 1 ≤ (2 * M / Real.sqrt (2 / Real.pi)) * rate := by
        calc
          1 = (2 * M / Real.sqrt (2 / Real.pi)) * ((1 / (2 * M)) * Real.sqrt (2 / Real.pi)) := by
            field_simp [hMpos.ne', hFloorPos.ne'] <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hRateFloor hC
      exact (rectangleDistance_le_one μ (sumVector ξ) A).trans
        (hOne.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hRate))
  · have hGsq : 2 / Real.pi ≤ g ^ 2 := by
      have hh := pow_le_pow_left₀ hFloorPos.le hFloor 2
      rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)] at hh
    have hRateFloor : 2 / Real.pi ≤ rate := hGsq.trans (by
      calc
        g ^ 2 = g * g := by ring
        _ ≤ (δ * L) * g := mul_le_mul_of_nonneg_right (lt_of_not_ge hSmall).le hg.le
        _ = rate := by unfold rate; ring)
    have hOne : 1 ≤ (Real.pi / 2) * rate := by
      calc
        1 = (Real.pi / 2) * (2 / Real.pi) := by field_simp [Real.pi_pos.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRateFloor (by positivity)
    exact (rectangleDistance_le_one μ (sumVector ξ) A).trans
      (hOne.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hRate))

/-- Discharge the additive one-sided input in the manuscript's observation
model. The constant depends only on the chosen lower bound on the gap. -/
theorem fixedGapAdditiveInput_proved {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    FixedGapAdditiveInput.{u} c (oneSidedAdditiveConstant c) := by
  intro Ω _ μ _ n d Y h B hBound hGap Q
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
  have hRect := rectangleError_le_rectangleDistance μ (ordinarySum Y) h.gaussianFactor Q.toRect
  have hResult := hRect.trans hDist
  rw [exitProbability_eq_one_sub μ _ h.measurable_ordinarySum Q,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id Q]
  simp only [Set.preimage_id, sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  exact hResult.trans_eq (by unfold Observations.gaussianWidth; ring)

end

end ModerateDeviations
