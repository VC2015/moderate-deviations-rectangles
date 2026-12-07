import ModerateDeviations.OneSidedAdditive
import ModerateDeviations.RangeRates
import ModerateDeviations.TransitionRestorationScale

/-! The ordinary-sum comparison inside the clipped conditional argument. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- At a nearby signed rectangle, the ordinary-sum relative error only
costs the row envelope times `(1 + x)^3`. The copied log dimension contains
no sample-size factor. -/
theorem transition_boundedOrdinary_relative
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {a c B x : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hx : 1 ≤ x) (hDim : a * dimensionLog d ≤ x ^ 2)
    (hGap : ∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hI : I.Nonempty)
    (hb : ∀ f ∈ I, b f ≤ 2 * x) :
    let L := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
    let S := 1 / a + L
    let C := oneSidedAdditiveConstant c * (4 * S * Real.sqrt S)
    C * (B / Real.sqrt (n : ℝ)) * (1 + x) ^ 3 ≤ 1 / 8 →
    |exitProbability μ (ordinarySum X) (transitionRectangle I b) /
      gaussianExitProbability h.gaussianTarget (transitionRectangle I b) - 1| ≤
      16 * (C * (B / Real.sqrt (n : ℝ)) * (1 + x) ^ 3) := by
  intro L S C hSmall
  let Q := transitionRectangle I b
  let p := gaussianExitProbability h.gaussianTarget Q
  let H := rectangleLogScale 1 d p
  let z := 1 + x
  have hF (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hFloor : Real.exp (-(L * x ^ 2)) ≤ p :=
    transitionRectangle_gaussianExit_exp_floor h.gaussianFactor hF hI hx hb
  have hp := (Real.exp_pos _).trans_le hFloor
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr h.dimension
  have hLogEq : H = dimensionLog d + Real.log (1 / p) := by
    dsimp [H, rectangleLogScale, dimensionLog]
    rw [Nat.cast_one, mul_one, div_eq_mul_one_div,
      Real.log_mul (by positivity : Real.exp 1 * (d : ℝ) ≠ 0) (one_div_pos.mpr hp).ne']
  have hLog : Real.log (1 / p) ≤ L * x ^ 2 := by
    have hP := Real.log_le_log (Real.exp_pos _) hFloor
    rw [Real.log_exp] at hP
    rw [one_div, Real.log_inv]
    linarith only [hP]
  have hx₀ := zero_le_one.trans hx
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hS : 0 < S := by dsimp [S, L]; positivity
  have hScale : H ≤ S * z ^ 2 := by
    have hDim' : dimensionLog d ≤ x ^ 2 / a := (le_div_iff₀ ha).mpr (by linarith only [hDim])
    have hPow : x ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hx₀ (by dsimp [z]; linarith) 2
    calc
      _ ≤ x ^ 2 / a + L * x ^ 2 := by rw [hLogEq]; exact add_le_add hDim' hLog
      _ = S * x ^ 2 := by dsimp only [S]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow hS.le
  have hWidth := tailAdjustedWidth_le_width_cap (n := 1) le_rfl h.dimension hp hp₁ h.gaussianWidth_le_dimension_cap
  have hH : 0 ≤ H := by
    have hInv : (1 : ℝ) ≤ 1 / p := (le_div_iff₀ hp).mpr (by simpa only [one_mul] using hp₁)
    have hD : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension)
    rw [hLogEq]
    exact add_nonneg hD (Real.log_nonneg hInv)
  have hWidth' : tailAdjustedWidth h.gaussianWidth p ≤ 4 * (Real.sqrt S * z) := by
    refine hWidth.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hScale) (by norm_num) |>.trans_eq ?_)
    rw [Real.sqrt_mul hS.le, Real.sqrt_sq hz₀]
  have hB := (show 0 ≤ (1 : ℝ) by norm_num).trans (boundedEnvelope_one_le h hEnvelope)
  have hConst := (oneSidedAdditiveConstant_pos c).le
  have hRate : oneSidedAdditiveConstant c *
      (B * tailAdjustedWidth h.gaussianWidth p * H / Real.sqrt (n : ℝ) * 1) ≤
      C * (B / Real.sqrt (n : ℝ)) * z ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hWidth' hB) hScale hH
        (by positivity)) (Real.sqrt_nonneg _)) zero_le_one) hConst).trans_eq ?_
    dsimp only [C]
    ring
  have hRel := boundedOrdinary_relative_from_additive_at_logScale h (nLog := 1) le_rfl hConst
    (factor := 1) zero_le_one hEnvelope Q hp le_rfl (hRate.trans hSmall)
  have hAdd (k : ℕ) (hk : 0 < k) := fixedGapAdditiveInput_proved hc hc₁
    (observations_copyArray (k := k) h hk)
    (ae_norm_copyArray_le (k := k) hB hEnvelope) (correlation_copyArray_offDiagonal_le h hc₁ hGap)
    (copyRectangle (k := k) Q)
  exact (hRel (fun k hk => by simpa only [mul_one] using hAdd k hk)).trans
    (mul_le_mul_of_nonneg_left hRate (by norm_num))

end

end ModerateDeviations
