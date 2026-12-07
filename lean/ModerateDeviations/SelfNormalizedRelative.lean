import ModerateDeviations.Radius
import ModerateDeviations.SelfNormalized

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

universe u

noncomputable section

def selfNormalizedComparisonConstant : ℝ := intrinsicUniversalConstant + 65

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

theorem boundedSelfNormalized_relative_from_additive
    (h : Observations μ X) {B α C factor : ℝ} (hC : 0 ≤ C) (hFactor : 1 ≤ factor)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let ρ := boundedRelativeRate n d B h.gaussianWidth α * factor
      ρ ≤ 1 / 32 ∧ (C + 65) * ρ ≤ 1 / 8)
    (hAdditive : ∀ (k : ℕ) (hk : 0 < k) (Q : ClosedRectangle (k * d)),
      let hRep := observations_copyArray (k := k) h hk
      |exitProbability (copyMeasure k μ) (ordinarySum (copyArray (k := k) X)) Q -
        gaussianExitProbability hRep.gaussianTarget Q| ≤
        C * ((B * hRep.gaussianWidth * dimensionLog (k * d) / Real.sqrt (n : ℝ)) * factor)) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      (16 * (C + 65)) * (boundedRelativeRate n d B h.gaussianWidth α * factor +
        ((n : ℝ) ^ 2)⁻¹) := by
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let H := rectangleLogScale n d α
  let g := tailAdjustedWidth h.gaussianWidth α
  let r := boundedRelativeRate n d B h.gaussianWidth α
  let ρ := r * factor
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hK : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hKReal : (0 : ℝ) < k := by exact_mod_cast hk
  let u := denominatorLogLevel n (k * d)
  obtain ⟨hH, hu, huH⟩ := replicated_log_confidence_bounds h.sampleSize h.dimension hk
    hα (hTail.trans hp₁) hK
  have hg : 1 / 2 ≤ g := h.one_half_le_tailAdjustedWidth α
  have hB : 1 ≤ B := boundedEnvelope_one_le h hEnvelope
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnReal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hr₀ : 0 ≤ r := by
    change 0 ≤ B * g * H / Real.sqrt (n : ℝ)
    positivity
  have hrρ : r ≤ ρ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hFactor hr₀
  have hr : r ≤ 1 / 32 := hrρ.trans hSmall.1
  obtain ⟨hRadius, hShiftPos, hShift⟩ := selfNormalized_radii_bound hnReal
    (zero_lt_one.trans_le hB) hu hH huH hg hr
  have hBad : 4 / (n : ℝ) ^ 2 ≤ r :=
    selfNormalized_bad_event_bound_le_rate hnReal hB hH hg hr
  have hCmp : 0 ≤ C + 65 := add_nonneg hC (by norm_num)
  have hClose :
      |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
        16 * ((C + 65) * ρ) := by
    apply boundedSelfNormalized_relative_of_copy_shiftedRect h
      (δ := C * ρ) hEnvelope A hp hSmall.2
    dsimp only
    intro hk'
    let hRep := observations_copyArray (k := k) h hk'
    have hWidth : hRep.gaussianWidth ≤ g := by
      refine (gaussianWidth_copyArray_le h hk').trans ?_
      exact add_le_add_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log hKReal hK) (by norm_num))) _
    have hWing := gaussianMaximumMean_nonneg hRep.gaussianFactor
    have hLog : dimensionLog (k * d) ≤ H :=
      copied_dimensionLog_le hn h.dimension hk hα hK
    have hDim : 0 ≤ dimensionLog (k * d) :=
      zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hk h.dimension))
    have hNum : B * hRep.gaussianWidth * dimensionLog (k * d) ≤ B * g * H :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWidth (zero_le_one.trans hB)) hLog hDim
        (mul_nonneg (zero_le_one.trans hB) (by linarith [hg]))
    have hOrdinary (Q : ClosedRectangle (k * d)) := (hAdditive k hk' Q).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hNum (Real.sqrt_nonneg (n : ℝ)))
          (zero_le_one.trans hFactor)) hC)
    have hShell : 2 * denominatorShift B n (k * d) * hRep.gaussianWidth ≤ 64 * r := by
      have hShift' : denominatorShift B n (k * d) ≤ 32 * B * H / Real.sqrt (n : ℝ) := hShift
      calc
        _ ≤ (2 * (32 * B * H / Real.sqrt (n : ℝ))) * g :=
          mul_le_mul (mul_le_mul_of_nonneg_left hShift' (by norm_num)) hWidth hWing
            (by positivity)
        _ = _ := by
          change _ = 64 * (B * g * H / Real.sqrt (n : ℝ))
          ring
    refine ⟨hRadius, shiftedRect_error_le_of_closedRectangle hRep hOrdinary
      (copyRectangle (k := k) A), ?_⟩
    change C * ρ +
        2 * denominatorShift B n (k * d) * hRep.gaussianWidth + 4 / (n : ℝ) ^ 2 ≤
      (C + 65) * ρ
    calc
      _ ≤ C * ρ + 64 * r + r :=
        add_le_add (add_le_add_left hShell _) hBad
      _ = C * ρ + 65 * r := by ring
      _ ≤ C * ρ + 65 * ρ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hrρ (by norm_num)) _
      _ = _ := by ring
  calc
    _ ≤ 16 * ((C + 65) * ρ) := hClose
    _ = (16 * (C + 65)) * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg _))) (by positivity)

/-- The unrestricted-covariance branch of Theorem 2.3. The two smallness
inequalities can be imposed together by a single universal threshold. -/
theorem boundedSelfNormalized_relative
    (h : Observations μ X) {B α : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let ρ := boundedRelativeRate n d B h.gaussianWidth α * Real.sqrt (dimensionLog n)
      ρ ≤ 1 / 32 ∧ selfNormalizedComparisonConstant * ρ ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      (16 * selfNormalizedComparisonConstant) *
        (boundedRelativeRate n d B h.gaussianWidth α * Real.sqrt (dimensionLog n) +
          ((n : ℝ) ^ 2)⁻¹) := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hFactor : 1 ≤ Real.sqrt (dimensionLog n) :=
    Real.one_le_sqrt.mpr (log_exp_mul_nat_ge_one hn)
  apply boundedSelfNormalized_relative_from_additive h intrinsicUniversalConstant_pos.le
    hFactor hEnvelope A hα hTail hSmall
  intro k hk Q
  exact boundedOrdinary_additive (observations_copyArray (k := k) h hk)
    (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope))
      hEnvelope) Q

/-- The fixed one-sided branch of Theorem 2.3, conditional on the same
fixed-gap additive comparison as Theorem 2.2. -/
theorem boundedSelfNormalized_relative_of_fixedGapAdditive
    (h : Observations μ X) {B α c₀ C : ℝ} (hc₀ : c₀ ≤ 1) (hC : 0 ≤ C)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c₀)
    (hInput : FixedGapAdditiveInput.{u} c₀ C)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let r := boundedRelativeRate n d B h.gaussianWidth α
      r ≤ 1 / 32 ∧ (C + 65) * r ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      (16 * (C + 65)) * (boundedRelativeRate n d B h.gaussianWidth α + ((n : ℝ) ^ 2)⁻¹) := by
  have hResult := boundedSelfNormalized_relative_from_additive h hC (factor := 1) le_rfl
    hEnvelope A hα hTail (by simpa only [mul_one] using hSmall)
  have hBound := hResult (fun k hk Q => by
    simpa only [mul_one] using hInput (observations_copyArray (k := k) h hk)
      (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope))
        hEnvelope) (correlation_copyArray_offDiagonal_le h hc₀ hGap) Q)
  simpa only [mul_one] using hBound

end

end ModerateDeviations
