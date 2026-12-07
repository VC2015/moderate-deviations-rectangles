import ModerateDeviations.Model
import RectangleCLTArxivV1.BernsteinMixedTail

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {d n : ℕ} {X : Fin n → Ω → Vector d}

/-- Unit aggregate variance in positive dimension forces an envelope of at least one. -/
theorem boundedEnvelope_one_le (h : Observations μ X) {B : ℝ}
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) : 1 ≤ B := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hBounded := boundedIndependent_of_raw hn X B h.measurable h.independent h.centered hBound
  let j : Fin d := ⟨0, h.dimension⟩
  have hInt (i : Fin n) : (∫ ω, X i ω j ^ 2 ∂μ) ≤ B ^ 2 := by
    have hae : ∀ᵐ ω ∂μ, |X i ω j| ≤ B := by
      filter_upwards [hBound i] with ω hω
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (X i ω) j).trans hω
    have hmeas : Measurable (fun ω => X i ω j) :=
      (measurable_pi_apply j).comp (h.measurable i)
    have hsq := (integrable_and_sq_of_ae_bound _ hmeas B hBounded.delta_nonneg hae).2
    have hle : ∀ᵐ ω ∂μ, X i ω j ^ 2 ≤ B ^ 2 := by
      filter_upwards [hae] with ω hω
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (X i ω j)) hω 2
    simpa using (integral_mono_ae hsq (integrable_const (B ^ 2)) hle)
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from hn)
  have hsum : (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) ≤ (n : ℝ) * B ^ 2 := by
    calc
      (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) ≤ ∑ _i : Fin n, B ^ 2 :=
        Finset.sum_le_sum fun i _ => hInt i
      _ = (n : ℝ) * B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSquare : 1 ≤ B ^ 2 := by
    calc
      1 = (1 / (n : ℝ)) * (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) :=
        (h.aggregateVariance j).symm
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * B ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B ^ 2 := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hnReal.ne', one_mul]
  simpa only [Real.sqrt_one] using (Real.sqrt_le_left hBounded.delta_nonneg).2 hSquare

/-- Before replication, the unrestricted envelope bound has at most the
extra factor `sqrt (log (e * n))` used in Theorem 2.2. -/
theorem intrinsicObservationRate_le {B g : ℝ} (hB : 1 ≤ B) (hg : 0 ≤ g)
    (hd : 1 ≤ d) (hn : 1 ≤ n) :
    intrinsicObservationRate B g n (dimensionLog d) ≤
      (B * g * dimensionLog d / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n) := by
  have hL : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one hd
  have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnReal
  have hden : 1 ≤ B * Real.sqrt (dimensionLog d) := by
    have hs : 1 ≤ Real.sqrt (dimensionLog d) := Real.one_le_sqrt.mpr hL
    simpa only [one_mul] using mul_le_mul hB hs zero_le_one (zero_le_one.trans hB)
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    (Real.sqrt_le_left hnPos.le).2 (by nlinarith [mul_nonneg hnPos.le (sub_nonneg.mpr hnReal)])
  have hquot : Real.sqrt (n : ℝ) / (B * Real.sqrt (dimensionLog d)) ≤ (n : ℝ) := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hden)).2
    exact hsqrt.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hnPos.le)
  have hlog : 1 + logPlus (Real.sqrt (n : ℝ) / (B * Real.sqrt (dimensionLog d))) ≤
      dimensionLog n := by
    have hlogPos : 0 < Real.sqrt (n : ℝ) / (B * Real.sqrt (dimensionLog d)) :=
      div_pos (Real.sqrt_pos.mpr hnPos) (zero_lt_one.trans_le hden)
    unfold logPlus dimensionLog
    rw [Real.log_mul (Real.exp_ne_zero _) hnPos.ne', Real.log_exp]
    exact add_le_add_left (max_le (Real.log_nonneg hnReal) (Real.log_le_log hlogPos hquot)) _
  unfold intrinsicObservationRate
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog)
    (div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hB) hg) (zero_le_one.trans hL))
      (Real.sqrt_nonneg _))

/-- The additive unrestricted bounded-sum comparison in the pinned
rectangle class, which also includes every shifted rectangle. -/
theorem boundedOrdinary_rectangleDistance (h : Observations μ X) {B : ℝ}
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    rectangleDistance μ (ordinarySum X) h.gaussianFactor ≤
      intrinsicUniversalConstant *
        ((B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) *
          Real.sqrt (dimensionLog n)) := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hd : 1 ≤ d := h.dimension
  have hBounded := boundedIndependent_of_raw hn X B h.measurable h.independent h.centered hBound
  have hclt := normalizedObservationsIntrinsicCLT hBounded hd hn h.aggregateVariance
    h.gaussianFactor h.gaussianFactor_covariance
  have hRate := intrinsicObservationRate_le (boundedEnvelope_one_le h hBound)
    (gaussianMaximumMean_nonneg h.gaussianFactor) hd hn
  exact hclt.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans hRate) intrinsicUniversalConstant_pos.le)

/-- The same unrestricted comparison for the manuscript's exit probabilities. -/
theorem boundedOrdinary_additive (h : Observations μ X) {B : ℝ}
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d) :
    |exitProbability μ (ordinarySum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      intrinsicUniversalConstant *
        ((B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) *
          Real.sqrt (dimensionLog n)) := by
  have hrect := rectangleError_le_rectangleDistance μ (ordinarySum X) h.gaussianFactor A.toRect
  have hclt' := hrect.trans (boundedOrdinary_rectangleDistance h hBound)
  rw [exitProbability_eq_one_sub μ _ h.measurable_ordinarySum A,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id A]
  simp only [Set.preimage_id, sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  exact hclt'

end

end ModerateDeviations
