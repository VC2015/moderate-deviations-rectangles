import ModerateDeviations.BoundedRelative
import RectangleCLTCompanion.SplitV4.ConditionalPolynomial
import SharpV9.Transfers

/-! The December comparison uses one constant for all original sample spaces.
We apply Corollary 1 on the law of the row array, which lives in Type 0. -/
namespace ModerateDeviations.V2
open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
noncomputable section

def cltConstant : ℝ := SharpV9.corollary_one.{0}.choose

theorem cltConstant_pos : 0 < cltConstant :=
  SharpV9.corollary_one.{0}.choose_spec.1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {d n : ℕ} {X : Fin n → Ω → Vector d}

theorem boundedOrdinary_rectangleDistance (h : Observations μ X) {B : ℝ}
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    rectangleDistance μ (ordinarySum X) h.gaussianFactor ≤
      cltConstant * (B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) := by
  let F := fun ω i => X i ω
  let Y := fun (i : Fin n) (x : Fin n → Vector d) => x i
  have hF : Measurable F := measurable_pi_lambda _ h.measurable
  let ν := μ.map F
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hF.aemeasurable
  have hY (i : Fin n) : Measurable (Y i) := measurable_pi_apply i
  have hmap : ν = Measure.pi (fun i => μ.map (X i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h.measurable i).aemeasurable)).mp h.independent
  have hind : iIndepFun Y ν := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).mpr
    have hEval (i : Fin n) : ν.map (Y i) = μ.map (X i) := Measure.map_map (hY i) hF
    simp_rw [hEval]
    change ν.map id = _
    rw [Measure.map_id, hmap]
  have hcen (i : Fin n) (j : Fin d) : (∫ x, Y i x j ∂ν) = 0 := by
    exact (integral_map (μ := μ) (f := fun x => Y i x j) hF.aemeasurable
      ((measurable_pi_apply j).comp (hY i)).aestronglyMeasurable).trans (h.centered i j)
  have hbd (i : Fin n) : ∀ᵐ x ∂ν, ‖Y i x‖ ≤ B :=
    (ae_map_iff hF.aemeasurable (measurableSet_le (hY i).norm measurable_const)).mpr (hBound i)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hb := boundedIndependent_of_raw hn Y B hY hind hcen hbd
  have ha (j : Fin d) : 1 / (n : ℝ) * (∑ i, ∫ x, Y i x j ^ 2 ∂ν) = 1 := by
    have he (i : Fin n) : (∫ x, Y i x j ^ 2 ∂ν) = ∫ ω, X i ω j ^ 2 ∂μ :=
      integral_map hF.aemeasurable (((measurable_pi_apply j).comp (hY i)).pow_const 2).aestronglyMeasurable
    simp_rw [he]
    exact h.aggregateVariance j
  have hW : Measurable (normalizedObservationSum Y) := by
    unfold normalizedObservationSum sumVector
    exact measurable_const.smul (Finset.measurable_sum _ (fun i _ => hY i))
  have hcov : covariance ν (normalizedObservationSum Y) = correlation μ X :=
    covariance_map_of_measurable μ F hF _ hW
  have hc := SharpV9.corollary_one.{0}.choose_spec.2 hb h.dimension hn ha
    h.gaussianFactor (h.gaussianFactor_covariance.trans hcov.symm)
  rw [hmap, normalized_product_rectangleDistance_eq μ X h.measurable h.independent] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) cltConstant_pos.le)

theorem boundedOrdinary_additive (h : Observations μ X) {B : ℝ}
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d) :
    |exitProbability μ (ordinarySum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      cltConstant * (B * h.gaussianWidth * dimensionLog d / Real.sqrt (n : ℝ)) := by
  have hrect := rectangleError_le_rectangleDistance μ (ordinarySum X) h.gaussianFactor A.toRect
  have hc := hrect.trans (boundedOrdinary_rectangleDistance h hBound)
  rw [exitProbability_eq_one_sub μ _ h.measurable_ordinarySum A,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id A]
  simp only [Set.preimage_id, sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  exact hc

end
end ModerateDeviations.V2
