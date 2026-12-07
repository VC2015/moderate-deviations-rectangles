import ModerateDeviations.OrliczAdditive
import ModerateDeviations.SignedContrastRelative
import ModerateDeviations.SubWeibullContrastBounds

/-! The manuscript's Orlicz norm assumption for signed multiplier contrasts. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

omit [IsProbabilityMeasure μ] in
private theorem measurable_observedSampleContrast (h : Observations μ X) (v : Fin d × Fin d)
    (i : Fin n) : Measurable (fun ω => sampleContrast v (X i ω)) := by
  have hm (j : Fin d) : Measurable (fun ω => X i ω j) := (measurable_pi_apply j).comp (h.measurable i)
  unfold sampleContrast
  split_ifs
  · exact hm _
  · exact (hm _).add (hm _)
  · exact (hm _).sub (hm _)

/-- Eq. (3.2)'s radius under the infimum definition of the Orlicz norm. -/
def subWeibullContrastNormRadius (K γ : ℝ) (n d : ℕ) (u : ℝ) : ℝ :=
  let L := signedContrastLogScale d u
  4 * subWeibullContrastConstant (K + 1) * (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ))

/-- The actual raw and centered multiplier covariances satisfy Eq. (3.2)
under the manuscript's Orlicz norm assumption on nondegenerate contrasts. -/
theorem Observations.multiplier_signedContrast_tail_subWeibull_of_orliczNorm (h : Observations μ X)
    {K γ u : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hNorm : ∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
      orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) :
    μ.real {ω | ¬ ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) (subWeibullContrastNormRadius K γ n d u)} ≤ 2 * Real.exp (-u) := by
  apply h.multiplier_signedContrast_tail_subWeibull (show 0 < K + 1 by positivity) hγ hu hL
  intro v hPositive i
  exact OrliczMomentBound.of_orliczNorm_le ((measurable_observedSampleContrast h v i).div_const _)
    hK (lt_add_of_pos_right K zero_lt_one) (zero_le_one.trans hγ) (hNorm v hPositive i)

omit [IsProbabilityMeasure μ] in
private theorem measurable_multiplier_signedContrast_good (h : Observations μ X) (δ : ℝ) :
    MeasurableSet {ω | ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) δ} := by
  simp only [signedContrastError_iff_sampleContrastVariance, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro centered
  apply MeasurableSet.iInter
  intro v
  have hn : n ≠ 0 := by have := h.sampleSize; omega
  have hm (i : Fin n) := measurable_observedSampleContrast h v i
  have hSecond : Measurable (fun ω => scalarSampleSecondMoment (fun i => sampleContrast v (X i ω))) := by
    unfold scalarSampleSecondMoment
    exact (Finset.measurable_sum _ (fun i _ => (hm i).pow_const 2)).div_const _
  have hMean : Measurable (fun ω => scalarSampleMean (fun i => sampleContrast v (X i ω))) := by
    unfold scalarSampleMean
    exact (Finset.measurable_sum _ (fun i _ => hm i)).div_const _
  simp_rw [multiplierLaw_sampleContrastVariance hn]
  have hCentered : Measurable (fun ω => if centered then
      scalarSampleMean (fun i => sampleContrast v (X i ω)) ^ 2 else 0) := by
    cases centered
    · exact measurable_const
    · exact hMean.pow_const 2
  exact measurableSet_le (((hSecond.sub hCentered).sub_const _).abs) measurable_const

/-- Subject to the additive signed-contrast Gaussian comparison, the actual
raw and centered conditional multiplier laws satisfy the relative rectangle
bound for all eligible tail levels on one measurable sample event. -/
theorem Observations.multiplier_relative_rectangles_subWeibull_of_orliczNorm (h : Observations μ X)
    {C K γ u : ℝ} (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hNorm : ∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
      orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) :
    let δ := subWeibullContrastNormRadius K γ n d u
    ∃ E : Set Ω, MeasurableSet E ∧ μ.real Eᶜ ≤ 2 * Real.exp (-u) ∧
      ∀ ω ∈ E, ∀ (centered : Bool) (α : ℝ), 0 < α → α ≤ 1 →
        C * gaussianTailSquaredWidth h.gaussianFactor α * δ ≤ 1 / 8 →
        ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
          |gaussianExitProbability (multiplierLaw centered false (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤
            16 * (C * gaussianTailSquaredWidth h.gaussianFactor α * δ) := by
  let δ := subWeibullContrastNormRadius K γ n d u
  let E : Set Ω := {ω | ∀ centered : Bool,
    SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
      (correlation μ X) δ}
  have hException : μ.real Eᶜ ≤ 2 * Real.exp (-u) :=
    h.multiplier_signedContrast_tail_subWeibull_of_orliczNorm hK hγ hu hL hNorm
  have hUnit (i : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) i i = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hLog : 0 ≤ signedContrastLogScale d u := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
    unfold signedContrastLogScale
    exact add_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hd))
      (zero_le_one.trans hu)
  have hδ : 0 ≤ δ := by
    unfold δ subWeibullContrastNormRadius subWeibullContrastConstant subWeibullSumConstant
    positivity
  refine ⟨E, measurable_multiplier_signedContrast_good h δ, hException, ?_⟩
  intro ω hGood centered α hα _hα₁ hSmall A hEligible
  have hContrast : SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
      (h.gaussianFactor * h.gaussianFactor.transpose) δ := by
    rw [h.gaussianFactor_covariance]
    exact hGood centered
  simpa only [Observations.gaussianTarget] using
    signedContrast_multiplier_relative_of_additive hC hInput h.dimension h.gaussianFactor hUnit
      centered false (fun i => X i ω) hδ hα hContrast hSmall A hEligible

end

end ModerateDeviations
