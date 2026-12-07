import ModerateDeviations.BoundedRelative
import RectangleCLTArxivV1.GaussianMaximumCap
import RectangleCLTArxivV1.SubexponentialIntrinsicMain
import RectangleCLTArxivV1.TransfersConditionalInput

/-! The ordinary-sum ψ₁ specialization of Theorem 2.5. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The leading term H^(3/2) ℓ^(3/2) / √n, with its positive scales written
using square roots. -/
def psiOneOrdinaryLeadingRate (n d : ℕ) (α : ℝ) : ℝ :=
  let H := rectangleLogScale n d α
  let ℓ := dimensionLog n
  (H * Real.sqrt H) * (ℓ * Real.sqrt ℓ) / Real.sqrt (n : ℝ)

def psiOneOrdinaryRate (n d : ℕ) (α : ℝ) : ℝ :=
  psiOneOrdinaryLeadingRate n d α + ((n : ℝ) ^ 2)⁻¹

def psiOneOrdinaryComparisonConstant (K : ℝ) : ℝ :=
  2 * max 1 K * subexponentialWidthConstant

theorem psiOneOrdinaryComparisonConstant_pos (K : ℝ) :
    0 < psiOneOrdinaryComparisonConstant K :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))
    (zero_lt_one.trans_le one_le_subexponentialWidthConstant)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

omit [IsProbabilityMeasure μ] in
/-- A uniform ψ₁ bound supplies the square-integrability required by the
common observation model. -/
theorem observations_of_psi1Norm (hn : 2 ≤ n) (hd : 0 < d)
    (hX : ∀ i, Measurable (X i)) (hIndependent : iIndepFun X μ)
    (hCentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hVariance : ∀ j, (1 / (n : ℝ)) * ∑ i, ∫ ω, X i ω j ^ 2 ∂μ = 1)
    {K : ℝ} (hNorm : ∀ i j, psi1Norm μ (fun ω => X i ω j) ≤ ENNReal.ofReal K) :
    Observations μ X := by
  have hPsi : Psi1IndependentHypotheses μ X (max 1 K) :=
    ⟨hX, hIndependent, hCentered,
      fun i j => (hNorm i j).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
      le_max_left _ _⟩
  exact ⟨hn, hd, hX, hIndependent, hCentered,
    hPsi.exponentialHypotheses.coordinate_memLp_two, hVariance⟩

private theorem psi1Norm_copy_eval {k : ℕ} (r : Fin k) {f : Ω → ℝ} (hf : Measurable f) :
    psi1Norm (copyMeasure k μ) (fun ω : Fin k → Ω => f (ω r)) = psi1Norm μ f := by
  have hScales : psi1Scales (copyMeasure k μ) (fun ω : Fin k → Ω => f (ω r)) =
      psi1Scales μ f := by
    ext t
    let F := fun ω => Real.exp (|f ω| / t)
    have hF : Measurable F := (hf.abs.div_const t).exp
    have hProjection : Measurable (fun ω : Fin k → Ω => ω r) := measurable_pi_apply r
    have hint := integrable_map_measure (μ := copyMeasure k μ)
      hF.aestronglyMeasurable hProjection.aemeasurable
    rw [map_copy_eval k μ r] at hint
    have hint' : Integrable (fun ω : Fin k → Ω => F (ω r)) (copyMeasure k μ) ↔
        Integrable F μ := hint.symm
    change (0 < t ∧ Integrable (fun ω : Fin k → Ω => F (ω r)) (copyMeasure k μ) ∧
      (∫ ω, F (ω r) ∂copyMeasure k μ) ≤ 2) ↔
      (0 < t ∧ Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ 2)
    rw [hint', integral_copy_eval k μ r hF]
  by_cases hNonempty : (psi1Scales μ f).Nonempty
  · have hCopy : (psi1Scales (copyMeasure k μ) (fun ω : Fin k → Ω => f (ω r))).Nonempty := by
      rwa [hScales]
    simp only [psi1Norm, if_pos hCopy, if_pos hNonempty, hScales]
  · have hCopy : ¬(psi1Scales (copyMeasure k μ) (fun ω : Fin k → Ω => f (ω r))).Nonempty := by
      rwa [hScales]
    simp only [psi1Norm, if_neg hCopy, if_neg hNonempty]

private theorem psi1Independent_copyArray (h : Observations μ X) {k : ℕ} (hk : 0 < k)
    {K : ℝ} (hNorm : ∀ i j, psi1Norm μ (fun ω => X i ω j) ≤ ENNReal.ofReal K) :
    Psi1IndependentHypotheses (copyMeasure k μ) (copyArray (k := k) X) (max 1 K) := by
  let hRep := observations_copyArray h hk
  refine ⟨hRep.measurable, hRep.independent, hRep.centered, ?_, le_max_left _ _⟩
  intro i a
  obtain ⟨⟨r, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective a
  simp only [copyArray_apply]
  have hf : Measurable (fun ω : Ω => X i ω j) :=
    (measurable_pi_apply j).comp (h.measurable i)
  rw [psi1Norm_copy_eval (μ := μ) r hf]
  exact (hNorm i j).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

private theorem subexponentialWidthRate_le_psiOneLeading
    {p : ℕ} {K H g : ℝ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hL : dimensionLog p ≤ H) (hg : 0 ≤ g)
    (hWidth : g ≤ 2 * Real.sqrt (dimensionLog p)) :
    subexponentialWidthRate n p K g ≤
      (2 * K) * ((H * Real.sqrt H) * (dimensionLog n * Real.sqrt (dimensionLog n)) /
        Real.sqrt (n : ℝ)) := by
  have hLn := log_exp_mul_nat_ge_one hn
  have hLp : 0 ≤ dimensionLog p := zero_le_one.trans (log_exp_mul_nat_ge_one hp)
  have hScale : 0 ≤ subexponentialScale n K := (subexponentialScale_pos hn hK).le
  have hCutoff : (1 / 4 : ℝ) ≤ K * dimensionLog n / 4 :=
    div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hK hLn) (by norm_num)
  have hDL := conditional_D_L_le hp hn hCutoff
  have heq : 4 * (K * dimensionLog n / 4) / Real.sqrt (n : ℝ) = subexponentialScale n K := by
    unfold subexponentialScale
    ring
  rw [heq] at hDL
  have hWidth' := hWidth.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (by norm_num))
  have hNum : g * dimensionLog p ≤ (2 * Real.sqrt H) * H :=
    mul_le_mul hWidth' hL hLp (by positivity)
  unfold subexponentialWidthRate
  calc
    _ = subexponentialScale n K * (g * dimensionLog p * Real.sqrt
        (D_L (subexponentialScale n K) (dimensionLog p))) := by ring
    _ ≤ subexponentialScale n K * ((2 * Real.sqrt H) * H * Real.sqrt (dimensionLog n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hNum (Real.sqrt_le_sqrt hDL) (Real.sqrt_nonneg _)
          ((mul_nonneg hg hLp).trans hNum)) hScale
    _ = _ := by unfold subexponentialScale; ring

/-- The ordinary ψ₁ relative bound at the manuscript rate. The only tail
assumption is the uniform marginal Orlicz bound on the original observations. -/
theorem psiOneOrdinary_relative (h : Observations μ X) {K α : ℝ}
    (hNorm : ∀ i j, psi1Norm μ (fun ω => X i ω j) ≤ ENNReal.ofReal K)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : psiOneOrdinaryComparisonConstant K * psiOneOrdinaryRate n d α ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (psiOneOrdinaryComparisonConstant K * psiOneOrdinaryRate n d α) := by
  let p := gaussianExitProbability h.gaussianTarget A
  let s := exitProbability μ (ordinarySum X) A
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hs₁ : s ≤ 1 := by
    simpa only [s, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := μ) (Set.subset_univ (ordinarySum X ⁻¹' A.carrier)ᶜ))
  let k := replicationCount p
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hkBound : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  let hRep := observations_copyArray (k := k) h hk
  let Q := copyRectangle (k := k) A
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hPsi := psi1Independent_copyArray h hk hNorm
  have hCLT := subexponentialCLT_psi1_intrinsic (copyMeasure k μ) hRep.dimension hn
    (copyArray (k := k) X) hPsi hRep.aggregateVariance hRep.gaussianFactor
    hRep.gaussianFactor_covariance
  have hLog := copied_dimensionLog_le hn h.dimension hk hα hkBound
  have hg := gaussianMaximumMean_nonneg hRep.gaussianFactor
  have hWidth : gaussianMaximumMean hRep.gaussianFactor ≤ 2 * Real.sqrt (dimensionLog (k * d)) := by
    simpa only [one_mul] using gaussianMaximumMean_le_of_diagonal_le hRep.dimension
      hRep.gaussianFactor zero_le_one
      (fun j => by rw [hRep.gaussianFactor_covariance, hRep.correlation_diagonal j])
  have hRate := subexponentialWidthRate_le_psiOneLeading hRep.dimension hn
    (le_max_left 1 K) hLog hg hWidth
  have hRect := rectangleError_le_rectangleDistance (copyMeasure k μ)
    (ordinarySum (copyArray (k := k) X)) hRep.gaussianFactor Q.toRect
  have hClose := hRect.trans (hCLT.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans hRate) (zero_le_one.trans one_le_subexponentialWidthConstant)))
  have hNoExit :
      |exitProbability (copyMeasure k μ) (ordinarySum (copyArray (k := k) X)) Q -
        gaussianExitProbability hRep.gaussianTarget Q| ≤
        psiOneOrdinaryComparisonConstant K * psiOneOrdinaryRate n d α := by
    rw [exitProbability_eq_one_sub _ _ hRep.measurable_ordinarySum Q,
      gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id Q]
    simp only [Set.preimage_id, sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    calc
      _ ≤ subexponentialWidthConstant * ((2 * max 1 K) * psiOneOrdinaryLeadingRate n d α) := hClose
      _ = psiOneOrdinaryComparisonConstant K * psiOneOrdinaryLeadingRate n d α := by
        unfold psiOneOrdinaryComparisonConstant
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (psiOneOrdinaryComparisonConstant_pos K).le
  rw [exitProbability_eq_one_sub _ _ hRep.measurable_ordinarySum,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id,
    Set.preimage_id] at hNoExit
  change |(1 - (copyMeasure k μ).real
      (ordinarySum (copyArray (k := k) X) ⁻¹' (copyRectangle (k := k) A).carrier)) -
    (1 - hRep.gaussianTarget.real (copyRectangle (k := k) A).carrier)| ≤ _ at hNoExit
  rw [ordinarySum_copyArray_survival (k := k) h, gaussianTarget_copyArray_survival (k := k) h hk,
    sub_sub_sub_cancel_left, abs_sub_comm] at hNoExit
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hNoExit

end

end ModerateDeviations
