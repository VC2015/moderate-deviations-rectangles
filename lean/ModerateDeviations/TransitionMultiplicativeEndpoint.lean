import ModerateDeviations.TransitionMultiplicativeLimit
import ModerateDeviations.TransitionMultiplicativeGaussianSum
import ModerateDeviations.TransitionMultiplicativeRows

/-! The bounded-shift branch of multiplicative replacement in Appendix D.2. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- An independent centered bounded array can be replaced by a centered
Gaussian with the actual covariance of its sum at relative cubic cost. -/
theorem transitionMultiplicativeReplacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {D : Fin n → Ω → Vector d} {F : Vector d → ℝ} {A₁ A₃ t C₀ : ℝ}
    (hRows : BoundedIndependentHypotheses μ D t)
    (hF : ContDiff ℝ 3 F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃ * F w)
    (hC₀ : A₁ * t ≤ C₀) (v : Vector d)
    (C : Matrix (Fin d) (Fin d) ℝ) (hC : C * C.transpose = covariance μ (sumVector D)) :
    |Real.log ((∫ ω, F (v + sumVector D ω) ∂μ) / (∫ x, F (v + x) ∂gaussianLaw C))| ≤
      (5 * Real.exp (4 * C₀) / (6 * (1 - (Real.sqrt 2)⁻¹))) * A₃ *
        ∑ i, ∫ ω, ‖D i ω‖ ^ 3 ∂μ := by
  have hA₁ : 0 ≤ A₁ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h₁ 0)) (hPos 0)
  have hA₃ : 0 ≤ A₃ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h₃ 0)) (hPos 0)
  let P := fun i => μ.map (D i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hRows.measurable i).aemeasurable
  obtain ⟨G, R, hRow, hCov, hGram⟩ := transition_boundedRows_gaussianFactors hRows
  have hGGram : C * C.transpose = ∑ i, G i * (G i).transpose := hC.trans (hCov.symm.trans hGram)
  have hOrig : transitionProductValue F P v = ∫ ω, F (v + sumVector D ω) ∂μ :=
    transitionProductValue_of_independent F hF.continuous D hRows.measurable hRows.independent v
  have hGauss : transitionProductValue F (fun i => gaussianLaw (G i)) v =
      ∫ x, F (v + x) ∂gaussianLaw C := by
    rw [← transition_gaussianLaw_pi_sum_of_gram G C hGGram]
    have hSum : Measurable (fun z : Fin n → Vector d => ∑ i, z i) :=
      Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    exact (integral_map hSum.aemeasurable
      (show AEStronglyMeasurable (fun x : Vector d => F (v + x)) _ from
        (hF.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)).symm
  have hCub (i : Fin n) : Integrable (fun x : Vector d => ‖x‖ ^ 3) (P i) :=
    transitionRowLaw_integrable_cubic (hRows.measurable i) (hRows.bounded i)
  have hBound (i : Fin n) : ∀ᵐ x ∂P i, ‖x‖ ≤ t :=
    transitionRowLaw_ae_norm_le (hRows.measurable i) (hRows.bounded i)
  have hMean (i : Fin n) (j : Fin d) : (∫ x, x j ∂P i) = 0 :=
    (transitionRowLaw_integral_coordinate (hRows.measurable i) j).trans (hRows.centered i j)
  have hSecond (i : Fin n) (j k : Fin d) : (∫ x, x j * x k ∂P i) = (G i * (G i).transpose) j k :=
    (transitionRowLaw_integral_coordinate_product (hRows.measurable i) j k).trans (hRow i j k).symm
  have hBudget (i : Fin n) : (∫ x, ‖x‖ ^ 3 ∂P i) = ∫ ω, ‖D i ω‖ ^ 3 ∂μ :=
    integral_map (hRows.measurable i).aemeasurable (continuous_norm.pow 3).aestronglyMeasurable
  have hh := transitionMultiplicativeReplacement_product hF hPos hUnit h₁ h₃ hA₁ hA₃
    hRows.delta_nonneg hC₀ P G hCub (fun i => transition_gaussianLaw_integrable_cubic (G i))
    hBound hMean hSecond v
  simpa only [hOrig, hGauss, hBudget] using hh

/-- Coordinate derivative bounds as in the printed multiplicative
replacement lemma imply the bounded-shift comparison. -/
theorem transitionMultiplicativeReplacement_of_coordinate_derivatives
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {D : Fin n → Ω → Vector d} {F : Vector d → ℝ} {A₁ A₃ t C₀ : ℝ}
    (hRows : BoundedIndependentHypotheses μ D t)
    (hF : ContDiff ℝ 3 F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, (∑ j : Fin d, |fderiv ℝ F w (Pi.single j 1)|) ≤ A₁ * F w)
    (h₃ : ∀ w, (∑ a : Fin 3 → Fin d,
      |iteratedFDeriv ℝ 3 F w (fun l => Pi.single (a l) 1)|) ≤ A₃ * F w)
    (hC₀ : A₁ * t ≤ C₀) (v : Vector d)
    (C : Matrix (Fin d) (Fin d) ℝ) (hC : C * C.transpose = covariance μ (sumVector D)) :
    |Real.log ((∫ ω, F (v + sumVector D ω) ∂μ) / (∫ x, F (v + x) ∂gaussianLaw C))| ≤
      (5 * Real.exp (4 * C₀) / (6 * (1 - (Real.sqrt 2)⁻¹))) * A₃ *
        ∑ i, ∫ ω, ‖D i ω‖ ^ 3 ∂μ :=
  transitionMultiplicativeReplacement hRows hF hPos hUnit
    (fun w => transition_fderiv_norm_le_of_coordinate_sum w (h₁ w))
    (fun w => transition_iteratedFDeriv_norm_le_of_coordinate_sum w (h₃ w)) hC₀ v C hC

end

end ModerateDeviations
