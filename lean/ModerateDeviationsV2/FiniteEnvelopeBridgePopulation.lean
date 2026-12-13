import ModerateDeviations.FiniteEnvelopeBridgePopulation
import ModerateDeviationsV2.FiniteEnvelopeBridgeSign

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ}
  {X : Fin n → Ω → Vector d}

/-- The population signed comparison on the actual whole-row clipped array. -/
theorem finiteEnvelopeBridge_population_signed_le [IsProbabilityMeasure μ]
    (h : Observations μ X) {m : ℕ} (hm : 0 < m) {τ q : ℝ} (hτ : 0 < τ) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : envelopeTailMoment μ X τ 2 ≤ 1 / 2)
    (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F * F.transpose = bridgeSecondMoment μ (fun i => envelopeClippedObservation τ ∘ X i))
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ (fun i => envelopeClippedObservation τ ∘ X i)
        A.carrier - (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
      boundedBridgeConditionalRate n d m τ := by
  let Y := fun i => envelopeClippedObservation τ ∘ X i
  let σ : Vector d := fun j => Real.sqrt (bridgeSecondMoment μ Y j j)
  have hLower (j : Fin d) : (1 / 2 : ℝ) ≤ bridgeSecondMoment μ Y j j := by
    have hSum := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j)
      (envelopeBridgeJointMoment_restored h τ).2
    simp only [Matrix.add_apply, envelopeBridgeJointMoment_block11, h.correlation_diagonal] at hSum
    have hBound := (envelopeBridgeJointMoment_residual_diagonal h hτ hq hMom j).2.trans hSmall
    have hY : bridgeSecondMoment μ Y j j +
        covarianceBlock22 (envelopeBridgeJointMoment μ τ X) j j = 1 := hSum
    linarith only [hY, hBound]
  exact populationSignPower_additive_of_variance_floor h.sampleSize h.dimension hm
    (fun i => (measurable_envelopeClippedObservation τ).comp (h.measurable i))
    (h.independent.comp (fun _ => envelopeClippedObservation τ)
      (fun _ => measurable_envelopeClippedObservation τ))
    hτ.le (fun i => ae_of_all _ fun ω => norm_envelopeClippedObservation_le hτ.le (X i ω))
    σ (fun j => Real.le_sqrt_of_sq_le (by linarith only [hLower j]))
    (fun j => Real.sq_sqrt (by linarith only [hLower j])) F hF A

/-- The actual clipped shared-data signed draws compare with the original
population Gaussian. The second term is the copied Gaussian shell, and the
third is the exceptional common-draw displacement probability. -/
theorem finiteEnvelopeBridge_population_signPower_le [IsProbabilityMeasure μ]
    (h : Observations μ X) {m : ℕ} (hm : 0 < m) {τ q t : ℝ}
    (hτ : 0 < τ) (hq : 2 ≤ q) (ht : 0 ≤ t)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : envelopeTailMoment μ X τ 2 ≤ 1 / 2) (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ (fun i => envelopeClippedObservation τ ∘ X i)
      A.carrier - (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      boundedBridgeConditionalRate n d m τ +
        (2 * (Real.sqrt (envelopeTailMoment μ X τ 2) * Real.sqrt (2 * t)) *
          (observations_copyArray (k := m) h hm).gaussianWidth +
        2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)) := by
  let a := envelopeTailMoment μ X τ 2
  let σ := Real.sqrt a
  let η := σ * Real.sqrt (2 * t)
  have ha : 0 ≤ a := envelopeTailMoment_nonneg μ X τ 2
  have hη : 0 ≤ η := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨F, L, D, hF, hL, hFull, hRows⟩ := finiteEnvelopeBridge_population_gaussianCoupling h τ
  obtain ⟨Qminus, hMinus⟩ := A.exists_carrier_eq_shiftedRect h.dimension (-η)
  obtain ⟨Qplus, hPlus⟩ := A.exists_carrier_eq_shiftedRect h.dimension η
  have hRowBound (j : Fin d) : (∑ k, (L j k - (L + D) j k) ^ 2) ≤ σ ^ 2 := by
    simp only [Matrix.add_apply, sub_add_cancel_left, neg_sq, σ, Real.sq_sqrt ha, hRows]
    exact (envelopeBridgeJointMoment_residual_diagonal h hτ hq hMom j).2
  have hCoupled := gaussianFactor_power_sandwich m L (L + D) A Qminus Qplus
    (Real.sqrt_nonneg a) ht hMinus hPlus hRowBound
  dsimp only at hCoupled
  rw [hL, hFull] at hCoupled
  have hShell := boundedBridge_population_shifted_power_sandwich h hm A Qminus Qplus hη hMinus hPlus
  dsimp only at hShell
  have hRestore : |(1 - gaussianExitProbability (gaussianLaw F) A) ^ m -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      2 * η * (observations_copyArray (k := m) h hm).gaussianWidth +
        2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) := by
    have hLower := hCoupled.1
    have hUpper := hCoupled.2
    change (1 - gaussianExitProbability h.gaussianTarget Qminus) ^ m -
      2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) ≤
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m at hLower
    change (1 - gaussianExitProbability (gaussianLaw F) A) ^ m ≤
      (1 - gaussianExitProbability h.gaussianTarget Qplus) ^ m +
      2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) at hUpper
    exact abs_le.mpr ⟨by linarith only [hLower, hShell.2], by linarith only [hUpper, hShell.1]⟩
  exact (abs_sub_le _ ((1 - gaussianExitProbability (gaussianLaw F) A) ^ m) _).trans
    (add_le_add (finiteEnvelopeBridge_population_signed_le h hm hτ hq hMom hSmall F hF A) hRestore)

end
end ModerateDeviations.V2
