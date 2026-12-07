import ModerateDeviations.HeterogeneousGaussianBridgeEntropy

/-! Integration of the drift using the Gaussian reverse bridge. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal

noncomputable section

/-- The squared drift energy can be pushed forward through the reverse
one-time bridge law as a measurable nonnegative function. -/
theorem measurable_gaussianBridgeDrift_energy {d : ℕ} (t : ℝ)
    {K : Set (Vector d)} (hK : MeasurableSet K) :
    Measurable (fun y => ENNReal.ofReal (t * ∑ i, gaussianBridgeDrift y t K i ^ 2)) :=
  Measurable.ennreal_ofReal
    (measurable_const.mul (measurable_gaussianBridgeDrift_normSq t hK))

/-- Integrating a measurable nonnegative test under the actual conditioned
first point is equivalent to drawing the endpoint first, then using the
Gaussian reverse bridge. -/
theorem gaussianBridge_firstPoint_lintegral_reverse {d : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) {K : Set (Vector d)} (hK : MeasurableSet K)
    (F : Vector d → ℝ≥0∞) (hF : Measurable F) :
    let γ := standardGaussian d
    (∫⁻ y, F y ∂gaussianBridgeFirstPoint (0 : Vector d) (1 - t) t K) =
      ∫⁻ x, (∫⁻ g, F ((1 - t) • x + Real.sqrt (t * (1 - t)) • g) ∂γ) ∂(γ[|K]) := by
  let γ := standardGaussian d
  let P := (γ.prod γ)[|gaussianBridgeTerminal (0 : Vector d) (1 - t) t ⁻¹' K]
  let J (z : Vector d × Vector d) :=
    (gaussianBridgeTerminal (0 : Vector d) (1 - t) t z, Real.sqrt (1 - t) • z.1)
  let B (z : Vector d × Vector d) := (z.1, (1 - t) • z.1 + Real.sqrt (t * (1 - t)) • z.2)
  have hJ : Measurable J := by dsimp only [J, gaussianBridgeTerminal]; fun_prop
  have hB : Measurable B := by dsimp only [B]; fun_prop
  have h := congrArg (fun μ : Measure (Vector d × Vector d) => μ.map Prod.snd)
    (gaussianBridge_cond_terminal_firstPoint_map ht ht₁ hK)
  change (P.map J).map Prod.snd = (((γ[|K]).prod γ).map B).map Prod.snd at h
  rw [Measure.map_map measurable_snd hJ, Measure.map_map measurable_snd hB] at h
  have hEq : gaussianBridgeFirstPoint (0 : Vector d) (1 - t) t K =
      ((γ[|K]).prod γ).map (Prod.snd ∘ B) := by
    unfold gaussianBridgeFirstPoint
    simpa only [J, P, Function.comp_apply, zero_add] using h
  have hTest : Measurable (F ∘ Prod.snd ∘ B) := hF.comp ((measurable_snd).comp hB)
  rw [hEq, lintegral_map hF (measurable_snd.comp hB)]
  exact lintegral_prod (F ∘ Prod.snd ∘ B) hTest.aemeasurable

end

end ModerateDeviations
