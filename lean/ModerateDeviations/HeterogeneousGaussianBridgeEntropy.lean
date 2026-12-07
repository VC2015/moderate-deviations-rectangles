import ModerateDeviations.HeterogeneousGaussianBridgeMean
import ModerateDeviations.HeterogeneousGaussianPositive

/-!
# The entropy budget of a finite Gaussian bridge

The relative entropy of a conditional step is the difference of Gaussian
survival potentials at successive times.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory InformationTheory RectangleCLT
open scoped BigOperators ENNReal

/-- The entropy of the conditional first step multiplied by the probability
of its terminal event under the original Gaussian law. -/
def gaussianBridge_weightedStepEntropy {d : ℕ} (x : Vector d) (Δ R : ℝ)
    (K : Set (Vector d)) : ℝ :=
  (isotropicGaussianTransition x (Δ + R) K).toReal *
    (klDiv (gaussianBridgeFirstPoint x Δ R K) (isotropicGaussianTransition x Δ)).toReal

private def gaussianBridge_survivalLogWeight {d : ℕ} (R : ℝ) (K : Set (Vector d))
    (y : Vector d) : ℝ :=
  (isotropicGaussianTransition y R K).toReal * Real.log (isotropicGaussianTransition y R K).toReal

private theorem integrable_gaussianBridge_survivalLogWeight {d : ℕ} (R : ℝ) {K : Set (Vector d)}
    (hK : MeasurableSet K) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → Vector d} (hX : Measurable X) : Integrable (fun z => gaussianBridge_survivalLogWeight R K (X z)) μ := by
  have hm := (measurable_gaussianBridge_survival R hK).ennreal_toReal.comp hX
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine (integrable_const C).mono' (hm.mul hm.log).aestronglyMeasurable (ae_of_all _ fun z => hC _ ?_)
  exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ :=
    isotropicGaussianTransition (X z) R) (s := K))⟩

private theorem gaussianBridge_weightedStepEntropy_eq {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hMass : isotropicGaussianTransition x (Δ + R) K ≠ 0) :
    gaussianBridge_weightedStepEntropy x Δ R K =
      (∫ y, gaussianBridge_survivalLogWeight R K y ∂isotropicGaussianTransition x Δ) -
        gaussianBridge_survivalLogWeight (Δ + R) K x := by
  let m := isotropicGaussianTransition x (Δ + R) K
  let ν := isotropicGaussianTransition x Δ
  let μ := gaussianBridgeFirstPoint x Δ R K
  let f (y : Vector d) := m⁻¹ * isotropicGaussianTransition y R K
  have hLaw : μ = ν.withDensity f := gaussianBridge_firstPoint_eq_withDensity x hΔ hR hS hK
  have hf : Measurable f := measurable_const.mul (measurable_gaussianBridge_survival R hK)
  have hfinite : ∀ᵐ y ∂ν, f y < ⊤ := ae_of_all _ fun y =>
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hMass)) (measure_lt_top _ _)
  have hKL := (gaussianBridge_step_klDiv_eq_log_survival_change x hΔ hR hS hK hMass).2
  change (klDiv μ ν).toReal = _ at hKL
  have hInt : (∫ y, Real.log ((isotropicGaussianTransition y R K).toReal) ∂μ) =
      m.toReal⁻¹ * ∫ y, gaussianBridge_survivalLogWeight R K y ∂ν := by
    rw [hLaw, integral_withDensity_eq_integral_toReal_smul hf hfinite, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [f, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul, gaussianBridge_survivalLogWeight]
    rw [mul_assoc]
  change m.toReal * (klDiv μ ν).toReal = _
  rw [hKL, hInt, mul_sub, ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hMass (measure_ne_top _ _)).ne',
    one_mul]
  rfl

private theorem gaussianBridge_terminal_map {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) :
    ((standardGaussian d).prod (standardGaussian d)).map (gaussianBridgeTerminal x Δ R) =
      isotropicGaussianTransition x (Δ + R) := by
  let γ := standardGaussian d
  let F (z : Vector d × Vector d) := (gaussianBridgeTerminal x Δ R z, gaussianBridgeInnovation Δ R z)
  let ξ := γ.map (fun z => (Real.sqrt Δ * (Real.sqrt R / Real.sqrt (Δ + R))) • z)
  have hF : Measurable F := by dsimp only [F, gaussianBridgeTerminal, gaussianBridgeInnovation]; fun_prop
  haveI : IsProbabilityMeasure ξ := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => (Real.sqrt Δ * (Real.sqrt R / Real.sqrt (Δ + R))) • z)).aemeasurable
  have hLaw : (γ.prod γ).map F = (isotropicGaussianTransition x (Δ + R)).prod ξ :=
    gaussianBridge_terminal_innovation_map x hΔ hR hS
  change (γ.prod γ).map (Prod.fst ∘ F) = _
  rw [← Measure.map_map measurable_fst hF, hLaw, Measure.map_fst_prod, measure_univ, one_smul]

/-- The mean of `p log p` at elapsed time `s`, where `p` is the Gaussian
probability of reaching `K` in the remaining time `t`. -/
def gaussianBridge_entropyPotential {d : ℕ} (s t : ℝ) (K : Set (Vector d)) : ℝ :=
  ∫ y, gaussianBridge_survivalLogWeight t K y ∂isotropicGaussianTransition (0 : Vector d) s

/-- The entropy supplied by one bridge step is a difference of potentials.
The weighted entropy can therefore be summed over a finite time grid. -/
theorem gaussianBridge_integrated_weightedStepEntropy {d : ℕ} {s Δ R : ℝ}
    (hs : 0 ≤ s) (hΔ : 0 < Δ) (hR : 0 ≤ R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hK₀ : standardGaussian d K ≠ 0) :
    let ρ := isotropicGaussianTransition (0 : Vector d) s
    Integrable (fun x => gaussianBridge_weightedStepEntropy x Δ R K) ρ ∧
      (∫ x, gaussianBridge_weightedStepEntropy x Δ R K ∂ρ) =
        gaussianBridge_entropyPotential (s + Δ) R K - gaussianBridge_entropyPotential s (Δ + R) K := by
  intro ρ
  let γ := standardGaussian d
  let A (z : Vector d) := (0 : Vector d) + Real.sqrt s • z
  let B (z : Vector d × Vector d) := z.1 + Real.sqrt Δ • z.2
  let g := gaussianBridge_survivalLogWeight R K
  have hA : Measurable A := by dsimp only [A]; fun_prop
  have hB : Measurable B := by dsimp only [B]; fun_prop
  have hg : Measurable g :=
    (measurable_gaussianBridge_survival R hK).ennreal_toReal.mul (measurable_gaussianBridge_survival R hK).ennreal_toReal.log
  have hInt : Integrable (fun z => g (B z)) (ρ.prod γ) :=
    integrable_gaussianBridge_survivalLogWeight R hK _ hB
  have hBefore : Integrable (gaussianBridge_survivalLogWeight (Δ + R) K) ρ :=
    integrable_gaussianBridge_survivalLogWeight (Δ + R) hK _ measurable_id
  have hStep (x : Vector d) : gaussianBridge_weightedStepEntropy x Δ R K =
      (∫ z, g (B (x, z)) ∂γ) - gaussianBridge_survivalLogWeight (Δ + R) K x := by
    have hS : 0 < Δ + R := add_pos_of_pos_of_nonneg hΔ hR
    have hP := shifted_scaled_standardGaussian_ne_zero x (Real.sqrt_pos.mpr hS) hK hK₀
    rw [gaussianBridge_weightedStepEntropy_eq x hΔ.le hR hS hK hP]
    rw [isotropicGaussianTransition, integral_map (by fun_prop : Measurable (fun z : Vector d =>
      x + Real.sqrt Δ • z)).aemeasurable hg.aestronglyMeasurable]
  have hMap : (ρ.prod γ).map B = isotropicGaussianTransition (0 : Vector d) (s + Δ) := by
    have hProd : ρ.prod γ = (γ.prod γ).map (Prod.map A id) := by
      simpa only [Measure.map_id, show γ.map A = ρ from rfl] using
        (Measure.map_prod_map γ γ hA measurable_id)
    rw [hProd, Measure.map_map hB (hA.prodMap measurable_id)]
    have hEq : B ∘ Prod.map A id = gaussianBridgeTerminal 0 s Δ := by
      funext z
      simp only [B, A, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, zero_add,
        gaussianBridgeTerminal]
    rw [hEq]
    exact gaussianBridge_terminal_map 0 hs hΔ.le (add_pos_of_nonneg_of_pos hs hΔ)
  have hIntStep : Integrable (fun x => ∫ z, g (B (x, z)) ∂γ) ρ := hInt.integral_prod_left
  simp_rw [hStep]
  refine ⟨hIntStep.sub hBefore, ?_⟩
  rw [integral_sub hIntStep hBefore, ← integral_prod _ hInt, ← integral_map hB.aemeasurable hg.aestronglyMeasurable, hMap]
  rfl

/-- Each conditional-mean coordinate is measurable in the starting point,
including points where the terminal event has zero probability. -/
theorem measurable_gaussianTerminalCondMean_coordinate {d : ℕ} (t : ℝ) {K : Set (Vector d)}
    (hK : MeasurableSet K) (j : Fin d) : Measurable (fun x => gaussianTerminalCondMean x t K j) := by
  let γ := standardGaussian d
  let F (z : Vector d × Vector d) := z.1 + Real.sqrt t • z.2
  let E := F ⁻¹' K
  let f (z : Vector d × Vector d) := E.indicator (fun z => (F z) j) z
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hf : Measurable f := ((measurable_pi_apply j).comp hF).indicator (hF hK)
  have hI : Measurable (fun x => ∫ z, f (x, z) ∂γ) := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (x : Vector d) : gaussianTerminalCondMean x t K j =
      (isotropicGaussianTransition x t K).toReal⁻¹ * ∫ z, f (x, z) ∂γ := by
    let g (z : Vector d) := x + Real.sqrt t • z
    have hg : Measurable g := by dsimp only [g]; fun_prop
    change (∫ z : Vector d, z j ∂((γ.map g)[|K])) = _
    rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hK,
      integral_map hg.aemeasurable ((measurable_pi_apply j).indicator hK).aestronglyMeasurable,
      ENNReal.toReal_inv, smul_eq_mul]
    congr 1
  simp_rw [hEq]
  exact (measurable_gaussianBridge_survival t hK).ennreal_toReal.inv.mul hI

/-- The squared norm of the bridge drift is measurable in its starting
point. -/
theorem measurable_gaussianBridgeDrift_normSq {d : ℕ} (t : ℝ) {K : Set (Vector d)}
    (hK : MeasurableSet K) : Measurable (fun x => ∑ j, (gaussianBridgeDrift x t K j) ^ 2) := by
  apply Finset.measurable_sum
  intro j _
  exact (measurable_const.mul ((measurable_gaussianTerminalCondMean_coordinate t hK j).sub
    (measurable_pi_apply j))).pow_const _

private theorem isotropicGaussianTransition_zero_one {d : ℕ} :
    isotropicGaussianTransition (0 : Vector d) 1 = standardGaussian d := by
  simp only [isotropicGaussianTransition, Real.sqrt_one, one_smul, zero_add,
    show (fun z : Vector d => z) = id from rfl, Measure.map_id]

/-- The expected squared drift over one grid interval spends at most that
interval's increase in the Gaussian survival entropy potential. -/
theorem gaussianBridge_step_driftEnergy_budget {d : ℕ} {s Δ : ℝ}
    (hs : 0 ≤ s) (hΔ : 0 < Δ) (hsΔ : s + Δ ≤ 1) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hK₀ : standardGaussian d K ≠ 0) :
    let μ := gaussianBridgeFirstPoint (0 : Vector d) s (1 - s) K
    let p := (standardGaussian d K).toReal
    let n (y : Vector d) := ∑ j, (gaussianBridgeDrift y (1 - s) K j) ^ 2
    Integrable n μ ∧
      p * (Δ / 2 * ∫ y, n y ∂μ) ≤
        gaussianBridge_entropyPotential (s + Δ) (1 - (s + Δ)) K - gaussianBridge_entropyPotential s (1 - s) K := by
  intro μ p n
  let ρ := isotropicGaussianTransition (0 : Vector d) s
  let R := 1 - (s + Δ)
  let m (y : Vector d) := isotropicGaussianTransition y (1 - s) K
  let f (y : Vector d) := (standardGaussian d K)⁻¹ * m y
  let E (y : Vector d) := Δ / 2 * n y
  let W (y : Vector d) := (m y).toReal * E y
  have hs₁ : 0 ≤ 1 - s := by linarith only [hsΔ, hΔ]
  have hR : 0 ≤ R := sub_nonneg.mpr hsΔ
  have hSum : Δ + R = 1 - s := by dsimp only [R]; ring
  have hOne : s + (1 - s) = 1 := by ring
  have hμ : μ = ρ.withDensity f := by
    have h := gaussianBridge_firstPoint_eq_withDensity (0 : Vector d) hs hs₁ (by rw [hOne]; norm_num) hK
    simpa only [hOne, isotropicGaussianTransition_zero_one] using h
  have hp : 0 < p := ENNReal.toReal_pos hK₀ (measure_ne_top _ _)
  have hf : Measurable f := measurable_const.mul (measurable_gaussianBridge_survival (1 - s) hK)
  have hfinite : ∀ᵐ y ∂ρ, f y < ⊤ := ae_of_all _ fun _ => ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hK₀)) (measure_lt_top _ _)
  have hn : Measurable n := measurable_gaussianBridgeDrift_normSq (1 - s) hK
  have hE : Measurable E := measurable_const.mul hn
  have hW : Measurable W := (measurable_gaussianBridge_survival (1 - s) hK).ennreal_toReal.mul hE
  have hW₀ (y : Vector d) : 0 ≤ W y := mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hStep := gaussianBridge_integrated_weightedStepEntropy hs hΔ hR hK hK₀
  have hKL (y : Vector d) : W y ≤ gaussianBridge_weightedStepEntropy y Δ R K := by
    have hS : 0 < Δ + R := add_pos_of_pos_of_nonneg hΔ hR
    have hP := shifted_scaled_standardGaussian_ne_zero y (Real.sqrt_pos.mpr hS) hK hK₀
    have hFinite := (gaussianBridge_step_klDiv_eq_log_survival_change y hΔ.le hR hS hK hP).1
    have hEnergy := (ENNReal.ofReal_le_iff_le_toReal hFinite).mp
      (gaussianBridge_step_drift_energy_le_klDiv y hΔ hR hK hP)
    rw [hSum] at hEnergy
    unfold gaussianBridge_weightedStepEntropy
    rw [show isotropicGaussianTransition y (Δ + R) K = m y by rw [hSum]]
    exact mul_le_mul_of_nonneg_left hEnergy ENNReal.toReal_nonneg
  have hWInt : Integrable W ρ := hStep.1.mono' hW.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hW₀ y)]; exact hKL y)
  have hScale (y : Vector d) : (f y).toReal • E y = p⁻¹ * W y := by
    simp only [W, f, p, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul, mul_assoc]
  have hEInt : Integrable E μ := by
    rw [hμ, integrable_withDensity_iff_integrable_smul' hf hfinite]
    exact (hWInt.const_mul p⁻¹).congr (ae_of_all _ fun y => (hScale y).symm)
  refine ⟨?_, ?_⟩
  · exact (hEInt.const_mul (Δ / 2)⁻¹).congr (ae_of_all _ fun y => by
      change (Δ / 2)⁻¹ * (Δ / 2 * n y) = n y
      rw [← mul_assoc, inv_mul_cancel₀ (div_pos hΔ (by norm_num)).ne', one_mul])
  have hEqInt : (∫ y, E y ∂μ) = p⁻¹ * ∫ y, W y ∂ρ := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hf hfinite, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hScale)
  change p * (Δ / 2 * ∫ y, n y ∂μ) ≤ _
  rw [← integral_const_mul, show (fun y => Δ / 2 * n y) = E from rfl, hEqInt,
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have hI := integral_mono hWInt hStep.1 hKL
  rw [hStep.2, hSum] at hI
  exact hI

private theorem gaussianBridge_entropyPotential_nonpos {d : ℕ} (s t : ℝ) (K : Set (Vector d)) :
    gaussianBridge_entropyPotential s t K ≤ 0 := by
  apply integral_nonpos
  intro y
  apply mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
  apply Real.log_nonpos ENNReal.toReal_nonneg
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := isotropicGaussianTransition y t) (s := K))

private theorem gaussianBridge_entropyPotential_zero_one {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) : gaussianBridge_entropyPotential 0 1 K =
      (standardGaussian d K).toReal * Real.log (standardGaussian d K).toReal := by
  let g := gaussianBridge_survivalLogWeight 1 K
  have hp := (measurable_gaussianBridge_survival 1 hK).ennreal_toReal
  have hg : Measurable g := hp.mul hp.log
  change (∫ y, g y ∂isotropicGaussianTransition (0 : Vector d) 0) = _
  rw [show isotropicGaussianTransition (0 : Vector d) 0 = (standardGaussian d).map
      (fun _ => (0 : Vector d)) by simp [isotropicGaussianTransition],
    integral_map measurable_const.aemeasurable hg.aestronglyMeasurable]
  simp [g, gaussianBridge_survivalLogWeight, isotropicGaussianTransition_zero_one]

/-- Summing the expected squared drift over a time grid costs at most the
logarithm of the inverse terminal probability. -/
theorem gaussianBridge_grid_driftEnergy_le_log_inv_event {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) (hK₀ : standardGaussian d K ≠ 0) (n : ℕ) (s : ℕ → ℝ)
    (hStart : s 0 = 0) (hGrid : ∀ i < n, 0 ≤ s i ∧ s i < s (i + 1) ∧ s (i + 1) ≤ 1) :
    (∑ i ∈ Finset.range n, ((s (i + 1) - s i) / 2) *
      ∫ y, (∑ j, (gaussianBridgeDrift y (1 - s i) K j) ^ 2)
        ∂gaussianBridgeFirstPoint (0 : Vector d) (s i) (1 - s i) K) ≤
      -Real.log ((standardGaussian d K).toReal) := by
  let p := (standardGaussian d K).toReal
  let F (i : ℕ) := gaussianBridge_entropyPotential (s i) (1 - s i) K
  let A (i : ℕ) := ((s (i + 1) - s i) / 2) *
    ∫ y, (∑ j, (gaussianBridgeDrift y (1 - s i) K j) ^ 2)
      ∂gaussianBridgeFirstPoint (0 : Vector d) (s i) (1 - s i) K
  have hp : 0 < p := ENNReal.toReal_pos hK₀ (measure_ne_top _ _)
  have hInit : F 0 = p * Real.log p := by
    simpa only [F, hStart, sub_zero] using gaussianBridge_entropyPotential_zero_one hK
  have hTerm : F n ≤ 0 := gaussianBridge_entropyPotential_nonpos _ _ _
  have hOne (i : ℕ) (hi : i ∈ Finset.range n) : p * A i ≤ F (i + 1) - F i := by
    obtain ⟨hs, hs', hs₁⟩ := hGrid i (Finset.mem_range.mp hi)
    have hSum : s i + (s (i + 1) - s i) = s (i + 1) := by ring
    have hStep := (gaussianBridge_step_driftEnergy_budget hs (sub_pos.mpr hs')
      (by rw [hSum]; exact hs₁) hK hK₀).2
    rw [hSum] at hStep
    exact hStep
  have hTotal := Finset.sum_le_sum hOne
  rw [← Finset.mul_sum, Finset.sum_range_sub F, hInit] at hTotal
  apply (mul_le_mul_left hp).mp
  change p * (∑ i ∈ Finset.range n, A i) ≤ p * -Real.log p
  linarith only [hTotal, hTerm]

end ModerateDeviations
