import RectangleCLTCompanion.SplitV4.Printed.GaussianOrthogonalIndependence
import RectangleCLTCompanion.SharpGaussianRotation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ConditionalProbability
import ModerateDeviations.HeterogeneousGaussianMeanEnergy

/-!
# One-step conditional means for the Gaussian bridge

Two independent increments can be written as a terminal increment and an
independent residual. Terminal weighting then leaves the mean of the
residual equal to zero.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory InformationTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4.Printed
open scoped BigOperators ENNReal

private def gaussianBridgeScalarMix (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (a * z.1 + b * z.2, b * z.1 - a * z.2)

private theorem gaussianBridgeScalarMix_preserving {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (gaussianBridgeScalarMix a b) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ := gaussianReal 0 1
  let u : Vector 2 := ![a, b]
  let v : Vector 2 := ![b, -a]
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he : MeasurePreserving e (standardGaussian 2) (γ.prod γ) :=
    measurePreserving_piFinTwo (fun _ => γ)
  have hU : vectorNormSq u = 1 := by simpa [u, vectorNormSq, Fin.sum_univ_two] using h
  have hV : vectorNormSq v = 1 := by simpa [v, vectorNormSq, Fin.sum_univ_two, add_comm] using h
  have hOrth : faceDot v u = 0 := by
    simp only [faceDot, u, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hMeas : Measurable (gaussianBridgeScalarMix a b) := by unfold gaussianBridgeScalarMix; fun_prop
  refine ⟨hMeas, ?_⟩
  rw [← he.map_eq, Measure.map_map hMeas he.measurable]
  have hEq : gaussianBridgeScalarMix a b ∘ e = fun g => (faceDot u g, faceDot v g) := by
    funext g
    apply Prod.ext
    · change a * g 0 + b * g 1 = faceDot u g
      simp [faceDot, u, Fin.sum_univ_two]
    · change b * g 0 - a * g 1 = faceDot v g
      simp [faceDot, v, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hEq, standardGaussian_map_orthogonal_pair u v hU hOrth, standardGaussian_map_unit_faceDot v hV]
  exact he.map_eq.symm

/-- The orthogonal change of variables rotates two independent standard
Gaussian vectors coordinatewise. -/
def gaussianBridgeMix {d : ℕ} (a b : ℝ) (z : Vector d × Vector d) : Vector d × Vector d :=
  (a • z.1 + b • z.2, b • z.1 - a • z.2)

theorem gaussianBridgeMix_preserving {d : ℕ} {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (gaussianBridgeMix (d := d) a b) ((standardGaussian d).prod (standardGaussian d))
      ((standardGaussian d).prod (standardGaussian d)) := by
  let γ := gaussianReal 0 1
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _ => γ) (fun _ => γ)
  have hp := measurePreserving_pi (fun _ : Fin d => γ.prod γ) (fun _ => γ.prod γ)
    (fun _ => gaussianBridgeScalarMix_preserving h)
  convert he.comp (hp.comp (he.symm e)) using 1

/-- Two independent Gaussian increments for a step of length `Δ` and a
remaining interval of length `R` give this terminal point. -/
def gaussianBridgeTerminal {d : ℕ} (x : Vector d) (Δ R : ℝ)
    (z : Vector d × Vector d) : Vector d :=
  x + (Real.sqrt Δ • z.1 + Real.sqrt R • z.2)

/-- The first increment after subtracting its linear regression on the
terminal increment. -/
def gaussianBridgeInnovation {d : ℕ} (Δ R : ℝ) (z : Vector d × Vector d) : Vector d :=
  Real.sqrt Δ • z.1 - (Δ / (Δ + R)) • (Real.sqrt Δ • z.1 + Real.sqrt R • z.2)

private theorem measurable_gaussianBridgeTerminal {d : ℕ} (x : Vector d) (Δ R : ℝ) :
    Measurable (gaussianBridgeTerminal x Δ R) := by unfold gaussianBridgeTerminal; fun_prop

private theorem measurable_gaussianBridgeInnovation {d : ℕ} (Δ R : ℝ) :
    Measurable (gaussianBridgeInnovation (d := d) Δ R) := by unfold gaussianBridgeInnovation; fun_prop

private theorem gaussianBridgeMix_decomposition {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) :
    let s := Real.sqrt (Δ + R)
    let A := Real.sqrt Δ / s
    let B := Real.sqrt R / s
    (fun z : Vector d × Vector d => (gaussianBridgeTerminal x Δ R z,
      gaussianBridgeInnovation Δ R z)) ∘ gaussianBridgeMix A B =
      Prod.map (fun z => x + s • z) (fun z => (Real.sqrt Δ * B) • z) := by
  intro s A B
  have hs : 0 < s := Real.sqrt_pos.mpr hS
  have hs₂ : s ^ 2 = Δ + R := Real.sq_sqrt hS.le
  have hD₂ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  have hR₂ : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  have hFirst : Real.sqrt Δ * A + Real.sqrt R * B = s := by
    apply (mul_left_cancel₀ hs.ne')
    dsimp only [A, B]
    field_simp
    nlinarith only [hs₂, hD₂, hR₂]
  have hCross : Real.sqrt Δ * B - Real.sqrt R * A = 0 := by dsimp only [A, B]; ring
  have hProj : Real.sqrt Δ * A = (Δ / (Δ + R)) * s := by
    dsimp only [A]
    field_simp [hs.ne', hS.ne']
    nlinarith only [hs₂, hD₂]
  have hEnd (z : Vector d × Vector d) : gaussianBridgeTerminal x Δ R (gaussianBridgeMix A B z) =
      x + s • z.1 := by
    ext j
    simp only [gaussianBridgeTerminal, gaussianBridgeMix, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = x j + ((Real.sqrt Δ * A + Real.sqrt R * B) * z.1 j +
        (Real.sqrt Δ * B - Real.sqrt R * A) * z.2 j) := by ring
      _ = _ := by rw [hFirst, hCross, zero_mul, add_zero]
  funext z
  apply Prod.ext
  · exact hEnd z
  · have hDis := hEnd z
    unfold gaussianBridgeTerminal at hDis
    have hInner := add_left_cancel hDis
    change gaussianBridgeInnovation Δ R (gaussianBridgeMix A B z) = (Real.sqrt Δ * B) • z.2
    unfold gaussianBridgeInnovation
    rw [hInner]
    ext j
    simp only [gaussianBridgeMix, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination z.1 j * hProj

/-- The endpoint and the innovation have an exact product law on vector
factor space. This also covers a zero first or remaining interval. -/
theorem gaussianBridge_terminal_innovation_map {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) :
    let γ := standardGaussian d
    let s := Real.sqrt (Δ + R)
    (γ.prod γ).map (fun z => (gaussianBridgeTerminal x Δ R z, gaussianBridgeInnovation Δ R z)) =
      (γ.map (fun z => x + s • z)).prod (γ.map (fun z => (Real.sqrt Δ * (Real.sqrt R / s)) • z)) := by
  intro γ s
  let A := Real.sqrt Δ / s
  let B := Real.sqrt R / s
  have hs : 0 < s := Real.sqrt_pos.mpr hS
  have hs₂ : s ^ 2 = Δ + R := Real.sq_sqrt hS.le
  have hUnit : A ^ 2 + B ^ 2 = 1 := by
    dsimp only [A, B]
    rw [div_pow, div_pow, Real.sq_sqrt hΔ, Real.sq_sqrt hR, ← add_div, hs₂, div_self hS.ne']
  have hPres := gaussianBridgeMix_preserving (d := d) hUnit
  let T (z : Vector d × Vector d) := (gaussianBridgeTerminal x Δ R z, gaussianBridgeInnovation Δ R z)
  have hT : Measurable T := (measurable_gaussianBridgeTerminal x Δ R).prodMk
    (measurable_gaussianBridgeInnovation Δ R)
  change (γ.prod γ).map T = _
  conv_lhs => rw [← hPres.map_eq, Measure.map_map hT hPres.measurable,
    gaussianBridgeMix_decomposition x hΔ hR hS]
  exact (Measure.map_prod_map γ γ (by fun_prop) (by fun_prop)).symm

/-- Conditioning the terminal point restricts only its factor in the joint
law. The independent innovation keeps its original Gaussian law. -/
theorem gaussianBridge_terminal_innovation_cond_map {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K) :
    let γ := standardGaussian d
    let s := Real.sqrt (Δ + R)
    let T := gaussianBridgeTerminal x Δ R
    let J := gaussianBridgeInnovation (d := d) Δ R
    let ν := γ.map (fun z => x + s • z)
    let ξ := γ.map (fun z => (Real.sqrt Δ * (Real.sqrt R / s)) • z)
    ((γ.prod γ)[| T ⁻¹' K]).map (fun z => (T z, J z)) = (ν[|K]).prod ξ := by
  intro γ s T J ν ξ
  let P := γ.prod γ
  let E := T ⁻¹' K
  let F (z : Vector d × Vector d) := (T z, J z)
  have hT : Measurable T := measurable_gaussianBridgeTerminal x Δ R
  have hJ : Measurable J := measurable_gaussianBridgeInnovation Δ R
  have hF : Measurable F := hT.prodMk hJ
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_map (by fun_prop : Measurable (fun z => x + s • z)).aemeasurable
  have hξ : IsProbabilityMeasure ξ := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => (Real.sqrt Δ * (Real.sqrt R / s)) • z)).aemeasurable
  have hLaw : P.map F = ν.prod ξ := gaussianBridge_terminal_innovation_map x hΔ hR hS
  have hPre : F ⁻¹' (K ×ˢ (Set.univ : Set (Vector d))) = E := by
    ext z
    simp [F, E]
  have hMass : P E = ν K := by
    calc
      _ = P.map F (K ×ˢ Set.univ) := by rw [Measure.map_apply hF (hK.prod MeasurableSet.univ), hPre]
      _ = _ := by rw [hLaw, Measure.prod_prod, measure_univ, mul_one]
  have hRestr : (P.restrict E).map F = (ν.restrict K).prod ξ := by
    have hMeas : MeasurableSet (K ×ˢ (Set.univ : Set (Vector d))) := hK.prod MeasurableSet.univ
    rw [← hPre, ← Measure.restrict_map hF hMeas, hLaw, Measure.restrict_prod_eq_prod_univ]
  have hScale : ((ν K)⁻¹ • ν.restrict K).prod ξ = (ν K)⁻¹ • (ν.restrict K).prod ξ := by
    letI : IsFiniteMeasure ((ν K)⁻¹ • ν.restrict K) := inferInstanceAs (IsFiniteMeasure (ν[|K]))
    apply Measure.prod_eq
    intro S U hS' hU
    simp only [Measure.smul_apply, Measure.prod_prod, smul_eq_mul, mul_assoc]
  change (P[|E]).map F = _
  simp only [ProbabilityTheory.cond, Measure.map_smul, hMass, hRestr, hScale]

/-- The conditional mean of the Gaussian innovation vanishes, even after
conditioning on an arbitrary measurable set of terminal points. -/
theorem gaussianBridge_cond_integral_innovation_eq_zero {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (j : Fin d) :
    let γ := standardGaussian d
    let P := γ.prod γ
    let T := gaussianBridgeTerminal x Δ R
    ∫ z, gaussianBridgeInnovation Δ R z j ∂(P[|T ⁻¹' K]) = 0 := by
  intro γ P T
  let s := Real.sqrt (Δ + R)
  let C := Real.sqrt Δ * (Real.sqrt R / s)
  let J := gaussianBridgeInnovation (d := d) Δ R
  let ν := γ.map (fun z => x + s • z)
  let ξ := γ.map (fun z : Vector d => C • z)
  let F (z : Vector d × Vector d) := (T z, J z)
  let Q := P[| T ⁻¹' K]
  have hF : Measurable F := (measurable_gaussianBridgeTerminal x Δ R).prodMk
    (measurable_gaussianBridgeInnovation Δ R)
  have hEval : Measurable (fun z : Vector d × Vector d => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hξ : IsProbabilityMeasure ξ := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => C • z)).aemeasurable
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => x + s • z)).aemeasurable
  have hLaw : Q.map F = (ν[|K]).prod ξ := gaussianBridge_terminal_innovation_cond_map x hΔ hR hS hK
  have hCentered : (∫ z : Vector d, z j ∂ξ) = 0 := by
    rw [show ξ = γ.map (fun z : Vector d => C • z) from rfl,
      integral_map (by fun_prop : Measurable (fun z : Vector d => C • z)).aemeasurable
        (measurable_pi_apply j).aestronglyMeasurable]
    simp [Pi.smul_apply, smul_eq_mul, integral_const_mul, γ, standardGaussian_integral_coordinate]
  change (∫ z, (F z).2 j ∂Q) = 0
  rw [← integral_map hF.aemeasurable hEval.aestronglyMeasurable, hLaw]
  rw [integral_fun_snd (fun z : Vector d => z j), hCentered, smul_zero]

private theorem integrable_under_set_conditioning {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : Set Ω} {f : Ω → ℝ} (hf : Integrable f μ) : Integrable f (μ[|K]) := by
  by_cases hμ : μ K = 0
  · rw [cond_eq_zero_of_meas_eq_zero hμ]
    exact integrable_zero_measure
  · exact (hf.integrableOn (s := K)).smul_measure (ENNReal.inv_ne_top.mpr hμ)

/-- The mean of the first step under terminal conditioning is the same
fraction of the terminal displacement as the first step of the total time. -/
theorem gaussianBridge_cond_integral_first_increment {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (j : Fin d) :
    let γ := standardGaussian d
    let s := Real.sqrt (Δ + R)
    let P := γ.prod γ
    let T := gaussianBridgeTerminal x Δ R
    let ν := γ.map (fun z => x + s • z)
    (∫ z, Real.sqrt Δ * z.1 j ∂(P[|T ⁻¹' K])) =
      (Δ / (Δ + R)) * (∫ u, u j - x j ∂(ν[|K])) := by
  intro γ s P T ν
  let C := Real.sqrt Δ * (Real.sqrt R / s)
  let J := gaussianBridgeInnovation (d := d) Δ R
  let ξ := γ.map (fun z : Vector d => C • z)
  let F (z : Vector d × Vector d) := (T z, J z)
  let Q := P[| T ⁻¹' K]
  let W (z : Vector d × Vector d) := T z j - x j
  have hF : Measurable F := (measurable_gaussianBridgeTerminal x Δ R).prodMk
    (measurable_gaussianBridgeInnovation Δ R)
  have hEval : Measurable (fun z : Vector d × Vector d => z.1 j - x j) :=
    ((measurable_pi_apply j).comp measurable_fst).sub_const _
  have hξ : IsProbabilityMeasure ξ := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => C • z)).aemeasurable
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => x + s • z)).aemeasurable
  have hLaw : Q.map F = (ν[|K]).prod ξ := gaussianBridge_terminal_innovation_cond_map x hΔ hR hS hK
  have hWMap : (∫ z, W z ∂Q) = ∫ u, u j - x j ∂(ν[|K]) := by
    change (∫ z, (F z).1 j - x j ∂Q) = _
    rw [← integral_map hF.aemeasurable hEval.aestronglyMeasurable, hLaw]
    rw [integral_fun_fst (fun u : Vector d => u j - x j), measureReal_univ_eq_one, one_smul]
  have hCoord : Integrable (fun z : Vector d => z j) γ := standardGaussian_integrable_coordinate d j
  have hA : Integrable (fun z : Vector d × Vector d => z.1 j) P := by
    simpa only [mul_one] using hCoord.mul_prod (integrable_const (μ := γ) (1 : ℝ))
  have hB : Integrable (fun z : Vector d × Vector d => z.2 j) P := by
    simpa only [one_mul] using (integrable_const (μ := γ) (1 : ℝ)).mul_prod hCoord
  have hD (z : Vector d × Vector d) : W z = Real.sqrt Δ * z.1 j + Real.sqrt R * z.2 j := by
    dsimp [W, T, gaussianBridgeTerminal]
    ring
  have hIntW : Integrable W P := ((hA.const_mul _).add (hB.const_mul _)).congr
    (ae_of_all _ fun z => (hD z).symm)
  have hJDecomp (z : Vector d × Vector d) : J z j = Real.sqrt Δ * z.1 j - (Δ / (Δ + R)) * W z := by
    rw [hD]
    rfl
  have hIntJ : Integrable (fun z => J z j) P := ((hA.const_mul _).sub (hIntW.const_mul _)).congr
    (ae_of_all _ fun z => (hJDecomp z).symm)
  have hCentered : (∫ z, J z j ∂Q) = 0 := gaussianBridge_cond_integral_innovation_eq_zero x hΔ hR hS hK j
  change (∫ z : Vector d × Vector d, Real.sqrt Δ * z.1 j ∂Q) = _
  calc
    _ = ∫ z, J z j + (Δ / (Δ + R)) * W z ∂Q := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      rw [hJDecomp, sub_add_cancel]
    _ = _ := by
      rw [integral_add (integrable_under_set_conditioning hIntJ)
        ((integrable_under_set_conditioning hIntW).const_mul _),
        hCentered, zero_add, integral_const_mul, hWMap]

/-- At time `1 - t`, the actual Gaussian bridge to a terminal point has
mean `(1 - t)` times that point and independent Gaussian fluctuation of
variance `t * (1 - t)`. Conditioning at the terminal time keeps this
factor-space representation. -/
theorem gaussianBridge_cond_terminal_firstPoint_map {d : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) {K : Set (Vector d)} (hK : MeasurableSet K) :
    let γ := standardGaussian d
    let Δ := 1 - t
    let T := gaussianBridgeTerminal (0 : Vector d) Δ t
    let Q := (γ.prod γ)[| T ⁻¹' K]
    Q.map (fun z => (T z, Real.sqrt Δ • z.1)) =
      ((γ[|K]).prod γ).map (fun z => (z.1, Δ • z.1 + Real.sqrt (t * Δ) • z.2)) := by
  intro γ Δ T Q
  let J := gaussianBridgeInnovation (d := d) Δ t
  let F (z : Vector d × Vector d) := (T z, J z)
  let G (z : Vector d × Vector d) := (z.1, Δ • z.1 + z.2)
  let S (z : Vector d) := Real.sqrt (t * Δ) • z
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht₁
  have hSum : Δ + t = 1 := sub_add_cancel _ _
  have hS : 0 < Δ + t := by rw [hSum]; norm_num
  have hF : Measurable F := (measurable_gaussianBridgeTerminal 0 Δ t).prodMk
    (measurable_gaussianBridgeInnovation Δ t)
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hMeasS : Measurable S := by dsimp only [S]; fun_prop
  have hMul : Real.sqrt Δ * Real.sqrt t = Real.sqrt (t * Δ) := by
    rw [mul_comm, Real.sqrt_mul ht]
  have hLaw : Q.map F = (γ[|K]).prod (γ.map S) := by
    have h := gaussianBridge_terminal_innovation_cond_map (d := d) (0 : Vector d) hΔ ht hS hK
    simpa only [hSum, Real.sqrt_one, div_one, one_smul, zero_add, hMul, S, show (fun z : Vector d => z) = id from rfl, Measure.map_id] using h
  have hGF (z : Vector d × Vector d) : G (F z) = (T z, Real.sqrt Δ • z.1) := by
    apply Prod.ext
    · rfl
    · change Δ • T z + J z = _
      unfold T J gaussianBridgeInnovation gaussianBridgeTerminal
      rw [zero_add, hSum, div_one]
      change Δ • (Real.sqrt Δ • z.1 + Real.sqrt t • z.2) +
        (Real.sqrt Δ • z.1 - Δ • (Real.sqrt Δ • z.1 + Real.sqrt t • z.2)) = Real.sqrt Δ • z.1
      abel
  have hProd := Measure.map_prod_map (γ[|K]) γ measurable_id hMeasS
  rw [Measure.map_id] at hProd
  rw [show (fun z : Vector d × Vector d => (T z, Real.sqrt Δ • z.1)) = G ∘ F from
    funext fun z => (hGF z).symm]
  rw [← Measure.map_map hG hF, hLaw, hProd, Measure.map_map hG (measurable_id.prodMap hMeasS)]
  rfl

/-- The terminal mean for an isotropic Gaussian of variance `t`, started
at `x` and conditioned to end in `K`. -/
def gaussianTerminalCondMean {d : ℕ} (x : Vector d) (t : ℝ) (K : Set (Vector d)) : Vector d :=
  fun j => ∫ z : Vector d, z j ∂(((standardGaussian d).map (fun g => x + Real.sqrt t • g))[|K])

/-- The first moment displacement per unit of remaining time. -/
def gaussianBridgeDrift {d : ℕ} (x : Vector d) (t : ℝ) (K : Set (Vector d)) : Vector d :=
  t⁻¹ • (gaussianTerminalCondMean x t K - x)

private theorem integrable_gaussianAffine_coordinate {d : ℕ} (x : Vector d) (t : ℝ) (j : Fin d) :
    Integrable (fun z : Vector d => z j)
      ((standardGaussian d).map (fun g => x + Real.sqrt t • g)) := by
  have hm : Measurable (fun g : Vector d => x + Real.sqrt t • g) := by fun_prop
  apply (integrable_map_measure (measurable_pi_apply j).aestronglyMeasurable hm.aemeasurable).mpr
  exact (integrable_const _).add ((standardGaussian_integrable_coordinate d j).const_mul _)

/-- Any halfspace containing the conditioning set also contains its
conditional mean. This is the face inequality for the high-band drift. -/
theorem gaussianBridge_condMean_faceDot_le {d : ℕ} (x v : Vector d) {t b : ℝ}
    {K : Set (Vector d)} (hK : MeasurableSet K)
    (hMass : ((standardGaussian d).map (fun g => x + Real.sqrt t • g)) K ≠ 0)
    (hFace : ∀ z ∈ K, faceDot v z ≤ b) : faceDot v (gaussianTerminalCondMean x t K) ≤ b := by
  let ν := (standardGaussian d).map (fun g => x + Real.sqrt t • g)
  haveI : IsProbabilityMeasure ν :=
    isProbabilityMeasure_map (by fun_prop : Measurable (fun g : Vector d => x + Real.sqrt t • g)).aemeasurable
  haveI : IsProbabilityMeasure (ν[|K]) := cond_isProbabilityMeasure hMass
  have hInt (j : Fin d) : Integrable (fun z : Vector d => v j * z j) (ν[|K]) :=
    (integrable_under_set_conditioning (K := K) (integrable_gaussianAffine_coordinate x t j)).const_mul _
  have hSum : Integrable (fun z : Vector d => faceDot v z) (ν[|K]) :=
    integrable_finset_sum _ (fun j _ => hInt j)
  have hI := integral_mono_ae hSum (integrable_const b) (ae_cond_mem (μ := ν) hK |>.mono hFace)
  change (∫ z : Vector d, (∑ j, v j * z j) ∂(ν[|K])) ≤ ∫ _ : Vector d, b ∂(ν[|K]) at hI
  rw [integral_finset_sum _ (fun j _ => hInt j)] at hI
  simpa only [faceDot, gaussianTerminalCondMean, ν, integral_const_mul, integral_const,
    measureReal_univ_eq_one, one_smul] using hI

/-- In the high-band estimate the drift pushes the current position's
terminal mean into every halfspace containing the target event. -/
theorem gaussianBridge_drift_faceDot_le {d : ℕ} (x v : Vector d) {t b : ℝ} (ht : 0 < t)
    {K : Set (Vector d)} (hK : MeasurableSet K)
    (hMass : ((standardGaussian d).map (fun g => x + Real.sqrt t • g)) K ≠ 0)
    (hFace : ∀ z ∈ K, faceDot v z ≤ b) : faceDot v (x + t • gaussianBridgeDrift x t K) ≤ b := by
  have hEq : x + t • gaussianBridgeDrift x t K = gaussianTerminalCondMean x t K := by
    rw [gaussianBridgeDrift, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  rw [hEq]
  exact gaussianBridge_condMean_faceDot_le x v hK hMass hFace

/-- The first point of a two-increment Gaussian path conditioned on its
terminal point lying in `K`. -/
def gaussianBridgeFirstPoint {d : ℕ} (x : Vector d) (Δ R : ℝ) (K : Set (Vector d)) :
    Measure (Vector d) :=
  (((standardGaussian d).prod (standardGaussian d))[|gaussianBridgeTerminal x Δ R ⁻¹' K]).map
    (fun z => x + Real.sqrt Δ • z.1)

private theorem gaussianBridge_terminal_mass {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K) :
    ((standardGaussian d).prod (standardGaussian d)) (gaussianBridgeTerminal x Δ R ⁻¹' K) =
      isotropicGaussianTransition x (Δ + R) K := by
  let γ := standardGaussian d
  let F (z : Vector d × Vector d) := (gaussianBridgeTerminal x Δ R z, gaussianBridgeInnovation Δ R z)
  let ξ := γ.map (fun z => (Real.sqrt Δ * (Real.sqrt R / Real.sqrt (Δ + R))) • z)
  have hF : Measurable F := (measurable_gaussianBridgeTerminal x Δ R).prodMk
    (measurable_gaussianBridgeInnovation Δ R)
  haveI : IsProbabilityMeasure ξ := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d => (Real.sqrt Δ * (Real.sqrt R / Real.sqrt (Δ + R))) • z)).aemeasurable
  have hLaw : (γ.prod γ).map F = (isotropicGaussianTransition x (Δ + R)).prod ξ :=
    gaussianBridge_terminal_innovation_map x hΔ hR hS
  rw [← show F ⁻¹' (K ×ˢ (Set.univ : Set (Vector d))) = gaussianBridgeTerminal x Δ R ⁻¹' K from by
    ext z; simp [F], ← Measure.map_apply hF (hK.prod MeasurableSet.univ), hLaw,
    Measure.prod_prod, measure_univ, mul_one]

/-- Each coordinate of the conditional first-point mean differs from its
starting coordinate by the step length times the bridge drift. -/
theorem gaussianBridge_firstPoint_mean_sub_eq_step_mul_drift {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hMass : isotropicGaussianTransition x (Δ + R) K ≠ 0) (j : Fin d) :
    (∫ z, z j ∂gaussianBridgeFirstPoint x Δ R K) - x j = Δ * gaussianBridgeDrift x (Δ + R) K j := by
  let γ := standardGaussian d
  let P := γ.prod γ
  let T := gaussianBridgeTerminal x Δ R
  let ν := isotropicGaussianTransition x (Δ + R)
  let Q := P[|T ⁻¹' K]
  have hMassQ : P (T ⁻¹' K) ≠ 0 := by rwa [gaussianBridge_terminal_mass x hΔ hR hS hK]
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hMassQ
  haveI : IsProbabilityMeasure (ν[|K]) := cond_isProbabilityMeasure hMass
  have hInt : Integrable (fun z : Vector d × Vector d => Real.sqrt Δ * z.1 j) P := by
    simpa only [mul_one] using ((standardGaussian_integrable_coordinate d j).const_mul
      (Real.sqrt Δ)).mul_prod (integrable_const (μ := γ) (1 : ℝ))
  have hTerminalInt : Integrable (fun z : Vector d => z j) (ν[|K]) :=
    integrable_under_set_conditioning (integrable_gaussianAffine_coordinate x (Δ + R) j)
  have hStep := gaussianBridge_cond_integral_first_increment x hΔ hR hS hK j
  change (∫ z : Vector d × Vector d, Real.sqrt Δ * z.1 j ∂Q) =
    (Δ / (Δ + R)) * ∫ u : Vector d, u j - x j ∂(ν[|K]) at hStep
  change (∫ z, z j ∂Q.map (fun z => x + Real.sqrt Δ • z.1)) - x j = _
  rw [integral_map (by fun_prop : Measurable (fun z : Vector d × Vector d =>
        x + Real.sqrt Δ • z.1)).aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  change (∫ z : Vector d × Vector d, x j + Real.sqrt Δ * z.1 j ∂Q) - x j = _
  rw [integral_add (integrable_const _) (integrable_under_set_conditioning hInt), hStep,
    integral_sub hTerminalInt (integrable_const _)]
  simp only [integral_const, measureReal_univ_eq_one, one_smul, gaussianBridgeDrift, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, one_mul]
  change x j + (Δ / (Δ + R)) * ((∫ u : Vector d, u j ∂(ν[|K])) - x j) - x j =
    Δ * ((Δ + R)⁻¹ * ((∫ u : Vector d, u j ∂(ν[|K])) - x j))
  ring

/-- The relative entropy of the actual conditionally tilted first step
bounds its step length times half the squared bridge drift. -/
theorem gaussianBridge_step_drift_energy_le_klDiv {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 < Δ) (hR : 0 ≤ R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hMass : isotropicGaussianTransition x (Δ + R) K ≠ 0) :
    ENNReal.ofReal (Δ / 2 * ∑ j, (gaussianBridgeDrift x (Δ + R) K j) ^ 2) ≤
      klDiv (gaussianBridgeFirstPoint x Δ R K) (isotropicGaussianTransition x Δ) := by
  have hS : 0 < Δ + R := add_pos_of_pos_of_nonneg hΔ hR
  let γ := standardGaussian d
  let P := γ.prod γ
  let T := gaussianBridgeTerminal x Δ R
  have hMassQ : P (T ⁻¹' K) ≠ 0 := by rwa [gaussianBridge_terminal_mass x hΔ.le hR hS hK]
  haveI : IsProbabilityMeasure (P[|T ⁻¹' K]) := cond_isProbabilityMeasure hMassQ
  haveI : IsProbabilityMeasure (gaussianBridgeFirstPoint x Δ R K) :=
    isProbabilityMeasure_map (by fun_prop : Measurable (fun z : Vector d × Vector d =>
      x + Real.sqrt Δ • z.1)).aemeasurable
  have hKL := gaussianTransition_meanEnergy_le_klDiv_unconditional x hΔ (gaussianBridgeFirstPoint x Δ R K)
  simp_rw [gaussianBridge_firstPoint_mean_sub_eq_step_mul_drift x hΔ.le hR hS hK hMass] at hKL
  convert hKL using 2
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hΔ.ne']; ring

/-- The probability of terminal membership is measurable as a function of
the Gaussian starting point. -/
theorem measurable_gaussianBridge_survival {d : ℕ} (R : ℝ) {K : Set (Vector d)}
    (hK : MeasurableSet K) : Measurable (fun y => isotropicGaussianTransition y R K) := by
  let G (z : Vector d × Vector d) := z.1 + Real.sqrt R • z.2
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hSections : Measurable (fun y => standardGaussian d (Prod.mk y ⁻¹' (G ⁻¹' K))) :=
    measurable_measure_prodMk_left (hG hK)
  convert hSections using 1
  funext y
  exact Measure.map_apply (by fun_prop) hK

/-- The conditional first-step law has the Gaussian transition density
given by the ratio of the remaining and initial terminal probabilities. -/
theorem gaussianBridge_firstPoint_eq_withDensity {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K) :
    gaussianBridgeFirstPoint x Δ R K = (isotropicGaussianTransition x Δ).withDensity
      (fun y => (isotropicGaussianTransition x (Δ + R) K)⁻¹ * isotropicGaussianTransition y R K) := by
  let γ := standardGaussian d
  let P := γ.prod γ
  let T := gaussianBridgeTerminal x Δ R
  let ν := isotropicGaussianTransition x Δ
  let m := isotropicGaussianTransition x (Δ + R) K
  let L (z : Vector d) := x + Real.sqrt Δ • z
  let f (y : Vector d) := m⁻¹ * isotropicGaussianTransition y R K
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hT : Measurable T := measurable_gaussianBridgeTerminal x Δ R
  have hf : Measurable f := measurable_const.mul (measurable_gaussianBridge_survival R hK)
  have hMass : P (T ⁻¹' K) = m := gaussianBridge_terminal_mass x hΔ hR hS hK
  ext U hU
  have hSec : MeasurableSet (T ⁻¹' K ∩ (L ∘ Prod.fst) ⁻¹' U) :=
    (hT hK).inter ((hL.comp measurable_fst) hU)
  have hIntegral : Measurable (fun z => γ (Prod.mk z ⁻¹' (T ⁻¹' K ∩ (L ∘ Prod.fst) ⁻¹' U))) :=
    measurable_measure_prodMk_left hSec
  change ((P[|T ⁻¹' K]).map (L ∘ Prod.fst)) U = (ν.withDensity f) U
  rw [Measure.map_apply (hL.comp measurable_fst) hU, cond_apply (hT hK), hMass,
    Measure.prod_apply hSec, withDensity_apply _ hU,
    ← lintegral_indicator hU, show ν = γ.map L from rfl, lintegral_map (hf.indicator hU) hL,
    ← lintegral_const_mul _ hIntegral]
  apply lintegral_congr
  intro z
  by_cases hz : L z ∈ U
  · have hSlice : Prod.mk z ⁻¹' (T ⁻¹' K ∩ (L ∘ Prod.fst) ⁻¹' U) =
        (fun w => L z + Real.sqrt R • w) ⁻¹' K := by
      ext w
      simp only [Set.mem_preimage, Set.mem_inter_iff, Function.comp_apply, hz, and_true]
      change x + (Real.sqrt Δ • z + Real.sqrt R • w) ∈ K ↔
        x + Real.sqrt Δ • z + Real.sqrt R • w ∈ K
      rw [add_assoc]
    rw [Set.indicator_of_mem hz, hSlice]
    unfold f isotropicGaussianTransition
    rw [Measure.map_apply (by fun_prop) hK]
  · have hSlice : Prod.mk z ⁻¹' (T ⁻¹' K ∩ (L ∘ Prod.fst) ⁻¹' U) = ∅ := by
      ext w
      simp [hz]
    simp [Function.comp_apply, hz, hSlice]

/-- The first-step entropy is finite and equals the mean change in the
logarithm of the terminal probability. -/
theorem gaussianBridge_step_klDiv_eq_log_survival_change {d : ℕ} (x : Vector d) {Δ R : ℝ}
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R) (hS : 0 < Δ + R) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hMass : isotropicGaussianTransition x (Δ + R) K ≠ 0) :
    let μ := gaussianBridgeFirstPoint x Δ R K
    let ν := isotropicGaussianTransition x Δ
    let m := isotropicGaussianTransition x (Δ + R) K
    klDiv μ ν ≠ ⊤ ∧ (klDiv μ ν).toReal =
      (∫ y, Real.log ((isotropicGaussianTransition y R K).toReal) ∂μ) - Real.log m.toReal := by
  intro μ ν m
  let f (y : Vector d) := m⁻¹ * isotropicGaussianTransition y R K
  have hLaw : μ = ν.withDensity f := gaussianBridge_firstPoint_eq_withDensity x hΔ hR hS hK
  have hf : Measurable f := measurable_const.mul (measurable_gaussianBridge_survival R hK)
  let P := (standardGaussian d).prod (standardGaussian d)
  let T := gaussianBridgeTerminal x Δ R
  have hMassQ : P (T ⁻¹' K) ≠ 0 := by rwa [gaussianBridge_terminal_mass x hΔ hR hS hK]
  haveI : IsProbabilityMeasure (P[|T ⁻¹' K]) := cond_isProbabilityMeasure hMassQ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map
    (by fun_prop : Measurable (fun z : Vector d × Vector d => x + Real.sqrt Δ • z.1)).aemeasurable
  have hAC : μ ≪ ν := hLaw ▸ (withDensity_absolutelyContinuous ν f)
  haveI : μ.HaveLebesgueDecomposition ν := hLaw ▸ Measure.haveLebesgueDecomposition_withDensity ν hf
  have hRN : μ.rnDeriv ν =ᵐ[ν] f := hLaw ▸ Measure.rnDeriv_withDensity ν hf
  have hM : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hMass
  have hBound (y : Vector d) : f y ≤ m⁻¹ := by
    simpa only [mul_one] using mul_le_mul_left' (prob_le_one (μ := isotropicGaussianTransition y R) (s := K)) m⁻¹
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := (m⁻¹).toReal)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hInt : Integrable (fun y => (f y).toReal * Real.log ((f y).toReal)) ν :=
    (integrable_const C).mono' (hf.ennreal_toReal.mul hf.ennreal_toReal.log).aestronglyMeasurable
      (ae_of_all _ fun y => hC _ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hM (hBound y)⟩)
  have hLL : Integrable (llr μ ν) μ := (integrable_rnDeriv_mul_log_iff hAC).mp
    (hInt.congr (hRN.mono (fun _ hy => by dsimp only; rw [hy])))
  have hAE : llr μ ν =ᵐ[μ] fun y =>
      Real.log ((isotropicGaussianTransition y R K).toReal) - Real.log m.toReal := by
    filter_upwards [hAC.ae_le hRN, Measure.rnDeriv_pos hAC] with y hy hPos
    have hNext : isotropicGaussianTransition y R K ≠ 0 := by
      intro hZero
      rw [hy] at hPos
      dsimp only [f] at hPos
      rw [hZero, mul_zero] at hPos
      exact (lt_irrefl _ hPos)
    have hmℝ : m.toReal ≠ 0 := (ENNReal.toReal_pos hMass (measure_ne_top _ _)).ne'
    have hNextℝ : (isotropicGaussianTransition y R K).toReal ≠ 0 :=
      (ENNReal.toReal_pos hNext (measure_ne_top _ _)).ne'
    rw [llr, hy]
    dsimp only [f]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, Real.log_mul (inv_ne_zero hmℝ) hNextℝ,
      Real.log_inv]
    ring
  have hF := hLL.congr hAE
  have hSurvInt : Integrable (fun y => Real.log ((isotropicGaussianTransition y R K).toReal)) μ :=
    (hF.add (integrable_const (Real.log m.toReal))).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  refine ⟨klDiv_ne_top_iff.mpr ⟨hAC, hLL⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hAC (by simp), integral_congr_ae hAE,
    integral_sub hSurvInt (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul]

end ModerateDeviations
