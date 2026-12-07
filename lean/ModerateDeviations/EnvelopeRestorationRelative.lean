import ModerateDeviations.EnvelopeCentering
import ModerateDeviations.EnvelopeRestorationMoment
import RectangleCLTCompanion.SplitV4.ConditionalTruncationKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Averaging the typical and rare conditional restorations in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

private theorem restorationExp_sub_one_le {t x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    Real.exp (t * x) - 1 ≤ 2 * (Real.exp (t / 2) - 1) * x := by
  have hExp := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t / 2))
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by positivity)
    (show (1 - 2 * x) + 2 * x = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hExp
  rw [show 2 * x * (t / 2) = t * x by ring] at hExp
  linarith only [hExp]

private theorem restoration_typical_abs_le {f p ε β t x : ℝ}
    (hp : 0 ≤ p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1 / 2)
    (hLower : (1 - ε) * Real.exp (-(t * x)) * p - β ≤ f)
    (hUpper : f ≤ (1 + ε) * Real.exp (t * x) * p + β) :
    |f - p| ≤ p * ε + β + (p * (t + 4 * (Real.exp (t / 2) - 1))) * x := by
  let E := Real.exp (t * x) - 1
  let e := 1 - Real.exp (-(t * x))
  have hE : 0 ≤ E := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht hx))
  have he : 0 ≤ e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx)))
  have hC : 0 ≤ Real.exp (t / 2) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hEU : E ≤ 2 * (Real.exp (t / 2) - 1) * x := restorationExp_sub_one_le hx hx₁
  have heU : e ≤ t * x := by
    unfold e
    linarith only [Real.add_one_le_exp (-(t * x))]
  have hU : (1 + ε) * E ≤ 4 * (Real.exp (t / 2) - 1) * x := by
    calc
      _ ≤ 2 * E := mul_le_mul_of_nonneg_right (by linarith) hE
      _ ≤ 2 * (2 * (Real.exp (t / 2) - 1) * x) := mul_le_mul_of_nonneg_left hEU (by norm_num)
      _ = _ := by ring
  have hL : (1 - ε) * e ≤ t * x := (mul_le_mul_of_nonneg_right
    (sub_le_self _ hε) he).trans (by simpa only [one_mul] using heU)
  apply abs_le.mpr
  constructor
  · have hL' : p * ((1 - ε) * e) ≤ p * (t * x) := mul_le_mul_of_nonneg_left hL hp
    unfold e at hL'
    nlinarith only [hLower, hL', mul_nonneg hp (mul_nonneg hC hx)]
  · have hU' := mul_le_mul_of_nonneg_left hU hp
    unfold E at hU'
    nlinarith only [hUpper, hU', mul_nonneg hp (mul_nonneg ht hx)]

/-- Integrate the conditional lower and upper brackets. The exceptional set
can depend on the conditioning data. Its contribution is at most its probability. -/
theorem envelopeRestoration_average
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f Δ : Ω → ℝ} {S : Set Ω} {p ε β t a b η : ℝ}
    (hF : Measurable f) (hΔ : Measurable Δ) (hS : MeasurableSet S)
    (hFbounds : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hΔ₀ : ∀ ω, 0 ≤ Δ ω) (hΔInt : Integrable Δ μ)
    (hExpInt : Integrable (fun ω => Real.exp (t * Δ ω)) μ)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hBad : μ.real S ≤ p * η)
    (hMean : (∫ ω, Δ ω ∂μ) ≤ a)
    (hRare : (∫ ω in {ω | 1 / 2 < Δ ω}, Real.exp (t * Δ ω) ∂μ) ≤ b)
    (hTypical : ∀ ω, ω ∉ S → Δ ω ≤ 1 / 2 →
      (1 - ε) * Real.exp (-(t * Δ ω)) * p - β ≤ f ω ∧
        f ω ≤ (1 + ε) * Real.exp (t * Δ ω) * p + β)
    (hRareUpper : ∀ ω, ω ∉ S → 1 / 2 < Δ ω →
      f ω ≤ (1 + ε) * Real.exp (t * Δ ω) * p + β) :
    |(∫ ω, f ω ∂μ) / p - 1| ≤
      ε + β / p + η + (t + 4 * (Real.exp (t / 2) - 1)) * a + 3 * b := by
  let C := t + 4 * (Real.exp (t / 2) - 1)
  let E : Set Ω := {ω | 1 / 2 < Δ ω}
  let X (ω : Ω) := p * ε + β + (p * C) * Δ ω + S.indicator (fun _ => (1 : ℝ)) ω +
    (3 * p) * E.indicator (fun ω => Real.exp (t * Δ ω)) ω
  have hC : 0 ≤ C := by
    unfold C
    exact add_nonneg ht (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (by positivity))))
  have hE : MeasurableSet E := measurableSet_lt measurable_const hΔ
  have hFInt : Integrable f μ := by
    apply (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hFbounds ω).1] using (hFbounds ω).2
  have hLInt : Integrable (fun ω => f ω - p) μ := hFInt.sub (integrable_const p)
  have hXInt : Integrable X μ :=
    (((integrable_const _).add (hΔInt.const_mul _)).add ((integrable_const _).indicator hS)).add
      ((hExpInt.indicator hE).const_mul _)
  have hPoint (ω : Ω) : |f ω - p| ≤ X ω := by
    by_cases hBadω : ω ∈ S
    · have hOne : |f ω - p| ≤ 1 := (abs_le).2 (by constructor <;>
        linarith only [(hFbounds ω).1, (hFbounds ω).2, hp.le, hp₁])
      refine hOne.trans ?_
      unfold X
      rw [Set.indicator_of_mem hBadω]
      have hNonneg := Set.indicator_nonneg (fun z _ => Real.exp_nonneg (t * Δ z)) ω (s := E)
      have hPos := add_nonneg (add_nonneg (mul_nonneg hp.le hε) hβ)
        (mul_nonneg (mul_nonneg hp.le hC) (hΔ₀ ω))
      exact (le_add_of_nonneg_left hPos).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) hNonneg))
    · have hZero : S.indicator (fun _ => (1 : ℝ)) ω = 0 := Set.indicator_of_not_mem hBadω _
      by_cases hx : Δ ω ≤ 1 / 2
      · obtain ⟨hl, hu⟩ := hTypical ω hBadω hx
        have h := restoration_typical_abs_le hp.le hε hε₁ ht (hΔ₀ ω) hx hl hu
        apply h.trans
        unfold X C
        rw [hZero, add_zero, Set.indicator_of_not_mem (show ω ∉ E from not_lt.mpr hx), mul_zero, add_zero]
      · have hx' : 1 / 2 < Δ ω := lt_of_not_ge hx
        have hu := hRareUpper ω hBadω hx'
        have hExp₁ : 1 ≤ Real.exp (t * Δ ω) := Real.one_le_exp_iff.mpr (mul_nonneg ht (hΔ₀ ω))
        have hUF : f ω ≤ (2 * p) * Real.exp (t * Δ ω) + β := by
          have hb := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (show 1 + ε ≤ 2 by linarith) hp.le)
            (Real.exp_nonneg (t * Δ ω))
          nlinarith only [hu, hb]
        have habs := (abs_sub (f ω) p).trans_eq
          (by rw [abs_of_nonneg (hFbounds ω).1, abs_of_pos hp])
        unfold X
        rw [hZero, add_zero, Set.indicator_of_mem (show ω ∈ E from hx')]
        have hMul := mul_le_mul_of_nonneg_left hExp₁ hp.le
        nlinarith only [habs, hUF, hMul, mul_nonneg hp.le hε,
          mul_nonneg (mul_nonneg hp.le hC) (hΔ₀ ω)]
  have hIntegral : (∫ ω, X ω ∂μ) =
      p * ε + β + (p * C) * (∫ ω, Δ ω ∂μ) + μ.real S +
      (3 * p) * (∫ ω in E, Real.exp (t * Δ ω) ∂μ) := by
    let a₀ : Ω → ℝ := fun _ => p * ε + β
    let a₁ : Ω → ℝ := fun ω => (p * C) * Δ ω
    let a₂ : Ω → ℝ := S.indicator (fun _ => 1)
    let a₃ : Ω → ℝ := fun ω => (3 * p) * E.indicator (fun z => Real.exp (t * Δ z)) ω
    have ha₀ : Integrable a₀ μ := integrable_const _
    have ha₁ : Integrable a₁ μ := hΔInt.const_mul _
    have ha₂ : Integrable a₂ μ := (integrable_const _).indicator hS
    have ha₃ : Integrable a₃ μ := (hExpInt.indicator hE).const_mul _
    change integral μ (a₀ + a₁ + a₂ + a₃) = _
    rw [integral_add' ((ha₀.add ha₁).add ha₂) ha₃,
      integral_add' (ha₀.add ha₁) ha₂, integral_add' ha₀ ha₁]
    unfold a₀ a₁ a₂ a₃
    rw [integral_const_mul, integral_const_mul, integral_indicator_const _ hS, integral_indicator hE]
    simp [smul_eq_mul]
  have hA : |(∫ ω, f ω ∂μ) - p| ≤
      p * ε + β + (p * C) * a + p * η + (3 * p) * b := by
    calc
      _ = |∫ ω, f ω - p ∂μ| := by
        rw [integral_sub hFInt (integrable_const p)]
        simp
      _ ≤ ∫ ω, |f ω - p| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, X ω ∂μ := integral_mono hLInt.abs hXInt hPoint
      _ ≤ _ := by
        rw [hIntegral]
        have hm := mul_le_mul_of_nonneg_left hMean (mul_nonneg hp.le hC)
        have he := mul_le_mul_of_nonneg_left hRare (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hp.le)
        linarith only [hm, he, hBad]
  rw [show (∫ ω, f ω ∂μ) / p - 1 = ((∫ ω, f ω ∂μ) - p) / p by
    rw [sub_div, div_self hp.ne'], abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  convert hA using 1
  unfold C
  field_simp [hp.ne']
  ring

variable {n d : ℕ}

/-- The concrete conditional probability given the discarded observations. -/
def envelopeRestorationKernelProbability (laws : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (laws i)] (T : ℝ) (E : Set (Fin n → Vector d))
    (tag : TruncationTag d n) : ℝ :=
  (conditionalTruncationKernel laws T tag).real E

theorem measurable_envelopeRestorationKernelProbability (laws : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (laws i)] (T : ℝ) {E : Set (Fin n → Vector d)}
    (hE : MeasurableSet E) : Measurable (envelopeRestorationKernelProbability laws T E) := by
  exact ((conditionalTruncationKernel laws T).measurable_coe hE).ennreal_toReal

/-- Averaging the concrete conditional probability over the observed tags
recovers the full independent observation law. -/
theorem integral_envelopeRestorationKernelProbability (laws : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (laws i)] (T : ℝ) {E : Set (Fin n → Vector d)}
    (hE : MeasurableSet E) :
    (∫ x, envelopeRestorationKernelProbability laws T E
      (observedTruncationMask T x, observedExceptionalArray T x) ∂Measure.pi laws) =
      (Measure.pi laws).real E := by
  let F (z : TruncationTag d n × (Fin n → Vector d)) := E.indicator (fun _ => (1 : ℝ)) z.2
  let G (z : TruncationTag d n × (Fin n → Vector d)) := envelopeRestorationKernelProbability laws T E z.1
  have hFM : Measurable F := (measurable_const.indicator hE).comp measurable_snd
  have hGM : Measurable G := (measurable_envelopeRestorationKernelProbability laws T hE).comp measurable_fst
  have hFB (z : TruncationTag d n × (Fin n → Vector d)) : |F z| ≤ 1 := by
    by_cases hz : z.2 ∈ E <;> simp [F, hz]
  have hGB (z : TruncationTag d n × (Fin n → Vector d)) : |G z| ≤ 1 := by
    unfold G envelopeRestorationKernelProbability
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hF := integral_product_conditionalTruncationKernel laws T F hFM 1 hFB
  have hG := integral_product_conditionalTruncationKernel laws T G hGM 1 hGB
  simp only [F, integral_indicator_const _ hE, smul_eq_mul, mul_one] at hF
  simp only [G, envelopeRestorationKernelProbability, integral_const, measureReal_univ_eq_one,
    one_smul] at hG
  exact hG.trans hF.symm

/-- The exit probability on the original sample space is the average of the
actual restoration kernel on the discarded tags. -/
theorem selfNormalized_exit_eq_integral_independent_restorationKernel
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (T : ℝ) (Q : ClosedRectangle d) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hX i).aemeasurable
    let E := (selfNormalizedSum (fun (i : Fin n) (x : Fin n → Vector d) => x i) ⁻¹' Q.carrier)ᶜ
    exitProbability μ (selfNormalizedSum X) Q =
      ∫ ω, envelopeRestorationKernelProbability laws T E
        (observedTruncationMask T (fun i => X i ω), observedExceptionalArray T (fun i => X i ω)) ∂μ := by
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hX i).aemeasurable
  let rows (ω : Ω) (i : Fin n) := X i ω
  let Y (i : Fin n) (x : Fin n → Vector d) := x i
  let E := (selfNormalizedSum Y ⁻¹' Q.carrier)ᶜ
  have hY : Measurable (selfNormalizedSum Y) := by
    have hEq : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) = Y := by
      funext i x
      simp [rawRetainedEnvelope, Y]
    rw [← hEq]
    exact measurable_selfNormalizedSum_rawRetainedEnvelope _
  have hE : MeasurableSet E := (Q.measurableSet_carrier.preimage hY).compl
  have hRows : Measurable rows := measurable_pi_lambda _ hX
  have hMap : μ.map rows = Measure.pi laws :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).1 hInd
  let f (x : Fin n → Vector d) := envelopeRestorationKernelProbability laws T E
    (observedTruncationMask T x, observedExceptionalArray T x)
  have hf : Measurable f := (measurable_envelopeRestorationKernelProbability laws T hE).comp
    ((measurable_observedTruncationMask T).prodMk (measurable_observedExceptionalArray T))
  have hSample : selfNormalizedSum X = selfNormalizedSum Y ∘ rows := by
    funext ω j
    simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment, Function.comp_apply, Y, rows]
  change exitProbability μ (selfNormalizedSum X) Q = ∫ ω, f (rows ω) ∂μ
  calc
    _ = μ.real (rows ⁻¹' E) := by rw [exitProbability, hSample]; rfl
    _ = (Measure.pi laws).real E := by
      rw [← hMap]
      simp only [Measure.real, Measure.map_apply hRows hE]
    _ = ∫ x, f x ∂Measure.pi laws := (integral_envelopeRestorationKernelProbability laws T hE).symm
    _ = _ := by rw [← hMap, integral_map hRows.aemeasurable hf.aestronglyMeasurable]

theorem selfNormalized_exit_eq_integral_restorationKernel
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (T : ℝ) (Q : ClosedRectangle d) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let E := (selfNormalizedSum (fun (i : Fin n) (x : Fin n → Vector d) => x i) ⁻¹' Q.carrier)ᶜ
    exitProbability μ (selfNormalizedSum X) Q =
      ∫ ω, envelopeRestorationKernelProbability laws T E
        (observedTruncationMask T (fun i => X i ω), observedExceptionalArray T (fun i => X i ω)) ∂μ :=
  selfNormalized_exit_eq_integral_independent_restorationKernel h.measurable h.independent T Q

/-- The conditional full-sample rectangle exit on the original sample space. -/
def restoredEnvelopeConditionalExit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (T : ℝ) (Q : ClosedRectangle d)
    (ω : Ω) : ℝ :=
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let E := (selfNormalizedSum (fun (i : Fin n) (x : Fin n → Vector d) => x i) ⁻¹' Q.carrier)ᶜ
  envelopeRestorationKernelProbability laws T E
    (observedTruncationMask T (fun i => X i ω), observedExceptionalArray T (fun i => X i ω))

theorem measurable_restoredEnvelopeConditionalExit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (T : ℝ) (Q : ClosedRectangle d) :
    Measurable (restoredEnvelopeConditionalExit h T Q) := by
  let Y (i : Fin n) (x : Fin n → Vector d) := x i
  have hY : Measurable (selfNormalizedSum Y) := by
    have hEq : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) = Y := by
      funext i x
      simp [rawRetainedEnvelope, Y]
    rw [← hEq]
    exact measurable_selfNormalizedSum_rawRetainedEnvelope _
  have hE : MeasurableSet (selfNormalizedSum Y ⁻¹' Q.carrier)ᶜ :=
    (Q.measurableSet_carrier.preimage hY).compl
  have hRows : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ h.measurable
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  exact ((measurable_envelopeRestorationKernelProbability laws T hE).comp
    ((measurable_observedTruncationMask T).prodMk (measurable_observedExceptionalArray T))).comp hRows

/-- The relative restoration bound once the typical and rare conditional
brackets have been established for the actual discarded-data kernel. -/
theorem restoredEnvelope_relative_from_conditional_brackets
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {H c T q K t ε β η : ℝ}
    (hH : 1 ≤ H) (hc : 0 < c) (hc₁ : c ≤ 1) (hT : 0 < T) (hq : 1 < q) (hK : 0 ≤ K)
    (ht : 0 < t) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hβ : 0 ≤ β)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K)
    (hSmall : Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ 1)
    (Q : ClosedRectangle d) (hp : 0 < gaussianExitProbability h.gaussianTarget Q)
    {S : Set Ω} (hS : MeasurableSet S) (hBad : μ.real S ≤ gaussianExitProbability h.gaussianTarget Q * η)
    (hTypical : let Δ := envelopeRestorationSize X T ((1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)) c
      let p := gaussianExitProbability h.gaussianTarget Q
      ∀ ω, ω ∉ S → Δ ω ≤ 1 / 2 →
        (1 - ε) * Real.exp (-(t * Δ ω)) * p - β ≤ restoredEnvelopeConditionalExit h T Q ω ∧
          restoredEnvelopeConditionalExit h T Q ω ≤ (1 + ε) * Real.exp (t * Δ ω) * p + β)
    (hRare : let Δ := envelopeRestorationSize X T ((1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)) c
      let p := gaussianExitProbability h.gaussianTarget Q
      ∀ ω, ω ∉ S → 1 / 2 < Δ ω →
        restoredEnvelopeConditionalExit h T Q ω ≤ (1 + ε) * Real.exp (t * Δ ω) * p + β) :
    let p := gaussianExitProbability h.gaussianTarget Q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * K)
    |exitProbability μ (selfNormalizedSum X) Q / p - 1| ≤ ε + β / p + η +
      ((t + 4 * (Real.exp (t / 2) - 1)) * (4 * K / Real.sqrt c) +
        3 * ((Real.exp C - 1) / (1 - Real.exp (-(t / 2))))) * A := by
  let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
  let Δ := envelopeRestorationSize X T u c
  let p := gaussianExitProbability h.gaussianTarget Q
  let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
  let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * K)
  let f := restoredEnvelopeConditionalExit h T Q
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hf : Measurable f := measurable_restoredEnvelopeConditionalExit h T Q
  have hFBounds (ω : Ω) : 0 ≤ f ω ∧ f ω ≤ 1 := by
    unfold f restoredEnvelopeConditionalExit envelopeRestorationKernelProbability
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hu : 0 ≤ u := by unfold u; positivity
  have hΔM : Measurable Δ := by
    apply Finset.measurable_sum
    intro i _
    have hi := (h.measurable i).norm
    unfold envelopeRestorationWeight
    exact (measurable_const.ite
      (measurableSet_lt measurable_const (hi.const_mul u))
      ((hi.const_mul u).div_const _)).ite (measurableSet_lt measurable_const hi) measurable_const
  have hΔ₀ (ω : Ω) : 0 ≤ Δ ω := by
    apply Finset.sum_nonneg
    intro i _
    unfold envelopeRestorationWeight
    split_ifs <;> positivity
  have hExp : Integrable (fun ω => Real.exp (t * Δ ω)) μ :=
    (envelopeRestorationSize_mgf_le h hH hc hc₁ hT hq hK ht.le hMom hBudget).1
  have hΔInt : Integrable Δ μ := by
    apply (hExp.const_mul t⁻¹).mono' hΔM.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΔ₀ ω)]
      calc
        _ = t⁻¹ * (t * Δ ω) := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (t * Δ ω)])
          (inv_nonneg.mpr ht.le)
  have hMean : (∫ ω, Δ ω ∂μ) ≤ (4 * K / Real.sqrt c) * A :=
    envelopeRestorationSize_mean_le h hH hc hc₁ hT hq hK hMom hBudget
  have hRareMoment : (∫ ω in {ω | 1 / 2 < Δ ω}, Real.exp (t * Δ ω) ∂μ) ≤
      ((Real.exp C - 1) / (1 - Real.exp (-(t / 2)))) * A :=
    (envelopeRestorationSize_rare_bounds h hH hc hc₁ hT hq hK ht hMom hBudget hSmall).2
  change |exitProbability μ (selfNormalizedSum X) Q / p - 1| ≤ _
  rw [selfNormalized_exit_eq_integral_restorationKernel h T Q]
  refine (envelopeRestoration_average μ hf hΔM hS hFBounds hΔ₀ hΔInt hExp hp hp₁ hε hε₁ hβ ht.le
    hBad hMean hRareMoment hTypical hRare).trans_eq ?_
  ring

end

end ModerateDeviations
