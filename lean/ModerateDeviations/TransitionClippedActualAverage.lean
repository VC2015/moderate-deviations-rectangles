import ModerateDeviations.TransitionInnerClippingKernel

/-! Relative averaging on the actual independent clipped sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set

noncomputable section

/-- A relative fixed-mask comparison and a comparison of its mean jointly
bound the original clipped self-normalized exit. Only positive observed
masks are needed in the conditional comparison. -/
theorem transition_clipped_relative_of_actual_averages
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    (hP : P = fun i => μ.map (Y i)) (h : ℝ) (Q : ClosedRectangle d)
    {F : Ω → ℝ} (hF : Measurable F) (hF₁ : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) {p θ E B D : ℝ}
    (hp : 0 < p) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hE : 0 ≤ E) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hExceptional : μ.real S ≤ B)
    (hConditional : ∀ ω ∉ S,
      let y : Fin n → Vector d := fun i => Y i ω
      let mask := transitionInnerObservedMask P h y
      transitionInnerMaskWeight P h mask ≠ 0 →
      |exitProbability (conditionalGoodProductLaw P h)
        (selfNormalizedSum (fun i g => selectConditionalArrays mask (y, g) i)) Q - F ω| ≤
        E * θ * F ω + B)
    (hGaussian : |(∫ ω, F ω ∂μ) / p - 1| ≤ D * (θ + B / p)) :
    |exitProbability μ (selfNormalizedSum Y) Q / p - 1| ≤ (E + D + E * D + 2) * (θ + B / p) := by
  let rows (ω : Ω) (i : Fin n) := Y i ω
  let tag (y : Fin n → Vector d) := (transitionInnerObservedMask P h y, y)
  let W (i : Fin n) (y : Fin n → Vector d) := y i
  let R := (selfNormalizedSum W ⁻¹' Q.carrier)ᶜ
  let f := (fun z : (Fin n → Bool) × (Fin n → Vector d) =>
    transitionInnerKernelProbability P h R z.1 z.2) ∘ tag ∘ rows
  have hRows : Measurable rows := measurable_pi_lambda _ hY
  have hTag : Measurable tag := (measurable_transitionInnerObservedMask P h).prodMk measurable_id
  have hR : MeasurableSet R := by
    have hId : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) = W := by
      funext i y
      simp [rawRetainedEnvelope, W]
    dsimp only [R]
    rw [← hId]
    exact (Q.measurableSet_carrier.preimage (measurable_selfNormalizedSum_rawRetainedEnvelope _)).compl
  have hf : Measurable f := (measurable_transitionInnerKernelProbability P h hR).comp (hTag.comp hRows)
  have hf₁ (ω : Ω) : 0 ≤ f ω ∧ f ω ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hMap : μ.map rows = Measure.pi P := by
    rw [hP]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).mp hInd
  have hObserved : ∀ᵐ ω ∂μ, transitionInnerMaskWeight P h (transitionInnerObservedMask P h (rows ω)) ≠ 0 := by
    have hh : ∀ᵐ y ∂μ.map rows, transitionInnerMaskWeight P h (transitionInnerObservedMask P h y) ≠ 0 := by
      rw [hMap]
      exact transitionInnerObservedMask_weight_ne_zero_ae P h
    exact ae_of_ae_map hRows.aemeasurable hh
  have hLocal : ∀ᵐ ω ∂μ, ω ∉ S → |f ω - F ω| ≤ E * θ * F ω + B := by
    filter_upwards [hObserved] with ω hω hOutside
    let mask := transitionInnerObservedMask P h (rows ω)
    have hEq : f ω = exitProbability (conditionalGoodProductLaw P h)
        (selfNormalizedSum (fun i g => selectConditionalArrays mask (rows ω, g) i)) Q := by
      change transitionInnerKernelProbability P h R mask (rows ω) = _
      rw [transitionInnerKernelProbability_eq_goodLaw P h hR mask hω (rows ω)]
      rfl
    rw [hEq]
    exact hConditional ω hOutside hω
  have hReconstruct : exitProbability μ (selfNormalizedSum Y) Q = ∫ ω, f ω ∂μ :=
    transitionInner_selfNormalized_exit_eq_integral P Y hY hInd hP h Q
  rw [hReconstruct]
  exact transition_clipped_relative_average_of_ae μ hf hF hf₁ hF₁ hS hp hθ hθ₁ hE hB hD
    hExceptional hLocal hGaussian

end

end ModerateDeviations
