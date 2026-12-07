import ModerateDeviations.TransitionGaussianLogComparison

/-! Derivatives of translated tests under a fixed probability measure. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- A translation in one coordinate commutes with averaging a smooth test
when its corresponding coordinate derivative is globally bounded. -/
theorem transition_integral_shift_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 1 F) {L H : ℝ} (hB : ∀ x, ‖F x‖ ≤ L)
    (hD : ∀ x j, ‖fderiv ℝ F x (Pi.single j 1)‖ ≤ H)
    (W : Ω → Vector d) (hW : Measurable W) (j : Fin d) (x : Vector d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ z, F (x + r • (Pi.single j 1 : Vector d) + W z) ∂μ)
      (∫ z, fderiv ℝ F (x + t • (Pi.single j 1 : Vector d) + W z) (Pi.single j 1) ∂μ) t := by
  let e : Vector d := Pi.single j 1
  let f (r : ℝ) (z : Ω) := F (x + r • e + W z)
  let g (r : ℝ) (z : Ω) := fderiv ℝ F (x + r • e + W z) e
  have hPath (r : ℝ) : Measurable (fun z => x + r • e + W z) := measurable_const.add hW
  have hf (r : ℝ) : Measurable (f r) := hF.continuous.measurable.comp (hPath r)
  have hg : Measurable (g t) :=
    (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable.comp (hPath t))
  have hfInt : Integrable (f t) μ :=
    (integrable_const L).mono' (hf t).aestronglyMeasurable (ae_of_all _ fun z => hB (x + t • e + W z))
  have hDer (z : Ω) (r : ℝ) : HasDerivAt (fun t => f t z) (g r z) r := by
    have hLine : HasDerivAt (fun t : ℝ => x + t • e + W z) e r := by
      simpa only [one_smul] using (((hasDerivAt_id r).smul_const e).const_add x).add_const (W z)
    exact ((hF.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt r hLine
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ => H)
    (ε := 1) (F := f) (F' := g) (x₀ := t) zero_lt_one
    (Filter.Eventually.of_forall fun r => (hf r).aestronglyMeasurable) hfInt hg.aestronglyMeasurable
    (ae_of_all _ fun z r _ => hD (x + r • e + W z) j) (integrable_const _)
    (ae_of_all _ fun z r _ => hDer z r)
  exact h.2

/-- The derivative of a partial derivative agrees with the corresponding
coordinate contraction of the iterated Fréchet Hessian. -/
theorem transition_gaussianHessian_eq_fderiv {d : ℕ} {F : Vector d → ℝ} (hF : ContDiff ℝ 2 F)
    (x : Vector d) (j k : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j 1)) x (Pi.single k 1) =
      iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1) := by
  let e : Fin 1 → Vector d := fun _ => Pi.single j 1
  have hd := ((hF.differentiable_iteratedFDeriv (m := 1) (by norm_num)) x).hasFDerivAt
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vector d) ℝ e).hasFDerivAt.comp x hd
  change HasFDerivAt (fun y => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Vector d) ℝ e)
    (iteratedFDeriv ℝ 1 F y)) _ x at h
  simp only [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, e] at h
  rw [h.fderiv, iteratedFDeriv_succ_apply_left]
  simp [e]

/-- The mixed coordinate derivative can also be averaged under the same
boundedness hypotheses. -/
theorem transition_integral_shift_gradient_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} {F : Vector d → ℝ}
    (hF : ContDiff ℝ 2 F) {L H : ℝ}
    (hG : ∀ x j : _, ‖fderiv ℝ F x (Pi.single j 1)‖ ≤ L)
    (hH : ∀ (x : Vector d) (j k : Fin d),
      ‖iteratedFDeriv ℝ 2 F x (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)‖ ≤ H)
    (W : Ω → Vector d) (hW : Measurable W) (j k : Fin d) (x : Vector d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ z, fderiv ℝ F (x + r • (Pi.single k 1 : Vector d) + W z)
      (Pi.single j 1) ∂μ)
      (∫ z, iteratedFDeriv ℝ 2 F (x + t • (Pi.single k 1 : Vector d) + W z)
        (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1) ∂μ) t := by
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ F y (Pi.single j 1)) :=
    (hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hD (y : Vector d) (l : Fin d) :
      ‖fderiv ℝ (fun w => fderiv ℝ F w (Pi.single j 1)) y (Pi.single l 1)‖ ≤ H := by
    rw [transition_gaussianHessian_eq_fderiv hF]
    exact hH y j l
  simpa only [transition_gaussianHessian_eq_fderiv hF] using
    transition_integral_shift_hasDerivAt μ hg (fun y => hG y j) hD W hW k x t

end

end ModerateDeviations
