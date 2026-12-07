import ModerateDeviations.TransitionMultiplicativeEndpoint
import ModerateDeviations.TransitionGaussianLogComparison

/-! Replacement, mean removal, and covariance removal for the saturated test. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

private theorem transition_integrable_positive_unit_test
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hPos : ∀ ω, 0 < f ω) (hOne : ∀ ω, f ω ≤ 1) :
    Integrable f μ ∧ 0 < ∫ ω, f ω ∂μ := by
  have hInt := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs, abs_of_pos (hPos ω)] using hOne ω)
  refine ⟨hInt, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hPos ω).le) hInt]
  have hSupport : Function.support f = Set.univ := Set.eq_univ_of_forall (fun ω => (hPos ω).ne')
  rw [hSupport, measure_univ]
  exact zero_lt_one

/-- A deterministic mean shift pays the same relative first-derivative
budget after integrating over any probability law. -/
theorem transition_test_meanShift_log_le
    {d : ℕ} (ν : Measure (Vector d)) [IsProbabilityMeasure ν]
    {F : Vector d → ℝ} {A₁ : ℝ} (hF : Differentiable ℝ F)
    (hPos : ∀ w, 0 < F w) (hOne : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w) (v : Vector d) :
    |Real.log ((∫ x, F (v + x) ∂ν) / (∫ x, F x ∂ν))| ≤ A₁ * ‖v‖ := by
  obtain ⟨hInt, hp⟩ := transition_integrable_positive_unit_test (μ := ν) hF.continuous.measurable hPos hOne
  obtain ⟨hShift, hp'⟩ := transition_integrable_positive_unit_test (μ := ν)
    (hF.continuous.comp (continuous_const.add continuous_id)).measurable
    (fun x => hPos (v + x)) (fun x => hOne (v + x))
  have hLo := integral_mono (hInt.const_mul (Real.exp (-(A₁ * ‖v‖)))) hShift
    (fun x => by simpa only [add_comm x v] using (transition_test_exp_bounds hF hPos h₁ x v).1)
  have hHi := integral_mono hShift (hInt.const_mul (Real.exp (A₁ * ‖v‖)))
    (fun x => by simpa only [add_comm x v] using (transition_test_exp_bounds hF hPos h₁ x v).2)
  rw [integral_const_mul] at hLo hHi
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← Real.log_exp (-(A₁ * ‖v‖))]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hp).mpr hLo)
  · rw [← Real.log_exp (A₁ * ‖v‖)]
    exact Real.log_le_log (div_pos hp' hp) ((div_le_iff₀ hp).mpr hHi)

/-- Combine the three log costs in the order used for the joint clipped
array. The last factor may have zero covariance in some coordinates. -/
theorem transition_clipped_jointLogComparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {D : Fin n → Ω → Vector d} {F : Vector d → ℝ} {A₁ A₂ A₃ t C₀ : ℝ}
    (hRows : BoundedIndependentHypotheses μ D t) (hF : ContDiff ℝ 3 F)
    (hPos : ∀ w, 0 < F w) (hOne : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, (∑ j : Fin d, |fderiv ℝ F w (Pi.single j 1)|) ≤ A₁ * F w)
    (h₂ : ∀ w, (∑ j : Fin d, ∑ k : Fin d,
      |iteratedFDeriv ℝ 2 F w (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)|) ≤ A₂ * F w)
    (h₃ : ∀ w, (∑ a : Fin 3 → Fin d,
      |iteratedFDeriv ℝ 3 F w (fun l => Pi.single (a l) 1)|) ≤ A₃ * F w)
    (hC₀ : A₁ * t ≤ C₀) (v : Vector d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (sumVector D)) :
    |Real.log ((∫ ω, F (v + sumVector D ω) ∂μ) / (∫ x, F x ∂gaussianLaw B))| ≤
      (5 * Real.exp (4 * C₀) / (6 * (1 - (Real.sqrt 2)⁻¹))) * A₃ *
        (∑ i, ∫ ω, ‖D i ω‖ ^ 3 ∂μ) + A₁ * ‖v‖ +
      A₂ * ‖fun j k => (B * B.transpose) j k - (A * A.transpose) j k‖ / 2 := by
  let M := ∫ ω, F (v + sumVector D ω) ∂μ
  let P := ∫ x, F (v + x) ∂gaussianLaw A
  let R := ∫ x, F x ∂gaussianLaw A
  let S := ∫ x, F x ∂gaussianLaw B
  have hD : Measurable (sumVector D) := by
    unfold sumVector
    exact Finset.measurable_sum _ (fun i _ => hRows.measurable i)
  have hMp : 0 < M := (transition_integrable_positive_unit_test
    (hF.continuous.measurable.comp (measurable_const.add hD))
    (fun ω => hPos (v + sumVector D ω)) (fun ω => hOne (v + sumVector D ω))).2
  have hPp : 0 < P := (transition_integrable_positive_unit_test (μ := gaussianLaw A)
    (hF.continuous.comp (continuous_const.add continuous_id)).measurable
    (fun x => hPos (v + x)) (fun x => hOne (v + x))).2
  have hRp : 0 < R := (transition_integrable_positive_unit_test (μ := gaussianLaw A)
    hF.continuous.measurable hPos hOne).2
  have hSp : 0 < S := (transition_integrable_positive_unit_test (μ := gaussianLaw B)
    hF.continuous.measurable hPos hOne).2
  have hRep := transitionMultiplicativeReplacement_of_coordinate_derivatives hRows
    hF hPos hOne h₁ h₃ hC₀ v A hA
  have hMean := transition_test_meanShift_log_le (gaussianLaw A) (hF.differentiable (by norm_num))
    hPos hOne (fun x => transition_fderiv_norm_le_of_coordinate_sum x (h₁ x)) v
  have hCov := gaussianLogExpectation_comparison F (hF.of_le (by decide)) hPos hOne h₁ h₂ A B 0
  simp only [zero_add] at hCov
  change |Real.log (M / S)| ≤ _
  have hLog : Real.log (M / S) = Real.log (M / P) + Real.log (P / R) - Real.log (S / R) := by
    rw [Real.log_div hMp.ne' hSp.ne', Real.log_div hMp.ne' hPp.ne', Real.log_div hPp.ne' hRp.ne',
      Real.log_div hSp.ne' hRp.ne']
    ring
  rw [hLog, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add hRep hMean)) hCov

end

end ModerateDeviations
