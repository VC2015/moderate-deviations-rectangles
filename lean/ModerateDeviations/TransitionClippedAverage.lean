import ModerateDeviations.TransitionClippedModel

/-! Averaging the conditional Gaussian comparison in Appendix D.3. -/

namespace ModerateDeviations

open MeasureTheory Set

noncomputable section

/-- The corridor comparison is relative to the conditional Gaussian
probability. Integrating that probability before comparing to the final
target preserves the relative budget. -/
theorem transition_clipped_relative_average_of_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f F : Ω → ℝ} (hf : Measurable f) (hF : Measurable F)
    (hf₁ : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hF₁ : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) {p θ E B D : ℝ}
    (hp : 0 < p) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hE : 0 ≤ E) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hExceptional : μ.real S ≤ B)
    (hConditional : ∀ᵐ ω ∂μ, ω ∉ S → |f ω - F ω| ≤ E * θ * F ω + B)
    (hGaussian : |(∫ ω, F ω ∂μ) / p - 1| ≤ D * (θ + B / p)) :
    |(∫ ω, f ω ∂μ) / p - 1| ≤ (E + D + E * D + 2) * (θ + B / p) := by
  let v := ∫ ω, F ω ∂μ
  let u := ∫ ω, f ω ∂μ
  let γ := θ + B / p
  have hγ : 0 ≤ γ := add_nonneg hθ (div_nonneg hB hp.le)
  have hfInt : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₁ ω).1] using (hf₁ ω).2)
  have hFInt : Integrable F μ := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hF₁ ω).1] using (hF₁ ω).2)
  have hErrorInt : Integrable (fun ω => |f ω - F ω|) μ := (hfInt.sub hFInt).abs
  have hLocalInt : Integrable (fun ω => E * θ * F ω + B + S.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((hFInt.const_mul (E * θ)).add (integrable_const B)).add ((integrable_const (1 : ℝ)).indicator hS)
  have hDom : ∀ᵐ ω ∂μ, |f ω - F ω| ≤ E * θ * F ω + B + S.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hConditional] with ω hLocal
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      have hDiff : |f ω - F ω| ≤ 1 := abs_le.mpr ⟨by linarith only [(hf₁ ω).1, (hF₁ ω).2],
        by linarith only [(hf₁ ω).2, (hF₁ ω).1]⟩
      exact hDiff.trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg (mul_nonneg hE hθ) (hF₁ ω).1) hB))
    · rw [indicator_of_not_mem hω, add_zero]
      exact hLocal hω
  have hAbs : |u - v| ≤ E * θ * v + 2 * B := by
    dsimp only [u, v]
    rw [← integral_sub hfInt hFInt]
    refine (abs_integral_le_integral_abs (f := fun ω => f ω - F ω)).trans ?_
    have h := integral_mono_ae hErrorInt hLocalInt hDom
    have hDomInt : (∫ ω, E * θ * F ω + B + S.indicator (fun _ => (1 : ℝ)) ω ∂μ) =
        E * θ * (∫ ω, F ω ∂μ) + B + μ.real S := by
      have hFirst : Integrable (fun ω => E * θ * F ω + B) μ :=
        (hFInt.const_mul (E * θ)).add (integrable_const B)
      rw [integral_add hFirst ((integrable_const (1 : ℝ)).indicator hS),
        integral_add (hFInt.const_mul (E * θ)) (integrable_const B), integral_const_mul,
        integral_const, integral_indicator_const _ hS]
      simp only [measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_one, one_mul]
    rw [hDomInt] at h
    exact h.trans (by linarith only [hExceptional])
  have hV : v / p ≤ 1 + D * γ := by linarith only [(abs_le.mp hGaussian).2]
  have hDiff : |u / p - v / p| ≤ E * θ * (v / p) + 2 * (B / p) := by
    rw [← sub_div, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hAbs hp.le).trans_eq (by ring)
  have hMain : E * θ * (v / p) ≤ E * θ + E * D * γ := by
    have h := mul_le_mul_of_nonneg_left hV (mul_nonneg hE hθ)
    have h' := mul_le_mul_of_nonneg_right hθ₁ (mul_nonneg (mul_nonneg hE hD) hγ)
    calc
      _ ≤ E * θ * (1 + D * γ) := h
      _ = E * θ + θ * (E * D * γ) := by ring
      _ ≤ _ := by simpa only [one_mul] using add_le_add_left h' (E * θ)
  have hθγ : θ ≤ γ := le_add_of_nonneg_right (div_nonneg hB hp.le)
  have hBγ : B / p ≤ γ := le_add_of_nonneg_left hθ
  change |u / p - 1| ≤ (E + D + E * D + 2) * γ
  rw [show u / p - 1 = (u / p - v / p) + (v / p - 1) by ring]
  calc
    _ ≤ |u / p - v / p| + |v / p - 1| := abs_add_le _ _
    _ ≤ E * θ * (v / p) + 2 * (B / p) + D * γ := add_le_add hDiff hGaussian
    _ ≤ (E * γ + E * D * γ) + 2 * γ + D * γ :=
      add_le_add_right (add_le_add (hMain.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hθγ hE) _))
        (mul_le_mul_of_nonneg_left hBγ (by norm_num))) _
    _ = _ := by ring

theorem transition_clipped_relative_average
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f F : Ω → ℝ} (hf : Measurable f) (hF : Measurable F)
    (hf₁ : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hF₁ : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) {p θ E B D : ℝ}
    (hp : 0 < p) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hE : 0 ≤ E) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hExceptional : μ.real S ≤ B)
    (hConditional : ∀ ω ∉ S, |f ω - F ω| ≤ E * θ * F ω + B)
    (hGaussian : |(∫ ω, F ω ∂μ) / p - 1| ≤ D * (θ + B / p)) :
    |(∫ ω, f ω ∂μ) / p - 1| ≤ (E + D + E * D + 2) * (θ + B / p) :=
  transition_clipped_relative_average_of_ae μ hf hF hf₁ hF₁ hS hp hθ hθ₁ hE hB hD
    hExceptional (ae_of_all μ hConditional) hGaussian

end

end ModerateDeviations
