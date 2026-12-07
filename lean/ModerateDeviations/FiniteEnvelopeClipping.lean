import ModerateDeviations.Model
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Whole-row clipping at the envelope cutoff in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- Retain the entire observation if its sup norm fits the envelope cutoff. -/
def envelopeClippedObservation {d : ℕ} (τ : ℝ) (x : Vector d) : Vector d :=
  if ‖x‖ ≤ τ then x else 0

theorem measurable_envelopeClippedObservation {d : ℕ} (τ : ℝ) :
    Measurable (envelopeClippedObservation (d := d) τ) :=
  Measurable.piecewise (measurableSet_le measurable_id.norm measurable_const)
    measurable_id measurable_const

theorem norm_envelopeClippedObservation_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (x : Vector d) : ‖envelopeClippedObservation τ x‖ ≤ τ := by
  by_cases hx : ‖x‖ ≤ τ
  · simp [envelopeClippedObservation, hx]
  · simpa [envelopeClippedObservation, hx] using hτ

/-- The empirical squared norm of the observations excluded by whole-row clipping. -/
def finiteEnvelopeBridgeResidual {n d : ℕ} (τ : ℝ) (sample : Fin n → Vector d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, if τ < ‖sample i‖ then ‖sample i‖ ^ 2 else 0

theorem finiteEnvelopeBridgeResidual_nonneg {n d : ℕ} (τ : ℝ) (sample : Fin n → Vector d) :
    0 ≤ finiteEnvelopeBridgeResidual τ sample := by
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg (fun i _ => by split <;> positivity)

/-- The power of the observation envelope on discarded observations. -/
def envelopeTailPower {d : ℕ} (τ r : ℝ) (x : Vector d) : ℝ :=
  if τ < ‖x‖ then ‖x‖ ^ r else 0

theorem measurable_envelopeTailPower {d : ℕ} (τ r : ℝ) :
    Measurable (envelopeTailPower (d := d) τ r) :=
  Measurable.piecewise (measurableSet_lt measurable_const measurable_id.norm)
    (measurable_id.norm.pow_const r) measurable_const

theorem envelopeTailPower_nonneg {d : ℕ} (τ r : ℝ) (x : Vector d) :
    0 ≤ envelopeTailPower τ r x := by
  unfold envelopeTailPower
  split <;> positivity

theorem envelopeTailPower_le {d : ℕ} {τ s q : ℝ} (hτ : 0 < τ) (hsq : s ≤ q)
    (x : Vector d) :
    envelopeTailPower τ s x ≤ τ ^ (s - q) * ‖x‖ ^ q := by
  by_cases hx : τ < ‖x‖
  · have hx0 := hτ.trans hx
    rw [envelopeTailPower, if_pos hx, show s - q = -(q - s) by ring, Real.rpow_neg hτ.le,
      ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hτ _)]
    calc
      _ ≤ ‖x‖ ^ s * ‖x‖ ^ (q - s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hx.le (sub_nonneg.mpr hsq))
          (Real.rpow_nonneg hx0.le _)
      _ = ‖x‖ ^ q := by rw [← Real.rpow_add hx0]; congr 1; ring
  · rw [envelopeTailPower, if_neg hx]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ}
    {X : Fin n → Ω → Vector d} {τ s q K : ℝ}

/-- The average discarded envelope moment in Appendix E. -/
def envelopeTailMoment (μ : Measure Ω) (X : Fin n → Ω → Vector d) (τ r : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ∫ ω, envelopeTailPower τ r (X i ω) ∂μ

theorem envelopeTailMoment_nonneg (μ : Measure Ω) (X : Fin n → Ω → Vector d) (τ r : ℝ) :
    0 ≤ envelopeTailMoment μ X τ r :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => envelopeTailPower_nonneg τ r (X i ω))))

theorem integrable_envelopeTailPower (hX : ∀ i, Measurable (X i)) (hτ : 0 < τ) (hsq : s ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) (i : Fin n) :
    Integrable (fun ω => envelopeTailPower τ s (X i ω)) μ := by
  refine ((hMom i).const_mul (τ ^ (s - q))).mono'
    ((measurable_envelopeTailPower τ s).comp (hX i)).aestronglyMeasurable ?_
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (envelopeTailPower_nonneg τ s (X i ω))]
    exact envelopeTailPower_le hτ hsq (X i ω))

theorem envelopeTailMoment_le (hX : ∀ i, Measurable (X i)) (hτ : 0 < τ) (hsq : s ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : (n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    envelopeTailMoment μ X τ s ≤ K * τ ^ (s - q) := by
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, τ ^ (s - q) * ‖X i ω‖ ^ q ∂μ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
        integral_mono (integrable_envelopeTailPower hX hτ hsq hMom i)
          ((hMom i).const_mul _) (fun ω => envelopeTailPower_le hτ hsq (X i ω))))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖X i ω‖ ^ q ∂μ)) * τ ^ (s - q) := by
      simp_rw [integral_const_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg hτ.le _)

theorem integrable_finiteEnvelopeBridgeResidual (hX : ∀ i, Measurable (X i)) (hτ : 0 < τ)
    (hq : 2 ≤ q) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    Integrable (fun ω => finiteEnvelopeBridgeResidual τ (fun i => X i ω)) μ := by
  simp only [finiteEnvelopeBridgeResidual, ← Real.rpow_two]
  exact (integrable_finset_sum Finset.univ (fun i _ =>
    integrable_envelopeTailPower hX hτ hq hMom i)).const_mul _

theorem integral_finiteEnvelopeBridgeResidual (hX : ∀ i, Measurable (X i)) (hτ : 0 < τ)
    (hq : 2 ≤ q) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    (∫ ω, finiteEnvelopeBridgeResidual τ (fun i => X i ω) ∂μ) =
      envelopeTailMoment μ X τ 2 := by
  change (∫ ω, (n : ℝ)⁻¹ * ∑ i, if τ < ‖X i ω‖ then ‖X i ω‖ ^ 2 else 0 ∂μ) = _
  simp only [← Real.rpow_two]
  change (∫ ω, (n : ℝ)⁻¹ * ∑ i, envelopeTailPower τ 2 (X i ω) ∂μ) = _
  rw [integral_const_mul, integral_finset_sum _ (fun i _ =>
    integrable_envelopeTailPower hX hτ hq hMom i)]
  rfl

theorem integrable_sqrt_finiteEnvelopeBridgeResidual [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hτ : 0 < τ) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    Integrable (fun ω => Real.sqrt (finiteEnvelopeBridgeResidual τ (fun i => X i ω))) μ := by
  let F := fun ω => finiteEnvelopeBridgeResidual τ (fun i => X i ω)
  have hF := integrable_finiteEnvelopeBridgeResidual hX hτ hq hMom
  refine ((integrable_const (1 : ℝ)).add hF).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable) ?_
  apply ae_of_all _
  intro ω
  change ‖Real.sqrt (F ω)‖ ≤ 1 + F ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hF0 : 0 ≤ F ω := finiteEnvelopeBridgeResidual_nonneg _ _
  nlinarith only [Real.sq_sqrt hF0, sq_nonneg (Real.sqrt (F ω) - 1 / 2)]

theorem integral_sqrt_finiteEnvelopeBridgeResidual_le [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hτ : 0 < τ) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    (∫ ω, Real.sqrt (finiteEnvelopeBridgeResidual τ (fun i => X i ω)) ∂μ) ≤
      Real.sqrt (envelopeTailMoment μ X τ 2) := by
  let F := fun ω => finiteEnvelopeBridgeResidual τ (fun i => X i ω)
  have hF := integrable_finiteEnvelopeBridgeResidual hX hτ hq hMom
  have hS := integrable_sqrt_finiteEnvelopeBridgeResidual hX hτ hq hMom
  have hc : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := by
    rw [show Real.sqrt = (fun x : ℝ => x ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
    exact
      Real.concaveOn_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hh := hc.le_map_integral (f := F) Real.continuous_sqrt.continuousOn isClosed_Ici
    (ae_of_all _ (fun ω => finiteEnvelopeBridgeResidual_nonneg τ (fun i => X i ω))) hF hS
  exact hh.trans_eq (congrArg Real.sqrt (integral_finiteEnvelopeBridgeResidual hX hτ hq hMom))

end

end ModerateDeviations
