import ModerateDeviations.Model
import ModerateDeviations.Sharpness

/-! Numerator and envelope identities for the Bernoulli activation model. -/

namespace ModerateDeviations

open RectangleCLT MeasureTheory
open scoped BigOperators

noncomputable section

/-- The shared inactive term and the active signed term in a weighted
activation numerator. The weights can be either all ones or multipliers. -/
theorem activation_weighted_sum {n : ℕ} (active : Fin n → Bool)
    (commonSign localSign weight : Fin n → ℝ) (a : ℝ) :
    (∑ i, weight i * activatedCoordinate (active i) (commonSign i) a (localSign i)) =
      (∑ i ∈ Finset.univ.filter (fun i => active i = false), weight i * commonSign i) +
        a * ∑ i ∈ Finset.univ.filter (fun i => active i = true), weight i * localSign i := by
  rw [Finset.mul_sum]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : active i <;> simp [activatedCoordinate, h, mul_left_comm]

/-- If every active sign pattern occurs among the columns, the largest
weighted numerator is the shared term plus the sum of absolute active
weights. This applies pointwise to every realization of the multipliers. -/
theorem activation_weighted_max_eq {n d : ℕ} (hd : 0 < d) (active : Fin n → Bool)
    (commonSign weight : Fin n → ℝ) (localSign : Fin n → Fin d → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hLocal : ∀ i j, localSign i j ^ 2 = 1)
    (hPatterns : ∀ p : Fin n → Bool, ∃ j, ∀ i, active i = true →
      localSign i j = if p i then 1 else -1) :
    oneSidedMaximum hd
        (fun j => ∑ i, weight i * activatedCoordinate (active i) (commonSign i) a (localSign i j)) =
      (∑ i ∈ Finset.univ.filter (fun i => active i = false), weight i * commonSign i) +
        a * ∑ i ∈ Finset.univ.filter (fun i => active i = true), |weight i| := by
  classical
  let S := Finset.univ.filter (fun i => active i = true)
  let I := ∑ i ∈ Finset.univ.filter (fun i => active i = false), weight i * commonSign i
  have hSplit (j : Fin d) : (∑ i, weight i *
      activatedCoordinate (active i) (commonSign i) a (localSign i j)) =
        I + a * ∑ i ∈ S, weight i * localSign i j :=
    activation_weighted_sum active commonSign (fun i => localSign i j) weight a
  unfold oneSidedMaximum
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    rw [hSplit j]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ ha
    apply Finset.sum_le_sum
    intro i _
    have hAbs : |localSign i j| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, hLocal i j, Real.sqrt_one]
    simpa only [abs_mul, hAbs, mul_one] using le_abs_self (weight i * localSign i j)
  · obtain ⟨j, hj⟩ := hPatterns (fun i => decide (0 ≤ weight i))
    have hSum : ∑ i ∈ S, weight i * localSign i j = ∑ i ∈ S, |weight i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hj i (Finset.mem_filter.mp hi).2]
      by_cases h : 0 ≤ weight i
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    have hUpper := Finset.le_sup'
      (fun j => ∑ i, weight i * activatedCoordinate (active i) (commonSign i) a (localSign i j))
      (Finset.mem_univ j)
    rwa [hSplit j, hSum] at hUpper

/-- In a positive dimension the envelope of an activation row depends only
on whether it was activated, even when the amplitude is zero. -/
theorem activationRow_norm {d : ℕ} (hd : 0 < d) (active : Bool)
    {common a : ℝ} (localSign : Fin d → ℝ) (hCommon : common ^ 2 = 1)
    (hLocal : ∀ j, localSign j ^ 2 = 1) :
    ‖(fun j : Fin d => activatedCoordinate active common a (localSign j))‖ =
      if active then |a| else 1 := by
  let v : Vector d := fun j => activatedCoordinate active common a (localSign j)
  let b : ℝ := if active then |a| else 1
  have hB : 0 ≤ b := by cases active <;> simp [b]
  have hAt (j : Fin d) : ‖v j‖ = b := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, activatedCoordinate_sq active hCommon (hLocal j)]
    cases active <;> simp [b, Real.sqrt_sq_eq_abs]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun j => (hAt j).le)
  · simpa only [hAt] using norm_le_pi_norm v ⟨0, hd⟩

/-- An exact expectation for any function of the standardized envelope.
This applies to the finite moment and Orlicz moment in the sharpness example. -/
theorem activationRow_integral_envelope {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (hd : 0 < d)
    (active : Ω → Bool) (hActive : Measurable active)
    (common : Ω → ℝ) (sign : Ω → Fin d → ℝ) (a σ : ℝ) (hσ : 0 < σ)
    (hCommon : ∀ ω, common ω ^ 2 = 1) (hSign : ∀ ω j, sign ω j ^ 2 = 1)
    (f : ℝ → ℝ) :
    let p := μ.real {ω | active ω = true}
    (∫ ω, f ‖(σ⁻¹ : ℝ) •
      (fun j : Fin d => activatedCoordinate (active ω) (common ω) a (sign ω j))‖ ∂μ) =
        (1 - p) * f (1 / σ) + p * f (|a| / σ) := by
  let E : Set Ω := {ω | active ω = true}
  have hE : MeasurableSet E := hActive (measurableSet_singleton true)
  have hNorm (ω : Ω) :
      ‖(σ⁻¹ : ℝ) • (fun j : Fin d => activatedCoordinate (active ω)
        (common ω) a (sign ω j))‖ = if active ω then |a| / σ else 1 / σ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ),
      activationRow_norm hd _ _ (hCommon ω) (hSign ω)]
    cases active ω <;> simp [div_eq_mul_inv, mul_comm]
  have hMix (ω : Ω) :
      f (if active ω then |a| / σ else 1 / σ) =
        Eᶜ.indicator (fun _ => f (1 / σ)) ω + E.indicator (fun _ => f (|a| / σ)) ω := by
    cases hh : active ω <;> simp [E, hh]
  simp_rw [hNorm, hMix]
  rw [MeasureTheory.integral_add ((MeasureTheory.integrable_const _).indicator hE.compl)
      ((MeasureTheory.integrable_const _).indicator hE),
    MeasureTheory.integral_indicator hE.compl, MeasureTheory.integral_indicator hE]
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul,
    MeasureTheory.measureReal_compl hE, MeasureTheory.measureReal_univ_eq_one, E]

end

end ModerateDeviations
