import ModerateDeviations.BoundedContrastNorms
import ModerateDeviations.MultiplierConcentrationTransfer

/-! A single measurable data event supplies the corrected factors of Appendix B. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

private theorem measurable_multiplierLaw_covariance_entry {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (X : Fin n → Ω → Vector d) (hX : ∀ i, Measurable (X i))
    (centered : Bool) (j l : Fin d) :
    Measurable (fun ω => covariance (multiplierLaw centered false (fun i => X i ω)) id j l) := by
  have hEntry (ω : Ω) : covariance (multiplierLaw centered false (fun i => X i ω)) id j l =
      ∑ i, multiplierCoefficients centered false (fun k => X k ω) j i *
        multiplierCoefficients centered false (fun k => X k ω) l i := by
    rw [multiplierLaw_covariance, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
  simp_rw [hEntry]
  exact Finset.measurable_sum _ (fun i _ =>
    (measurable_multiplierCoefficient centered false X hX j i).mul
      (measurable_multiplierCoefficient centered false X hX l i))

private theorem measurable_sampleContrastVariance_multiplierLaw {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (X : Fin n → Ω → Vector d) (hX : ∀ i, Measurable (X i))
    (centered : Bool) (v : Fin d × Fin d) :
    Measurable (fun ω => sampleContrastVariance (covariance
      (multiplierLaw centered false (fun i => X i ω)) id) v) := by
  by_cases hEq : v.1 = v.2
  · simpa only [sampleContrastVariance, if_pos hEq] using
      measurable_multiplierLaw_covariance_entry X hX centered v.1 v.1
  · simp only [sampleContrastVariance, if_neg hEq, signedPairVariance]
    exact ((measurable_multiplierLaw_covariance_entry X hX centered _ _).add
      (measurable_multiplierLaw_covariance_entry X hX centered _ _)).add
      (measurable_const.mul ((measurable_multiplierLaw_covariance_entry X hX centered _ _).add
        (measurable_multiplierLaw_covariance_entry X hX centered _ _)))

private theorem signedPairVariance_swap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (j l : Fin d) : signedPairVariance M s j l = signedPairVariance M s l j := by
  unfold signedPairVariance
  ring

/-- Under a bounded envelope, a common measurable event supplies the corrected
factors and coupling radius for all four conditional multiplier laws. -/
theorem Observations.corrected_multiplier_factor_event_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B c u : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hc₁ : c ≤ 1) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hSmall : 6 * ((2 * (8 * B + 304 * B ^ 2) + 1) *
      Real.sqrt (signedContrastLogScale d u / (n : ℝ))) ≤ 1 / 2) :
    let ε := 6 * ((2 * (8 * B + 304 * B ^ 2) + 1) *
      Real.sqrt (signedContrastLogScale d u / (n : ℝ)))
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∃ C : Bool → Matrix (Fin d) (Fin n) ℝ,
        (∀ (centered : Bool) j, (C centered * (C centered).transpose) j j = 1) ∧
        (∀ (centered standardized : Bool) j,
          (∑ i, (multiplierCoefficients centered standardized (fun k => X k ω) j i - C centered j i) ^ 2)
            ≤ (4 * ε) ^ 2) ∧
        (∀ centered, SignedContrastError (C centered * (C centered).transpose) (correlation μ X)
          (56 * ε / c)) := by
  let δ := Real.sqrt (signedContrastLogScale d u / (n : ℝ))
  let K := 8 * B + 304 * B ^ 2
  let A := h.gaussianFactor
  let R := correlation μ X
  let S (centered : Bool) (ω : Ω) := covariance (multiplierLaw centered false (fun i => X i ω)) id
  let threshold (v : Fin d × Fin d) := K * (Real.sqrt (sampleContrastVariance R v) * δ + δ ^ 2)
  let E : Set Ω := {ω | ∀ (centered : Bool) v,
    |sampleContrastVariance (S centered ω) v - sampleContrastVariance R v| ≤ threshold v}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ centered : Bool, ⋂ v : Fin d × Fin d, {ω |
      |sampleContrastVariance (S centered ω) v - sampleContrastVariance R v| ≤ threshold v} by
        ext ω
        simp only [E, Set.mem_setOf_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun centered => MeasurableSet.iInter fun v =>
      measurableSet_le ((measurable_sampleContrastVariance_multiplierLaw X h.measurable centered v).sub_const
        (sampleContrastVariance R v)).abs measurable_const
  have hBad : μ.real Eᶜ ≤ 2 * Real.exp (-u) :=
    h.multiplier_sampleContrast_tail_coordinate_envelope hB hu hL hEnvelope
  have hProb : 1 - 2 * Real.exp (-u) ≤ μ.real E := by
    rw [measureReal_compl hE, measureReal_univ_eq_one] at hBad
    linarith
  refine ⟨E, hE, hProb, ?_⟩
  intro ω hω
  have hAt (centered : Bool) (v : Fin d × Fin d) :
      |sampleContrastVariance (S centered ω) v - sampleContrastVariance R v| ≤ threshold v :=
    hω centered v
  have hDiag (centered : Bool) (j : Fin d) : |S centered ω j j - 1| ≤ K * (δ + δ ^ 2) := by
    simpa [threshold, sampleContrastVariance, R, h.correlation_diagonal] using hAt centered (j, j)
  have hPlus (centered : Bool) (j l : Fin d) (hjl : j ≠ l) :
      |signedPairVariance (S centered ω) 1 j l - signedPairVariance R 1 j l| ≤
        K * (Real.sqrt (signedPairVariance R 1 j l) * δ + δ ^ 2) := by
    have hSorted {i k : Fin d} (hik : i < k) :
        |signedPairVariance (S centered ω) 1 i k - signedPairVariance R 1 i k| ≤
          K * (Real.sqrt (signedPairVariance R 1 i k) * δ + δ ^ 2) := by
      simpa [threshold, sampleContrastVariance, hik.ne, hik] using hAt centered (i, k)
    rcases lt_or_gt_of_ne hjl with hlt | hgt
    · exact hSorted hlt
    · rw [signedPairVariance_swap (S centered ω) 1 j l, signedPairVariance_swap R 1 j l]
      exact hSorted hgt
  have hGram : A * A.transpose = R := h.gaussianFactor_covariance
  have hResult := exists_corrected_multiplier_factors_of_raw_variance_bounds h.sampleSize A (fun i => X i ω)
    hc hc₁ (by dsimp only [K]; positivity : 0 ≤ K) (Real.sqrt_nonneg _) hSmall
    (fun j => by rw [hGram]; exact h.correlation_diagonal j)
    (fun j l hjl => by rw [hGram]; exact hGap j l hjl)
    hDiag (fun centered j l hjl => by rw [hGram]; exact hPlus centered j l hjl)
  simpa only [hGram] using hResult

end

end ModerateDeviations
