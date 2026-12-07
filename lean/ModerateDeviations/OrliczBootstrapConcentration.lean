import ModerateDeviations.OrliczBootstrapPopulation
import ModerateDeviations.OrliczSecondMoment

/-! Concentration for the empirical variances of the hard-truncated sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {K γ τ u : ℝ} {X : Fin n → Ω → Vector d}

/-- Bernstein concentration around the actual hard-truncated second moment. -/
theorem hardClipped_empiricalSecondMoment_coordinate_tail (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (hτ : 0 ≤ τ) (hu : 0 < u) (j : Fin d) :
    let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
    μ.real {ω | orliczClippedSquareRadius n K τ u <
      |empiricalSecondMoment Y ω j - hardMultiplierClippedMoment μ τ X j j|} ≤ 2 * Real.exp (-u) := by
  have hDom (x : ℝ) : |multiplierHardTruncate τ x| ≤ |x| := by
    unfold multiplierHardTruncate
    split_ifs
    · exact le_rfl
    · simp
  have hTail := orliczBoundedSquare_coordinate_tail h hX hγ (multiplierHardTruncate τ)
    (measurable_multiplierHardTruncate τ) (abs_multiplierHardTruncate_le hτ) hDom hu j
  let Q : Fin n → Ω → ℝ := fun i ω => multiplierHardTruncate τ (X i ω j) ^ 2
  let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
  have hId (ω : Ω) : empiricalSecondMoment Y ω j - hardMultiplierClippedMoment μ τ X j j =
      (1 / (n : ℝ)) * ∑ i, (Q i ω - ∫ w, Q i w ∂μ) := by
    simp only [empiricalSecondMoment, hardMultiplierClippedMoment_apply, ← pow_two, Y,
      hardTruncatedMultiplierSample, Q, ← mul_sub, ← Finset.sum_sub_distrib]
  change μ.real {ω | orliczClippedSquareRadius n K τ u <
    |empiricalSecondMoment Y ω j - hardMultiplierClippedMoment μ τ X j j|} ≤ _
  simp_rw [hId]
  exact hTail

/-- The clipped empirical variance floor needed by the conditional
sign comparison, with the exact population loss at the log cutoff. -/
theorem hardClipped_empiricalSecondMoment_floor_tail (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hu : 0 < u)
    (hSmall : orliczClippedSquareRadius n K (orliczClipThreshold K γ (16 * dimensionLog n)) u +
      16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹ ≤ 1 / 2) :
    let τ := orliczClipThreshold K γ (16 * dimensionLog n)
    let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
    μ.real {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ≤ 2 * (d : ℝ) * Real.exp (-u) := by
  let τ := orliczClipThreshold K γ (16 * dimensionLog n)
  let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
  let E (j : Fin d) := {ω | orliczClippedSquareRadius n K τ u <
    |empiricalSecondMoment Y ω j - hardMultiplierClippedMoment μ τ X j j|}
  have hτ : 0 ≤ τ := orliczClipThreshold_nonneg hK
    (mul_nonneg (by norm_num) (zero_le_one.trans
      (log_exp_mul_nat_ge_one ((by decide : 1 ≤ 2).trans h.sampleSize))))
  have hSet : {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ⊆ ⋃ j, E j := by
    rintro ω ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hDiag := (hardMultiplierClippedMoment_diag_at_log_cutoff h hX hγ j).1
    change 1 - 16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹ ≤
      hardMultiplierClippedMoment μ τ X j j at hDiag
    change orliczClippedSquareRadius n K τ u +
      16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹ ≤ 1 / 2 at hSmall
    change orliczClippedSquareRadius n K τ u <
      |empiricalSecondMoment Y ω j - hardMultiplierClippedMoment μ τ X j j|
    have hRad : 0 ≤ orliczClippedSquareRadius n K τ u := by
      unfold orliczClippedSquareRadius
      positivity
    rw [abs_of_neg (by linarith only [hSmall, hDiag, hj, hRad])]
    linarith only [hSmall, hDiag, hj]
  calc
    _ ≤ μ.real (⋃ j, E j) := measureReal_mono hSet
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin d, 2 * Real.exp (-u) := Finset.sum_le_sum (fun j _ =>
      hardClipped_empiricalSecondMoment_coordinate_tail h hX hγ hτ hu j)
    _ = _ := by simp [nsmul_eq_mul]; ring

end

end ModerateDeviations
