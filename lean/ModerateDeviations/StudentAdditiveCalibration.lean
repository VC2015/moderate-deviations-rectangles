import ModerateDeviations.StudentCalibration

/-! The additive comparison guarantee for the same-sample Student penalty. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT
open scoped Topology

noncomputable section

/-- Uniform additive sampling and conditional errors give an additive
upper size guarantee for an actual same-sample Gaussian multiplier quantile.
One exceptional probability covers the conditional comparison. -/
theorem same_sample_absolute_additive_size_upper
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 0 < d) (G : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (G * G.transpose) j j = 1)
    (score : Ω → Vector d) (sample : Ω → Fin n → Vector d) (bad : Set Ω)
    {α δ r β : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hLevel : α + δ < 1 / 2)
    (hBad : μ.real bad ≤ β)
    (hSampling : ∀ x > 0,
      |maximumExit .absolute μ score x - maximumExit .absolute (gaussianLaw G) id x| ≤ r)
    (hConditional : ∀ ω ∉ bad, ∀ x > 0,
      |centeredAbsoluteMultiplierTail (sample ω) x -
        maximumExit .absolute (gaussianLaw G) id x| ≤ δ) :
    let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (sample ω) x ≤ α}
    μ.real {ω | q ω < absoluteMaximum (score ω)} ≤ α + δ + r + β := by
  intro q
  apply le_of_forall_pos_le_add
  intro ε hε
  let slack := min (ε / 2) ((1 / 2 - (α + δ)) / 2)
  have hSlack : 0 < slack := lt_min (by positivity) (by linarith only [hLevel])
  have hSlackε : slack ≤ ε := (min_le_left _ _).trans (by linarith only [hε])
  have hSlackHalf : α + δ + slack < 1 / 2 := by
    have h := min_le_right (ε / 2) ((1 / 2 - (α + δ)) / 2)
    linarith only [h, hLevel]
  obtain ⟨x, hx, hAt⟩ := gaussianMaximumExit_exists_pos_eq .absolute hd G hUnit
    (show 0 < α + δ + slack by positivity) hSlackHalf
  have hCutoff (ω : Ω) (hω : ω ∉ bad) : x ≤ q ω := by
    have hExcess : α < centeredAbsoluteMultiplierTail (sample ω) x := by
      have hErr := (abs_le.mp (hConditional ω hω x hx)).1
      rw [hAt] at hErr
      linarith only [hErr, hSlack]
    have hAnti : Antitone (centeredAbsoluteMultiplierTail (sample ω)) := fun _ _ hxy =>
      measureReal_mono (fun _ hy => hxy.trans_lt hy) (measure_ne_top _ _)
    let A := multiplierCoefficients true true (sample ω)
    have hPSD : (A * A.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    obtain ⟨F, hF⟩ := gaussianComparison_factor_exists hPSD
    obtain ⟨t, ht⟩ := ((tendsto_gaussianMaximumExit_atTop .absolute hd F).eventually_lt_const hα).exists
    have ht' : centeredAbsoluteMultiplierTail (sample ω) t ≤ α := by
      rw [centeredAbsoluteMultiplierTail, multiplierLaw_eq_gaussianLaw_of_gram true true (sample ω) F hF]
      rw [maximumExit_eq_tail .absolute hd] at ht
      exact ht.le
    apply le_csInf ⟨t, ht'⟩
    intro y hy
    exact le_of_not_gt fun hlt => (not_le_of_gt (hExcess.trans_le (hAnti hlt.le))) hy
  have hSubset : {ω | q ω < absoluteMaximum (score ω)} ⊆
      {ω | x < absoluteMaximum (score ω)} ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · exact Or.inl ((hCutoff ω hb).trans_lt hω)
  have hReject := (measureReal_mono (μ := μ) hSubset).trans (measureReal_union_le _ _)
  have hTail := (abs_le.mp (hSampling x hx)).2
  rw [maximumExit_eq_tail .absolute hd, hAt] at hTail
  change μ.real {ω | x < absoluteMaximum (score ω)} - (α + δ + slack) ≤ r at hTail
  linarith only [hReject, hTail, hBad, hSlackε]

/-- The additive CLT size guarantee applies to the actual Student penalty.
Here the three errors are the conditional comparison, sampling comparison,
and exceptional-event terms. -/
theorem student_penalty_size_upper_of_additive_errors
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (m σ : Vector d) (hσ : ∀ j, 0 < σ j) (bad : Set Ω)
    {α δ r β : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hLevel : α + δ < 1 / 2)
    (hBad : μ.real bad ≤ β) (hFinite : 2 * Real.log (2 * (d : ℝ) / α) < (n : ℝ))
    (hSampling : ∀ x > 0,
      |maximumExit .absolute μ (selfNormalizedSum X) x -
        maximumExit .absolute h.gaussianTarget id x| ≤ r)
    (hConditional : ∀ ω ∉ bad, ∀ x > 0,
      |centeredAbsoluteMultiplierTail (fun i => X i ω) x -
        maximumExit .absolute h.gaussianTarget id x| ≤ δ) :
    let Y := fun ω i j => σ j * X i ω j + m j
    let q := fun ω => sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ α}
    μ.real {ω | ∃ j, studentTransform n (q ω) < columnStudent (fun i => Y ω i j) (m j) ∨
      columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (q ω)} ≤ α + (δ + r + β) := by
  intro Y q
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hLaw (ω : Ω) : multiplierLaw true true (Y ω) = multiplierLaw true true (fun i => X i ω) :=
    centeredStandardized_multiplierLaw_affine hn (fun i => X i ω) m σ hσ
  have hCutoff (ω : Ω) : 0 ≤ q ω ∧ (q ω) ^ 2 ≤ (n : ℝ) := by
    have hCutoff := centeredAbsoluteMultiplierRealQuantile_sq_lt h.dimension (Y ω) hα
      (by linarith only [hLevel, hδ] : α < 1 / 2) hFinite
    exact ⟨hCutoff.1, hCutoff.2.le⟩
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hSize := same_sample_absolute_additive_size_upper h.dimension h.gaussianFactor hUnit
    (selfNormalizedSum X) Y bad hα hδ hLevel hBad hSampling (fun ω hω x hx => by
      rw [← maximumExit_centeredAbsoluteMultiplier_eq h.dimension, hLaw,
        maximumExit_centeredAbsoluteMultiplier_eq h.dimension]
      exact hConditional ω hω x hx)
  have hRatio (ω : Ω) :
      (fun j => columnRatioAbout (fun i => Y ω i j) (m j)) = selfNormalizedSum X ω :=
    funext fun j => columnRatioAbout_affine_eq_selfNormalizedSum hn X m σ ω j (hσ j)
  rw [student_maxScore_failure_eq h.sampleSize Y m q hCutoff]
  simp only [hRatio]
  exact hSize.trans_eq (by ring)

end

end ModerateDeviations
