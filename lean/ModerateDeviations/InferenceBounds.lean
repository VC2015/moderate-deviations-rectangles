import ModerateDeviations.Quantiles

/-! Finite-family error budgets and the deterministic-level treatment of p-value ties. -/

namespace ModerateDeviations

open MeasureTheory
open scoped BigOperators

/-- A deterministic budget for per-family levels controls the probability of
any outer error. The upper size bounds need only hold marginally. -/
theorem outerFamily_error_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (errors : I → Set Ω) (levels : I → ℝ)
    {α r : ℝ} (hr : 0 ≤ r) (hBudget : ∑ i, levels i ≤ α)
    (hSize : ∀ i, μ.real (errors i) ≤ (1 + r) * levels i) :
    μ.real (⋃ i, errors i) ≤ (1 + r) * α := by
  calc
    _ ≤ ∑ i, μ.real (errors i) := measureReal_iUnion_fintype_le errors
    _ ≤ ∑ i, (1 + r) * levels i := Finset.sum_le_sum (fun i _ => hSize i)
    _ = (1 + r) * ∑ i, levels i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by linarith)

/-- A uniform relative size error enters the outer bound only as a common
multiplicative factor on the total level budget. -/
theorem outerFamily_error_le_of_relative_size {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (errors : I → Set Ω) (levels : I → ℝ)
    {α r : ℝ} (hr : 0 ≤ r) (hLevels : ∀ i, 0 < levels i) (hBudget : ∑ i, levels i ≤ α)
    (hSize : ∀ i, |μ.real (errors i) / levels i - 1| ≤ r) :
    μ.real (⋃ i, errors i) ≤ (1 + r) * α := by
  apply outerFamily_error_le μ errors levels hr hBudget
  intro i
  apply (div_le_iff₀ (hLevels i)).mp
  linarith only [(abs_le.mp (hSize i)).2]

/-- Equal outer levels sum to the original nominal level. -/
theorem outerFamily_equal_levels_le_of_relative_size {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (errors : Fin m → Set Ω) {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hSize : ∀ i, |μ.real (errors i) / (α / (m : ℝ)) - 1| ≤ r) :
    μ.real (⋃ i, errors i) ≤ (1 + r) * α := by
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hBudget : (∑ _ : Fin m, α / (m : ℝ)) = α := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ hmReal.ne']
  exact outerFamily_error_le_of_relative_size μ errors (fun _ => α / (m : ℝ)) hr
    (fun _ => div_pos hα hmReal) hBudget.le hSize

/-- A data-dependent choice can incur a family error only if some candidate
family would incur an error on the same data. -/
theorem selectedFamily_error_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (errors : I → Set Ω) (levels : I → ℝ)
    (select : Ω → I) {α r : ℝ} (hr : 0 ≤ r) (hBudget : ∑ i, levels i ≤ α)
    (hSize : ∀ i, μ.real (errors i) ≤ (1 + r) * levels i) :
    μ.real {ω | ω ∈ errors (select ω)} ≤ (1 + r) * α := by
  have hSubset : {ω | ω ∈ errors (select ω)} ⊆ ⋃ i, errors i := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨select ω, hω⟩
  exact (measureReal_mono (μ := μ) hSubset).trans
    (outerFamily_error_le μ errors levels hr hBudget hSize)

/-- A strict tail p-value event is the strict exceedance event at its
conditional quantile, on the nonnegative range of the group statistic. -/
theorem strict_pvalue_iff_quantile_exceedance {tail : ℝ → ℝ} {x c u : ℝ}
    (hTail : StrictAntiOn tail (Set.Ici 0)) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hQuantile : tail c = u) :
    tail x < u ↔ c < x := by
  rw [← hQuantile]
  constructor
  · intro h
    exact lt_of_not_ge (fun hxc => h.not_le (hTail.antitoneOn hx hc hxc))
  · exact hTail hc hx

/-- Relative accuracy at two deterministic strict rejection levels controls
the weak p-value event, including its possible atom at the lower level.
The exceptional-event probability is divided by the nominal level. -/
theorem pvalue_le_relative_error_of_strict_brackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (pvalue : Ω → ℝ) (reject : ℝ → Set Ω)
    (bad : Set Ω) {u ε r β : ℝ} (hu : 0 < u) (hε : 0 < ε) (hr : 0 ≤ r)
    (hBad : μ.real bad ≤ β)
    (hAgree : ∀ ω ∉ bad,
      (ω ∈ reject u ↔ pvalue ω < u) ∧
      (ω ∈ reject ((1 + ε) * u) ↔ pvalue ω < (1 + ε) * u))
    (hLower : |μ.real (reject u) / u - 1| ≤ r)
    (hUpper : |μ.real (reject ((1 + ε) * u)) / ((1 + ε) * u) - 1| ≤ r) :
    |μ.real {ω | pvalue ω ≤ u} / u - 1| ≤ r + ε * (1 + r) + β / u := by
  let E : Set Ω := {ω | pvalue ω ≤ u}
  have hLarger : u < (1 + ε) * u := by nlinarith only [mul_pos hε hu]
  have hSubsetLower : reject u \ bad ⊆ E := by
    intro ω hω
    exact ((hAgree ω hω.2).1.mp hω.1).le
  have hSubsetUpper : E ⊆ reject ((1 + ε) * u) ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · exact Or.inl ((hAgree ω hb).2.mpr ((show pvalue ω ≤ u from hω).trans_lt hLarger))
  have hEvent := same_sample_event_probability_bounds μ hSubsetLower hSubsetUpper
  have hMassLower : (1 - r) * u ≤ μ.real (reject u) :=
    (le_div_iff₀ hu).mp (by linarith only [(abs_le.mp hLower).1])
  have hMassUpper : μ.real (reject ((1 + ε) * u)) ≤ (1 + r) * ((1 + ε) * u) :=
    (div_le_iff₀ (hu.trans hLarger)).mp (by linarith only [(abs_le.mp hUpper).2])
  have hRatioLower : 1 - r - β / u ≤ μ.real E / u := by
    apply (le_div_iff₀ hu).mpr
    rw [sub_mul, div_mul_cancel₀ _ hu.ne']
    linarith only [hEvent.1, hBad, hMassLower]
  have hRatioUpper : μ.real E / u ≤ (1 + r) * (1 + ε) + β / u := by
    apply (div_le_iff₀ hu).mpr
    rw [add_mul, div_mul_cancel₀ _ hu.ne', mul_assoc]
    linarith only [hEvent.2, hBad, hMassUpper]
  have hMargin : 0 ≤ ε * (1 + r) := mul_nonneg hε.le (by linarith)
  apply abs_le.mpr
  constructor
  · linarith only [hRatioLower, hMargin]
  · nlinarith only [hRatioUpper]

end ModerateDeviations
