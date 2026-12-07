import ModerateDeviations.Replication
import ModerateDeviations.Root

namespace ModerateDeviations

open MeasureTheory

/-- The chosen number of copies is positive at every eligible exit probability. -/
theorem replicationCount_pos {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    0 < replicationCount p := by
  unfold replicationCount
  split_ifs
  · apply (Nat.le_floor_iff' Nat.one_ne_zero).mpr
    simpa only [Nat.cast_one] using (le_div_iff₀ hp).mpr (show 1 * p ≤ 1 by simpa using hp₁)
  · exact Nat.one_pos

/-- The replication increases the dimension by a factor of at most `1 / α`. -/
theorem replicationCount_le_inv {α p : ℝ} (hα : 0 < α) (hαp : α ≤ p) (hp₁ : p ≤ 1) :
    (replicationCount p : ℝ) ≤ 1 / α := by
  unfold replicationCount
  split_ifs
  · have hp := hα.trans_le hαp
    exact (Nat.floor_le (div_nonneg zero_le_one hp.le)).trans
      (one_div_le_one_div_of_le hα hαp)
  · simpa only [Nat.cast_one] using (le_div_iff₀ hα).mpr
      (show 1 * α ≤ 1 by simpa using hαp.trans hp₁)

/-- Probability-space form of the scalar root lemma. The sole comparison
assumption is additive on the product no-exit events. -/
theorem relative_exit_of_copy_comparison
    {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → E} {G : Ξ → E} {A : Set E} {ε : ℝ}
    (hX : Measurable X) (hG : Measurable G) (hA : MeasurableSet A)
    (hp : 0 < ν.real (G ⁻¹' A)ᶜ) (hε : ε ≤ 1 / 8)
    (hCopies :
      let k := replicationCount (ν.real (G ⁻¹' A)ᶜ)
      |(copyMeasure k μ).real {ω | ∀ r, X (ω r) ∈ A} -
        (copyMeasure k ν).real {ω | ∀ r, G (ω r) ∈ A}| ≤ ε) :
    |μ.real (X ⁻¹' A)ᶜ / ν.real (G ⁻¹' A)ᶜ - 1| ≤ 16 * ε := by
  have hμ₁ : μ.real (X ⁻¹' A)ᶜ ≤ 1 := by
    simpa only [measureReal_univ_eq_one] using
      (measureReal_mono (μ := μ) (Set.subset_univ (X ⁻¹' A)ᶜ))
  have hν₁ : ν.real (G ⁻¹' A)ᶜ ≤ 1 := by
    simpa only [measureReal_univ_eq_one] using
      (measureReal_mono (μ := ν) (Set.subset_univ (G ⁻¹' A)ᶜ))
  apply root hp hν₁ measureReal_nonneg hμ₁ hε
  let k := replicationCount (ν.real (G ⁻¹' A)ᶜ)
  change |(copyMeasure k μ).real {ω | ∀ r, X (ω r) ∈ A} -
    (copyMeasure k ν).real {ω | ∀ r, G (ω r) ∈ A}| ≤ ε at hCopies
  rwa [copy_survival_probability k μ hX hA, copy_survival_probability k ν hG hA] at hCopies

/-- Two tail probabilities close to a common positive reference remain
close when one is used as the denominator. -/
theorem abs_div_sub_one_le_of_common_tail {a b p δ : ℝ}
    (hp : 0 < p) (hδ : δ ≤ 1 / 2) (ha : |a / p - 1| ≤ δ) (hb : |b / p - 1| ≤ δ) :
    0 < b ∧ |a / b - 1| ≤ 4 * δ := by
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans ha
  have hbFloor : 1 / 2 ≤ b / p := by
    linarith only [(abs_le.mp hb).1, hδ]
  have hbRatio : 0 < b / p := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hbFloor
  have hbPos : 0 < b := (div_pos_iff_of_pos_right hp).mp hbRatio
  have hDiff : |a / p - b / p| ≤ 2 * δ :=
    (abs_sub_le (a / p) 1 (b / p)).trans (by
      rw [abs_sub_comm 1]
      linarith only [ha, hb])
  refine ⟨hbPos, ?_⟩
  have hEq : a / b - 1 = (a / p - b / p) / (b / p) := by
    field_simp [hp.ne', hbPos.ne']
  rw [hEq, abs_div, abs_of_pos hbRatio]
  calc
    _ ≤ (2 * δ) / (1 / 2) := div_le_div₀ (by positivity) hDiff (by norm_num) hbFloor
    _ = _ := by ring

end ModerateDeviations
