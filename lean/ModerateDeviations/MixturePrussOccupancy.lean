import ModerateDeviations.MixtureOccupancy
import Mathlib.Data.Finset.Powerset

/-! The half-occupancy bound in Pruss's symmetric regular-covering comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem card_label_powersetCard_le {n : ℕ} [NeZero n] (k : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard k).card ≤ 2 ^ (n - 1) := by
  let a : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let U : Finset (Fin n) := Finset.univ
  suffices (U.powersetCard k).card ≤ ((U.erase a).powerset).card by
    simpa only [U, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] using this
  refine Finset.card_le_card_of_injOn (fun S => S.erase a) ?_ ?_
  · intro S hS
    exact Finset.mem_powerset.mpr
      (Finset.erase_subset_erase _ (Finset.mem_powersetCard.mp hS).1)
  · intro S hS T hT hEq
    change S.erase a = T.erase a at hEq
    have hSc := (Finset.mem_powersetCard.mp (show S ∈ U.powersetCard k from hS)).2
    have hTc := (Finset.mem_powersetCard.mp (show T ∈ U.powersetCard k from hT)).2
    by_cases hSa : a ∈ S <;> by_cases hTa : a ∈ T
    · exact Finset.erase_injOn' a hSa hTa hEq
    · have hcard := congrArg Finset.card hEq
      rw [Finset.card_erase_of_mem hSa, Finset.erase_eq_of_not_mem hTa, hSc, hTc] at hcard
      have hpos := Finset.card_pos.mpr ⟨a, hSa⟩
      omega
    · have hcard := congrArg Finset.card hEq
      rw [Finset.erase_eq_of_not_mem hSa, Finset.card_erase_of_mem hTa, hSc, hTc] at hcard
      have hpos := Finset.card_pos.mpr ⟨a, hTa⟩
      omega
    · simpa only [Finset.erase_eq_of_not_mem hSa, Finset.erase_eq_of_not_mem hTa] using hEq

/-- More than half the labels occur in a uniform iid sample with probability
at least one half, as in Pruss (1997), Lemma 3. -/
theorem uniform_label_occupancy_half {n : ℕ} [NeZero n] :
    let μ : Measure (Fin n) := uniformOn Set.univ
    1 / 2 ≤ (copyMeasure n μ).real
      {y | (n : ℝ) / 2 < ((Finset.univ.image y).card : ℝ)} := by
  classical
  let μ : Measure (Fin n) := uniformOn Set.univ
  letI : IsProbabilityMeasure μ := uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  let ν := copyMeasure n μ
  let S : Finset (Finset (Fin n)) := Finset.univ.powersetCard (n / 2)
  let A (U : Finset (Fin n)) : Set (Fin n → Fin n) := {y | ∀ i, y i ∈ U}
  let G : Set (Fin n → Fin n) := {y | (n : ℝ) / 2 < ((Finset.univ.image y).card : ℝ)}
  have hnNat : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hnNat
  have hCover : Gᶜ ⊆ ⋃ U ∈ S, A U := by
    intro y hy
    have h : ¬ (n : ℝ) / 2 < ((Finset.univ.image y).card : ℝ) := hy
    have hcard : (Finset.univ.image y).card ≤ n / 2 := by
      have h₂ : (2 : ℝ) * ((Finset.univ.image y).card : ℝ) ≤ n := by
        linarith only [le_of_not_gt h]
      have hnat : 2 * (Finset.univ.image y).card ≤ n := by exact_mod_cast h₂
      omega
    obtain ⟨U, hU, -, hUcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.image y)) hcard (by simp; omega)
    exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUcard⟩,
      fun i => hU (Finset.mem_image_of_mem y (Finset.mem_univ i))⟩
  have hBall (U : Finset (Fin n)) (hU : U ∈ S) : ν.real (A U) ≤ (1 / 2 : ℝ) ^ n := by
    have h0 : μ.real (U : Set (Fin n)) = (U.card : ℝ) / (n : ℝ) := by
      simp only [μ, measureReal_def, uniformOn_univ, Measure.count_apply_finset,
        Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]
    have hEq := copy_survival_probability n μ (f := id) measurable_id (A := (U : Set (Fin n)))
      U.measurableSet
    simp only [Set.preimage_id] at hEq
    have hComp := measureReal_compl (μ := μ) U.measurableSet.compl
    rw [compl_compl, measureReal_univ_eq_one] at hComp
    change ν.real (A U) = (1 - μ.real (U : Set (Fin n))ᶜ) ^ n at hEq
    rw [hEq, ← hComp, h0]
    apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hn.le)
    rw [div_le_iff₀ hn]
    have hc := (Finset.mem_powersetCard.mp (show U ∈ Finset.univ.powersetCard (n / 2) from hU)).2
    have hnat : 2 * U.card ≤ n := by omega
    have hr : (2 : ℝ) * (U.card : ℝ) ≤ n := by exact_mod_cast hnat
    linarith only [hr]
  have hSum : ν.real Gᶜ ≤ 1 / 2 := by
    have hCard : (S.card : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast card_label_powersetCard_le (n := n) (n / 2)
    calc
      _ ≤ ν.real (⋃ U ∈ S, A U) := measureReal_mono hCover
      _ ≤ ∑ U ∈ S, ν.real (A U) := measureReal_biUnion_finset_le S A
      _ ≤ ∑ _U ∈ S, (1 / 2 : ℝ) ^ n := Finset.sum_le_sum hBall
      _ = (S.card : ℝ) * (1 / 2 : ℝ) ^ n := by simp [nsmul_eq_mul]
      _ ≤ 2 ^ (n - 1) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = 1 / 2 := by
        have hidx : n = (n - 1) + 1 := by omega
        have hPow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2) :=
          (congrArg (fun k : ℕ => (1 / 2 : ℝ) ^ k) hidx).trans (pow_succ _ _)
        rw [hPow]
        rw [← mul_assoc, ← mul_pow]
        norm_num
  have hG : MeasurableSet G := MeasurableSet.of_discrete
  rw [measureReal_compl hG, measureReal_univ_eq_one] at hSum
  change 1 / 2 ≤ ν.real G
  linarith only [hSum]

end

end ModerateDeviations
