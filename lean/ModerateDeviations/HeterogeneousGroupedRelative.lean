import ModerateDeviations.GaussianCopyLaw
import ModerateDeviations.RelativeExit

/-!
# Replication with a prescribed partition

Copies of all coordinates in a given group are assigned to the same group.
The group grows by the number of copies, and the correlations between
different copies are zero.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

/-- The group label of a replicated coordinate is its original group label. -/
def copyGroupMap {C : Type*} {d k : ℕ} (group : Fin d → C) : Fin (k * d) → C :=
  fun j => group (finProdFinEquiv.symm j).2

@[simp] theorem copyGroupMap_apply {C : Type*} {d k : ℕ} (group : Fin d → C)
    (r : Fin k) (j : Fin d) : copyGroupMap group (finProdFinEquiv (r, j)) = group j := by
  simp [copyGroupMap]

/-- The coordinates carrying a prescribed group label. -/
def coordinateGroup {C : Type*} [DecidableEq C] {d : ℕ} (group : Fin d → C)
    (g : C) : Finset (Fin d) :=
  Finset.univ.filter fun j => group j = g

theorem coordinateGroup_nonempty {C : Type*} [DecidableEq C] {d : ℕ}
    {group : Fin d → C} (hGroup : Function.Surjective group) (g : C) :
    (coordinateGroup group g).Nonempty := by
  obtain ⟨j, hj⟩ := hGroup g
  exact ⟨j, by simp [coordinateGroup, hj]⟩

theorem copyGroupMap_surjective {C : Type*} {d k : ℕ} {group : Fin d → C}
    (hGroup : Function.Surjective group) (hk : 0 < k) :
    Function.Surjective (copyGroupMap (k := k) group) := by
  intro g
  obtain ⟨j, hj⟩ := hGroup g
  exact ⟨finProdFinEquiv (⟨0, hk⟩, j), by simpa only [copyGroupMap_apply] using hj⟩

/-- Replication multiplies the size of each group by the number of copies. -/
theorem card_copyCoordinateGroup {C : Type*} [DecidableEq C] {d k : ℕ}
    (group : Fin d → C) (g : C) :
    (coordinateGroup (copyGroupMap (k := k) group) g).card =
      k * (coordinateGroup group g).card := by
  let e : {j : Fin (k * d) // copyGroupMap group j = g} ≃
      Fin k × {j : Fin d // group j = g} :=
    { toFun := fun a => ⟨(finProdFinEquiv.symm a.1).1, ⟨(finProdFinEquiv.symm a.1).2, a.2⟩⟩
      invFun := fun a => ⟨finProdFinEquiv (a.1, a.2.1), by
        simpa only [copyGroupMap_apply] using a.2.2⟩
      left_inv := by
        intro a
        apply Subtype.ext
        exact finProdFinEquiv.apply_symm_apply a.1
      right_inv := by
        rintro ⟨r, j⟩
        simp [Prod.ext_iff, Subtype.ext_iff] }
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, coordinateGroup] using
    Fintype.card_congr e

/-- The prescribed within-group gap is preserved by independent copies. -/
theorem correlation_copyArray_withinGroup_le
    {Ω C : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (group : Fin d → C) {c : ℝ} (hc : c ≤ 1)
    (hGap : ∀ j l, j ≠ l → group j = group l → correlation μ X j l ≤ 1 - c) :
    ∀ a b, a ≠ b → copyGroupMap (k := k) group a = copyGroupMap (k := k) group b →
      correlation (copyMeasure k μ) (copyArray (k := k) X) a b ≤ 1 - c := by
  intro a b hab hSame
  obtain ⟨⟨r, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective a
  obtain ⟨⟨s, l⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective b
  rw [correlation_copyArray h]
  by_cases hrs : r = s
  · subst s
    have hjl : j ≠ l := fun he => hab (by rw [he])
    simpa [blockDiagonal] using hGap j l hjl (by simpa only [copyGroupMap_apply] using hSame)
  · simpa [blockDiagonal, hrs] using sub_nonneg.mpr hc

/-- The logarithmic sum in the prescribed-group relative comparison.
Putting the minimum tail probability equal to one gives the additive scale. -/
def groupedMomentLogSum {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
    (q α : ℝ) (group : Fin d → C) : ℝ :=
  ∑ g, (Real.log (Real.exp 1 * ((coordinateGroup group g).card : ℝ) / α)) ^ (q / 2)

private theorem groupLog_nonneg {m : ℕ} (hm : 0 < m) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) : 0 ≤ Real.log (Real.exp 1 * (m : ℝ) / α) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.log_nonneg
  calc
    1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    _ ≤ Real.exp 1 * m := le_mul_of_one_le_right (Real.exp_nonneg _) hm₁
    _ ≤ _ := (le_div_iff₀ hα).mpr (mul_le_of_le_one_right (by positivity) hα₁)

/-- The normalized logarithmic sum that must vanish for a grouped comparison. -/
def groupedMomentRate {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
    (n : ℕ) (q α : ℝ) (group : Fin d → C) : ℝ :=
  (n : ℝ) ^ (1 - q / 2) * groupedMomentLogSum q α group

/-- At most `1 / α` copies make the additive group scale no larger than the
original relative group scale for tails bounded below by `α`. -/
theorem groupedMomentRate_copy_le {C : Type*} [Fintype C] [DecidableEq C] {d k n : ℕ}
    {group : Fin d → C} (hGroup : Function.Surjective group) (hk : 0 < k)
    {q α : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hkα : (k : ℝ) ≤ 1 / α) :
    groupedMomentRate n q 1 (copyGroupMap (k := k) group) ≤ groupedMomentRate n q α group := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  unfold groupedMomentLogSum
  apply Finset.sum_le_sum
  intro g _
  have hCard := Finset.card_pos.mpr (coordinateGroup_nonempty hGroup g)
  have hCopyCard := Finset.card_pos.mpr (coordinateGroup_nonempty (copyGroupMap_surjective hGroup hk) g)
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hCard₀ : 0 < ((coordinateGroup group g).card : ℝ) := Nat.cast_pos.mpr hCard
  apply Real.rpow_le_rpow (groupLog_nonneg hCopyCard zero_lt_one le_rfl) _ (by linarith only [hq])
  rw [card_copyCoordinateGroup, Nat.cast_mul, div_one]
  apply Real.log_le_log (by positivity)
  apply (le_div_iff₀ hα).mpr
  have hkα' := (le_div_iff₀ hα).mp hkα
  calc
    _ = (Real.exp 1 * ((coordinateGroup group g).card : ℝ)) * ((k : ℝ) * α) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hkα'

end ModerateDeviations
