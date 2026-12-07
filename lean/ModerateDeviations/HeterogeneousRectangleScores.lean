import ModerateDeviations.HeterogeneousScoreSandwich

/-! The upper and lower finite face groups of an actual rectangle. -/

namespace ModerateDeviations

open RectangleCLT

noncomputable section

/-- Each sign group retains coordinates with a constraint of that sign. -/
def ClosedRectangle.finiteScoreGroup {d : ℕ} (A : ClosedRectangle d) (side : Bool) :
    Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j => if side then A.upper j ≠ ⊤ else A.lower j ≠ ⊥

/-- Drop empty groups before forming their log sums. -/
def ClosedRectangle.finiteScoreGroups {d : ℕ} (A : ClosedRectangle d) : Finset Bool := by
  classical
  exact Finset.univ.filter fun side => (A.finiteScoreGroup side).Nonempty

theorem ClosedRectangle.card_finiteScoreGroups_le {d : ℕ} (A : ClosedRectangle d) :
    Fintype.card ↥A.finiteScoreGroups ≤ 2 := by
  simpa using Fintype.card_le_of_injective
    (fun s : ↥A.finiteScoreGroups => (s : Bool)) Subtype.val_injective

theorem ClosedRectangle.carrier_empty_of_impossibleFace {d : ℕ} (A : ClosedRectangle d)
    (h : (∃ j, A.lower j = ⊤) ∨ (∃ j, A.upper j = ⊥)) : A.carrier = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  rw [ClosedRectangle.mem_carrier] at hx
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact EReal.coe_ne_top _ (top_le_iff.mp (hj ▸ (hx j).1))
  · exact EReal.coe_ne_bot _ (le_bot_iff.mp (hj ▸ (hx j).2))

theorem ClosedRectangle.carrier_univ_of_noScoreGroups {d : ℕ} (A : ClosedRectangle d)
    (h : ¬ A.finiteScoreGroups.Nonempty) : A.carrier = Set.univ := by
  classical
  have hNone (s : Bool) : ¬ (A.finiteScoreGroup s).Nonempty := by
    intro hs
    exact h ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  ext x
  simp only [Set.mem_univ, iff_true, ClosedRectangle.mem_carrier]
  intro j
  have hLower : A.lower j = ⊥ := by
    by_contra hj
    exact hNone false ⟨j, by simp [ClosedRectangle.finiteScoreGroup, hj]⟩
  have hUpper : A.upper j = ⊤ := by
    by_contra hj
    exact hNone true ⟨j, by simp [ClosedRectangle.finiteScoreGroup, hj]⟩
  rw [hLower, hUpper]
  exact ⟨bot_le, le_top⟩

theorem ClosedRectangle.finiteScoreGroup_nonempty {d : ℕ} (A : ClosedRectangle d)
    (s : ↥A.finiteScoreGroups) : (A.finiteScoreGroup s).Nonempty := by
  classical
  exact (Finset.mem_filter.mp s.property).2

/-- Signed coordinates turn the lower faces into upper thresholds. -/
def ClosedRectangle.finiteScoreSign {d : ℕ} (A : ClosedRectangle d)
    (s : ↥A.finiteScoreGroups) : Vector d := fun _ => if (s : Bool) then 1 else -1

theorem ClosedRectangle.abs_finiteScoreSign {d : ℕ} (A : ClosedRectangle d)
    (s : ↥A.finiteScoreGroups) (j : Fin d) : |A.finiteScoreSign s j| = 1 := by
  unfold ClosedRectangle.finiteScoreSign
  split <;> norm_num

def ClosedRectangle.finiteScoreBound {d : ℕ} (A : ClosedRectangle d)
    (s : ↥A.finiteScoreGroups) : Vector d :=
  fun j => if (s : Bool) then (A.upper j).toReal else -(A.lower j).toReal

/-- For rectangles without impossible infinite faces, the two groups give
the exact rectangle event, including rectangles with other infinite faces. -/
theorem ClosedRectangle.carrier_eq_finiteScoreEvent {d : ℕ} (A : ClosedRectangle d)
    [Nonempty ↥A.finiteScoreGroups] (hLower : ∀ j, A.lower j ≠ ⊤)
    (hUpper : ∀ j, A.upper j ≠ ⊥) :
    A.carrier = {x | groupedScoreMaximum
      (fun s : ↥A.finiteScoreGroups => A.finiteScoreGroup s)
      A.finiteScoreGroup_nonempty A.finiteScoreSign A.finiteScoreBound x ≤ 0} := by
  classical
  ext x
  rw [Set.mem_setOf_eq, groupedScoreMaximum_nonpos_iff, ClosedRectangle.mem_carrier]
  constructor
  · intro hx s j hj
    cases hs : (s : Bool) with
    | false =>
      have hbot : A.lower j ≠ ⊥ := by
        simpa [ClosedRectangle.finiteScoreGroup, hs] using hj
      have h := (hx j).1
      rw [← EReal.coe_toReal (hLower j) hbot] at h
      have hReal := EReal.coe_le_coe_iff.mp h
      simp only [ClosedRectangle.finiteScoreSign, ClosedRectangle.finiteScoreBound,
        hs, Bool.false_eq_true, if_false, neg_one_mul, neg_le_neg_iff]
      exact hReal
    | true =>
      have htop : A.upper j ≠ ⊤ := by
        simpa [ClosedRectangle.finiteScoreGroup, hs] using hj
      have h := (hx j).2
      rw [← EReal.coe_toReal htop (hUpper j)] at h
      simpa only [ClosedRectangle.finiteScoreSign, ClosedRectangle.finiteScoreBound,
        hs, if_true, one_mul] using EReal.coe_le_coe_iff.mp h
  · intro hx j
    constructor
    · by_cases hj : A.lower j = ⊥
      · rw [hj]
        exact bot_le
      · have hj' : j ∈ A.finiteScoreGroup false := by
          simp [ClosedRectangle.finiteScoreGroup, hj]
        let s : ↥A.finiteScoreGroups := ⟨false, by
          simp only [ClosedRectangle.finiteScoreGroups, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, hj'⟩⟩
        have h : (A.lower j).toReal ≤ x j := by
          simpa only [s, ClosedRectangle.finiteScoreSign, ClosedRectangle.finiteScoreBound,
            Bool.false_eq_true, if_false, neg_one_mul, neg_le_neg_iff] using hx s j hj'
        rw [← EReal.coe_toReal (hLower j) hj]
        exact EReal.coe_le_coe_iff.mpr h
    · by_cases hj : A.upper j = ⊤
      · rw [hj]
        exact le_top
      · have hj' : j ∈ A.finiteScoreGroup true := by
          simp [ClosedRectangle.finiteScoreGroup, hj]
        let s : ↥A.finiteScoreGroups := ⟨true, by
          simp only [ClosedRectangle.finiteScoreGroups, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, hj'⟩⟩
        have h : x j ≤ (A.upper j).toReal := by
          simpa only [s, ClosedRectangle.finiteScoreSign, ClosedRectangle.finiteScoreBound,
            if_true, one_mul] using hx s j hj'
        rw [← EReal.coe_toReal hj (hUpper j)]
        exact EReal.coe_le_coe_iff.mpr h

end

end ModerateDeviations
