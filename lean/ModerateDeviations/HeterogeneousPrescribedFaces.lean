import ModerateDeviations.HeterogeneousRectangleScores
import ModerateDeviations.HeterogeneousGroupedRelative

/-! Splitting a prescribed coordinate partition into its actual signed faces. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- Keep just the finite faces of the given sign within each prescribed group. -/
def ClosedRectangle.prescribedFaceGroup {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) (g : Fin groups × Bool) : Finset (Fin d) :=
  coordinateGroup partition g.1 ∩ A.finiteScoreGroup g.2

/-- Signed groups without any finite faces can be omitted from the smoother. -/
def ClosedRectangle.prescribedFaceGroups {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) : Finset (Fin groups × Bool) := by
  classical
  exact Finset.univ.filter fun g => (A.prescribedFaceGroup partition g).Nonempty

theorem ClosedRectangle.prescribedFaceGroup_nonempty {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) (g : ↥(A.prescribedFaceGroups partition)) :
    (A.prescribedFaceGroup partition g).Nonempty := by
  classical
  exact (Finset.mem_filter.mp g.property).2

/-- A constrained coordinate supplies a nonempty signed group in the split. -/
theorem ClosedRectangle.mem_prescribedFaceGroups_of_finiteFace {d groups : ℕ}
    (A : ClosedRectangle d) (partition : Fin d → Fin groups)
    {s : Bool} {j : Fin d} (hj : j ∈ A.finiteScoreGroup s) :
    (partition j, s) ∈ A.prescribedFaceGroups partition := by
  classical
  have hCoord : j ∈ coordinateGroup partition (partition j) := by simp [coordinateGroup]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Finset.mem_inter.mpr ⟨hCoord, hj⟩⟩⟩

theorem ClosedRectangle.carrier_univ_of_no_prescribedFaces {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) (h : ¬ (A.prescribedFaceGroups partition).Nonempty) :
    A.carrier = Set.univ := by
  apply A.carrier_univ_of_noScoreGroups
  rintro ⟨s, hs⟩
  obtain ⟨j, hj⟩ := A.finiteScoreGroup_nonempty ⟨s, hs⟩
  exact h ⟨_, A.mem_prescribedFaceGroups_of_finiteFace partition hj⟩

def ClosedRectangle.prescribedFaceSign {d : ℕ} (_A : ClosedRectangle d) {groups : ℕ}
    (g : Fin groups × Bool) : Vector d :=
  fun _ => if g.2 then 1 else -1

def ClosedRectangle.prescribedFaceBound {d : ℕ} (A : ClosedRectangle d) {groups : ℕ}
    (g : Fin groups × Bool) : Vector d :=
  fun j => if g.2 then (A.upper j).toReal else -(A.lower j).toReal

theorem ClosedRectangle.abs_prescribedFaceSign {d : ℕ} (A : ClosedRectangle d) {groups : ℕ}
    (g : Fin groups × Bool) (j : Fin d) : |A.prescribedFaceSign g j| = 1 := by
  unfold ClosedRectangle.prescribedFaceSign
  split <;> norm_num

/-- Splitting the signed faces by the prescribed partition preserves the
rectangle event, including infinite endpoints. -/
theorem ClosedRectangle.carrier_eq_prescribedFaceEvent {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) [Nonempty ↥(A.prescribedFaceGroups partition)]
    (hLower : ∀ j, A.lower j ≠ ⊤) (hUpper : ∀ j, A.upper j ≠ ⊥) :
    A.carrier = {x | groupedScoreMaximum
      (fun g : ↥(A.prescribedFaceGroups partition) => A.prescribedFaceGroup partition g)
      (A.prescribedFaceGroup_nonempty partition) (fun g => A.prescribedFaceSign g.val)
      (fun g => A.prescribedFaceBound g.val) x ≤ 0} := by
  classical
  have hSide (g : ↥(A.prescribedFaceGroups partition)) : g.val.2 ∈ A.finiteScoreGroups := by
    apply Finset.mem_filter.mpr
    obtain ⟨j, hj⟩ := A.prescribedFaceGroup_nonempty partition g
    exact ⟨Finset.mem_univ _, ⟨j, (Finset.mem_inter.mp hj).2⟩⟩
  letI : Nonempty ↥A.finiteScoreGroups := ⟨⟨(Classical.choice inferInstance :
    ↥(A.prescribedFaceGroups partition)).val.2, hSide (Classical.choice inferInstance)⟩⟩
  rw [A.carrier_eq_finiteScoreEvent hLower hUpper]
  ext x
  simp only [Set.mem_setOf_eq, groupedScoreMaximum_nonpos_iff]
  constructor
  · intro h g j hj
    let s : ↥A.finiteScoreGroups := ⟨g.val.2, hSide g⟩
    exact h s j (Finset.mem_inter.mp hj).2
  · intro h s j hj
    let g : ↥(A.prescribedFaceGroups partition) :=
      ⟨(partition j, s), A.mem_prescribedFaceGroups_of_finiteFace partition hj⟩
    exact h g j (Finset.mem_inter.mpr ⟨by simp [coordinateGroup, g], hj⟩)

/-- Within a signed group both coordinates have the same sign and belong to
the same part of the original partition, so the one-sided gap is preserved. -/
theorem ClosedRectangle.prescribedFaceGap {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) (R : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}
    (hGap : ∀ j k, j ≠ k → partition j = partition k → R j k ≤ 1 - c)
    (g : ↥(A.prescribedFaceGroups partition)) {j k : Fin d}
    (hj : j ∈ A.prescribedFaceGroup partition g) (hk : k ∈ A.prescribedFaceGroup partition g)
    (hjk : j ≠ k) :
    A.prescribedFaceSign (g : Fin groups × Bool) j *
      A.prescribedFaceSign (g : Fin groups × Bool) k * R j k ≤ 1 - c := by
  have hJ : partition j = g.val.1 := by
    simpa [coordinateGroup] using (Finset.mem_inter.mp hj).1
  have hK : partition k = g.val.1 := by
    simpa [coordinateGroup] using (Finset.mem_inter.mp hk).1
  have h := hGap j k hjk (hJ.trans hK.symm)
  unfold ClosedRectangle.prescribedFaceSign
  split <;> simpa only [one_mul, neg_mul, neg_neg] using h

/-- Splitting the upper and lower faces costs at most twice the prescribed
group logarithmic sum. -/
theorem ClosedRectangle.prescribedFaceLogSum_le {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) (hPartition : Function.Surjective partition)
    {q : ℝ} (hq : 0 ≤ q) :
    (∑ g : ↥(A.prescribedFaceGroups partition),
      (Real.log (Real.exp 1 * ((A.prescribedFaceGroup partition g).card : ℝ))) ^ (q / 2)) ≤
        2 * groupedMomentLogSum q 1 partition := by
  classical
  let F (g : Fin groups × Bool) :=
    (Real.log (Real.exp 1 * ((A.prescribedFaceGroup partition g).card : ℝ))) ^ (q / 2)
  let G (g : Fin groups) :=
    (Real.log (Real.exp 1 * ((coordinateGroup partition g).card : ℝ))) ^ (q / 2)
  have hLocal (g : Fin groups × Bool) (hg : g ∈ A.prescribedFaceGroups partition) : F g ≤ G g.1 := by
    have hCard := Finset.card_pos.mpr (A.prescribedFaceGroup_nonempty partition ⟨g, hg⟩)
    have hCardReal : (1 : ℝ) ≤ (A.prescribedFaceGroup partition g).card := by exact_mod_cast hCard
    have hF : 0 ≤ Real.log (Real.exp 1 * ((A.prescribedFaceGroup partition g).card : ℝ)) :=
      Real.log_nonneg ((Real.one_le_exp zero_le_one).trans
        (le_mul_of_one_le_right (Real.exp_nonneg _) hCardReal))
    have hLe : (A.prescribedFaceGroup partition g).card ≤ (coordinateGroup partition g.1).card :=
      Finset.card_le_card Finset.inter_subset_left
    exact Real.rpow_le_rpow hF (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hLe) (Real.exp_nonneg _))) (by positivity)
  have hNonneg (g : Fin groups) : 0 ≤ G g := by
    have hCard := Finset.card_pos.mpr (coordinateGroup_nonempty hPartition g)
    have hCardReal : (1 : ℝ) ≤ (coordinateGroup partition g).card := by exact_mod_cast hCard
    exact Real.rpow_nonneg (Real.log_nonneg ((Real.one_le_exp zero_le_one).trans
      (le_mul_of_one_le_right (Real.exp_nonneg _) hCardReal))) _
  calc
    _ = ∑ g ∈ A.prescribedFaceGroups partition, F g :=
      Finset.sum_attach _ _
    _ ≤ ∑ g ∈ A.prescribedFaceGroups partition, G g.1 := Finset.sum_le_sum hLocal
    _ ≤ ∑ g : Fin groups × Bool, G g.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ => hNonneg g.1)
    _ = 2 * groupedMomentLogSum q 1 partition := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        ← Finset.mul_sum, groupedMomentLogSum, div_one, G]

/-- The two families of score factors have their full replacement cost
controlled by the original partition's moment sum. -/
theorem ClosedRectangle.prescribedFace_momentCost_le {d groups : ℕ} (A : ClosedRectangle d)
    (partition : Fin d → Fin groups) (hPartition : Function.Surjective partition)
    {q : ℝ} (hq : 0 ≤ q) :
    let L := ∑ g : ↥(A.prescribedFaceGroups partition), 2000 *
      (Real.log (Real.exp 1 * ((A.prescribedFaceGroup partition g).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)
    L + L ≤ 16000 * Real.exp 1 * groupedMomentLogSum q 1 partition := by
  intro L
  let S := ∑ g : ↥(A.prescribedFaceGroups partition),
    (Real.log (Real.exp 1 * ((A.prescribedFaceGroup partition g).card : ℝ))) ^ (q / 2)
  have hL : L = 4000 * Real.exp 1 * S := by
    unfold L S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  calc
    L + L = (8000 * Real.exp 1) * S := by rw [hL]; ring
    _ ≤ (8000 * Real.exp 1) * (2 * groupedMomentLogSum q 1 partition) :=
      mul_le_mul_of_nonneg_left (A.prescribedFaceLogSum_le partition hPartition hq) (by positivity)
    _ = _ := by ring

end

end ModerateDeviations
