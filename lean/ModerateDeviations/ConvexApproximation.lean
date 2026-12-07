import ModerateDeviations.Geometry
import RectangleCLTCompanion.SplitV4.GaussianMaximumLimits
import Mathlib.Topology.Compactness.Lindelof

/-! The finite supporting-half-space approximation and displacement in Remark 4.2. -/

namespace ModerateDeviations

open Set RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The first `n+1` of a sequence of supporting half-spaces define a polyhedron. -/
def supportingPolyhedron {d : ℕ} (a : ℕ → Fin d → ℝ) (b : ℕ → ℝ) (n : ℕ) :
    Set (Fin d → ℝ) :=
  facePolyhedron (fun i : Fin (n + 1) => a i) (fun _ => ⊥) (fun i => (b i : EReal))

theorem mem_supportingPolyhedron {d n : ℕ} {a : ℕ → Fin d → ℝ} {b : ℕ → ℝ}
    {x : Fin d → ℝ} :
    x ∈ supportingPolyhedron a b n ↔ ∀ j : Fin (n + 1), faceDot (a j) x ≤ b j := by
  simp only [supportingPolyhedron, facePolyhedron, mem_iInter, mem_preimage, mem_Icc,
    bot_le, true_and, EReal.coe_le_coe_iff]

/-- An intersection of closed supporting half-spaces has a decreasing
sequence of finite polyhedral approximants using the original faces. -/
theorem exists_decreasing_supportingPolyhedra {I : Type*} [Nonempty I] {d : ℕ}
    (a : I → Fin d → ℝ) (b : I → ℝ) (K : Set (Fin d → ℝ))
    (hK : K = ⋂ i, {x | faceDot (a i) x ≤ b i}) :
    ∃ e : ℕ → I,
      Antitone (supportingPolyhedron (a ∘ e) (b ∘ e)) ∧
        (⋂ n, supportingPolyhedron (a ∘ e) (b ∘ e) n) = K := by
  classical
  let U (i : I) : Set (Fin d → ℝ) := {x | b i < faceDot (a i) x}
  have hOpen : ∀ i, IsOpen (U i) := by
    intro i
    exact isOpen_lt continuous_const (continuous_faceDot_left (a i))
  have hCover : Kᶜ ⊆ ⋃ i, U i := by
    intro x hx
    by_contra h
    apply hx
    rw [hK, mem_iInter]
    intro i
    change faceDot (a i) x ≤ b i
    exact not_lt.mp (fun hi => h (mem_iUnion.mpr ⟨i, show x ∈ U i from hi⟩))
  obtain ⟨e, he⟩ := (HereditarilyLindelof_LindelofSets Kᶜ).indexed_countable_subcover
    U hOpen hCover
  refine ⟨e, ?_, ?_⟩
  · intro m n hmn x hx
    rw [mem_supportingPolyhedron] at hx ⊢
    intro j
    exact hx (Fin.castLE (Nat.succ_le_succ hmn) j)
  · ext x
    constructor
    · intro hx
      apply Classical.byContradiction
      intro h
      have hOutside : x ∈ Kᶜ := h
      obtain ⟨n, hn⟩ := mem_iUnion.mp (he hOutside)
      have hFinite := mem_supportingPolyhedron.mp (mem_iInter.mp hx n) ⟨n, Nat.lt_succ_self n⟩
      exact (not_lt_of_ge hFinite) hn
    · intro hx
      rw [hK, mem_iInter] at hx
      exact mem_iInter.mpr (fun n => mem_supportingPolyhedron.mpr (fun j => hx (e j)))

/-- The face displacement for an already self-normalized vector is
controlled by the norm of the difference and the face's own scale. -/
theorem standardized_face_displacement_le {d m : ℕ} (a : Fin m → Fin d → ℝ)
    (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j) (T W : Fin d → ℝ) (j : Fin m) :
    |faceDot (a j) (T - W)| / σ j ≤ ((∑ i, |a j i|) / σ j) * ‖T - W‖ := by
  have hSum : |faceDot (a j) (T - W)| ≤ (∑ i, |a j i|) * ‖T - W‖ := by
    unfold faceDot
    calc
      _ ≤ ∑ i, |a j i * (T - W) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a j i| * ‖T - W‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (T - W) i
      _ = _ := Finset.sum_mul .. |>.symm
  exact (div_le_div_of_nonneg_right hSum (hσ j).le).trans_eq (by ring)

end

end ModerateDeviations
