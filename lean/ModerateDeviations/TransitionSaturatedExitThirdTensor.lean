import ModerateDeviations.TransitionSaturatedExitThirdChain

/-! A bound for summing contractions of a multilinear form. -/

namespace ModerateDeviations

open RectangleCLT
open scoped BigOperators

noncomputable section

/-- Absolute sums of multilinear evaluations over independent choices
factor into the entrywise norm and the absolute column sums. -/
theorem transition_multilinear_sum_abs_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (L : ContinuousMultilinearMap ℝ (fun _ : ι => Vector m) ℝ)
    (D : ∀ i, κ i → Vector m) (C : ι → ℝ)
    (h : ∀ i j, ∑ a, |D i a j| ≤ C i) :
    (∑ p : ∀ i, κ i, |L (fun i => D i (p i))|) ≤
      (∑ q : ι → Fin m, |L (fun i => Pi.single (q i) 1)|) * (∏ i, C i) := by
  classical
  let A (q : ι → Fin m) := |L (fun i => Pi.single (q i) 1)|
  have hSum (p : ∀ i, κ i) : (fun i => D i (p i)) =
      fun i => ∑ j, D i (p i) j • (Pi.single j 1 : Vector m) := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk.symm, smul_zero]
    · simp
  have hPoint (p : ∀ i, κ i) : |L (fun i => D i (p i))| ≤
      ∑ q : ι → Fin m, A q * ∏ i, |D i (p i) (q i)| := by
    rw [hSum p, L.map_sum_finset]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q _ => ?_))
    rw [L.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod, mul_comm]
  refine (Finset.sum_le_sum (fun p _ => hPoint p)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q _
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i (a : κ i) => |D i a (q i)|)]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (fun i _ => h i (q i))) (abs_nonneg _)

universe u

/-- Sum two independent arguments of a bilinear form using the absolute
sums of their coordinates and the absolute sum of the entries of the form. -/
theorem transition_multilinear_pair_sum_abs_apply_le
    {α β : Type u} [Fintype α] [Fintype β] {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vector m) ℝ)
    (D₁ : α → Vector m) (D₂ : β → Vector m) (B₁ B₂ : ℝ)
    (h₁ : ∀ j, ∑ a, |D₁ a j| ≤ B₁) (h₂ : ∀ j, ∑ b, |D₂ b j| ≤ B₂) :
    (∑ a, ∑ b, |L (![D₁ a,D₂ b])|) ≤
      (∑ q : Fin 2 → Fin m, |L (fun i => Pi.single (q i) 1)|) * (B₁ * B₂) := by
  let κ : Fin 2 → Type u := ![α, β]
  let FI : ∀ i : Fin 2, Fintype (κ i) :=
    Fin.cons ‹Fintype α› (Fin.cons ‹Fintype β› finZeroElim)
  letI : ∀ i : Fin 2, Fintype (κ i) := FI
  let D : ∀ i, κ i → Vector m :=
    Fin.cons D₁ (Fin.cons D₂ finZeroElim)
  let C : Fin 2 → ℝ := ![B₁, B₂]
  have h : ∀ i j, ∑ a, |D i a j| ≤ C i := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa only [D, C, FI, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero] using h₁
    · simpa only [D, C, FI, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_one] using h₂
  have hval (a : α) (b : β) :
      |L (![D₁ a,D₂ b])| =
        |L (fun i => D i (prodEquivPiFinTwo α β (a,b) i))| := by
    congr 2
    ext i
    fin_cases i <;> rfl
  calc
    _ = ∑ z : α × β, |L (![D₁ z.1,D₂ z.2])| :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ p : ∀ i, κ i, |L (fun i => D i (p i))| :=
      Fintype.sum_equiv (prodEquivPiFinTwo α β) _ _ (fun z => hval z.1 z.2)
    _ ≤ _ := by
      simpa only [C, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        using transition_multilinear_sum_abs_apply_le L D C h

/-- A permutation of the three arguments does not affect an aggregate
over all independent choices. -/
theorem transition_sum_finThree_pair {α M : Type*} [Fintype α] [AddCommMonoid M]
    (e : Equiv.Perm (Fin 3)) (f : α → (Fin 2 → α) → M) :
    (∑ p : Fin 3 → α, f (p (e 0)) ![p (e 1),p (e 2)]) =
      ∑ a, ∑ q : Fin 2 → α, f a q := by
  classical
  calc
    _ = ∑ p : Fin 3 → α, f (p 0) ![p 1,p 2] :=
      Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl α)) _ _ (fun _ => by simp)
    _ = ∑ z : α × (Fin 2 → α), f z.1 z.2 := by
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => α)).symm
      intro p
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := Fintype.sum_prod_type _

/-- A triple indexed by functions on `Fin 3` can be summed one index
at a time, in any prescribed permutation. -/
theorem transition_sum_finThree {α M : Type*} [Fintype α] [AddCommMonoid M]
    (e : Equiv.Perm (Fin 3)) (f : α → α → α → M) :
    (∑ p : Fin 3 → α, f (p (e 0)) (p (e 1)) (p (e 2))) =
      ∑ a, ∑ b, ∑ c, f a b c := by
  classical
  calc
    _ = ∑ a, ∑ q : Fin 2 → α, f a (q 0) (q 1) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one]
        using transition_sum_finThree_pair e (fun a q => f a (q 0) (q 1))
    _ = _ := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      calc
        _ = ∑ z : α × α, f a z.1 z.2 :=
          Fintype.sum_equiv (finTwoArrowEquiv α) _ _ (fun _ => rfl)
        _ = _ := Fintype.sum_prod_type _

end

end ModerateDeviations
