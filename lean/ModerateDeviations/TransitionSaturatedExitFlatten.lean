import ModerateDeviations.TransitionSaturatedExitEntrywise

/-! Joint-vector coordinates for the saturated test. -/

namespace ModerateDeviations

open RectangleCLT Set
open scoped BigOperators

noncomputable section

/-- Split the joint vector into its mean and second-moment blocks. -/
def transitionSaturatedSplit (d : ℕ) : Vector (d+d) →L[ℝ] Vector d × Vector d :=
  (ContinuousLinearMap.pi (fun j : Fin d => ContinuousLinearMap.proj (Fin.castAdd d j))).prod
    (ContinuousLinearMap.pi (fun j : Fin d => ContinuousLinearMap.proj (Fin.natAdd d j)))

private theorem transitionSaturatedSplit_single {d : ℕ} (j : Fin (d+d)) :
    transitionSaturatedSplit d (Pi.single j 1) =
      transitionSaturatedInputBasis (finSumFinEquiv.symm j) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [finSumFinEquiv_symm_apply_castAdd]
    apply Prod.ext
    · funext l
      change (Pi.single (Fin.castAdd d k) 1 : Vector (d+d)) (Fin.castAdd d l) = (Pi.single k 1 : Vector d) l
      by_cases he : l = k
      · subst l; simp
      · rw [Pi.single_eq_of_ne ?_, Pi.single_eq_of_ne he]
        intro h
        apply he
        exact Sum.inl.inj ((finSumFinEquiv (m := d) (n := d)).injective
          (show finSumFinEquiv (Sum.inl l) = finSumFinEquiv (Sum.inl k) from h))
    · funext l
      change (Pi.single (Fin.castAdd d k) 1 : Vector (d+d)) (Fin.natAdd d l) = 0
      apply Pi.single_eq_of_ne
      intro h
      have e := (finSumFinEquiv (m := d) (n := d)).injective
        (show finSumFinEquiv (Sum.inr l) = finSumFinEquiv (Sum.inl k) from h)
      cases e
  · rw [finSumFinEquiv_symm_apply_natAdd]
    apply Prod.ext
    · funext l
      change (Pi.single (Fin.natAdd d k) 1 : Vector (d+d)) (Fin.castAdd d l) = 0
      apply Pi.single_eq_of_ne
      intro h
      have e := (finSumFinEquiv (m := d) (n := d)).injective
        (show finSumFinEquiv (Sum.inl l) = finSumFinEquiv (Sum.inr k) from h)
      cases e
    · funext l
      change (Pi.single (Fin.natAdd d k) 1 : Vector (d+d)) (Fin.natAdd d l) = (Pi.single k 1 : Vector d) l
      by_cases he : l = k
      · subst l; simp
      · rw [Pi.single_eq_of_ne ?_, Pi.single_eq_of_ne he]
        intro h
        apply he
        exact Sum.inr.inj ((finSumFinEquiv (m := d) (n := d)).injective
          (show finSumFinEquiv (Sum.inr l) = finSumFinEquiv (Sum.inr k) from h))

/-- Splitting the joint coordinates is a contraction for the supremum norm. -/
theorem transitionSaturatedSplit_opNorm_le (d : ℕ) : ‖transitionSaturatedSplit d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul, Prod.norm_def, max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  · intro j
    exact norm_le_pi_norm z (Fin.castAdd d j)
  · intro j
    exact norm_le_pi_norm z (Fin.natAdd d j)

/-- Fréchet derivative norms transfer to the joint-vector coordinates. -/
theorem transitionSaturatedSplit_iteratedFDeriv_norm_le {d k : ℕ}
    {F : Vector d × Vector d → ℝ} (hF : ContDiff ℝ k F) (z : Vector (d+d)) :
    ‖iteratedFDeriv ℝ k (F ∘ transitionSaturatedSplit d) z‖ ≤
      ‖iteratedFDeriv ℝ k F (transitionSaturatedSplit d z)‖ := by
  rw [(transitionSaturatedSplit d).iteratedFDeriv_comp_right hF z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (transitionSaturatedSplit_opNorm_le d))

/-- The gradient bound transfers directly as well. -/
theorem transitionSaturatedSplit_fderiv_norm_le {d : ℕ}
    {F : Vector d × Vector d → ℝ} (hF : Differentiable ℝ F) (z : Vector (d+d)) :
    ‖fderiv ℝ (F ∘ transitionSaturatedSplit d) z‖ ≤
      ‖fderiv ℝ F (transitionSaturatedSplit d z)‖ := by
  rw [fderiv_comp z (hF _) (transitionSaturatedSplit d).differentiableAt,
    (transitionSaturatedSplit d).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (transitionSaturatedSplit_opNorm_le d))

/-- Changing to a joint vector reindexes, and hence preserves, the sum of
absolute Hessian entries. -/
theorem transitionSaturatedSplit_coordinateHessian_sum {d : ℕ}
    {F : Vector d × Vector d → ℝ} (hF : ContDiff ℝ 2 F) (z : Vector (d+d)) :
    (∑ j : Fin (d+d), ∑ k : Fin (d+d),
      |iteratedFDeriv ℝ 2 (F ∘ transitionSaturatedSplit d) z
        (Fin.cons (Pi.single k 1) (fun _ => Pi.single j 1))|) =
    ∑ p : Fin 2 → Fin d ⊕ Fin d,
      |iteratedFDeriv ℝ 2 F (transitionSaturatedSplit d z) (transitionSaturatedInputBasis ∘ p)| := by
  let α := Fin (d+d)
  let β := Fin d ⊕ Fin d
  let H (p : Fin 2 → β) :=
    |iteratedFDeriv ℝ 2 F (transitionSaturatedSplit d z) (transitionSaturatedInputBasis ∘ p)|
  let E : α × α ≃ (Fin 2 → β) :=
    (finTwoArrowEquiv α).symm.trans (Equiv.piCongrRight (fun _ => finSumFinEquiv.symm))
  let h (q : α × α) := |iteratedFDeriv ℝ 2 (F ∘ transitionSaturatedSplit d) z
    (Fin.cons (Pi.single q.1 1) (fun _ => Pi.single q.2 1))|
  change (∑ j : α, ∑ k : α, h (k,j)) = ∑ p, H p
  rw [Finset.sum_comm, ← Fintype.sum_prod_type h]
  apply Fintype.sum_equiv E
  intro q
  dsimp only [h]
  rw [(transitionSaturatedSplit d).iteratedFDeriv_comp_right hF z le_rfl]
  change |iteratedFDeriv ℝ 2 F (transitionSaturatedSplit d z)
    (fun l => transitionSaturatedSplit d ((Fin.cons (Pi.single q.1 1)
      (fun _ => Pi.single q.2 1) : Fin 2 → Vector (d+d)) l))| = H (E q)
  congr 2
  funext l
  fin_cases l <;> simp [E, finTwoArrowEquiv, transitionSaturatedSplit_single] <;> rfl

end

end ModerateDeviations
