import ModerateDeviations.TransitionBandCovariancePadding

/-! The signed transform preserves the absolute entry sum bound for the Hessian. -/

namespace ModerateDeviations

open RectangleCLT
open scoped BigOperators

noncomputable section

/-- Moving from the selected signed faces back to the original coordinates
can only decrease the absolute entry sum of the Hessian. -/
theorem transitionBandFaceShift_hessian_abs_sum_le {d : ℕ}
    (I : Finset (TransitionFace d)) (M : Fin I.card → Fin I.card → ℝ) :
    (∑ j : Fin d, ∑ k : Fin d,
      |-(∑ a, ∑ l, (transitionBandFaceShift I (Pi.single j 1) a *
        transitionBandFaceShift I (Pi.single k 1) l) * M a l)|) ≤
      ∑ a, ∑ l, |M a l| := by
  let Q (j : Fin d) (a : Fin I.card) := |transitionBandFaceShift I (Pi.single j 1) a|
  have hQ (a : Fin I.card) : ∑ j, Q j a = 1 := by
    simp [Q, Pi.single_apply, abs_mul, abs_ite]
  calc
    _ ≤ ∑ j, ∑ k, ∑ a, ∑ l, (Q j a * Q k l) * |M a l| := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      simpa only [abs_mul, Q] using (Finset.abs_sum_le_sum_abs
        (fun l => (transitionBandFaceShift I (Pi.single j 1) a *
          transitionBandFaceShift I (Pi.single k 1) l) * M a l) Finset.univ)
    _ = ∑ a, ∑ l, ∑ j, ∑ k, (Q j a * Q k l) * |M a l| := by
      calc
        _ = ∑ j, ∑ a, ∑ k, ∑ l, (Q j a * Q k l) * |M a l| :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
        _ = ∑ a, ∑ j, ∑ k, ∑ l, (Q j a * Q k l) * |M a l| := Finset.sum_comm
        _ = ∑ a, ∑ j, ∑ l, ∑ k, (Q j a * Q k l) * |M a l| :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => Finset.sum_comm))
        _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hQ, one_mul]

end

end ModerateDeviations
