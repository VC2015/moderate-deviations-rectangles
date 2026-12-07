import ModerateDeviations.HeterogeneousBetaGumbelHessian
import ModerateDeviations.HeterogeneousManyGroupContDiff
import Mathlib.Data.Matrix.Notation

/-! Fréchet derivative bounds for the outer many-group smooth maximum. -/

noncomputable section

namespace ModerateDeviations

open scoped BigOperators

private theorem deriv_iteratedFDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {n : ℕ} (z : E) (m : Fin (n + 1) → E)
    (hf : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z) :
    deriv (fun t : ℝ => iteratedFDeriv ℝ n f (z + t • m 0) (Fin.tail m)) 0 =
      iteratedFDeriv ℝ (n + 1) f z m := by
  let b := Fin.tail m
  let ev : (E[×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun L => L b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (∏ i, ‖b i‖) (fun L => by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using L.le_opNorm b)
  have hLine : HasDerivAt (fun t : ℝ => z + t • m 0) (m 0) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const (m 0)).const_add z)
  have hF : HasFDerivAt (iteratedFDeriv ℝ n f) (fderiv ℝ (iteratedFDeriv ℝ n f) z)
      ((fun t : ℝ => z + t • m 0) 0) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hC := hF.comp_hasDerivAt 0 hLine
  rw [iteratedFDeriv_succ_apply_left]
  exact (ev.hasFDerivAt.comp_hasDerivAt 0 hC).deriv

private theorem deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (z u : E) :
    deriv (fun t : ℝ => f (z + t • u)) 0 = iteratedFDeriv ℝ 1 f z ![u] := by
  have hLine : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z)
  have hF : HasFDerivAt f (fderiv ℝ f z) ((fun t : ℝ => z + t • u) 0) := by
    simpa only [zero_smul, add_zero] using (hf z).hasFDerivAt
  rw [iteratedFDeriv_one_apply]
  exact (hF.comp_hasDerivAt 0 hLine).deriv

private theorem mixedSecond_deriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z u v : E) :
    deriv (fun α : ℝ => deriv (fun β : ℝ => f (z + α • v + β • u)) 0) 0 =
      iteratedFDeriv ℝ 2 f z ![v, u] := by
  simp_rw [fun α : ℝ => deriv_line (hf.differentiable (by norm_num)) (z + α • v) u]
  exact deriv_iteratedFDeriv_line f z ![v, u] ((hf.differentiable_iteratedFDeriv (by decide)) z)

private theorem mixedThird_deriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 3 f) (z u v w : E) :
    deriv (fun γ : ℝ => deriv (fun α : ℝ => deriv (fun β : ℝ =>
      f (z + γ • w + α • v + β • u)) 0) 0) 0 =
      iteratedFDeriv ℝ 3 f z ![w, v, u] := by
  simp_rw [fun γ : ℝ => mixedSecond_deriv_eq_iteratedFDeriv (hf.of_le (by decide)) (z + γ • w) u v]
  exact deriv_iteratedFDeriv_line f z ![w, v, u] ((hf.differentiable_iteratedFDeriv (by decide)) z)

/-- The mixed second Fréchet derivative has the product of the two group `L³` norms. -/
theorem manyGroupSmoothMaximum_iteratedFDeriv_two_abs_le {C : Type*} [Fintype C] [Nonempty C]
    (z u v : C → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |iteratedFDeriv ℝ 2 (manyGroupSmoothMaximum δ) z ![v, u]| ≤
      (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / (δ / 2) *
        (manyGroupL3 u * manyGroupL3 v) := by
  obtain ⟨L, hL, hBound⟩ := manyGroupSmoothMaximum_mixedSecond_abs_le z u v hδ
  have hEq := mixedSecond_deriv_eq_iteratedFDeriv (manyGroupSmoothMaximum_contDiff δ) z u v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEq
  rw [← hEq]
  convert hBound using 2
  exact hL.deriv

/-- The mixed third Fréchet derivative has the product of the three group `L³` norms. -/
theorem manyGroupSmoothMaximum_iteratedFDeriv_three_abs_le {C : Type*} [Fintype C] [Nonempty C]
    (z u v w : C → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |iteratedFDeriv ℝ 3 (manyGroupSmoothMaximum δ) z ![w, v, u]| ≤
      betaCDFProductThirdConstant / (δ / 2) ^ 2 * (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w) := by
  obtain ⟨L, hL, hBound⟩ := manyGroupSmoothMaximum_mixedThird_abs_le z u v w hδ
  have hEq := mixedThird_deriv_eq_iteratedFDeriv (manyGroupSmoothMaximum_contDiff δ) z u v w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEq
  rw [← hEq]
  convert hBound using 2
  exact hL.deriv

end ModerateDeviations
