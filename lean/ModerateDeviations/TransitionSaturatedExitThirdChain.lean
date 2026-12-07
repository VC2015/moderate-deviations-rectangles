import ModerateDeviations.TransitionSaturatedExitEntrywise
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The third-order chain formula in the coordinate estimates. -/

namespace ModerateDeviations

open Filter Set
open scoped Topology

noncomputable section

open private transition_iteratedFDeriv_two_comp from ModerateDeviations.TransitionSaturatedExitEntrywise in
/-- Evaluate the third derivative of the composed test on three directions. -/
theorem transition_iteratedFDeriv_three_comp {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ} {g : E → H} {P : Set H} (hP : IsOpen P)
    (hf : ContDiffOn ℝ 3 f P) (hg : ContDiff ℝ 3 g) (hMap : ∀ x, g x ∈ P)
    (x : E) (w : Fin 3 → E) :
    let G := fderiv ℝ g x
    let H₁ := fderiv ℝ f (g x)
    let H₂ := iteratedFDeriv ℝ 2 f (g x)
    let B (a b : E) := iteratedFDeriv ℝ 2 g x (![a,b])
    iteratedFDeriv ℝ 3 (f ∘ g) x w =
      iteratedFDeriv ℝ 3 f (g x) (G ∘ w) +
        H₂ (![B (w 0) (w 1), G (w 2)]) +
        H₂ (![G (w 1), B (w 0) (w 2)]) +
        H₂ (![G (w 0), B (w 1) (w 2)]) +
        H₁ (iteratedFDeriv ℝ 3 g x w) := by
  intro G H₁ H₂ B
  let v := Fin.tail w
  let A (y : E) : H [×2]→L[ℝ] ℝ := iteratedFDeriv ℝ 2 f (g y)
  let Q (y : E) : E [×2]→L[ℝ] H := iteratedFDeriv ℝ 2 g y
  let J (y : E) : H →L[ℝ] ℝ := fderiv ℝ f (g y)
  let L (i : Fin 2) (y : E) : H := fderiv ℝ g y (v i)
  have hf₁ : ContDiffOn ℝ 2 (fderiv ℝ f) P :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hP).mp (show ContDiffOn ℝ (2+1) f P from hf)).2.2
  have hDiff (y : E) : ∀ᶠ z in nhds (g y), DifferentiableAt ℝ f z := by
    filter_upwards [hP.mem_nhds (hMap y)] with z hz
    exact (hf.differentiableOn (by decide) z hz).differentiableAt (hP.mem_nhds hz)
  have hDf (y : E) : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
    (hf₁.differentiableOn (by decide) _ (hMap y)).differentiableAt (hP.mem_nhds (hMap y))
  have hDg (y : E) : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 2) (by decide)).differentiable (by decide) y
  have hEq (y : E) : iteratedFDeriv ℝ 2 (f ∘ g) y v =
      A y (fun i => L i y) + J y (Q y v) :=
    transition_iteratedFDeriv_two_comp (hDiff y) (Filter.Eventually.of_forall (hg.differentiable (by decide)))
      (hDf y) (hDg y) v
  have hF₂ : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (g x) := by
    have h := ((hf.differentiableOn_iteratedFDerivWithin (m := 2) (by decide)
      hP.uniqueDiffOn) (g x) (hMap x)).differentiableAt (hP.mem_nhds (hMap x))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hP.mem_nhds (hMap x)] with z hz
    exact (iteratedFDerivWithin_of_isOpen (f := f) 2 hP hz).symm
  have hA := hF₂.hasFDerivAt.comp x ((hg.differentiable (by decide) x).hasFDerivAt)
  have hL (i : Fin 2) := (hDg x).hasFDerivAt.clm_apply (hasFDerivAt_const (v i) x)
  have hJ := (hDf x).hasFDerivAt.comp x ((hg.differentiable (by decide) x).hasFDerivAt)
  have hQ := ((hg.differentiable_iteratedFDeriv (m := 2) (by decide)) x).hasFDerivAt.continuousMultilinear_apply_const v
  have hAL := HasFDerivAt.linear_multilinear_comp hA hL
    (ContinuousLinearMap.id ℝ (H [×2]→L[ℝ] ℝ))
  have hJQ := hJ.clm_apply hQ
  have hActual := (hAL.add hJQ).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
  rw [iteratedFDeriv_succ_apply_left]
  have hComp : ContDiff ℝ 3 (f ∘ g) :=
    contDiffOn_univ.mp (hf.comp hg.contDiffOn (fun z _ => hMap z))
  have hCompJet := ((hComp.differentiable_iteratedFDeriv (m := 2) (by decide)) x).hasFDerivAt
  have hJet := hCompJet.continuousMultilinear_apply_const v
  have hT := congrArg (fun h : E →L[ℝ] ℝ => h (w 0)) (hJet.unique hActual)
  change (fderiv ℝ (iteratedFDeriv ℝ 2 (f ∘ g)) x (w 0)) v = _ at hT
  rw [hT]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flipMultilinear_apply_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_comp, zero_add, add_zero, map_zero, Function.comp_apply,
    Fin.sum_univ_two]
  have h₀ : Fin.tail (G ∘ w) = (fun j : Fin 2 => G (v j)) := rfl
  have h₁ :
      Function.update (fun i => G (v i)) 0 (B (w 0) (w 1)) = ![B (w 0) (w 1), G (w 2)] := by
    funext i
    fin_cases i <;> simp [v]
    rfl
  have h₂ :
      Function.update (fun i => G (v i)) 1 (B (w 0) (w 2)) = ![G (w 1), B (w 0) (w 2)] := by
    funext i
    fin_cases i <;> simp [v]
    rfl
  have h₃ : v = ![w 1,w 2] := by
    funext i
    fin_cases i <;> rfl
  have hB (a b : E) : (fderiv ℝ (fderiv ℝ g) x a) b = B a b := by
    change _ = iteratedFDeriv ℝ 2 g x (![a,b])
    rw [iteratedFDeriv_two_apply]
    rfl
  have hH (a b : H) : (fderiv ℝ (fderiv ℝ f) (g x) a) b = H₂ (![a,b]) := by
    change _ = iteratedFDeriv ℝ 2 f (g x) (![a,b])
    rw [iteratedFDeriv_two_apply]
    rfl
  have hT₃ : (fderiv ℝ (iteratedFDeriv ℝ 2 f) (g x) (G (w 0))) (fun i => G (v i)) =
      iteratedFDeriv ℝ 3 f (g x) (G ∘ w) := by
    rw [iteratedFDeriv_succ_apply_left, h₀]
    rfl
  have hTg : (fderiv ℝ (iteratedFDeriv ℝ 2 g) x (w 0)) v =
      iteratedFDeriv ℝ 3 g x w := by
    rw [iteratedFDeriv_succ_apply_left]
  rw [show v 0 = w 1 from rfl, show v 1 = w 2 from rfl, hB, hB, h₁, h₂, hH, hT₃, hTg]
  rw [show iteratedFDeriv ℝ 2 g x v = B (w 1) (w 2) from congrArg _ h₃]
  change _ + (_ + _) + (_ + _) = _ + _ + _ + _ + _
  ring

end

end ModerateDeviations
