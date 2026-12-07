import Mathlib.Analysis.Convolution
import ModerateDeviations.HeterogeneousManyGroupSmoothMaximum

/-! Smoothness of the actual beta-smoothed outer maximum. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory Filter Set ContinuousLinearMap
open scoped BigOperators Convolution Topology

private theorem groupedSmoothMaximum_contDiff {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℝ) {n : ℕ∞} : ContDiff ℝ n (groupedSmoothMaximum (C := ι) τ) := by
  let S (z : ι → ℝ) := ∑ i, Real.exp (z i / τ)
  have hExp (i : ι) : ContDiff ℝ n (fun z : ι → ℝ => Real.exp (z i / τ)) :=
    ((contDiff_apply ℝ ℝ i : ContDiff ℝ n (fun z : ι → ℝ => z i)).div_const τ).exp
  have hS : ContDiff ℝ n S := ContDiff.sum (fun i _ => hExp i)
  have hPos (z : ι → ℝ) : 0 < S z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hL : ContDiff ℝ n (fun z => Real.log (S z)) := hS.log fun z => (hPos z).ne'
  exact contDiff_const.mul hL

private def betaSmoothingCompactCutoff {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ :=
  ∏ i, (1 - Real.smoothTransition ((y i) ^ 2 - 1))

private theorem betaSmoothingCompactCutoff_contDiff {ι : Type*} [Fintype ι] {n : ℕ∞} :
    ContDiff ℝ n (betaSmoothingCompactCutoff (ι := ι)) := by
  apply contDiff_prod
  intro i _
  have h : ContDiff ℝ n (fun z : ι → ℝ => z i) := contDiff_apply ℝ ℝ i
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((h.pow 2).sub contDiff_const))

private theorem betaSmoothingCompactCutoff_eq_zero_off_cube {ι : Type*} [Fintype ι]
    {y : ι → ℝ} (hy : y ∉ Set.univ.pi (fun _ => Icc (-2 : ℝ) 2)) : betaSmoothingCompactCutoff y = 0 := by
  have hy' : ¬∀ i, y i ∈ Icc (-2 : ℝ) 2 := by simpa only [Set.mem_pi, Set.mem_univ, true_implies] using hy
  obtain ⟨i, hi⟩ := not_forall.mp hy'
  have hi' : 2 < |y i| := lt_of_not_ge (fun h => hi (abs_le.mp h))
  have hsq : 4 ≤ y i ^ 2 := by rw [← sq_abs]; nlinarith only [hi', abs_nonneg (y i)]
  unfold betaSmoothingCompactCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hsq]), sub_self]

private theorem betaSmoothingCompactCutoff_neg_eq_one {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) : betaSmoothingCompactCutoff (-y) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have hsq : (y i) ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (hy i).1 (hy i).2 2
  change 1 - Real.smoothTransition ((-y i) ^ 2 - 1) = 1
  rw [neg_sq, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsq), sub_zero]

/-- The exact beta-smoothed maximum is smooth at every finite order. The
compact cutoff in the convolution proof equals one on the beta support. -/
theorem manyGroupSmoothMaximum_contDiff {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (manyGroupSmoothMaximum (C := ι) δ) := by
  let E := ι → ℝ
  let μ := smoothMaximumBetaProduct ι
  let τ := manyGroupSmoothMaximumScale ι δ
  let g (z : E) (y : E) := groupedSmoothMaximum τ (z - (δ / 2) • y) * betaSmoothingCompactCutoff y
  let K : Set E := Set.univ.pi (fun _ => Icc (-2 : ℝ) 2)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hg : ContDiff ℝ n (fun p : E × E => g p.1 p.2) := by
    have hp : ContDiff ℝ n (fun p : E × E => p.1 - (δ / 2) • p.2) :=
      contDiff_fst.sub (contDiff_snd.const_smul _)
    exact ((groupedSmoothMaximum_contDiff τ).comp hp).mul
      (betaSmoothingCompactCutoff_contDiff.comp contDiff_snd)
  have hConv : ContDiff ℝ n (fun z : E => ((fun _ : E => (1 : ℝ)) ⋆[lsmul ℝ ℝ, μ] g z) 0) := by
    apply contDiffOn_univ.mp
    refine contDiffOn_convolution_right_with_param_comp (lsmul ℝ ℝ) (v := fun _ : E => (0 : E))
      (contDiff_const.contDiffOn) isOpen_univ hK (fun z y _ hy => ?_) (locallyIntegrable_const 1) hg.contDiffOn
    exact mul_eq_zero_of_right _ (betaSmoothingCompactCutoff_eq_zero_off_cube hy)
  have hEq : manyGroupSmoothMaximum (C := ι) δ = fun z : E =>
      ((fun _ : E => (1 : ℝ)) ⋆[lsmul ℝ ℝ, μ] g z) 0 := by
    funext z
    rw [convolution_lsmul]
    unfold manyGroupSmoothMaximum
    apply integral_congr_ae
    filter_upwards [smoothMaximumBetaProduct_ae_mem ι] with y hy
    simp only [one_smul, zero_sub, g, smul_neg, sub_neg_eq_add, betaSmoothingCompactCutoff_neg_eq_one hy, mul_one]
    rfl
  exact hEq ▸ hConv

end ModerateDeviations
