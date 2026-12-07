import ModerateDeviations.TransitionSaturatedExitOuterSmooth
import ModerateDeviations.TransitionSaturatedExitChain

/-! From the Gaussian threshold coordinate tensors to their operator norms. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

private theorem transitionFaceExit_gradient {m n : ℕ} (u : Fin m → Vector (n + 1))
    (b : Vector m) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hreg : ∀ j, ResidualThresholdRegularity u b j) :
    HasFDerivAt (gaussianFaceExit u)
      (-(∑ j, gaussianThresholdFirst u b j • (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ))) b := by
  rw [show gaussianFaceExit u = (fun t => 1 - gaussianThresholdCDF u t) from
    funext (gaussianFaceExit_eq_one_sub_CDF u)]
  simpa only [zero_sub] using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) b).sub
    (hasFDerivAt_gaussianThresholdCDF_of_slack u b hu (localFace_thresholdRegularity_of_residual hreg))

private theorem transitionFaceExit_iteratedFDeriv_two_eval {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hP : IsOpen P) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j) (b : Vector m) (hb : b ∈ P)
    (w : Fin 2 → Vector m) :
    iteratedFDeriv ℝ 2 (gaussianFaceExit u) b w =
      -(∑ j, ∑ l, gaussianThresholdMixed u b j l * w 0 l * w 1 j) := by
  let p (j : Fin m) : Vector m →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let H (j : Fin m) : Vector m →L[ℝ] ℝ := ∑ l, gaussianThresholdMixed u b j l • p l
  have hJ (j : Fin m) : HasFDerivAt (fun c => gaussianThresholdFirst u c j) (H j) b := by
    simp only [H, gaussianThresholdMixed_eq_localFaceHessianEntry u b j _ (hu j)
      (localFace_thresholdRegularity_of_residual (hReg b hb)) (hReg b hb j)]
    exact hasFDerivAt_localFace_first u b j (hu j) (localFace_thresholdRegularity_of_residual
      (hReg b hb)) (hReg b hb j)
  have hActual : HasFDerivAt (fderiv ℝ (gaussianFaceExit u))
      (-(∑ j, (H j).smulRight (p j))) b := by
    have h := (HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hJ j).smul_const (p j))).neg
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hP.mem_nhds hb] with c hc
    exact (transitionFaceExit_gradient u c hu (hReg c hc)).fderiv
  rw [iteratedFDeriv_two_apply, hActual.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, H, p]
  simp_rw [Finset.sum_mul]

private theorem transitionFaceExit_iteratedFDeriv_three_eval {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hP : IsOpen P) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b ∈ P, LocalFacePairResidualRegularity u b)
    (hSmooth : ContDiffOn ℝ 3 (gaussianFaceExit u) P) (b : Vector m) (hb : b ∈ P)
    (w : Fin 3 → Vector m) :
    iteratedFDeriv ℝ 3 (gaussianFaceExit u) b w =
      -(∑ j, ∑ l, ∑ k, localFaceThirdDerivative u b j l k * w 0 k * w 1 l * w 2 j) := by
  let g := gaussianFaceExit u
  let v : Fin 2 → Vector m := Fin.tail w
  let A : Vector m → Vector m [×2]→L[ℝ] ℝ := iteratedFDeriv ℝ 2 g
  have hDiff : DifferentiableAt ℝ A b := by
    have h := ((hSmooth.differentiableOn_iteratedFDerivWithin (m := 2) (by decide)
      hP.uniqueDiffOn) b hb).differentiableAt (hP.mem_nhds hb)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hP.mem_nhds hb] with c hc
    exact (iteratedFDerivWithin_of_isOpen (f := g) 2 hP hc).symm
  have hEval := hDiff.hasFDerivAt.continuousMultilinear_apply_const v
  let p (k : Fin m) : Vector m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let J (j l : Fin m) : Vector m →L[ℝ] ℝ := ∑ k, localFaceThirdDerivative u b j l k • p k
  have hThird (j l : Fin m) :
      HasFDerivAt (fun c => gaussianThresholdMixed u c j l) (J j l) b :=
    transitionGaussianHessian_hasFDerivAt u P hP hu hReg hPair b hb j l
  have hActual : HasFDerivAt (fun c => A c v) (-(∑ j, ∑ l, (v 1 j * v 0 l) • J j l)) b := by
    have h := (HasFDerivAt.sum (u := Finset.univ) (fun j _ =>
      HasFDerivAt.sum (u := Finset.univ) (fun l _ => (hThird j l).const_smul (v 1 j * v 0 l)))).neg
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hP.mem_nhds hb] with c hc
    rw [show A c v = iteratedFDeriv ℝ 2 (gaussianFaceExit u) c v from rfl,
      transitionFaceExit_iteratedFDeriv_two_eval u P hP hu hReg c hc]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    simp only [smul_eq_mul]
    ring
  have hEqual := hEval.unique hActual
  rw [iteratedFDeriv_succ_apply_left]
  have h := congrArg (fun L : Vector m →L[ℝ] ℝ => L (w 0)) hEqual
  change (fderiv ℝ A b (w 0)) v = _ at h
  rw [show (fderiv ℝ (iteratedFDeriv ℝ 2 (gaussianFaceExit u)) b (w 0)) (Fin.tail w) =
    (fderiv ℝ A b (w 0)) v from rfl, h]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, J, p]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change w 2 j * w 1 l * (localFaceThirdDerivative u b j l k * w 0 k) = _
  ring

private theorem transition_abs_coord_le_norm {m : ℕ} (v : Vector m) (j : Fin m) :
    |v j| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j

private theorem transitionFaceExit_gradient_opNorm_bound {m n : ℕ} (u : Fin m → Vector (n + 1))
    (b : Vector m) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ j, ResidualThresholdRegularity u b j) :
    ‖iteratedFDeriv ℝ 1 (gaussianFaceExit u) b‖ ≤ ∑ j, |gaussianThresholdFirst u b j| := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  intro w
  rw [iteratedFDeriv_one_apply, (transitionFaceExit_gradient u b hu hReg).fderiv]
  simp only [Real.norm_eq_abs, ContinuousLinearMap.neg_apply, abs_neg, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.prod_univ_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (transition_abs_coord_le_norm _ _) (abs_nonneg _)

private theorem transitionFaceExit_hessian_opNorm_bound {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hP : IsOpen P) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j) (b : Vector m) (hb : b ∈ P) :
    ‖iteratedFDeriv ℝ 2 (gaussianFaceExit u) b‖ ≤ ∑ j, ∑ l, |gaussianThresholdMixed u b j l| := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  intro w
  rw [transitionFaceExit_iteratedFDeriv_two_eval u P hP hu hReg b hb]
  simp only [Real.norm_eq_abs, abs_neg, Fin.prod_univ_two]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ =>
    Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (transition_abs_coord_le_norm _ _) (abs_nonneg _))
    (transition_abs_coord_le_norm _ _) (abs_nonneg _) (by positivity)

private theorem transitionFaceExit_third_opNorm_bound {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hP : IsOpen P) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b ∈ P, LocalFacePairResidualRegularity u b)
    (hSmooth : ContDiffOn ℝ 3 (gaussianFaceExit u) P) (b : Vector m) (hb : b ∈ P) :
    ‖iteratedFDeriv ℝ 3 (gaussianFaceExit u) b‖ ≤ ∑ j, ∑ l, ∑ k, |localFaceThirdDerivative u b j l k| := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
  intro w
  rw [transitionFaceExit_iteratedFDeriv_three_eval u P hP hu hReg hPair hSmooth b hb]
  simp only [Real.norm_eq_abs, abs_neg, Fin.prod_univ_three]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ =>
      Finset.abs_sum_le_sum_abs _ _)))).trans ?_)
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro k _
  simp only [abs_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (transition_abs_coord_le_norm _ _) (abs_nonneg _))
    (transition_abs_coord_le_norm _ _) (abs_nonneg _) (by positivity))
    (transition_abs_coord_le_norm _ _) (abs_nonneg _) (by positivity)

/-- The relative bounds of the local-face lemma hold in Fréchet
operator norm for the actual Gaussian exit, on the positive band. -/
theorem transitionGaussianFaceExit_relative_iteratedFDeriv {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ A ≥ 1, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j - x| ≤ (c / 12) * x) →
      let u := fun j => s j • U (i j)
      let P : Set (Vector m) := {b | ∀ j, 0 < b j}
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDerivWithin ℝ k (gaussianFaceExit u) P b‖ ≤ A * gaussianFaceExit u b * (1 + x) ^ k := by
  obtain ⟨C, hC, hBounds⟩ := localFace_relative_first_second_third ha hc hc₁
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro d m n U i s b x honto hU hs hi hGap hx hScale hBand u P k hk₀ hk₃
  obtain ⟨hu, _⟩ := localFace_signed_unit_gap U i s hU hs hi hGap
  obtain ⟨h₁, h₂, h₃⟩ := hBounds U i s b x honto hU hs hi hGap hx hScale hBand
  have hP : IsOpen P := by
    simp only [P, setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))
  have hb : b ∈ P := by
    intro j
    have h := (abs_le.mp (hBand j)).1
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx.le
    linarith only [h, hcx, hx]
  have hReg (v : Vector m) (hv : v ∈ P) : ∀ j, ResidualThresholdRegularity u v j := by
    obtain ⟨hI, hW⟩ := localFace_coordinate_witnesses U i s v honto hs hi hv
    exact actualFacet_residualThresholdRegularity u v hI hW
  have hPair (v : Vector m) (hv : v ∈ P) : LocalFacePairResidualRegularity u v :=
    localFace_signed_pairResidualRegularity U i s v honto hU hs hi hv
  have hSmooth : ContDiffOn ℝ 3 (gaussianFaceExit u) P :=
    transitionGaussianFaceExit_contDiffOn_positive U i s honto hU hs hi
  rw [iteratedFDerivWithin_of_isOpen k hP hb]
  have hK : C * gaussianFaceExit u b * (1 + x) ^ k ≤
      max 1 C * gaussianFaceExit u b * (1 + x) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg) (by positivity)
  refine le_trans ?_ hK
  interval_cases k
  · simpa only [pow_one] using (transitionFaceExit_gradient_opNorm_bound u b hu (hReg b hb)).trans h₁
  · exact (transitionFaceExit_hessian_opNorm_bound u P hP hu hReg b hb).trans h₂
  · exact (transitionFaceExit_third_opNorm_bound u P hP hu hReg hPair hSmooth b hb).trans h₃

end

end ModerateDeviations
