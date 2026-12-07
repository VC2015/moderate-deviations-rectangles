import ModerateDeviations.TransitionSaturatedExitFirst

/-! Fréchet smoothness of the actual signed Gaussian exit on the
positive threshold region. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

private def transitionPositiveThresholds (m : ℕ) : Set (Vector m) := {b | ∀ j, 0 < b j}

private theorem transitionPositiveThresholds_isOpen (m : ℕ) :
    IsOpen (transitionPositiveThresholds m) := by
  simp only [transitionPositiveThresholds, setOf_forall]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))

private theorem transition_ridge_jacobian_zero {m r : ℕ} (u : Fin m → Vector r) (j l : Fin m)
    (hu : vectorNormSq (u j) = 1)
    (h : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) = 0 ∨
      projectionEuclideanVector (u j) - projectionEuclideanVector (u l) = 0) :
    Real.sqrt (1 - faceDot (u j) (u l) ^ 2) = 0 := by
  have hh : faceDot (u j) (u j) = 1 := by simpa only [faceDot, vectorNormSq, pow_two] using hu
  rcases h with h | h
  · have he : u l = -u j := by
      ext k
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin r) => z k) h
      change u j k + u l k = 0 at hk
      change u l k = -u j k
      linarith
    rw [he, show (-u j) = (-1 : ℝ) • u j by simp, threshold_faceDot_smul_right, hh]
    norm_num
  · have he : u j = u l := by
      ext k
      exact congrArg (fun z : EuclideanSpace ℝ (Fin r) => z k) (sub_eq_zero.mp h)
    rw [← he, hh]
    norm_num

private theorem transition_pdf_continuous : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_standardRealGaussian_density t).continuousAt)

private theorem transition_residualDensity_continuousOn {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (j l : Fin m) : ContinuousOn (fun b => hardFacetResidualDensity u b j l) P := by
  intro b hb
  let v := gaussianThresholdResidualNormals u j
  let d := gaussianThresholdResidualLevels u
  have hd : ContinuousAt (fun c => d c j) b := by
    change ContinuousAt (fun c : Vector m => fun k : Fin m => c k - c j * faceDot (u k) (u j)) b
    fun_prop
  have h : ContinuousAt (fun c : Vector m => gaussianFiniteThresholdFirst
      (Finset.univ.erase j) v (d c j) l) b :=
    (continuousAt_gaussianFiniteThresholdFirst_of_slack (Finset.univ.erase j) v (d b j)
      (hReg b hb j) l).comp (f := fun c : Vector m => d c j) (x := b) hd
  have hPDF : ContinuousAt (fun c : Vector m => gaussianPDFReal 0 1 (c j)) b :=
    transition_pdf_continuous.continuousAt.comp (continuous_apply j).continuousAt
  exact (hPDF.mul h).continuousWithinAt

private theorem transition_ridge_and_triple_continuousOn {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b ∈ P, LocalFacePairResidualRegularity u b) (j l : Fin m) :
    ContinuousOn (fun b => hardGaussianRidgeDensity u b j l) P ∧
      ∀ k, ContinuousOn (fun b => localFaceTripleDensity u b j l k) P := by
  by_cases h : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0 ∧
      projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0
  · obtain ⟨hp, hm⟩ := h
    have hjl : j ≠ l := fun h => hm (by simp [h])
    refine ⟨(transition_residualDensity_continuousOn u P hReg j l).congr
      (fun b hb => (hardFacetResidualDensity_eq_ridgeDensity u b j l hjl (hu j) (hu l) hp hm (hReg b hb j)).symm), ?_⟩
    intro k b hb
    let a := fun c : Vector m => thresholdPairFirstLevel u c j l
    let d := fun c : Vector m => thresholdPairSecondLevel u c j l
    let e := thresholdPairBisector u j l
    let f := thresholdPairDifference u j l
    let v := hardPairResidualNormals u e f
    let S := (Finset.univ.erase j).erase l
    let lev := fun c => hardPairResidualLevels u c e f (a c) (d c)
    have ha : Continuous a := by dsimp [a, thresholdPairFirstLevel]; fun_prop
    have hd : Continuous d := by dsimp [d, thresholdPairSecondLevel]; fun_prop
    have hlev : Continuous lev := by
      change Continuous (fun c : Vector m => fun k : Fin m => c k -
        a c * faceDot (u k) e - d c * faceDot (u k) f)
      fun_prop
    have hCDF := (continuousAt_gaussianFiniteThresholdFirst_of_slack S v (lev b)
      (hPair b hb j l hp hm) k).comp hlev.continuousAt
    have hPDF := (transition_pdf_continuous.comp ha).mul (transition_pdf_continuous.comp hd)
    exact ((hPDF.continuousAt.mul hCDF).div_const _).continuousWithinAt
  · have hZ : Real.sqrt (1 - faceDot (u j) (u l) ^ 2) = 0 := by
      apply transition_ridge_jacobian_zero u j l (hu j)
      by_cases h₁ : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) = 0
      · exact Or.inl h₁
      · exact Or.inr (not_not.mp (fun h₂ => h ⟨h₁, h₂⟩))
    have hr : (fun b : Vector m => hardGaussianRidgeDensity u b j l) = fun _ => 0 := by
      funext b
      simp [hardGaussianRidgeDensity, hZ]
    have ht (k : Fin m) : (fun b : Vector m => localFaceTripleDensity u b j l k) = fun _ => 0 := by
      funext b
      simp [localFaceTripleDensity, hZ]
    exact ⟨hr.symm ▸ continuousOn_const, fun k => (ht k).symm ▸ continuousOn_const⟩

private theorem transition_slope_continuousOn {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b ∈ P, LocalFacePairResidualRegularity u b) (w : Vector m) (j l : Fin m) :
    ContinuousOn (fun b => localFaceResidualDensitySlope u b w j l) P := by
  obtain ⟨hR, hQ⟩ := transition_ridge_and_triple_continuousOn u P hu hReg hPair j l
  let a := fun c : Vector m => thresholdPairFirstLevel u c j l
  let d := fun c : Vector m => thresholdPairSecondLevel u c j l
  have ha : Continuous a := by dsimp [a, thresholdPairFirstLevel]; fun_prop
  have hd : Continuous d := by dsimp [d, thresholdPairSecondLevel]; fun_prop
  exact (((ha.continuousOn.mul continuousOn_const).add (hd.continuousOn.mul continuousOn_const)).neg.mul
    hR).add (continuousOn_finset_sum _ fun k _ => continuousOn_const.mul (hQ k))

private theorem transition_first_continuousOn {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j) (j : Fin m) :
    ContinuousOn (fun b => gaussianThresholdFirst u b j) P := by
  intro b hb
  exact (hasFDerivAt_localFace_first u b j (hu j)
    (localFace_thresholdRegularity_of_residual (hReg b hb)) (hReg b hb j)).continuousAt.continuousWithinAt

private theorem transition_hessian_continuousOn {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j) (j l : Fin m) :
    ContinuousOn (fun b => localFaceHessianEntry u b j l) P := by
  by_cases h : j = l
  · simp only [localFaceHessianEntry, if_pos h]
    exact (((continuous_apply j).continuousOn.neg).mul (transition_first_continuousOn u P hu hReg j)).sub
      (continuousOn_finset_sum _ fun k _ => continuousOn_const.mul
         (transition_residualDensity_continuousOn u P hReg j k))
  · simpa only [localFaceHessianEntry, if_neg h] using transition_residualDensity_continuousOn u P hReg j l

private theorem transition_third_continuousOn {m n : ℕ} (u : Fin m → Vector (n + 1))
    (P : Set (Vector m)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b ∈ P, LocalFacePairResidualRegularity u b) (j l k : Fin m) :
    ContinuousOn (fun b => localFaceThirdDerivative u b j l k) P := by
  let w : Vector m := Pi.single k 1
  by_cases h : j = l
  · have hG := (continuousOn_const (c := -w j)).mul (transition_first_continuousOn u P hu hReg j)
    have hH := (continuous_apply j).continuousOn.mul (continuousOn_finset_sum Finset.univ (fun p _ =>
      (transition_hessian_continuousOn u P hu hReg j p).mul (continuousOn_const (c := w p))))
    have hS := continuousOn_finset_sum Finset.univ (fun p _ =>
      (continuousOn_const (c := faceDot (u p) (u j))).mul (transition_slope_continuousOn u P hu hReg hPair w j p))
    apply ((hG.sub hH).sub hS).congr
    intro b hb
    simpa only [if_pos h, w] using (hasDerivAt_localFace_third u b j l k hu (hReg b hb) (hPair b hb)).deriv
  · apply (transition_slope_continuousOn u P hu hReg hPair w j l).congr
    intro b hb
    simpa only [if_neg h, w] using (hasDerivAt_localFace_third u b j l k hu (hReg b hb) (hPair b hb)).deriv

/-- The Fréchet derivative of an actual Gaussian Hessian entry is the
row of its true third threshold derivatives. -/
theorem transitionGaussianHessian_hasFDerivAt {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (P : Set (Vector m)) (hP : IsOpen P)
    (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b ∈ P, ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b ∈ P, LocalFacePairResidualRegularity u b)
    (b : Vector m) (hb : b ∈ P) (j l : Fin m) :
    HasFDerivAt (fun b => gaussianThresholdMixed u b j l)
      (∑ k, localFaceThirdDerivative u b j l k • (ContinuousLinearMap.proj k : Vector m →L[ℝ] ℝ)) b := by
  apply hasFDerivAt_of_local_continuous_coordinate_derivatives _ _ b P hP hb
  · intro v hv k
    have h := hasDerivAt_localFace_third u v j l k hu (hReg v hv) (hPair v hv)
    change HasDerivAt _ (deriv (fun t => gaussianThresholdMixed u (Function.update v k t) j l) (v k)) _
    rw [h.deriv]
    exact h
  · intro k
    exact (transition_third_continuousOn u P hu hReg hPair j l k b hb).continuousAt (hP.mem_nhds hb)

private theorem transition_contDiffOn_succ_of_partials {m n : ℕ}
    (f : Vector m → ℝ) (d : Vector m → Fin m → ℝ) (P : Set (Vector m)) (hP : IsOpen P)
    (hd : ∀ b ∈ P, HasFDerivAt f
      (∑ j, d b j • (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ)) b)
    (hc : ∀ j, ContDiffOn ℝ n (fun b => d b j) P) : ContDiffOn ℝ (n + 1 : ℕ) f P := by
  have h : ContDiffOn ℝ n
      (fun b => ∑ j, d b j • (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ)) P := by
    apply ContDiffOn.sum
    intro j _
    exact (hc j).smul contDiffOn_const
  exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hP.uniqueDiffOn).mpr
    ⟨by simp, _, h, fun b hb => (hd b hb).hasFDerivWithinAt⟩

/-- The actual Gaussian exit is C³ on positive thresholds whenever
first and second residual sections are regular throughout that region. -/
theorem transitionGaussianFaceExit_contDiffOn_positive_of_regular {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hReg : ∀ b : Vector m, (∀ j, 0 < b j) → ∀ j, ResidualThresholdRegularity u b j)
    (hPair : ∀ b : Vector m, (∀ j, 0 < b j) → LocalFacePairResidualRegularity u b) :
    ContDiffOn ℝ 3 (gaussianFaceExit u) {b | ∀ j, 0 < b j} := by
  let P := transitionPositiveThresholds m
  have hP : IsOpen P := transitionPositiveThresholds_isOpen m
  have hR (b : Vector m) (hb : b ∈ P) : ∀ j, ResidualThresholdRegularity u b j := hReg b hb
  have hS (b : Vector m) (hb : b ∈ P) : LocalFacePairResidualRegularity u b := hPair b hb
  have hD₂ (b : Vector m) (hb : b ∈ P) (j l : Fin m) : gaussianThresholdMixed u b j l = localFaceHessianEntry u b j l :=
    gaussianThresholdMixed_eq_localFaceHessianEntry u b j l (hu j)
      (localFace_thresholdRegularity_of_residual (hR b hb)) (hR b hb j)
  have hDiff₂ (j l : Fin m) : ContDiffOn ℝ 1 (fun b => gaussianThresholdMixed u b j l) P := by
    apply transition_contDiffOn_succ_of_partials _ (fun b k => localFaceThirdDerivative u b j l k) P hP
    · intro b hb
      exact transitionGaussianHessian_hasFDerivAt u P hP hu hR hS b hb j l
    · intro k
      exact contDiffOn_zero.mpr (transition_third_continuousOn u P hu hR hS j l k)
  have hDiff₁ (j : Fin m) : ContDiffOn ℝ 2 (fun b => gaussianThresholdFirst u b j) P := by
    apply transition_contDiffOn_succ_of_partials _ (fun b l => gaussianThresholdMixed u b j l) P hP
    · intro b hb
      simpa only [hD₂ b hb] using hasFDerivAt_localFace_first u b j (hu j)
        (localFace_thresholdRegularity_of_residual (hR b hb)) (hR b hb j)
    · exact hDiff₂ j
  have hCDF : ContDiffOn ℝ 3 (gaussianThresholdCDF u) P := by
    apply transition_contDiffOn_succ_of_partials _ (gaussianThresholdFirst u) P hP
    · intro b hb
      exact hasFDerivAt_gaussianThresholdCDF_of_slack u b hu
        (localFace_thresholdRegularity_of_residual (hR b hb))
    · exact hDiff₁
  rw [show gaussianFaceExit u = (fun b => 1 - gaussianThresholdCDF u b) from
    funext (gaussianFaceExit_eq_one_sub_CDF u)]
  exact (contDiffOn_const (c := (1 : ℝ))).sub hCDF

/-- For actual signed coordinate faces, no extra threshold regularity
premises are needed in the smoothness conclusion. -/
theorem transitionGaussianFaceExit_contDiffOn_positive {d m n : ℕ}
    (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
    (honto : Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z))
    (hU : ∀ j, vectorNormSq (U j) = 1) (hs : ∀ j, |s j| = 1)
    (hi : Function.Injective (fun j => (i j, s j))) :
    ContDiffOn ℝ 3 (gaussianFaceExit (fun j => s j • U (i j))) {b | ∀ j, 0 < b j} := by
  let u := fun j => s j • U (i j)
  have hu (j : Fin m) : vectorNormSq (u j) = 1 := by
    change vectorNormSq (s j • U (i j)) = 1
    simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change s j ^ 2 * vectorNormSq (U (i j)) = 1
    rw [hU, ← sq_abs, hs, one_pow, mul_one]
  apply transitionGaussianFaceExit_contDiffOn_positive_of_regular u hu
  · intro b hb
    obtain ⟨hI, hW⟩ := localFace_coordinate_witnesses U i s b honto hs hi hb
    exact actualFacet_residualThresholdRegularity u b hI hW
  · intro b hb
    exact localFace_signed_pairResidualRegularity U i s b honto hU hs hi hb

end

end ModerateDeviations
