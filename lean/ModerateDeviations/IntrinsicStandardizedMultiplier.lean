import ModerateDeviations.IntrinsicThresholdDeformation

/-! Relative restoration for all four multiplier laws after empirical standardization. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The common relative calibration error before taking the replication root. -/
def intrinsicMultiplierRestorationError {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (τS τG s δ δVar w : ℝ) : ℝ :=
  δ + 2 * (k : ℝ) * Real.exp (-s) + 2 * signedRestorationWidthRadius (n := n) P τS τG s * w +
    gaussianRectangleMultiplicativeConstant * (2 * (τS + δVar)) * w ^ 2

/-- A retained comparison for the two unstandardized Gaussian multiplier
laws gives fixed-sample relative accuracy for all four actual multiplier laws.
The expansion error comes from the empirical log standard deviations. -/
theorem Observations.multiplier_relative_all_of_signedRepresentatives_width
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (sample : Fin n → Vector d) {τS τG s δ δVar α : ℝ}
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τG)
    (hτS : 0 ≤ τS) (hτG : 0 ≤ τG) (hs : 1 ≤ s) (hα : 0 < α)
    (hδVar : 0 ≤ δVar) (hVarianceSmall : τS + δVar ≤ 1 / 2)
    (hRows : ∀ centered j, ‖clusterGaussianRow (multiplierCoefficients centered false sample) j -
      representativeValue (reps.negative j)
        (clusterGaussianRow (multiplierCoefficients centered false sample) (reps.representative j).val)‖ ≤ τS)
    (hVar : ∀ centered l, |‖clusterGaussianRow (multiplierCoefficients centered false sample)
      (signedRetainedSelect reps l)‖ ^ 2 - 1| ≤ δVar)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hComparison : ∀ centered, RetainedReplicaComparison
      (replicationCount (gaussianExitProbability h.gaussianTarget A)) (signedRetainedSelect reps)
        (multiplierCoefficients centered false sample) h.gaussianFactor δ)
    (hSmall : intrinsicMultiplierRestorationError (n := n) h.gaussianFactor
      (replicationCount (gaussianExitProbability h.gaussianTarget A)) τS τG s δ δVar
        (tailAdjustedWidth h.gaussianWidth α) ≤ 1 / 8) :
    ∀ centered standardized,
      |gaussianExitProbability (multiplierLaw centered standardized sample) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤
        16 * intrinsicMultiplierRestorationError (n := n) h.gaussianFactor
          (replicationCount (gaussianExitProbability h.gaussianTarget A)) τS τG s δ δVar
            (tailAdjustedWidth h.gaussianWidth α) := by
  intro centered standardized
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  have hp : 0 < p := hα.trans_le hEligible
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  let hRep := observations_copyArray (k := k) h hk
  let F := multiplierCoefficients centered false sample
  let σ (j : Fin d) := ‖clusterGaussianRow F j‖
  let c (j : Fin d) := if standardized then Real.log (σ j) else 0
  let D := 2 * (τS + δVar)
  let Q := multiplicativeThresholdRectangle A c
  let cRep (j : Fin (k*d)) := c (finProdFinEquiv.symm j).2
  let η := signedRestorationWidthRadius (n := n) h.gaussianFactor τS τG s
  let w := tailAdjustedWidth h.gaussianWidth α
  have hσ (j : Fin d) : 0 < σ j ∧ |Real.log (σ j)| ≤ D := by
    exact signedRepresentative_abs_log_rowNorm_le F (signedRetainedSelect reps) (signedRetainedIndex reps)
      reps.negative hVarianceSmall
      (fun j => by simpa only [signedRetainedSelect_index] using hRows centered j) (hVar centered) j
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc (j : Fin d) : |c j| ≤ D := by
    cases standardized
    · simpa [c] using hD
    · exact (hσ j).2
  have hDraw (e : Vector n) : multiplierDraw centered standardized sample e =
      fun j => F.mulVec e j / Real.exp (c j) := by
    funext j
    cases standardized
    · simp [c, F, multiplierDraw]
    · have h := multiplierDraw_standardized_eq_div_clusterRowNorm (n := n) (by have := h.sampleSize; omega)
        centered sample e j
      change _ = F.mulVec e j / Real.exp (Real.log (σ j))
      rw [Real.exp_log (hσ j).1]
      exact h
  have hActualSet : {e : Fin k → Vector n | ∀ r, F.mulVec (e r) ∈ Q.carrier} =
      {e : Fin k → Vector n | ∀ r, multiplierDraw centered standardized sample (e r) ∈ A.carrier} := by
    ext e
    simp only [Set.mem_setOf_eq, Q, mem_multiplicativeThresholdRectangle, hDraw]
  have hCopy : (copyRectangle (k := k) Q).carrier =
      (multiplicativeThresholdRectangle (copyRectangle (k := k) A) cRep).carrier := by
    ext x
    rw [mem_copyRectangle, mem_multiplicativeThresholdRectangle, mem_copyRectangle]
    simp only [Q, mem_multiplicativeThresholdRectangle, cRep, Equiv.symm_apply_apply]
  have hUnit (j : Fin (k*d)) : (hRep.gaussianFactor * hRep.gaussianFactor.transpose) j j = 1 := by
    rw [hRep.gaussianFactor_covariance, hRep.correlation_diagonal]
  have hAdd := h.signedRestoration_width_additive_of_retained_comparison hk F
    (signedRetainedSelect reps) (signedRetainedIndex reps) reps.negative Q hτS hτG hs
    (fun j => by simpa only [signedRetainedSelect_index] using hRows centered j)
    (fun j => by simpa only [signedRetainedSelect_index] using reps.close j) (hComparison centered)
  have hDeform : |hRep.gaussianTarget.real (copyRectangle (k := k) Q).carrier -
      hRep.gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤
      gaussianRectangleMultiplicativeConstant * D * hRep.gaussianWidth ^ 2 := by
    rw [hCopy]
    exact gaussianClosedRectangle_multiplicativeThreshold_le hRep.dimension hRep.gaussianFactor hUnit
      (copyRectangle (k := k) A) cRep hD (fun j => hc _)
  have hWidth : hRep.gaussianWidth ≤ w := by
    have hLog : Real.log (k : ℝ) ≤ Real.log (1 / α) := Real.log_le_log (Nat.cast_pos.mpr hk)
      (replicationCount_le_inv hα hEligible hp₁)
    exact (gaussianWidth_copyArray_le h hk).trans (add_le_add_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog (by norm_num))) _)
  have hWidth0 : 0 ≤ hRep.gaussianWidth := gaussianMaximumMean_nonneg _
  have hη : 0 ≤ η := by
    have hSG : 0 ≤ standardizedSignedContrastWidth h.gaussianFactor := GenericChaining.gaussianWidth_nonneg _
    have hC0 := GenericChaining.gaussianMajorizingConstant_pos
    unfold η signedRestorationWidthRadius
    positivity
  have hCD : 0 ≤ gaussianRectangleMultiplicativeConstant * D := by
    have hCM := Real.exp_pos (3 / 2)
    unfold gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
    positivity
  have hBound : |(copyMeasure k (standardGaussian n)).real
      {e | ∀ r, F.mulVec (e r) ∈ Q.carrier} -
        hRep.gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤
      intrinsicMultiplierRestorationError (n := n) h.gaussianFactor k τS τG s δ δVar w := by
    refine (abs_sub_le _ (hRep.gaussianTarget.real (copyRectangle (k := k) Q).carrier) _).trans
      ((add_le_add hAdd hDeform).trans ?_)
    have hShell := mul_le_mul_of_nonneg_left hWidth (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη)
    have hThreshold := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWidth0 hWidth 2) hCD
    change _ ≤ δ + 2 * (k : ℝ) * Real.exp (-s) + 2 * η * w +
      gaussianRectangleMultiplicativeConstant * D * w ^ 2
    change δ + 2 * (k : ℝ) * Real.exp (-s) + 2 * η * hRep.gaussianWidth +
      gaussianRectangleMultiplicativeConstant * D * hRep.gaussianWidth ^ 2 ≤ _
    linarith only [hShell, hThreshold]
  rw [hActualSet, copy_survival_probability k (standardGaussian n)
    (measurable_multiplierDraw_fixed centered standardized sample) A.measurableSet_carrier,
    gaussianTarget_copyArray_survival h hk A] at hBound
  have hFExit : (standardGaussian n).real
      (multiplierDraw centered standardized sample ⁻¹' A.carrier)ᶜ =
      gaussianExitProbability (multiplierLaw centered standardized sample) A := by
    simp only [gaussianExitProbability, exitProbability, Set.preimage_id, multiplierLaw, Measure.real,
      Measure.map_apply (measurable_multiplierDraw_fixed centered standardized sample)
        A.measurableSet_carrier.compl, Set.preimage_compl]
  rw [hFExit] at hBound
  exact root hp hp₁ measureReal_nonneg measureReal_le_one hSmall hBound

end

end ModerateDeviations
