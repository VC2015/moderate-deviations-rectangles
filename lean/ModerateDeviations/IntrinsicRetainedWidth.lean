import ModerateDeviations.IntrinsicRetainedComparison

/-! The Gaussian width for the actual retained contrast features. -/

namespace ModerateDeviations

open MeasureTheory GenericChaining RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

private def normalizedContrastMaximum {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (x : Vector d) : ℝ :=
  ‖fun i : Fin (d * d) =>
    sampleContrast (blockIndex.symm i) x / Real.sqrt (sampleContrastVariance R (blockIndex.symm i))‖

private theorem measurable_normalizedContrastMaximum {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (normalizedContrastMaximum R) := by
  apply Measurable.norm
  apply measurable_pi_lambda
  intro i
  apply Measurable.div_const
  unfold sampleContrast
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).add (measurable_pi_apply _)
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

private theorem gaussianMaximum_normalizedContrastRows {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) (g : Vector p) :
    gaussianMaximum (signedVectors (normalizedSignedContrastRows A)) g =
      normalizedContrastMaximum (A * A.transpose) (A.mulVec g) := by
  simp only [gaussianMaximum, signedGaussianLinear, signedMaximum_eq_norm, normalizedContrastMaximum]
  congr 1
  funext i
  simp only [normalizedSignedContrastRows, gaussianLinear_smul, gaussianLinear_signedContrastCoefficient,
    ← signedContrastCoefficient_norm_sq, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
  ring

private theorem retained_sampleContrast_match {m d p : ℕ} (select : Fin m → Fin d)
    (hInjective : Function.Injective select) (F : Matrix (Fin d) (Fin p) ℝ)
    (v : Fin m × Fin m) :
    ∃ w : Fin d × Fin d,
      sampleContrastVariance ((retainedGaussianFactor select F) * (retainedGaussianFactor select F).transpose) v =
        sampleContrastVariance (F * F.transpose) w ∧
      ∀ x : Vector d, |sampleContrast v (netCoordinates select x)| = |sampleContrast w x| := by
  let j := select v.1
  let k := select v.2
  by_cases hv : v.1 = v.2
  · refine ⟨(j, j), ?_, ?_⟩
    · simp [sampleContrastVariance, hv, retainedGaussianFactor_gram_apply, j]
    · intro x
      simp [sampleContrast, hv, netCoordinates, j]
  have hjk : j ≠ k := fun hEq => hv (hInjective hEq)
  have hVar (s : ℝ) :
      signedPairVariance ((retainedGaussianFactor select F) * (retainedGaussianFactor select F).transpose)
        s v.1 v.2 = signedPairVariance (F * F.transpose) s j k := by
    simp only [signedPairVariance, retainedGaussianFactor_gram_apply, j, k]
  have hComm (s : ℝ) : signedPairVariance (F * F.transpose) s j k =
      signedPairVariance (F * F.transpose) s k j := by
    unfold signedPairVariance
    ring
  rcases lt_or_gt_of_ne hjk with hOrder | hOrder <;> by_cases hvOrder : v.1 < v.2
  · refine ⟨(j, k), ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, hjk, hOrder, if_true, if_false] using hVar 1
    · intro x
      simp only [sampleContrast, hv, hvOrder, hjk, hOrder, if_true, if_false, netCoordinates, j, k]
  · refine ⟨(k, j), ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, Ne.symm hjk, not_lt_of_ge hOrder.le, if_false]
        using (hVar (-1)).trans (hComm (-1))
    · intro x
      simpa only [sampleContrast, hv, hvOrder, Ne.symm hjk, not_lt_of_ge hOrder.le, if_false, netCoordinates]
        using abs_sub_comm (x j) (x k)
  · refine ⟨(k, j), ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, Ne.symm hjk, hOrder, if_true, if_false]
        using (hVar 1).trans (hComm 1)
    · intro x
      simp only [sampleContrast, hv, hvOrder, Ne.symm hjk, hOrder, if_true, if_false, netCoordinates]
      rw [add_comm]
  · refine ⟨(j, k), ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, hjk, not_lt_of_ge hOrder.le, if_false]
        using hVar (-1)
    · intro x
      simp only [sampleContrast, hv, hvOrder, hjk, not_lt_of_ge hOrder.le, if_false, netCoordinates, j, k]

private theorem normalizedContrastMaximum_retained_le {m d p : ℕ} (select : Fin m → Fin d)
    (hInjective : Function.Injective select) (F : Matrix (Fin d) (Fin p) ℝ) (x : Vector d) :
    normalizedContrastMaximum ((retainedGaussianFactor select F) * (retainedGaussianFactor select F).transpose)
      (netCoordinates select x) ≤ normalizedContrastMaximum (F * F.transpose) x := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  obtain ⟨w, hVar, hAbs⟩ := retained_sampleContrast_match select hInjective F (blockIndex.symm i)
  have hFull := norm_le_pi_norm (fun k : Fin (d * d) => sampleContrast (blockIndex.symm k) x /
    Real.sqrt (sampleContrastVariance (F * F.transpose) (blockIndex.symm k))) (blockIndex w)
  simp only [Real.norm_eq_abs, abs_div, hVar, hAbs, Equiv.symm_apply_apply] at hFull ⊢
  exact hFull

/-- Taking selected rows can only decrease the width of the standardized
signed contrasts. The selected covariance may be represented by any factor. -/
theorem standardizedSignedContrastWidth_retained_le {m d p : ℕ} (select : Fin m → Fin d)
    (hInjective : Function.Injective select) (F : Matrix (Fin d) (Fin p) ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hGram : A * A.transpose = (retainedGaussianFactor select F) * (retainedGaussianFactor select F).transpose) :
    standardizedSignedContrastWidth A ≤ standardizedSignedContrastWidth F := by
  let f := normalizedContrastMaximum (A * A.transpose)
  let g := normalizedContrastMaximum (F * F.transpose)
  let B := retainedGaussianFactor select F
  have hMap := rectangularGaussianLaw_eq_gaussianLaw B A hGram.symm
  change Measure.map B.mulVec (RectangleCLT.standardGaussian p) = Measure.map A.mulVec (RectangleCLT.standardGaussian m) at hMap
  change (∫ z, gaussianMaximum (signedVectors (normalizedSignedContrastRows A)) z ∂(RectangleCLT.standardGaussian m)) ≤
    ∫ z, gaussianMaximum (signedVectors (normalizedSignedContrastRows F)) z ∂(RectangleCLT.standardGaussian p)
  simp_rw [gaussianMaximum_normalizedContrastRows]
  change (∫ z, f (A.mulVec z) ∂(RectangleCLT.standardGaussian m)) ≤ ∫ z, g (F.mulVec z) ∂(RectangleCLT.standardGaussian p)
  have hf := (measurable_normalizedContrastMaximum (A * A.transpose)).aestronglyMeasurable
    (μ := Measure.map A.mulVec (RectangleCLT.standardGaussian m))
  rw [← integral_map (measurable_mulVec A).aemeasurable hf, ← hMap,
    integral_map (measurable_rectangular_mulVec B).aemeasurable
      (measurable_normalizedContrastMaximum (A * A.transpose)).aestronglyMeasurable]
  have hFull : Integrable (fun z => g (F.mulVec z)) (RectangleCLT.standardGaussian p) := by
    have hEq : gaussianMaximum (signedVectors (normalizedSignedContrastRows F)) =
        (fun z => g (F.mulVec z)) := funext (gaussianMaximum_normalizedContrastRows F)
    rw [← hEq]
    exact gaussianMaximum_integrable _
  have hUpper (z : Vector p) : f (B.mulVec z) ≤ g (F.mulVec z) := by
    change normalizedContrastMaximum (A * A.transpose) (netCoordinates select (F.mulVec z)) ≤ _
    rw [hGram]
    exact normalizedContrastMaximum_retained_le select hInjective F _
  have hIntegrable : Integrable (fun z => f (B.mulVec z)) (RectangleCLT.standardGaussian p) := by
    apply hFull.mono'
      ((measurable_normalizedContrastMaximum _).comp (measurable_rectangular_mulVec B)).aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      have hNonneg : 0 ≤ f (B.mulVec z) := norm_nonneg _
      change ‖f (B.mulVec z)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
      exact hUpper z)
  exact integral_mono hIntegrable hFull hUpper

/-- Adding a zero feature to the actual retained standardized contrast class
still gives width at most the original signed contrast width. -/
theorem anchoredContrastWidth_retained_le {m d p : ℕ} (select : Fin m → Fin d)
    (hInjective : Function.Injective select) (F : Matrix (Fin d) (Fin p) ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hGram : A * A.transpose = (retainedGaussianFactor select F) * (retainedGaussianFactor select F).transpose) :
    gaussianWidth (fun v : Option (Fin m × Fin m) =>
      v.elim 0 (fun i => normalizedSignedContrastRows A (blockIndex i))) ≤
      standardizedSignedContrastWidth F := by
  apply le_trans _ (standardizedSignedContrastWidth_retained_le select hInjective F A hGram)
  unfold gaussianWidth standardizedSignedContrastWidth
  apply integral_mono (gaussianMaximum_integrable _) (gaussianMaximum_integrable _)
  intro z
  unfold gaussianMaximum
  apply ciSup_le
  intro v
  cases v with
  | none =>
    have h := le_ciSup (Finite.bddAbove_range (fun j => gaussianLinear
      (signedVectors (normalizedSignedContrastRows A) j) z)) none
    simpa [signedVectors] using h
  | some i =>
    have h := le_ciSup (Finite.bddAbove_range (fun j => gaussianLinear
      (signedVectors (normalizedSignedContrastRows A) j) z)) (some (true, blockIndex i))
    simpa [signedVectors] using h

end

end ModerateDeviations
