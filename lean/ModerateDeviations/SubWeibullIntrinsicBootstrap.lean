import ModerateDeviations.SubWeibullContrastNorm
import ModerateDeviations.IntrinsicRetainedComparison
import ModerateDeviations.SignedContrastGaussianComparison

/-! Simultaneous relative comparison after empirical standardization in
Section 3.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1 Set
open scoped BigOperators ENNReal

noncomputable section

/-- The width-squared constant after accounting for empirical scaling. -/
def intrinsicSubWeibullBootstrapConstant (C : ℝ) : ℝ :=
  C + 2 * gaussianRectangleMultiplicativeConstant + Real.pi

private theorem subWeibull_deformation_constant_nonneg :
    0 ≤ gaussianRectangleMultiplicativeConstant := by
  unfold gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
  positivity

/-- The same raw and centered signed-contrast event controls all four
multiplier variants. For a standardized query, deform the target rectangle
on the Gaussian replica before taking the replication root. -/
theorem Observations.multiplier_relative_all_of_raw_signedContrastError
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {C : ℝ} (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C)
    (sample : Fin n → Vector d) {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hContrast : ∀ centered : Bool, SignedContrastError
      (covariance (multiplierLaw centered false sample) id) (correlation μ X) δ)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : intrinsicSubWeibullBootstrapConstant C *
      gaussianTailSquaredWidth h.gaussianFactor α * δ ≤ 1 / 8) :
    ∀ centered standardized,
      |gaussianExitProbability (multiplierLaw centered standardized sample) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (intrinsicSubWeibullBootstrapConstant C *
        gaussianTailSquaredWidth h.gaussianFactor α * δ) := by
  intro centered standardized
  let P := h.gaussianFactor
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let W := tailAdjustedWidth (gaussianMaximumMean P) α
  let G := gaussianBlockFactor k P
  have hP (j : Fin d) : (P * P.transpose) j j = 1 := by
    rw [show P * P.transpose = correlation μ X from h.gaussianFactor_covariance, h.correlation_diagonal]
  have hp : 0 < p := hα.trans_le hEligible
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hM := subWeibull_deformation_constant_nonneg
  have hπ : Real.pi ≤ intrinsicSubWeibullBootstrapConstant C := by
    unfold intrinsicSubWeibullBootstrapConstant
    exact le_add_of_nonneg_left (by positivity)
  have hWidthLower : 2 / Real.pi ≤ W ^ 2 := by
    have hlower := (sqrt_two_div_pi_le_gaussianMaximumMean h.dimension P hP).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg (2 * Real.log (1 / α))))
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlower 2
    rw [Real.sq_sqrt (by positivity)] at hSq
    exact hSq
  have hδSmall : δ ≤ 1 / 2 := by
    have hLower : 2 * δ ≤ intrinsicSubWeibullBootstrapConstant C * W ^ 2 * δ := by
      calc
        _ = Real.pi * (2 / Real.pi) * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hπ hWidthLower (by positivity) (Real.pi_pos.le.trans hπ)) hδ
    change intrinsicSubWeibullBootstrapConstant C * W ^ 2 * δ ≤ 1 / 8 at hSmall
    linarith only [hLower, hSmall]
  let F := multiplierCoefficients centered false sample
  let σ (j : Fin d) := ‖clusterGaussianRow F j‖
  have hGramContrast : SignedContrastError (F * F.transpose) (P * P.transpose) δ := by
    rw [show P * P.transpose = correlation μ X from h.gaussianFactor_covariance]
    simpa only [F, multiplierLaw_covariance] using hContrast centered
  have hVar (j : Fin d) : |σ j ^ 2 - 1| ≤ δ := by
    have hs : σ j ^ 2 = (F * F.transpose) j j := by
      rw [show σ j = ‖factorRows F j‖ from rfl, factorRows_norm_sq]
    rw [hs]
    simpa only [hP, mul_one] using hGramContrast.coordinate j
  have hσ (j : Fin d) : 0 < σ j ∧ |Real.log (σ j)| ≤ 2 * δ := by
    exact (by
      simpa only [zero_add, id_eq] using signedRepresentative_abs_log_rowNorm_le F
        (id : Fin d → Fin d) id (fun _ => false) (τ := 0)
        (by simpa only [zero_add] using hδSmall)
        (fun l => by simp [representativeValue]) hVar j)
  let c (j : Fin d) := if standardized then Real.log (σ j) else 0
  have hc (j : Fin d) : |c j| ≤ 2 * δ := by
    cases standardized
    · simpa [c] using (show 0 ≤ 2 * δ by positivity)
    · exact (hσ j).2
  let Q := multiplicativeThresholdRectangle A c
  let cRep (j : Fin (k * d)) := c (finProdFinEquiv.symm j).2
  have hCopy : (copyRectangle (k := k) Q).carrier =
      (multiplicativeThresholdRectangle (copyRectangle (k := k) A) cRep).carrier := by
    ext x
    rw [mem_copyRectangle, mem_multiplicativeThresholdRectangle, mem_copyRectangle]
    simp only [Q, mem_multiplicativeThresholdRectangle, cRep, Equiv.symm_apply_apply]
  have hDraw (e : Vector n) : multiplierDraw centered standardized sample e =
      fun j => F.mulVec e j / Real.exp (c j) := by
    funext j
    cases standardized
    · simp [c, F, multiplierDraw]
    · have h := multiplierDraw_standardized_eq_div_clusterRowNorm
        (show 0 < n by have := h.sampleSize; omega) centered sample e j
      change _ = F.mulVec e j / Real.exp (Real.log (σ j))
      rw [Real.exp_log (hσ j).1]
      exact h
  have hPSD : (F * F.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose F
  obtain ⟨B, hB⟩ := gaussianComparison_factor_exists hPSD
  have hLaw := multiplierLaw_eq_gaussianLaw_of_gram centered false sample B hB
  have hInside : (multiplierLaw centered standardized sample).real A.carrier =
      (gaussianLaw B).real Q.carrier := by
    rw [← hLaw]
    unfold multiplierLaw
    rw [map_measureReal_apply (measurable_multiplierDraw_fixed centered standardized sample) A.measurableSet_carrier,
      map_measureReal_apply (measurable_multiplierDraw_fixed centered false sample) Q.measurableSet_carrier]
    congr 1
    ext e
    change multiplierDraw centered standardized sample e ∈ A.carrier ↔ F.mulVec e ∈ Q.carrier
    rw [hDraw e, show Q = multiplicativeThresholdRectangle A c from rfl, mem_multiplicativeThresholdRectangle]
  have hExit : gaussianExitProbability (multiplierLaw centered standardized sample) A =
      gaussianExitProbability (gaussianLaw B) Q := by
    simp only [gaussianExitProbability, exitProbability, Set.preimage_id]
    rw [measureReal_compl A.measurableSet_carrier, measureReal_compl Q.measurableSet_carrier,
      measureReal_univ_eq_one, measureReal_univ_eq_one, hInside]
  have hGUnit (i : Fin (k * d)) : (G * G.transpose) i i = 1 := by
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    rw [show G = gaussianBlockFactor k P from rfl, gaussianBlockFactor_gram_apply]
    simpa only [blockDiagonal, if_pos rfl] using hP j
  have hRel : SignedContrastError (B * B.transpose) (P * P.transpose) δ := by
    rw [hB]
    exact hGramContrast
  have hBlockRel := (signedContrastError_gaussianBlockFactor_iff hk B P δ).mpr hRel
  have hAdd := hInput (Nat.mul_pos hk h.dimension) G (gaussianBlockFactor k B) δ hδ hGUnit hBlockRel
  have hShift : |(gaussianLaw G).real (copyRectangle (k := k) Q).carrier -
      (gaussianLaw G).real (copyRectangle (k := k) A).carrier| ≤
      gaussianRectangleMultiplicativeConstant * (2 * δ) * (gaussianMaximumMean G) ^ 2 := by
    rw [hCopy]
    exact gaussianClosedRectangle_multiplicativeThreshold_le (Nat.mul_pos hk h.dimension) G hGUnit
      (copyRectangle (k := k) A) cRep (by positivity) (fun j => hc _)
  have hWidth : gaussianMaximumMean G ≤ W := by
    have hLog := Real.log_le_log (Nat.cast_pos.mpr hk) (replicationCount_le_inv hα hEligible hp₁)
    exact (gaussianMaximumMean_blockFactor_le P hP).trans
      (add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog (by norm_num))) _)
  have hWidthSq := pow_le_pow_left₀ (gaussianMaximumMean_nonneg G) hWidth 2
  have hRawCopies := (rectangleError_le_rectangleDistance (gaussianLaw (gaussianBlockFactor k B))
    id G (copyRectangle (k := k) Q).toRect).trans hAdd
  change |(gaussianLaw (gaussianBlockFactor k B)).real (copyRectangle (k := k) Q).carrier -
      (gaussianLaw G).real (copyRectangle (k := k) Q).carrier| ≤
      C * (gaussianMaximumMean G) ^ 2 * δ at hRawCopies
  have hBoth : |(gaussianLaw (gaussianBlockFactor k B)).real (copyRectangle (k := k) Q).carrier -
      (gaussianLaw G).real (copyRectangle (k := k) A).carrier| ≤
      intrinsicSubWeibullBootstrapConstant C * W ^ 2 * δ := by
    refine (abs_sub_le _ ((gaussianLaw G).real (copyRectangle (k := k) Q).carrier) _).trans
      ((add_le_add hRawCopies hShift).trans ?_)
    have hCM : 0 ≤ C + 2 * gaussianRectangleMultiplicativeConstant := by positivity
    calc
      _ = (C + 2 * gaussianRectangleMultiplicativeConstant) * (gaussianMaximumMean G) ^ 2 * δ := by ring
      _ ≤ (C + 2 * gaussianRectangleMultiplicativeConstant) * W ^ 2 * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthSq hCM) hδ
      _ ≤ _ := by
        unfold intrinsicSubWeibullBootstrapConstant
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right Real.pi_pos.le) (sq_nonneg W)) hδ
  rw [show G = gaussianBlockFactor k P from rfl, gaussianBlockFactor_survival,
    gaussianBlockFactor_survival, ← hExit] at hBoth
  exact root hp hp₁ measureReal_nonneg measureReal_le_one hSmall hBoth

private theorem measurable_subWeibull_signedContrast_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (δ : ℝ) :
    MeasurableSet {ω | ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) δ} := by
  have hEntry (centered : Bool) (j l : Fin d) :
      Measurable (fun ω => covariance (multiplierLaw centered false (fun i => X i ω)) id j l) := by
    simp_rw [multiplierLaw_covariance, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_multiplierCoefficient centered false X h.measurable j i).mul
        (measurable_multiplierCoefficient centered false X h.measurable l i)
  have hContrast (centered : Bool) (v : Fin d × Fin d) :
      Measurable (fun ω => sampleContrastVariance (covariance
        (multiplierLaw centered false (fun i => X i ω)) id) v) := by
    by_cases hv : v.1 = v.2
    · simpa only [sampleContrastVariance, if_pos hv] using hEntry centered v.1 v.1
    · simp only [sampleContrastVariance, if_neg hv, signedPairVariance]
      exact ((hEntry centered _ _).add (hEntry centered _ _)).add
        (measurable_const.mul ((hEntry centered _ _).add (hEntry centered _ _)))
  simp only [signedContrastError_iff_sampleContrastVariance, Set.setOf_forall]
  exact MeasurableSet.iInter fun centered => MeasurableSet.iInter fun v =>
    measurableSet_le ((hContrast centered v).sub_const _).abs measurable_const

/-- Equation (3.2) supplies one measurable event for the simultaneous
width-squared relative comparison, including empirical standardization. -/
theorem Observations.multiplier_relative_rectangles_all_subWeibull_of_orliczNorm
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K γ u : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hNorm : ∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
      orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K) :
    let δ := subWeibullContrastNormRadius K γ n d u
    let C := intrinsicSubWeibullBootstrapConstant signedContrastGaussianConstant
    ∃ E : Set Ω, MeasurableSet E ∧ μ.real Eᶜ ≤ 2 * Real.exp (-u) ∧
      ∀ ω ∈ E, ∀ (α : ℝ) (A : ClosedRectangle d), 0 < α →
        α ≤ gaussianExitProbability h.gaussianTarget A →
        C * gaussianTailSquaredWidth h.gaussianFactor α * δ ≤ 1 / 8 →
        ∀ centered standardized,
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤
          16 * (C * gaussianTailSquaredWidth h.gaussianFactor α * δ) := by
  let δ := subWeibullContrastNormRadius K γ n d u
  let E : Set Ω := {ω | ∀ centered : Bool,
    SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
      (correlation μ X) δ}
  have hException : μ.real Eᶜ ≤ 2 * Real.exp (-u) :=
    h.multiplier_signedContrast_tail_subWeibull_of_orliczNorm hK hγ hu hL hNorm
  have hLog : 0 ≤ signedContrastLogScale d u := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
    unfold signedContrastLogScale
    exact add_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hd))
      (zero_le_one.trans hu)
  have hδ : 0 ≤ δ := by
    unfold δ subWeibullContrastNormRadius subWeibullContrastConstant subWeibullSumConstant
    positivity
  refine ⟨E, measurable_subWeibull_signedContrast_event h δ, hException, ?_⟩
  intro ω hGood α A hα hEligible hSmall
  exact h.multiplier_relative_all_of_raw_signedContrastError signedContrastGaussianConstant_nonneg
    signedContrastGaussianInput_proved (fun i => X i ω) hδ hα hGood A hEligible hSmall

end

end ModerateDeviations
