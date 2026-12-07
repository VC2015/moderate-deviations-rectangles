import ModerateDeviations.BoundedRelative
import ModerateDeviations.Multipliers
import ModerateDeviations.SignedContrasts
import Mathlib.Data.Real.StarOrdered

/-! Replication transfer for the relative signed-contrast Gaussian comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- Coordinate relabeling preserves every admissible relative contrast error. -/
theorem signedContrastError_reindex_iff {I J : Type*} (e : I ≃ J)
    (S R : J → J → ℝ) (δ : ℝ) :
    SignedContrastError (fun i j => S (e i) (e j)) (fun i j => R (e i) (e j)) δ ↔
      SignedContrastError S R δ := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [Equiv.apply_symm_apply] using h.coordinate (e.symm i)
    · intro i j hij s hs
      have hne : e.symm i ≠ e.symm j := fun heq => hij (e.symm.injective heq)
      simpa only [signedPairVariance, Equiv.apply_symm_apply] using
        h.pair (e.symm i) (e.symm j) hne s hs
  · intro h
    constructor
    · intro i
      exact h.coordinate (e i)
    · intro i j hij s hs
      exact h.pair (e i) (e j) (fun heq => hij (e.injective heq)) s hs

/-- The covariance of the actual flattened Gaussian copies has the same
admissible contrast thresholds as the original covariance. -/
theorem signedContrastError_gaussianBlockFactor_iff {k d : ℕ} (hk : 0 < k)
    (S R : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    SignedContrastError
      (gaussianBlockFactor k S * (gaussianBlockFactor k S).transpose)
      (gaussianBlockFactor k R * (gaussianBlockFactor k R).transpose) δ ↔
    SignedContrastError (S * S.transpose) (R * R.transpose) δ := by
  have h := signedContrastError_reindex_iff (blockIndex (k := k) (d := d))
    (gaussianBlockFactor k S * (gaussianBlockFactor k S).transpose)
    (gaussianBlockFactor k R * (gaussianBlockFactor k R).transpose) δ
  simp only [gaussianBlockFactor_gram_apply] at h
  exact h.symm.trans (signedContrastError_blockDiagonal_iff hk _ _ δ)

/-- When a finite signed-contrast error threshold exists, its infimum is
admissible. An empty set of thresholds corresponds to infinite discrepancy. -/
theorem signedContrastError_sInf {I : Type*} (S R : I → I → ℝ)
    (hExists : ∃ δ : ℝ, 0 ≤ δ ∧ SignedContrastError S R δ) :
    let errors : Set ℝ := {δ | 0 ≤ δ ∧ SignedContrastError S R δ}
    0 ≤ sInf errors ∧ SignedContrastError S R (sInf errors) := by
  let errors : Set ℝ := {δ | 0 ≤ δ ∧ SignedContrastError S R δ}
  change 0 ≤ sInf errors ∧ SignedContrastError S R (sInf errors)
  obtain ⟨δ, hδ⟩ := hExists
  have hNonempty : errors.Nonempty := ⟨δ, hδ⟩
  have hBdd : BddBelow errors := ⟨0, fun _ hx => hx.1⟩
  have hMul {a b : ℝ} (h : ∀ x ∈ errors, a ≤ x * b) : a ≤ sInf errors * b := by
    by_cases hb : 0 < b
    · apply (div_le_iff₀ hb).mp
      exact le_csInf hNonempty (fun x hx => (div_le_iff₀ hb).mpr (h x hx))
    · exact (h δ hδ).trans
        (mul_le_mul_of_nonpos_right (csInf_le hBdd hδ) (le_of_not_gt hb))
  refine ⟨le_csInf hNonempty (fun _ hx => hx.1), ?_⟩
  constructor
  · intro i
    exact hMul (fun _ hx => hx.2.coordinate i)
  · intro i j hij s hs
    exact hMul (fun _ hx => hx.2.pair i j hij s hs)

/-- The squared Gaussian width adjusted for the smallest eligible exit probability. -/
def gaussianTailSquaredWidth {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : ℝ :=
  tailAdjustedWidth (gaussianMaximumMean A) α ^ 2

/-- Equation (3.1) as a uniform relative transfer from the additive signed-contrast
Gaussian comparison. The additive comparison remains a separate input. -/
theorem signedContrast_relative_of_additive {C : ℝ} (hC : 0 ≤ C)
    (hInput : SignedContrastGaussianInput C) {d : ℕ} (hd : 0 < d)
    (population comparison : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ i, (population * population.transpose) i i = 1)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hContrast : SignedContrastError (comparison * comparison.transpose)
      (population * population.transpose) δ)
    (hSmall : C * gaussianTailSquaredWidth population α * δ ≤ 1 / 8)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability (gaussianLaw population) A) :
    |gaussianExitProbability (gaussianLaw comparison) A /
      gaussianExitProbability (gaussianLaw population) A - 1| ≤
      16 * (C * gaussianTailSquaredWidth population α * δ) := by
  let p := gaussianExitProbability (gaussianLaw population) A
  let s := gaussianExitProbability (gaussianLaw comparison) A
  let k := replicationCount p
  have hp : 0 < p := hα.trans_le hEligible
  have hpOne : p ≤ 1 := measureReal_le_one
  have hs : 0 ≤ s := measureReal_nonneg
  have hsOne : s ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hpOne
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkInv : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hEligible hpOne
  have hBlockUnit (i : Fin (k * d)) :
      (gaussianBlockFactor k population * (gaussianBlockFactor k population).transpose) i i =
        1 := by
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    rw [gaussianBlockFactor_gram_apply]
    simpa only [blockDiagonal, if_pos rfl] using hUnit j
  have hBlockContrast := (signedContrastError_gaussianBlockFactor_iff hk
    comparison population δ).mpr hContrast
  have hAdditive := hInput (Nat.mul_pos hk hd) (gaussianBlockFactor k population)
    (gaussianBlockFactor k comparison) δ hδ hBlockUnit hBlockContrast
  have hWidth : gaussianMaximumMean (gaussianBlockFactor k population) ≤
      gaussianMaximumMean population + Real.sqrt (2 * Real.log (1 / α)) := by
    apply (gaussianMaximumMean_blockFactor_le population hUnit).trans
    exact add_le_add_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log hkReal hkInv)
        (by norm_num))) _
  have hWidthSq : gaussianMaximumMean (gaussianBlockFactor k population) ^ 2 ≤
      gaussianTailSquaredWidth population α :=
    pow_le_pow_left₀ (gaussianMaximumMean_nonneg _) hWidth 2
  have hRate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthSq hC) hδ
  have hRect := rectangleError_le_rectangleDistance
    (gaussianLaw (gaussianBlockFactor k comparison)) id (gaussianBlockFactor k population)
    (copyRectangle (k := k) A).toRect
  have hCopies := hRect.trans (hAdditive.trans hRate)
  change |(gaussianLaw (gaussianBlockFactor k comparison)).real
    (copyRectangle (k := k) A).carrier -
    (gaussianLaw (gaussianBlockFactor k population)).real (copyRectangle (k := k) A).carrier| ≤
    C * gaussianTailSquaredWidth population α * δ at hCopies
  rw [gaussianBlockFactor_survival, gaussianBlockFactor_survival] at hCopies
  exact root hp hpOne hs hsOne hSmall hCopies

private theorem vectorFourier_rectangularGaussian {n d : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) (t : Vector d) :
    vectorFourier ((standardGaussian n).map A.mulVec) t =
      Complex.exp (-((dotProduct t ((A * A.transpose).mulVec t) : ℝ) : ℂ) / 2) := by
  have hMeas : Measurable A.mulVec :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hLinear (x : Vector n) :
      vectorFourierKernel t (A.mulVec x) = vectorFourierKernel (A.transpose.mulVec t) x := by
    have hDot : dotProduct (A.mulVec x) t = dotProduct x (A.transpose.mulVec t) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    unfold vectorFourierKernel
    rw [hDot]
  unfold vectorFourier
  rw [integral_map hMeas.aemeasurable (measurable_vectorFourierKernel t).aestronglyMeasurable]
  simp_rw [hLinear]
  change vectorFourier (standardGaussian n) (A.transpose.mulVec t) = _
  rw [vectorFourier_standardGaussian]
  have hQuadratic : (∑ j, (A.transpose.mulVec t j) ^ 2) =
      dotProduct t ((A * A.transpose).mulVec t) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, pow_two]
  rw [hQuadratic]

/-- Any square factor of the multiplier Gram matrix has the law of the actual
rectangular multiplier transform, including when the Gram matrix is singular. -/
theorem multiplierLaw_eq_gaussianLaw_of_gram {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (comparison : Matrix (Fin d) (Fin d) ℝ)
    (hGram : comparison * comparison.transpose =
      multiplierCoefficients centered standardized sample *
        (multiplierCoefficients centered standardized sample).transpose) :
    multiplierLaw centered standardized sample = gaussianLaw comparison := by
  apply measure_eq_of_vectorFourier_eq
  intro t
  change vectorFourier ((standardGaussian n).map
    (multiplierCoefficients centered standardized sample).mulVec) t = _
  rw [vectorFourier_rectangularGaussian, vectorFourier_gaussianLaw, hGram]

/-- On any fixed sample with the stated contrast accuracy, equation (3.1)
controls the conditional law of each of the four multiplier variants. -/
theorem signedContrast_multiplier_relative_of_additive {C : ℝ} (hC : 0 ≤ C)
    (hInput : SignedContrastGaussianInput C) {n d : ℕ} (hd : 0 < d)
    (population : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ i, (population * population.transpose) i i = 1)
    (centered standardized : Bool) (sample : Fin n → Vector d)
    {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α)
    (hContrast : SignedContrastError
      (covariance (multiplierLaw centered standardized sample) id)
      (population * population.transpose) δ)
    (hSmall : C * gaussianTailSquaredWidth population α * δ ≤ 1 / 8)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability (gaussianLaw population) A) :
    |gaussianExitProbability (multiplierLaw centered standardized sample) A /
      gaussianExitProbability (gaussianLaw population) A - 1| ≤
      16 * (C * gaussianTailSquaredWidth population α * δ) := by
  let B := multiplierCoefficients centered standardized sample
  have hPSD : (B * B.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨comparison, hGram⟩ := gaussianComparison_factor_exists hPSD
  rw [multiplierLaw_eq_gaussianLaw_of_gram centered standardized sample comparison hGram]
  have hFactorContrast : SignedContrastError (comparison * comparison.transpose)
      (population * population.transpose) δ := by
    rw [hGram]
    simpa only [B, multiplierLaw_covariance] using hContrast
  exact signedContrast_relative_of_additive hC hInput hd population comparison hUnit hδ hα
    hFactorContrast hSmall A hEligible

end

end ModerateDeviations
