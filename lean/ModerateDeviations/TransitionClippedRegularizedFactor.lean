import ModerateDeviations.TransitionBandCovarianceVariable
import Mathlib.Data.Real.StarOrdered

/-! An onto Gaussian factor for the regularized baseline covariance. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- Adding an identity fraction gives a positive definite covariance even
when the baseline covariance is singular. -/
theorem transition_clipped_regularizedCovariance_posDef {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ((1-δ) • S + δ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    simp only [star_trivial, hS.isHermitian.eq, Matrix.conjTranspose_one]
  · intro x hx
    rw [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ₁) (hS.2 x))
      (mul_pos hδ ((Matrix.PosDef.one (n := Fin d) (R := ℝ)).2 x hx))

/-- The regularized baseline has an onto square factor, and its entrywise
covariance discrepancy is at most the mixing fraction times the entry cap
of the baseline plus one. -/
theorem transition_clipped_regularized_factor_exists {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    {δ M : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M) (hCap : ∀ j k, |S j k| ≤ M) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      A * A.transpose = (1-δ) • S + δ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      Function.Surjective A.mulVec ∧ matrixMaxEntryNorm (A * A.transpose - S) ≤ δ*(1+M) := by
  have hPD := transition_clipped_regularizedCovariance_posDef S hS hδ hδ₁
  obtain ⟨A,hA⟩ := gaussianComparison_factor_exists hPD.posSemidef
  have hdet : IsUnit (A.det * A.transpose.det) := by
    rw [← Matrix.det_mul, hA]
    exact hPD.det_pos.ne'.isUnit
  refine ⟨A,hA,Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_mul_isUnit_left hdet)), ?_⟩
  rw [hA]
  have hN : 0 ≤ δ*(1+M) := by positivity
  apply (pi_norm_le_iff_of_nonneg hN).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg hN).mpr
  intro k
  let Id : Matrix (Fin d) (Fin d) ℝ := 1
  change |(1-δ)*S j k+δ*Id j k-S j k| ≤ δ*(1+M)
  rw [show (1-δ)*S j k+δ*Id j k-S j k = δ*(Id j k-S j k) by ring,
    abs_mul, abs_of_pos hδ]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  have hI : |Id j k| ≤ 1 := by
    by_cases hjk : j = k
    · simp [Id, Matrix.one_apply, hjk]
    · simp [Id, Matrix.one_apply, hjk]
  exact (abs_sub _ _).trans (add_le_add hI (hCap j k))

/-- Standardizing positive-variance rows preserves surjectivity of the
Gaussian factor used by the saturated derivative estimates. -/
theorem transition_standardized_factor_surjective {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (σ : Vector d) (hσ : ∀ j, 0 < σ j)
    (hA : Function.Surjective A.mulVec) :
    Function.Surjective (fun z : Vector d => fun j => faceDot (transitionStandardizedFactor A σ j) z) := by
  intro y
  obtain ⟨x,hx⟩ := hA (fun j => σ j*y j)
  refine ⟨x, ?_⟩
  funext j
  have hE : faceDot (transitionStandardizedFactor A σ j) x = A.mulVec x j / σ j := by
    simp only [faceDot, transitionStandardizedFactor, Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  change faceDot (transitionStandardizedFactor A σ j) x = y j
  rw [hE, hx]
  exact mul_div_cancel_left₀ _ (hσ j).ne'

end

end ModerateDeviations
