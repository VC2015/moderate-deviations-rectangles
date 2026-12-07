import ModerateDeviations.SignedContrasts
import RectangleCLTCompanion.SplitV4.UnrestrictedGaussianComparison

/-! Signed contrast variances along the pinned Gaussian interpolation. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

theorem signedPairVariance_gaussianComparisonCovariance {d : ℕ}
    (R S : Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) (j l : Fin d) :
    signedPairVariance (gaussianComparisonCovariance R S t) s j l =
      (1 - t) * signedPairVariance R s j l + t * signedPairVariance S s j l := by
  simp only [signedPairVariance, gaussianComparisonCovariance_apply]
  ring

private theorem signedPairVariance_gram_nonneg {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j l : Fin d) {s : ℝ}
    (hs : s = -1 ∨ s = 1) : 0 ≤ signedPairVariance (A * A.transpose) s j l := by
  have hVariance : signedPairVariance (A * A.transpose) s j l =
      ∑ i, (A j i + s * A l i) ^ 2 := by
    simp only [signedPairVariance, Matrix.mul_apply, Matrix.transpose_apply, mul_add, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases hs with rfl | rfl <;> ring
  rw [hVariance]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Each relative coordinate and contrast error grows linearly from the
reference endpoint of the affine covariance path. -/
theorem SignedContrastError.of_reference_covariancePath {d : ℕ}
    {S R : Matrix (Fin d) (Fin d) ℝ} {δ t : ℝ}
    (h : SignedContrastError S R δ) (ht : 0 ≤ t) :
    SignedContrastError (gaussianComparisonCovariance R S t) R (t * δ) := by
  have lift {a b : ℝ} (he : |b - a| ≤ δ * a) :
      |(1 - t) * a + t * b - a| ≤ (t * δ) * a := by
    rw [show (1 - t) * a + t * b - a = t * (b - a) by ring,
      abs_mul, abs_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left he ht
  constructor
  · intro j
    rw [gaussianComparisonCovariance_apply]
    exact lift (h.coordinate j)
  · intro j l hjl s hs
    rw [signedPairVariance_gaussianComparisonCovariance]
    exact lift (h.pair j l hjl s hs)

/-- For small endpoint discrepancy, the covariance-path velocity of each
coordinate or signed variance is controlled by its value on the path.
Zero reference contrasts remain zero throughout. -/
theorem SignedContrastError.gaussianComparisonCovariance_velocity {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {δ t : ℝ}
    (h : SignedContrastError S (A * A.transpose) δ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let R := A * A.transpose
    let M := gaussianComparisonCovariance R S t
    (∀ j, |S j j - R j j| ≤ 2 * δ * M j j) ∧
      (∀ j l, j ≠ l → ∀ s : ℝ, (s = -1 ∨ s = 1) →
        |signedPairVariance S s j l - signedPairVariance R s j l| ≤
          2 * δ * signedPairVariance M s j l) := by
  have lift {a b : ℝ} (ha : 0 ≤ a) (he : |b - a| ≤ δ * a) :
      |b - a| ≤ 2 * δ * ((1 - t) * a + t * b) := by
    have htδ₀ : t * δ ≤ δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ hδ
    have htδ : t * δ ≤ 1 / 2 := htδ₀.trans hδ₁
    have hscale := mul_le_mul_of_nonneg_left (abs_le.mp he).1 ht₀
    have hcap := mul_le_mul_of_nonneg_right htδ ha
    have ha' : a ≤ 2 * ((1 - t) * a + t * b) := by nlinarith only [hscale, hcap]
    exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_left ha' hδ])
  constructor
  · intro j
    rw [gaussianComparisonCovariance_apply]
    apply lift _ (h.coordinate j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro j l hjl s hs
    rw [signedPairVariance_gaussianComparisonCovariance]
    exact lift (signedPairVariance_gram_nonneg A j l hs) (h.pair j l hjl s hs)

/-- Coordinate and signed variance accuracy bound every covariance entry
when the reference has unit diagonal. Both signs are used off the diagonal. -/
theorem SignedContrastError.abs_entry_sub_le {d : ℕ}
    {S R : Matrix (Fin d) (Fin d) ℝ} {δ : ℝ} (h : SignedContrastError S R δ)
    (hS : ∀ j l, S j l = S l j) (hR : ∀ j l, R j l = R l j)
    (hDiag : ∀ j, R j j = 1) (j l : Fin d) : |S j l - R j l| ≤ δ := by
  by_cases hjl : j = l
  · subst l
    simpa only [hDiag, mul_one] using h.coordinate j
  · have hPlus := h.pair j l hjl 1 (Or.inr rfl)
    have hMinus := h.pair j l hjl (-1) (Or.inl rfl)
    simp only [signedPairVariance, hDiag, hS l j, hR l j] at hPlus hMinus
    obtain ⟨hPlo, hPhi⟩ := abs_le.mp hPlus
    obtain ⟨hMlo, hMhi⟩ := abs_le.mp hMinus
    exact abs_le.mpr ⟨by nlinarith only [hPlo, hMhi], by nlinarith only [hMlo, hPhi]⟩

/-- The unrestricted pinned Gaussian comparison gives a square-root rate
under the exact signed-contrast hypotheses. -/
theorem signedContrast_unrestrictedGaussianComparison {d : ℕ} (hd : 0 < d)
    (population comparison : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hUnit : ∀ j, (population * population.transpose) j j = 1)
    (hContrast : SignedContrastError (comparison * comparison.transpose)
      (population * population.transpose) δ) :
    rectangleDistance (gaussianLaw comparison) id population ≤
      unrestrictedGaussianComparisonConstant * min 1 (dimensionLog d * Real.sqrt δ) := by
  have hSym (A : Matrix (Fin d) (Fin d) ℝ) (j l : Fin d) :
      (A * A.transpose) j l = (A * A.transpose) l j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hEntry := hContrast.abs_entry_sub_le (hSym comparison) (hSym population) hUnit
  have hDisc : proxyCovarianceDiscrepancy (comparison * comparison.transpose)
      (population * population.transpose) ≤ δ := by
    unfold proxyCovarianceDiscrepancy
    exact (Finset.fold_max_le _).mpr ⟨hδ, fun jk _ => hEntry jk.1 jk.2⟩
  refine (unrestrictedGaussianComparison hd comparison population hUnit).trans ?_
  exact mul_le_mul_of_nonneg_left (min_le_min_left 1 (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hDisc) (zero_le_one.trans (log_exp_mul_nat_ge_one hd))))
    (zero_le_one.trans one_le_unrestrictedGaussianComparisonConstant)

end

end ModerateDeviations
