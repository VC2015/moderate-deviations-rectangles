import ModerateDeviations.SignedContrastCovariancePath
import RectangleCLTCompanion.SplitV4.CoordinateDuplication

/-! Determinant weights for the mixed Gaussian derivatives when both
endpoints have unit marginal variances. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 RectangleCLT.FaceSmoother
open RectangleCLT.GaussianTube
open scoped BigOperators Matrix

noncomputable section

private theorem gram_symmetric {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j l : Fin d) :
    (A * A.transpose) j l = (A * A.transpose) l j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem signedPairVariance_unit_gram {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ j, (A * A.transpose) j j = 1) (s : ℝ) (j l : Fin d) :
    signedPairVariance (A * A.transpose) s j l = 2 * (1 + s * (A * A.transpose) j l) := by
  rw [signedPairVariance, h j, h l, gram_symmetric A l j]
  ring

/-- Equal marginal variances convert each off-diagonal covariance velocity
into a multiple of its own two-coordinate Gram determinant. -/
theorem SignedContrastError.abs_entry_sub_le_covariancePath_det {d : ℕ}
    {A B P : Matrix (Fin d) (Fin d) ℝ} {δ t : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hP : P * P.transpose = gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) t)
    (j l : Fin d) (hjl : j ≠ l) :
    |(B * B.transpose) j l - (A * A.transpose) j l| ≤
      2 * δ * (1 - ((P * P.transpose) j l) ^ 2) := by
  have hPdiag : ∀ i, (P * P.transpose) i i = 1 := by
    rw [hP]
    exact gaussianComparisonCovariance_unit_diagonal _ _ hA hB t
  have hVel := (h.gaussianComparisonCovariance_velocity hδ hδ₁ ht₀ ht₁).2 j l hjl
  have hPlus := hVel 1 (Or.inr rfl)
  have hMinus := hVel (-1) (Or.inl rfl)
  let p := (P * P.transpose) j l
  let e := (B * B.transpose) j l - (A * A.transpose) j l
  change |signedPairVariance (B * B.transpose) 1 j l - signedPairVariance (A * A.transpose) 1 j l| ≤
    2 * δ * signedPairVariance (gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) t)
      1 j l at hPlus
  change |signedPairVariance (B * B.transpose) (-1) j l - signedPairVariance (A * A.transpose) (-1) j l| ≤
    2 * δ * signedPairVariance (gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) t)
      (-1) j l at hMinus
  rw [← hP, signedPairVariance_unit_gram B hB, signedPairVariance_unit_gram A hA,
    signedPairVariance_unit_gram P hPdiag] at hPlus hMinus
  rw [show 2 * (1 + 1 * (B * B.transpose) j l) - 2 * (1 + 1 * (A * A.transpose) j l) = 2 * e by
      dsimp only [e]; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hPlus
  rw [show 2 * (1 + -1 * (B * B.transpose) j l) - 2 * (1 + -1 * (A * A.transpose) j l) = -2 * e by
      dsimp only [e]; ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hMinus
  change 2 * |e| ≤ 2 * δ * (2 * (1 + 1 * p)) at hPlus
  change 2 * |e| ≤ 2 * δ * (2 * (1 + -1 * p)) at hMinus
  have he : |e| ≤ 2 * δ * (1 - |p|) := by
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp]
      linarith only [hMinus]
    · rw [abs_of_nonpos hp]
      linarith only [hPlus]
  have hpAbs : |p| ≤ 1 := gram_abs_entry_le_one P hPdiag j l
  have hDet : 1 - |p| ≤ 1 - p ^ 2 := by
    nlinarith only [mul_nonneg (abs_nonneg p) (sub_nonneg.mpr hpAbs), sq_abs p]
  exact he.trans (mul_le_mul_of_nonneg_left hDet (by positivity))

private theorem signed_facePair_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (f : Fin 2 → Face d) :
    (FaceSmoother.faceFamilyGram f (A * A.transpose)).det =
      1 - ((A * A.transpose) (f 0).1 (f 1).1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [FaceSmoother.faceFamilyGram, hA, mul_one, gram_symmetric A (f 1).1 (f 0).1]
  calc
    _ = (faceSign (f 0)) ^ 2 * (faceSign (f 1)) ^ 2 *
        (1 - ((A * A.transpose) (f 0).1 (f 1).1) ^ 2) := by ring
    _ = _ := by simp only [faceSign_sq, one_mul]

/-- The covariance derivative with unit marginals is controlled by the
existing determinant-weighted pair moments. No marginal Hessian term occurs. -/
theorem signedContrast_covariance_derivative_le_pair_moments {d : ℕ}
    (s : FaceSmoother d) (A B P : Matrix (Fin d) (Fin d) ℝ) {δ t : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hP : P * P.transpose = gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) t) :
    |(1 / 2 : ℝ) * ∑ j, ∑ l, ((B * B.transpose) j l - (A * A.transpose) j l) *
        s.gaussianComparisonSecond A B t j l| ≤
      (2 * δ / s.bandwidth ^ 2) * s.gaussianFaceMomentSumAll P 0 2 0 := by
  classical
  let Q := P * P.transpose
  let mass (j l : Fin d) := ∑ b : Bool, ∑ c : Bool,
    s.gaussianSoftFaceMoment P 0 {(j, b), (l, c)} 0
  let det (j l : Fin d) := 1 - (Q j l) ^ 2
  have hPdiag : ∀ i, Q i i = 1 := by
    change ∀ i, (P * P.transpose) i i = 1
    rw [hP]
    exact gaussianComparisonCovariance_unit_diagonal _ _ hA hB t
  have hMom : (∑ j, ∑ l, if j ≠ l then det j l * mass j l else 0) =
      s.gaussianFaceMomentSumAll P 0 2 0 := by
    let f (v : Fin 2 → Face d) := (FaceSmoother.faceFamilyGram v Q).det *
      s.gaussianSoftFaceMoment P 0 (faceFamilySet v) 0
    have hSum := sum_pair_coordinate_signs f
    change _ = ∑ T : OrderedFaceTuples (Finset.univ : Finset (Face d)) 2, f T.val.face
    conv at hSum =>
      lhs
      simp only [f, signed_facePair_det P hPdiag, faceFamilySet_pair, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← Finset.mul_sum, Q, det, mass]
    exact hSum
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ j, ∑ l,
        |((B * B.transpose) j l - (A * A.transpose) j l) * s.gaussianComparisonSecond A B t j l| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (1 / 2 : ℝ) * ∑ j, ∑ l,
        (4 * δ / s.bandwidth ^ 2) * (if j ≠ l then det j l * mass j l else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro l _
      by_cases hjl : j = l
      · subst l
        simp [hA, hB]
      · rw [if_pos hjl, abs_mul, s.gaussianComparisonSecond_eq_convolution A B P ht₀ ht₁ hP]
        have hPair := h.abs_entry_sub_le_covariancePath_det hA hB hδ hδ₁ ht₀ ht₁ hP j l hjl
        have hAbs := s.abs_convolutionSecondDerivative_distinct_soft_faces P 0 hjl
        have hDet : 0 ≤ det j l := by
          have hAbsEntry := gram_abs_entry_le_one P hPdiag j l
          have hSq := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hAbsEntry
          rw [sq_abs, one_pow] at hSq
          exact sub_nonneg.mpr hSq
        have hMajor : |(B * B.transpose) j l - (A * A.transpose) j l| *
            |s.convolutionSecondDerivative (gaussianLaw P) 0 j l| ≤
            (2 * δ * det j l) * ((2 / s.bandwidth ^ 2) * mass j l) := by
          apply mul_le_mul hPair _ (abs_nonneg _) (mul_nonneg (by positivity) hDet)
          simpa only [mass, FaceSmoother.gaussianSoftFaceMoment_zero] using hAbs
        exact hMajor.trans_eq (by ring)
    _ = _ := by simp only [← Finset.mul_sum, hMom]; ring

end

end ModerateDeviations
