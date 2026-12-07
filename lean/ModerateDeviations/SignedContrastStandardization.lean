import ModerateDeviations.SignedContrasts
import RectangleCLTCompanion.SubexponentialScaling

/-! Marginal normalization need not preserve relative signed contrast accuracy. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLT.Companion
open scoped Matrix BigOperators

noncomputable section

/-- Comparison covariances with arbitrarily small signed-contrast error can
lose a nonzero reference contrast through marginal standardization. -/
theorem signedContrastError_can_grow_after_standardization {e : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1 / 2) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j, (A * A.transpose) j j = 1) ∧
      (∀ j, 0 < (B * B.transpose) j j) ∧
      SignedContrastError (B * B.transpose) (A * A.transpose) (3 * e) ∧
      ∀ δ : ℝ,
        let C := scaledFactor (fun j => (Real.sqrt ((B * B.transpose) j j))⁻¹) B
        SignedContrastError (C * C.transpose) (A * A.transpose) δ → 1 ≤ δ := by
  let a := 1 - e ^ 2 / 2
  let b := e * Real.sqrt (1 - e ^ 2 / 4)
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; a, b]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 + e, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; a, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 + e; 1 + e, (1 + e) ^ 2]
  have he₂ : e ^ 2 ≤ e / 2 := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have he₂₁ : e ^ 2 ≤ 1 / 4 := by linarith only [he₂, he₁]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    rw [mul_pow, Real.sq_sqrt (by linarith only [he₂₁])]
    ring
  have hAlpha : A * A.transpose = R := by
    ext j l
    fin_cases j <;> fin_cases l <;>
      simp [A, R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← pow_two, hab]
  have hBeta : B * B.transpose = S := by
    ext j l
    fin_cases j <;> fin_cases l <;>
      simp [B, S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← pow_two]
  have hRdiag (j : Fin 2) : R j j = 1 := by fin_cases j <;> simp [R]
  have hSdiag (j : Fin 2) : 0 < S j j := by
    fin_cases j
    · simp [S]
    · change 0 < (1 + e) ^ 2
      positivity
  have hRpair (j l : Fin 2) (hjl : j ≠ l) (s : ℝ) :
      signedPairVariance R s j l = 2 + s * (2 - e ^ 2) := by
    fin_cases j <;> fin_cases l
    all_goals first | contradiction | skip
    all_goals simp [R, a, signedPairVariance] <;> ring
  have hSpair (j l : Fin 2) (hjl : j ≠ l) (s : ℝ) :
      signedPairVariance S s j l = 1 + (1 + e) ^ 2 + s * (2 * (1 + e)) := by
    fin_cases j <;> fin_cases l
    all_goals first | contradiction | skip
    all_goals simp [S, signedPairVariance] <;> ring_nf <;> simp
  have hRaw : SignedContrastError S R (3 * e) := by
    constructor
    · intro j
      rw [hRdiag]
      fin_cases j
      · simp [S, he.le]
      · change |(1 + e) ^ 2 - 1| ≤ 3 * e * 1
        rw [show (1 + e) ^ 2 - 1 = 2 * e + e ^ 2 by ring, abs_of_nonneg (by positivity)]
        linarith only [he₂, he.le]
    · intro j l hjl s hs
      rw [hRpair j l hjl, hSpair j l hjl]
      rcases hs with rfl | rfl
      · rw [show 1 + (1 + e) ^ 2 + -1 * (2 * (1 + e)) - (2 + -1 * (2 - e ^ 2)) = 0 by ring,
          abs_zero, show 2 + -1 * (2 - e ^ 2) = e ^ 2 by ring]
        positivity
      · rw [show 1 + (1 + e) ^ 2 + 1 * (2 * (1 + e)) - (2 + 1 * (2 - e ^ 2)) =
            4 * e + 2 * e ^ 2 by ring, abs_of_nonneg (by positivity)]
        have hLower : (3 * e) * (4 - 1 / 4) ≤ (3 * e) * (2 + 1 * (2 - e ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [he₂₁]) (by positivity)
        linarith only [hLower, he.le, he₂]
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [hAlpha]
    exact hRdiag
  · rw [hBeta]
    exact hSdiag
  · rw [hAlpha, hBeta]
    exact hRaw
  · intro δ
    let C := scaledFactor (fun j => (Real.sqrt ((B * B.transpose) j j))⁻¹) B
    change SignedContrastError (C * C.transpose) (A * A.transpose) δ → 1 ≤ δ
    have hRoot : Real.sqrt ((1 + e) ^ 2) = 1 + e := Real.sqrt_sq (by positivity)
    have hC (j l : Fin 2) : (C * C.transpose) j l = 1 := by
      change (scaledFactor (fun j => (Real.sqrt ((B * B.transpose) j j))⁻¹) B *
        (scaledFactor (fun j => (Real.sqrt ((B * B.transpose) j j))⁻¹) B).transpose) j l = 1
      rw [scaledFactor_gram, hBeta]
      have hPos : 0 < 1 + e := by positivity
      fin_cases j <;> fin_cases l <;> simp [S, hRoot, hPos.ne'] <;> field_simp [hPos.ne'] <;> ring
    intro h
    have hNorm := h.pair 0 1 (by decide) (-1) (Or.inl rfl)
    change |signedPairVariance (C * C.transpose) (-1) 0 1 -
      signedPairVariance (A * A.transpose) (-1) 0 1| ≤
        δ * signedPairVariance (A * A.transpose) (-1) 0 1 at hNorm
    rw [hAlpha, hRpair 0 1 (by decide), show (2 : ℝ) + -1 * (2 - e ^ 2) = e ^ 2 by ring] at hNorm
    have hZero : signedPairVariance (C * C.transpose) (-1) 0 1 = 0 := by
      norm_num [signedPairVariance, hC]
    rw [hZero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg e)] at hNorm
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hNorm) (sq_pos_of_pos he)

end

end ModerateDeviations
