import ModerateDeviations.SignedContrasts
import RectangleCLTArxivV1.GaussianWidthOrder

/-! The signed contrasts order the Gaussian widths without spectral assumptions. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLTArxivV1
open scoped Matrix BigOperators

noncomputable section

private theorem matrixQuadratic_two_coordinates {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) (a b : ℝ) :
    matrixQuadratic A (Pi.single j a + Pi.single k b) =
      a ^ 2 * A j j + b ^ 2 * A k k + a * b * (A j k + A k j) := by
  simp only [matrixQuadratic, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem matrixQuadratic_one_coordinate {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) (a : ℝ) :
    matrixQuadratic A (Pi.single j a) = a ^ 2 * A j j := by
  simpa using matrixQuadratic_two_coordinates A j j a 0

private theorem signedDirection_eq_single {d : ℕ} (b : Bool) (j : Fin d) :
    signedDirection (some (b, j)) = Pi.single j (if b then (1 : ℝ) else -1) := by
  cases b
  · ext k
    simp only [signedDirection, signedVectors, Pi.neg_apply, Bool.false_eq_true, if_false, Pi.single_apply]
    split <;> simp
  · rfl

private theorem matrixQuadratic_order_on_signed_differences {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) {C : ℝ}
    (hDiag : ∀ j, B j j ≤ C * A j j)
    (hPair : ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      signedPairVariance B s j k ≤ C * signedPairVariance A s j k)
    (v w : SignedIndex d) :
    matrixQuadratic B (signedDirection v - signedDirection w) ≤
      C * matrixQuadratic A (signedDirection v - signedDirection w) := by
  have hSingle (j : Fin d) (a : ℝ) :
      matrixQuadratic B (Pi.single j a) ≤ C * matrixQuadratic A (Pi.single j a) := by
    rw [matrixQuadratic_one_coordinate, matrixQuadratic_one_coordinate]
    calc
      _ ≤ a ^ 2 * (C * A j j) := mul_le_mul_of_nonneg_left (hDiag j) (sq_nonneg a)
      _ = _ := by ring
  have hZero : (signedDirection (none : SignedIndex d)) = 0 := rfl
  cases v with
  | none =>
    cases w with
    | none => simp [hZero, matrixQuadratic]
    | some w =>
      obtain ⟨b, j⟩ := w
      rw [hZero, signedDirection_eq_single, zero_sub]
      have hNeg : -(Pi.single j (if b then (1 : ℝ) else -1) : Fin d → ℝ) =
          Pi.single j (-(if b then (1 : ℝ) else -1)) := by
        ext k
        simp only [Pi.neg_apply, Pi.single_apply]
        split <;> simp
      rw [hNeg]
      exact hSingle _ _
  | some v =>
    obtain ⟨b, j⟩ := v
    cases w with
    | none =>
      rw [hZero, signedDirection_eq_single, sub_zero]
      exact hSingle _ _
    | some w =>
      obtain ⟨c, k⟩ := w
      let x : ℝ := if b then 1 else -1
      let y : ℝ := -(if c then 1 else -1)
      have hShape : signedDirection (some (b, j)) - signedDirection (some (c, k)) =
          Pi.single j x + Pi.single k y := by
        rw [signedDirection_eq_single, signedDirection_eq_single]
        ext l
        by_cases h : l = k <;>
          simp [x, y, Pi.single_apply, h, sub_eq_add_neg]
      rw [hShape, matrixQuadratic_two_coordinates, matrixQuadratic_two_coordinates]
      by_cases hjk : j = k
      · subst k
        calc
          _ = (x + y) ^ 2 * B j j := by ring
          _ ≤ (x + y) ^ 2 * (C * A j j) := mul_le_mul_of_nonneg_left (hDiag j) (sq_nonneg _)
          _ = _ := by ring
      · have hx : x ^ 2 = 1 := by cases b <;> norm_num [x]
        have hy : y ^ 2 = 1 := by cases c <;> norm_num [y]
        have hxy : x * y = -1 ∨ x * y = 1 := by cases b <;> cases c <;> norm_num [x, y]
        simpa only [hx, hy, one_mul, signedPairVariance] using hPair j k hjk (x * y) hxy

/-- Upper variance comparisons for coordinates and signed pairs suffice to
order the expected absolute Gaussian maxima. -/
theorem gaussianMaximumMean_le_of_signedPairVariance_le {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hDiag : ∀ j, (B * B.transpose) j j ≤ C * (A * A.transpose) j j)
    (hPair : ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      signedPairVariance (B * B.transpose) s j k ≤ C * signedPairVariance (A * A.transpose) s j k) :
    gaussianMaximumMean B ≤ Real.sqrt C * gaussianMaximumMean A := by
  let A' := Real.sqrt C • A
  have hWidth : gaussianMaximumMean B ≤ gaussianMaximumMean A' := by
    rw [← gaussianWidth_signedFactorRows B, ← gaussianWidth_signedFactorRows A']
    apply GenericChaining.gaussianWidth_mono_of_increment_le
    intro s t
    rw [signed_factorRows_norm_sq B t s, signed_factorRows_norm_sq A' t s,
      sqrt_smul_factor_gram C hC A, matrixQuadratic_smul_real]
    exact matrixQuadratic_order_on_signed_differences _ _ hDiag hPair s t
  simpa only [A', gaussianMaximumMean_smul, abs_of_nonneg (Real.sqrt_nonneg _)] using hWidth

/-- The relative signed-contrast discrepancy preserves the Gaussian width
up to the square root of its upper variance ratio. -/
theorem gaussianMaximumMean_le_of_signedContrastError {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ) :
    gaussianMaximumMean B ≤ Real.sqrt (1 + δ) * gaussianMaximumMean A := by
  apply gaussianMaximumMean_le_of_signedPairVariance_le A B (by positivity : 0 ≤ 1 + δ)
  · intro j
    have hBound := (abs_le.mp (h.coordinate j)).2
    linarith only [hBound]
  · intro j k hjk s hs
    have hBound := (abs_le.mp (h.pair j k hjk s hs)).2
    linarith only [hBound]

end

end ModerateDeviations
