import RectangleCLTArxivV1.GaussianCalibration
import GenericChaining.GaussianMinoration
import GenericChaining.GaussianComparison

/-! A logarithmic width floor for a unit-variance Gaussian with a fixed gap. -/

namespace ModerateDeviations

open MeasureTheory GenericChaining RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private theorem gap_factorRows_increment_sq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (j k : Fin p) :
    ‖factorRows A j - factorRows A k‖ ^ 2 =
      (A * A.transpose) j j + (A * A.transpose) k k - 2 * (A * A.transpose) j k := by
  have hInner : inner (𝕜 := ℝ) (factorRows A j) (factorRows A k) = (A * A.transpose) j k := by
    change (∑ i, A k i * A j i) = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm (A k _) (A j _)]
  rw [norm_sub_sq_real, factorRows_norm_sq, factorRows_norm_sq, hInner]
  ring

private theorem gap_gaussianWidth_le_gaussianMaximumMean {p : ℕ} [NeZero p]
    (A : Matrix (Fin p) (Fin p) ℝ) : gaussianWidth (factorRows A) ≤ gaussianMaximumMean A := by
  rw [← gaussianWidth_signedFactorRows]
  apply integral_mono (gaussianMaximum_integrable _) (gaussianMaximum_integrable _)
  intro g
  unfold gaussianMaximum
  simp only [signedGaussianLinear, gaussianLinear_factorRows, signedMaximum_eq_norm]
  refine ciSup_le (fun j => (le_abs_self _).trans ?_)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A.mulVec g) j

/-- A fixed upper correlation gap forces the Gaussian maximum mean to
dominate the square root of the logarithmic dimension. -/
theorem gaussianMaximumMean_fixedGap_width_floor {c : ℝ} (hc : 0 < c) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {p : ℕ}, 1 ≤ p → ∀ A : Matrix (Fin p) (Fin p) ℝ,
      (∀ j, (A * A.transpose) j j = 1) →
      (∀ j k, j ≠ k → (A * A.transpose) j k ≤ 1 - c) →
      Real.sqrt (dimensionLog p) ≤ Q * gaussianMaximumMean A := by
  let q := 1 - Real.exp (-(((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) / 2))
  have hq : 0 < q := standardGaussian_log_threshold_constant_pos
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hh : 0 < Real.sqrt (2 / Real.pi) := by positivity
  refine ⟨(Real.sqrt (2 / Real.pi))⁻¹ + (Real.sqrt c * q)⁻¹, by positivity, ?_⟩
  intro p hp A hDiag hGap
  letI : NeZero p := ⟨Nat.one_le_iff_ne_zero.mp hp⟩
  let B : Matrix (Fin p) (Fin p) ℝ := Real.sqrt c • 1
  have hB : B * B.transpose = c • 1 := by
    dsimp only [B]
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← pow_two, Real.sq_sqrt hc.le]
  have hComp : gaussianWidth (factorRows B) ≤ gaussianWidth (factorRows A) := by
    apply gaussianWidth_mono_of_increment_le
    intro j k
    by_cases hjk : j = k
    · subst k
      simp
    · rw [gap_factorRows_increment_sq B, gap_factorRows_increment_sq A, hB, hDiag, hDiag]
      simp [Matrix.one_apply, hjk]
      linarith only [hGap j k hjk]
  have hLinear (g : Fin p → ℝ) (j : Fin p) :
      gaussianLinear (factorRows B j) g = Real.sqrt c * g j := by
    rw [gaussianLinear_factorRows]
    simp [B, Matrix.smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul]
  have hWidth : gaussianWidth (factorRows B) =
      Real.sqrt c * (∫ g : Fin p → ℝ, (⨆ j, g j) ∂GenericChaining.standardGaussian p) := by
    unfold gaussianWidth gaussianMaximum
    simp_rw [hLinear, ← Real.mul_iSup_of_nonneg hs.le]
    exact integral_const_mul _ _
  have hLower : (Real.sqrt c * q) * Real.sqrt (Real.log (p : ℝ)) ≤ gaussianMaximumMean A := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (standardGaussian_iid_max_explicit_lower_bound (m := p))
      hs.le).trans (hWidth.ge.trans (hComp.trans (gap_gaussianWidth_le_gaussianMaximumMean A)))
  have hOne : 1 ≤ (Real.sqrt (2 / Real.pi))⁻¹ * gaussianMaximumMean A := by
    rw [inv_mul_eq_div]
    exact (one_le_div hh).mpr (sqrt_two_div_pi_le_gaussianMaximumMean hp A hDiag)
  have hLog : Real.sqrt (Real.log (p : ℝ)) ≤ (Real.sqrt c * q)⁻¹ * gaussianMaximumMean A := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (mul_pos hs hq)).mpr (by simpa only [mul_comm] using hLower)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hLogNonneg := Real.log_nonneg hpR
  have hSqrt : Real.sqrt (dimensionLog p) ≤ 1 + Real.sqrt (Real.log (p : ℝ)) := by
    unfold dimensionLog
    rw [Real.log_mul (Real.exp_ne_zero 1) (zero_lt_one.trans_le hpR).ne', Real.log_exp]
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [Real.sq_sqrt hLogNonneg, Real.sqrt_nonneg (Real.log (p : ℝ))]
  exact hSqrt.trans (by simpa only [add_mul] using add_le_add hOne hLog)

end

end ModerateDeviations
