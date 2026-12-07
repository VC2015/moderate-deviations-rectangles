import ModerateDeviations.EllipticalGaussianDecoupling
import ModerateDeviations.EllipticalGaussianBilinearWidth
import ModerateDeviations.EllipticalRawContrastReduction

/-! The deterministic weighted Gaussian bound for raw elliptical contrasts. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1
open GenericChaining (gaussianLinear gaussianLinear_measurable gaussianLinear_smul gaussianWidth)
open scoped BigOperators

noncomputable section

/-- The weighted Gaussian squared-contrast bound used in the iid elliptical
raw empirical comparison. -/
theorem gaussianWeightedRawContrastInput_proved : GaussianWeightedRawContrastInput 16 := by
  intro n m d _hd A w
  let v := normalizedSignedContrastRows A
  let b := signedVectors v
  let γ := copyMeasure n (standardGaussian m)
  let diag (z : (Fin n → Vector m) × (Fin n → Vector m)) (a : Fin (d * d)) :=
    ∑ i, w i * gaussianLinear (v a) (z.1 i) * gaussianLinear (v a) (z.2 i)
  let kernel (z : (Fin n → Vector m) × (Fin n → Vector m)) (p : SignedIndex (d * d) × SignedIndex (d * d)) :=
    ∑ i, w i * (gaussianLinear (b p.1) (z.1 i) * gaussianLinear (b p.2) (z.2 i))
  let maxKernel z := ⨆ p, kernel z p
  have hb (p : SignedIndex (d * d)) : ‖b p‖ ≤ 1 := by
    cases p with
    | none => simp [b, signedVectors]
    | some q =>
      obtain ⟨s, a⟩ := q
      cases s <;> simpa [b, signedVectors, v] using normalizedSignedContrastRows_le_one A a
  have hKernel (z : (Fin n → Vector m) × (Fin n → Vector m))
      (p : SignedIndex (d * d) × SignedIndex (d * d)) : kernel z p ≤ maxKernel z :=
    le_ciSup (Finite.bddAbove_range (kernel z)) p
  have hMaxNonneg (z : (Fin n → Vector m) × (Fin n → Vector m)) : 0 ≤ maxKernel z := by
    simpa [kernel, b, signedVectors] using hKernel z (none, none)
  have hDiag (z : (Fin n → Vector m) × (Fin n → Vector m)) : ‖diag z‖ ≤ maxKernel z := by
    apply (pi_norm_le_iff_of_nonneg (hMaxNonneg z)).mpr
    intro a
    rw [Real.norm_eq_abs, abs_le]
    have hPlus : kernel z (some (true, a), some (true, a)) = diag z a := by
      unfold kernel diag
      apply Finset.sum_congr rfl
      intro i _
      simp only [b, signedVectors, if_true]
      ring
    have hMinus : kernel z (some (false, a), some (true, a)) = -diag z a := by
      unfold kernel diag
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [b, signedVectors, Bool.false_eq_true, if_false, if_true]
      rw [← neg_one_smul ℝ (v a), gaussianLinear_smul]
      simp only [neg_one_smul, neg_one_mul]
      ring
    refine ⟨?_, ?_⟩
    · have h := hKernel z (some (false, a), some (true, a))
      rw [hMinus] at h
      linarith only [h]
    · exact hPlus ▸ hKernel z (some (true, a), some (true, a))
  have hMInt : Integrable maxKernel (γ.prod γ) := integrable_weightedGaussianBilinear w b
  have hDMeas : Measurable diag := by
    apply measurable_pi_iff.mpr
    intro a
    apply Finset.measurable_sum
    intro i _
    have hEval : Measurable (fun g : Fin n → Vector m => gaussianLinear (v a) (g i)) :=
      (gaussianLinear_measurable (v a)).comp (measurable_pi_apply i)
    exact ((hEval.comp measurable_fst).const_mul (w i)).mul (hEval.comp measurable_snd)
  have hDInt : Integrable (fun z => ‖diag z‖) (γ.prod γ) := by
    refine hMInt.mono' hDMeas.norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hDiag z
  have hD := integral_mono hDInt hMInt hDiag
  have hB : (∫ z, maxKernel z ∂(γ.prod γ)) ≤
      8 * ‖(WithLp.equiv 2 (Fin n → ℝ)).symm w‖ * (1 + gaussianWidth b) ^ 2 :=
    integral_weightedGaussianBilinear_le w b hb
  have hWeight : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm w‖ = Real.sqrt (∑ i, (w i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ((WithLp.equiv 2 (Fin n → ℝ)).symm w)),
      PiLp.norm_sq_eq_of_L2]
    simp only [WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ 2 * ∫ z, ‖diag z‖ ∂(γ.prod γ) := gaussian_weightedSquaredProjection_le_decoupled v w
    _ ≤ 2 * (8 * ‖(WithLp.equiv 2 (Fin n → ℝ)).symm w‖ * (1 + gaussianWidth b) ^ 2) :=
      mul_le_mul_of_nonneg_left (hD.trans hB) (by norm_num)
    _ = _ := by rw [hWeight]; unfold standardizedSignedContrastWidth; dsimp only [b, v]; ring

end

end ModerateDeviations
