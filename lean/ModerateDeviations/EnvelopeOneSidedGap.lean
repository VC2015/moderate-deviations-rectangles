import ModerateDeviations.EnvelopeTruncation
import ModerateDeviations.BoundedRelative

/-! The one-sided gap survives conditional centering and standardization. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4

noncomputable section

variable {n d : ℕ}

/-- A good retained mask loses at most half the original one-sided gap
under standardization. Negative covariances remain admissible. -/
theorem standardizedRetainedEnvelope_offDiagonal_le
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    {T c δ : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hc₁ : c ≤ 1) (hδ : δ ≤ c / 4)
    (mask : Fin n → Bool) (R : Matrix (Fin d) (Fin d) ℝ)
    (hDiag : ∀ j, R j j = 1) (hGap : ∀ j k, j ≠ k → R j k ≤ 1 - c)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ δ)
    (j k : Fin d) (hjk : j ≠ k) :
    correlation (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask) j k ≤
      1 - c / 2 := by
  let C := conditionalCovarianceForMask laws T mask
  let s := retainedEnvelopeScale laws T mask
  let D := C - R
  have hEntry (a b : Fin d) : |C a b - R a b| ≤ δ := by
    have h := (norm_le_pi_norm (D a) b).trans (norm_le_pi_norm (fun u v => D u v) a)
    exact (by simpa only [Real.norm_eq_abs, D, Matrix.sub_apply, matrixMaxEntryNorm] using h :
      |C a b - R a b| ≤ matrixMaxEntryNorm D).trans hGood
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hEntry j k)
  have hδ₁ : 0 < 1 - δ := by linarith only [hδ, hc₁]
  have hScale (a : Fin d) : Real.sqrt (1 - δ) ≤ s a := by
    apply Real.sqrt_le_sqrt
    have h := (abs_le.mp (hEntry a a)).1
    rw [hDiag] at h
    linarith only [h]
  have hPos (a : Fin d) : 0 < s a := (Real.sqrt_pos.mpr hδ₁).trans_le (hScale a)
  have hProduct : 1 - δ ≤ s j * s k := by
    have h := mul_le_mul (hScale j) (hScale k) (Real.sqrt_nonneg _) (hPos j).le
    simpa only [Real.mul_self_sqrt hδ₁.le] using h
  have hEntry' : C j k ≤ 1 - c + δ := by
    linarith only [hGap j k hjk, (abs_le.mp (hEntry j k)).2]
  have hScaleGap : C j k ≤ (1 - c / 2) * (s j * s k) := by
    calc
      _ ≤ 1 - c + δ := hEntry'
      _ ≤ (1 - c / 2) * (1 - δ) := by
        nlinarith only [hδ, mul_nonneg hc.le hδ₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left hProduct (by linarith only [hc₁])
  rw [standardizedRetainedEnvelope_correlation_apply laws mask hT]
  change (s j)⁻¹ * (s k)⁻¹ * C j k ≤ _
  calc
    _ = C j k / (s j * s k) := by field_simp [(hPos j).ne', (hPos k).ne']
    _ ≤ _ := (div_le_iff₀ (mul_pos (hPos j) (hPos k))).2 hScaleGap

/-- Copying the standardized retained law preserves the half-gap bound. -/
theorem standardizedRetainedEnvelope_copy_offDiagonal_le
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    {T c δ : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hc₁ : c ≤ 1) (hδ : δ ≤ c / 4)
    (mask : Fin n → Bool) (R : Matrix (Fin d) (Fin d) ℝ)
    (hDiag : ∀ j, R j j = 1) (hGap : ∀ j k, j ≠ k → R j k ≤ 1 - c)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ δ)
    (hObs : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask))
    (r : ℕ) (j k : Fin (r * d)) (hjk : j ≠ k) :
    correlation (copyMeasure r (conditionalGoodProductLaw laws T))
      (copyArray (k := r) (standardizedRetainedEnvelope laws T mask)) j k ≤ 1 - c / 2 := by
  exact correlation_copyArray_offDiagonal_le hObs (by linarith only [hc₁])
    (standardizedRetainedEnvelope_offDiagonal_le laws hT hc hc₁ hδ mask R hDiag hGap hGood) j k hjk

end

end ModerateDeviations
