import ModerateDeviations.FixedGapRelative
import ModerateDeviations.PolyhedralModel

/-! The bounded sampling applications of the polyhedral corollary. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d m : ℕ} {X : Fin n → Ω → Vector d} {a : Fin m → Vector d}

/-- Theorem 2.2's unrestricted bounded comparison after standardizing the faces. -/
theorem boundedOrdinary_relative_polyhedron
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {B α : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖faceObservationArray μ X a i ω‖ ≤ B)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall : intrinsicUniversalConstant *
      (boundedRelativeRate n m B hFace.gaussianWidth α * Real.sqrt (dimensionLog n)) ≤ 1 / 8) :
    |μ.real (ordinarySum X ⁻¹' facePolyhedron a lower upper)ᶜ /
        (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      16 * (intrinsicUniversalConstant *
        (boundedRelativeRate n m B hFace.gaussianWidth α * Real.sqrt (dimensionLog n))) := by
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hSample := ordinaryExitProbability_faceObservationArray hVar lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  rw [← hSample, ← hGaussian]
  exact boundedOrdinary_relative hFace hEnvelope Q hα (hGaussian.symm ▸ hTail) hSmall

/-- Theorem 2.3's unrestricted bounded comparison for face-wise self-normalization. -/
theorem boundedSelfNormalized_relative_polyhedron
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {B α : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖faceObservationArray μ X a i ω‖ ≤ B)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall :
      let ρ := boundedRelativeRate n m B hFace.gaussianWidth α * Real.sqrt (dimensionLog n)
      ρ ≤ 1 / 32 ∧ selfNormalizedComparisonConstant * ρ ≤ 1 / 8) :
    let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
    let T := fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω))
    |μ.real (T ⁻¹' Q.carrier)ᶜ / (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      (16 * selfNormalizedComparisonConstant) *
        (boundedRelativeRate n m B hFace.gaussianWidth α * Real.sqrt (dimensionLog n) +
          ((n : ℝ) ^ 2)⁻¹) := by
  dsimp only
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  have hT : selfNormalizedSum (faceObservationArray μ X a) =
      fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω)) := by
    funext ω j
    exact selfNormalizedSum_faceObservationArray
      (lt_of_lt_of_le (by decide : 0 < 2) hFace.sampleSize) hVar ω j
  rw [← hT, ← hGaussian]
  exact boundedSelfNormalized_relative hFace hEnvelope Q hα (hGaussian.symm ▸ hTail) hSmall

/-- The fixed-gap ordinary comparison with the gap on the projected correlation. -/
theorem boundedOrdinary_relative_polyhedron_of_oneSidedGap
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {B α c : ℝ} (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ (faceObservationArray μ X a)))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖faceObservationArray μ X a i ω‖ ≤ B)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall : oneSidedAdditiveConstant c * boundedRelativeRate n m B hFace.gaussianWidth α ≤ 1 / 8) :
    |μ.real (ordinarySum X ⁻¹' facePolyhedron a lower upper)ᶜ /
        (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      16 * (oneSidedAdditiveConstant c * boundedRelativeRate n m B hFace.gaussianWidth α) := by
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hSample := ordinaryExitProbability_faceObservationArray hVar lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  rw [← hSample, ← hGaussian]
  exact boundedOrdinary_relative_of_oneSidedGap hFace hc hGap hEnvelope hα hSmall Q
    (hGaussian.symm ▸ hTail)

/-- The fixed-gap comparison for self-normalizing the projected contrasts. -/
theorem boundedSelfNormalized_relative_polyhedron_of_oneSidedGap
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {B α c : ℝ} (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ (faceObservationArray μ X a)))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖faceObservationArray μ X a i ω‖ ≤ B)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall :
      let r := boundedRelativeRate n m B hFace.gaussianWidth α
      r ≤ 1 / 32 ∧ (oneSidedAdditiveConstant c + 65) * r ≤ 1 / 8) :
    let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
    let T := fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω))
    |μ.real (T ⁻¹' Q.carrier)ᶜ / (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      (16 * (oneSidedAdditiveConstant c + 65)) *
        (boundedRelativeRate n m B hFace.gaussianWidth α + ((n : ℝ) ^ 2)⁻¹) := by
  dsimp only
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  have hT : selfNormalizedSum (faceObservationArray μ X a) =
      fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω)) := by
    funext ω j
    exact selfNormalizedSum_faceObservationArray
      (lt_of_lt_of_le (by decide : 0 < 2) hFace.sampleSize) hVar ω j
  rw [← hT, ← hGaussian]
  exact boundedSelfNormalized_relative_of_oneSidedGap hFace hc hGap hEnvelope hα hSmall Q
    (hGaussian.symm ▸ hTail)

end

end ModerateDeviations
