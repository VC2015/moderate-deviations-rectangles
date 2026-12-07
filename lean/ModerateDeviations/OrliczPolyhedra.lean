import ModerateDeviations.OrliczSelfNormalized
import ModerateDeviations.PolyhedralModel

/-! Sub-Weibull comparisons for ordinary sums and face-wise self-normalized contrasts. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d m : ℕ} {X : Fin n → Ω → Vector d} {a : Fin m → Vector d}

omit [IsProbabilityMeasure μ] in
private theorem faceSelfNormalized_eq (hn : 0 < n)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j) :
    selfNormalizedSum (faceObservationArray μ X a) =
      fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω)) := by
  funext ω j
  exact selfNormalizedSum_faceObservationArray hn hVar ω j

/-- The ordinary-sum comparison over polyhedra under the marginal Orlicz bound on the standardized faces. -/
theorem orliczOrdinary_relative_polyhedron
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {K γ α : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hNorm : ∀ i j, orliczNorm μ (fun ω => faceObservationArray μ X a i ω j) γ ≤ ENNReal.ofReal K)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall : orliczComparisonConstant (K + 1) intrinsicUniversalConstant 1 *
      orliczOrdinaryRate n γ (rectangleLogScale n m α) (Real.sqrt (dimensionLog n)) ≤ 1 / 8) :
    |μ.real (ordinarySum X ⁻¹' facePolyhedron a lower upper)ᶜ /
        (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      16 * (orliczComparisonConstant (K + 1) intrinsicUniversalConstant 1 *
        orliczOrdinaryRate n γ (rectangleLogScale n m α) (Real.sqrt (dimensionLog n))) := by
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hSample := ordinaryExitProbability_faceObservationArray hVar lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  rw [← hSample, ← hGaussian]
  exact orliczOrdinary_relative hFace hK hγ hNorm Q hα (hGaussian.symm ▸ hTail) hSmall

/-- The self-normalized comparison uses the empirical second moment of each face contrast. -/
theorem orliczSelfNormalized_relative_polyhedron
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {K γ α : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hNorm : ∀ i j, orliczNorm μ (fun ω => faceObservationArray μ X a i ω j) γ ≤ ENNReal.ofReal K)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall : orliczSelfNormalizedConstant (K + 1) intrinsicUniversalConstant 1 *
      orliczSelfNormalizedRate n γ (rectangleLogScale n m α) (Real.sqrt (dimensionLog n)) ≤ 1 / 8) :
    let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
    let T := fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω))
    |μ.real (T ⁻¹' Q.carrier)ᶜ / (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      16 * (orliczSelfNormalizedConstant (K + 1) intrinsicUniversalConstant 1 *
        orliczSelfNormalizedRate n γ (rectangleLogScale n m α) (Real.sqrt (dimensionLog n))) := by
  dsimp only
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  have hT := faceSelfNormalized_eq ((by decide : 0 < 2).trans_le hFace.sampleSize) hVar
  rw [← hT, ← hGaussian]
  exact orliczSelfNormalized_relative hFace hK hγ hNorm Q hα (hGaussian.symm ▸ hTail) hSmall

/-- The one-sided gap is imposed on the correlation of the standardized faces. -/
theorem orliczOrdinary_relative_polyhedron_of_oneSidedGap
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {K γ α c : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hNorm : ∀ i j, orliczNorm μ (fun ω => faceObservationArray μ X a i ω j) γ ≤ ENNReal.ofReal K)
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hGap : ∀ j k, j ≠ k → correlation μ (faceObservationArray μ X a) j k ≤ 1 - c)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall : orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
      orliczOrdinaryRate n γ (rectangleLogScale n m α) 1 ≤ 1 / 8) :
    |μ.real (ordinarySum X ⁻¹' facePolyhedron a lower upper)ᶜ /
        (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      16 * (orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
        orliczOrdinaryRate n γ (rectangleLogScale n m α) 1) := by
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hSample := ordinaryExitProbability_faceObservationArray hVar lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  rw [← hSample, ← hGaussian]
  exact orliczOrdinary_relative_oneSidedGap hFace hK hγ hNorm hc hc₁ hGap Q hα
    (hGaussian.symm ▸ hTail) hSmall

/-- The fixed-gap sub-Weibull bound for face-wise self-normalization. -/
theorem orliczSelfNormalized_relative_polyhedron_of_oneSidedGap
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {K γ α c : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hNorm : ∀ i j, orliczNorm μ (fun ω => faceObservationArray μ X a i ω j) γ ≤ ENNReal.ofReal K)
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hGap : ∀ j k, j ≠ k → correlation μ (faceObservationArray μ X a) j k ≤ 1 - c)
    (hα : 0 < α) (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ)
    (hSmall : orliczSelfNormalizedConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
      orliczSelfNormalizedRate n γ (rectangleLogScale n m α) 1 ≤ 1 / 8) :
    let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
    let T := fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω))
    |μ.real (T ⁻¹' Q.carrier)ᶜ / (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      16 * (orliczSelfNormalizedConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
        orliczSelfNormalizedRate n γ (rectangleLogScale n m α) 1) := by
  dsimp only
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  have hT := faceSelfNormalized_eq ((by decide : 0 < 2).trans_le hFace.sampleSize) hVar
  rw [← hT, ← hGaussian]
  exact orliczSelfNormalized_relative_oneSidedGap hFace hK hγ hNorm hc hc₁ hGap Q hα
    (hGaussian.symm ▸ hTail) hSmall

end

end ModerateDeviations
