import ModerateDeviations.HazardDisplacements
import ModerateDeviations.TransitionRestorationGeometry
import ModerateDeviations.TransitionModel

/-! Gaussian estimates for the signed threshold shift after discarding rows. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set

noncomputable section

/-- Enumerating the finite signed faces identifies the exit of the actual
Gaussian law with its representation in Gaussian factor space. -/
theorem transitionRectangle_gaussianExit_eq_faceExit {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    gaussianExitProbability (gaussianLaw F) (transitionRectangle I b) =
      gaussianFaceExit (fun j => transitionFaceSign (transitionEnumerateFace I j) •
        F (transitionEnumerateFace I j).1) (fun j => b (transitionEnumerateFace I j)) := by
  let A := transitionRectangle I b
  unfold gaussianExitProbability gaussianLaw gaussianFaceExit exitProbability
  change (Measure.map F.mulVec (standardGaussian d)).real A.carrierᶜ = _
  rw [map_measureReal_apply (measurable_mulVec F) A.measurableSet_carrier.compl,
    preimage_compl, preimage_compl_transitionRectangle]
  congr 1
  ext g
  change (∃ f ∈ I, b f < transitionSignedValue f (F.mulVec g)) ↔
    ∃ j, b (transitionEnumerateFace I j) < faceDot
      (transitionFaceSign (transitionEnumerateFace I j) • F (transitionEnumerateFace I j).1) g
  have hFace (f : TransitionFace d) : transitionSignedValue f (F.mulVec g) =
      faceDot (transitionFaceSign f • F f.1) g := by
    rw [transitionSignedValue_eq_sign_mul]
    simp only [Matrix.mulVec, dotProduct, faceDot, Pi.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum]
  simp_rw [hFace]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨j, -, rfl⟩ := transitionEnumerateFace_surjOn I hf
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨_, transitionEnumerateFace_mem I j, h⟩

/-- The hazard comparison on the actual signed faces, for a simultaneous
inward shift of at most `Δ` in the moderate range. -/
theorem transitionRectangle_gaussianExit_inwardShift_le {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
    {I : Finset (TransitionFace d)} {b b' : TransitionFace d → ℝ} {x Δ : ℝ}
    (hx : 1 ≤ x) (hΔ : 0 ≤ Δ) (hb : ∀ f ∈ I, 0 ≤ b f ∧ b f ≤ 2 * x)
    (hShift : ∀ f ∈ I, b' f ≤ b f ∧ b f - b' f ≤ Δ) :
    gaussianExitProbability (gaussianLaw F) (transitionRectangle I b') ≤
      Real.exp (3 * Real.exp (3 / 2) * x * Δ) *
        gaussianExitProbability (gaussianLaw F) (transitionRectangle I b) := by
  rw [transitionRectangle_gaussianExit_eq_faceExit, transitionRectangle_gaussianExit_eq_faceExit]
  by_cases hZero : Δ = 0
  · have hQ : (fun j : Fin I.card => b' (transitionEnumerateFace I j)) =
        fun j => b (transitionEnumerateFace I j) := by
      funext j
      have h := hShift _ (transitionEnumerateFace_mem I j)
      linarith only [h.1, h.2, hZero]
    rw [hQ, hZero, mul_zero, Real.exp_zero, one_mul]
  · let k := 3 * Real.exp (3 / 2) * x * Δ
    have hx₀ := zero_lt_one.trans_le hx
    have hΔ₀ := lt_of_le_of_ne hΔ (Ne.symm hZero)
    refine gaussianFaceExit_le_exp_mul_of_hazardBudget_singular _ (fun j => ?_) _ _
      (show 0 < k by dsimp [k]; positivity) (fun j => (hShift _ (transitionEnumerateFace_mem I j)).1)
      (fun j => ?_)
    · let f := transitionEnumerateFace I j
      change vectorNormSq (transitionFaceSign f • F f.1) = 1
      have hNorm : vectorNormSq (F f.1) = 1 := by
        simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hF f.1
      simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change transitionFaceSign f ^ 2 * vectorNormSq (F f.1) = 1
      rw [hNorm, mul_one, ← sq_abs, abs_transitionFaceSign, one_pow]
    · let f := transitionEnumerateFace I j
      have hf := transitionEnumerateFace_mem I j
      obtain ⟨hOrder, hMove⟩ := hShift f hf
      change normalCumulativeHazard (b f) - normalCumulativeHazard (b' f) ≤ k
      have hMax : 1 + b f ≤ 3 * x := by linarith only [(hb f hf).2, hx]
      calc
        _ ≤ Real.exp (3 / 2) * (1 + b f) * (b f - b' f) := by
          simpa only [max_eq_left (hb f hf).1] using
            normalCumulativeHazard_diff_le_positivePart hOrder
        _ ≤ (Real.exp (3 / 2) * (3 * x)) * Δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMax (Real.exp_nonneg _)) hMove
            (sub_nonneg.mpr hOrder) (by positivity)
        _ = k := by dsimp [k]; ring

/-- Lowering squared thresholds by the discard count multiplies the actual
Gaussian exit by at most `exp (6 exp(3/2) * count)`. Opposite signed faces
and singular Gaussian laws are allowed. -/
theorem transitionRectangle_gaussianExit_lowered_threshold_le {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
    {I : Finset (TransitionFace d)} {b : TransitionFace d → ℝ} {c x r : ℝ}
    (hc₁ : c ≤ 1) (hx : 1 ≤ x) (hb : TransitionNearbyThresholds c x I b)
    (hr : 0 ≤ r) (hr₁ : r ≤ (c / 2048) * x ^ 2) :
    gaussianExitProbability (gaussianLaw F) (transitionRectangle I (fun f => Real.sqrt (b f ^ 2 - r))) ≤
      Real.exp ((6 * Real.exp (3 / 2)) * r) *
        gaussianExitProbability (gaussianLaw F) (transitionRectangle I b) := by
  have hx' := zero_lt_one.trans_le hx
  have hLocal (f : TransitionFace d) (hf : f ∈ I) :=
    transition_lowered_threshold_bounds hc₁ hx' (hb f hf) hr hr₁
  have hBand (f : TransitionFace d) (hf : f ∈ I) : 0 ≤ b f ∧ b f ≤ 2 * x := by
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx'.le
    have hUp : b f - x ≤ (c / 1024) * x := (abs_le.mp (hb f hf)).2
    exact ⟨(hLocal f hf).1.le, by nlinarith only [hUp, hcx, hx']⟩
  have h := transitionRectangle_gaussianExit_inwardShift_le F hF hx
    (show 0 ≤ 2 * r / x by positivity) hBand (fun f hf =>
      ⟨sub_nonneg.mp (hLocal f hf).2.2.1, (hLocal f hf).2.2.2.1⟩)
  simpa only [show 3 * Real.exp (3 / 2) * x * (2 * r / x) = (6 * Real.exp (3 / 2)) * r by
    field_simp [hx'.ne']; ring] using h

end

end ModerateDeviations
