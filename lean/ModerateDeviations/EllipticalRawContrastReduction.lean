import ModerateDeviations.EllipticalRadialReduction
import ModerateDeviations.EllipticalGaussianPolarDensity

/-! Reduction of the raw elliptical discrepancy to a weighted Gaussian square bound. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open GenericChaining (gaussianLinear gaussianLinear_measurable gaussianLinear_smul gaussianLinear_eq_inner)
open scoped BigOperators ENNReal

noncomputable section

/-- The weighted Gaussian projection-square bound needed for the iid
elliptical raw contrast expectation. -/
def GaussianWeightedRawContrastInput (C : ℝ) : Prop :=
  ∀ {n m d : ℕ}, 0 < d → ∀ (A : Matrix (Fin d) (Fin m) ℝ) (w : Fin n → ℝ),
    (∫ g, ‖weightedSquaredProjectionSum (normalizedSignedContrastRows A) w 1 g‖
      ∂copyMeasure n (standardGaussian m)) ≤ C * (1 + standardizedSignedContrastWidth A)^2 *
        Real.sqrt (∑ i, (w i)^2)

/-- Every normalized signed contrast row has Euclidean norm at most one. -/
theorem normalizedSignedContrastRows_le_one {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (a : Fin (d*d)) : ‖normalizedSignedContrastRows A a‖ ≤ 1 := by
  let x := signedContrastCoefficient A (blockIndex.symm a)
  change ‖‖x‖⁻¹ • x‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖x‖ = 0 <;> simp [h]

private theorem normalizedSignedContrastRows_projection {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (a : Fin (d*d)) (θ : Vector m) :
    gaussianLinear (normalizedSignedContrastRows A a) θ =
      contrastMomentCoordinate (A * A.transpose) (blockIndex.symm a) (A.mulVec θ) := by
  simp only [normalizedSignedContrastRows, contrastMomentCoordinate, gaussianLinear_smul,
    gaussianLinear_signedContrastCoefficient, ← signedContrastCoefficient_norm_sq,
    Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul]

private theorem normalizedSignedContrastRows_norm_sq {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (a : Fin (d*d)) : ‖normalizedSignedContrastRows A a‖^2 =
      if 0 < sampleContrastVariance (A * A.transpose) (blockIndex.symm a) then 1 else 0 := by
  let x := signedContrastCoefficient A (blockIndex.symm a)
  change ‖‖x‖⁻¹ • x‖^2 = if 0 < sampleContrastVariance (A * A.transpose) (blockIndex.symm a) then 1 else 0
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← signedContrastCoefficient_norm_sq]
  change (‖x‖⁻¹ * ‖x‖)^2 = if 0 < ‖x‖^2 then 1 else 0
  rcases (norm_nonneg x).eq_or_lt with h | h
  · simp [← h]
  · simp [h.ne', sq_pos_of_pos h]

private theorem contrastMomentCoordinate_smul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d × Fin d) (r : ℝ) (x : Vector d) :
    contrastMomentCoordinate R a (r • x) = r * contrastMomentCoordinate R a x := by
  simp only [contrastMomentCoordinate, sampleContrast, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem norm_comp_equiv {K J : Type*} [Fintype K] [Fintype J]
    (e : K ≃ J) (y : J → ℝ) : ‖fun a => y (e a)‖ = ‖y‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => norm_le_pi_norm y (e a)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa only [e.apply_symm_apply] using norm_le_pi_norm (fun a => y (e a)) (e.symm j)

private theorem rawSquaredContrastDiscrepancy_elliptical {n m d : ℕ}
    (hm : 0 < m) (A : Matrix (Fin d) (Fin m) ℝ) (z : Fin n → ℝ × Vector m) :
    rawSquaredContrastDiscrepancy (A * A.transpose) (fun i => ellipticalRow A (z i)) =
      ‖fun a : Fin (d*d) => (n : ℝ)⁻¹ * (∑ i, ((z i).1^2 / (m : ℝ)) *
          ((m : ℝ) * gaussianLinear (normalizedSignedContrastRows A a) (z i).2^2)) -
          ‖normalizedSignedContrastRows A a‖^2‖ := by
  let e : Fin (Fintype.card (Fin d × Fin d)) ≃ Fin (d*d) :=
    (Fintype.equivFin (Fin d × Fin d)).symm.trans blockIndex
  rw [← norm_comp_equiv e]
  unfold rawSquaredContrastDiscrepancy rawSquaredContrastFeature
  congr 1
  funext a
  have hIndex : blockIndex.symm (e a) = (Fintype.equivFin (Fin d × Fin d)).symm a := by simp [e]
  rw [normalizedSignedContrastRows_norm_sq, hIndex]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [normalizedSignedContrastRows_projection, hIndex]
  let j := (Fintype.equivFin (Fin d × Fin d)).symm a
  change contrastMomentCoordinate (A * A.transpose) j ((z i).1 • A.mulVec (z i).2) ^ 2 =
    ((z i).1^2 / (m : ℝ)) * ((m : ℝ) * contrastMomentCoordinate (A * A.transpose) j (A.mulVec (z i).2)^2)
  rw [contrastMomentCoordinate_smul, mul_pow]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hmR]
  ring

private theorem integrable_spherical_gaussianLinear_sq {m : ℕ} (hm : 0 < m)
    (v : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun θ : Vector m => gaussianLinear v θ ^ 2) (ellipticalUnitSphereLaw m) := by
  letI := ellipticalUnitSphereLaw_isProbability hm
  refine (integrable_const (‖v‖ ^ 2)).mono'
    ((gaussianLinear_measurable v).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ellipticalUnitSphereLaw_ae_norm m] with θ hθ
  rw [gaussianLinear_eq_inner, Real.norm_of_nonneg (sq_nonneg _)]
  have h := abs_real_inner_le_norm ((WithLp.equiv 2 (Vector m)).symm θ) v
  rw [hθ, one_mul] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The deterministic weighted Gaussian square bound implies the printed iid
elliptical raw discrepancy estimate under the actual uniform sphere law. -/
theorem iidEllipticalRawContrastInput_of_weightedGaussian {C : ℝ}
    (hG : GaussianWeightedRawContrastInput C) : IidEllipticalRawContrastInput (1+C) := by
  intro n m d _ hm hd A P Q _ _ hDiag hSphere hNonneg hP₂ hP hP₄
  subst Q
  let Q := ellipticalUnitSphereLaw m
  let U (r : ℝ) := r^2 / (m : ℝ)
  let P' := P.map U
  let H := ellipticalGaussianRadiusLaw m
  let v := normalizedSignedContrastRows A
  let κ := (∫ r : ℝ, r^4 ∂P) / (m : ℝ)^2
  let s := standardizedSignedContrastWidth A
  have hUm : Measurable U := (measurable_id.pow_const 2).div_const _
  letI : IsProbabilityMeasure P' := isProbabilityMeasure_map hUm.aemeasurable
  letI : IsProbabilityMeasure H := ellipticalGaussianRadiusLaw_isProbability hm
  have hU₂ : Integrable (fun r : ℝ => (U r)^2) P := by
    simpa only [U, div_pow, ← pow_mul, show 2*2 = 4 by decide] using hP₄.div_const ((m : ℝ)^2)
  have hP'₂ : MemLp (id : ℝ → ℝ) 2 P' := by
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hUm.aemeasurable).mpr hU₂
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hP' : (∫ x : ℝ, x ∂P') = 1 := by
    unfold P'
    rw [integral_map (f := fun x : ℝ => x) hUm.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ x : ℝ, x^2 / (m : ℝ) ∂P) = 1
    rw [integral_div, hP, div_self hmR]
  have hκ : (∫ x : ℝ, x^2 ∂P') = κ := by
    unfold P'
    rw [integral_map (f := fun x : ℝ => x^2) hUm.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable]
    simp only [κ, U, div_pow, ← pow_mul, show 2*2 = 4 by decide, integral_div]
  have hH := ellipticalGaussianRadiusLaw_secondMoment hm
  have hRaw := iid_ellipticalProjection_le_of_weightedGaussian (NeZero.pos n) v
    (normalizedSignedContrastRows_le_one A) P' H Q hP'₂ hP' hH.1 hH.2
    (fun a => integrable_spherical_gaussianLinear_sq hm (v a)) (standardGaussian_eq_elliptical_polar hm)
    (hCG := hG hd A)
  let Δ : (Fin n → Vector d) → ℝ := rawSquaredContrastDiscrepancy (A * A.transpose)
  let F (z : (Fin n → ℝ) × (Fin n → Vector m)) :=
    ‖fun a => (n : ℝ)⁻¹ * (∑ i, z.1 i * ((m : ℝ) * gaussianLinear (v a) (z.2 i)^2)) - ‖v a‖^2‖
  have hΔ : Measurable Δ := by
    unfold Δ rawSquaredContrastDiscrepancy
    apply Measurable.norm
    apply measurable_pi_iff.mpr
    intro a
    exact ((Finset.measurable_sum _ (fun i _ =>
      (measurable_rawSquaredContrastFeature _ a).comp (measurable_pi_apply i))).const_mul _).sub_const _
  let L : (Fin n → ℝ × Vector m) → (Fin n → ℝ) × (Fin n → Vector m) := fun z =>
    (fun i => U (z i).1, fun i => (z i).2)
  have hL₁ : Measurable (fun z : ℝ × Vector m => (U z.1, z.2)) :=
    (hUm.comp measurable_fst).prodMk measurable_snd
  have hL : MeasurePreserving L (copyMeasure n (P.prod Q)) ((copyMeasure n P').prod (copyMeasure n Q)) := by
    have hE := measurePreserving_arrowProdEquivProdArrow ℝ (Vector m) (Fin n) (fun _ => P') (fun _ => Q)
    refine hE.comp ⟨measurable_pi_iff.mpr fun i => hL₁.comp (measurable_pi_apply i), ?_⟩
    change (copyMeasure n (P.prod Q)).map (fun z : Fin n → ℝ × Vector m =>
      fun i => (U (z i).1, (z i).2)) = copyMeasure n (P'.prod Q)
    rw [map_copyMeasure_coordwise _ n hL₁]
    congr 1
    change (P.prod Q).map (Prod.map U id) = (P.map U).prod Q
    rw [← Measure.map_prod_map P Q hUm measurable_id, Measure.map_id]
  have hFm : Measurable F := by
    apply Measurable.norm
    apply measurable_pi_iff.mpr
    intro a
    have hθ (i : Fin n) : Measurable (fun z : (Fin n → ℝ) × (Fin n → Vector m) =>
        gaussianLinear (v a) (z.2 i)) :=
      (gaussianLinear_measurable (v a)).comp ((measurable_pi_apply i).comp measurable_snd)
    exact ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul
      (((hθ i).pow_const 2).const_mul _)).const_mul _).sub_const _
  have hRows : Measurable (fun z : Fin n → ℝ × Vector m => fun i => ellipticalRow A (z i)) :=
    measurable_pi_iff.mpr fun i => (measurable_ellipticalRow A).comp (measurable_pi_apply i)
  have hTransfer : (∫ y, Δ y ∂copyMeasure n ((P.prod Q).map (ellipticalRow A))) =
      ∫ z, F z ∂(copyMeasure n P').prod (copyMeasure n Q) := by
    rw [← map_copyMeasure_coordwise _ n (measurable_ellipticalRow A),
      integral_map hRows.aemeasurable hΔ.aestronglyMeasurable, ← hL.map_eq,
      integral_map hL.measurable.aemeasurable hFm.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z => rawSquaredContrastDiscrepancy_elliptical hm A z)
  have hS : 0 ≤ s := GenericChaining.gaussianWidth_nonneg _
  have hS₁ : (1 : ℝ) ≤ (1+s)^2 := by nlinarith only [hS, sq_nonneg s]
  change (∫ y, Δ y ∂copyMeasure n ((P.prod Q).map (ellipticalRow A))) ≤
    (1+C) * (1+s)^2 * Real.sqrt (κ / (n : ℝ))
  rw [hTransfer]
  have hBound : (∫ z, F z ∂(copyMeasure n P').prod (copyMeasure n Q)) ≤
      (1 + C * (1+s)^2) * Real.sqrt (κ / (n : ℝ)) := by
    rw [← hκ]
    exact hRaw
  apply hBound.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith only [hS₁]

end

end ModerateDeviations
