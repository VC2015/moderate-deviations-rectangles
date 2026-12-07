import ModerateDeviations.TransitionSaturatedExitEntrywise

/-! The absolute first-partial sum for the saturated exit. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

open private transitionFaceExit_gradient from ModerateDeviations.TransitionSaturatedExitOuterNorm in
/-- The sum of the saturated exit's absolute first partial derivatives
is bounded by its value times the threshold scale. -/
theorem transitionSaturatedExit_relative_coordinateGradient_of_band {c r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → (∀ j, |b j| ≤ 2 * x) → (∀ j, 1 / 2 ≤ σ j) →
      (∀ v j, |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x) →
      let F := transitionSaturatedExit U i s r x b σ
      ∀ v, (∑ p : Fin d ⊕ Fin d, |fderiv ℝ F v (transitionSaturatedInputBasis p)|) ≤ C * (1 + x) * F v := by
  obtain ⟨A, hA, hOuter⟩ := localFace_relative_first_second hc hc₁
  obtain ⟨K, hK, hD⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 0
  refine ⟨(2 * K + 1) * A, mul_pos (by positivity) hA, ?_⟩
  intro d m n U i s b σ x honto hU hs hi hGap hx hb' hσ' hBand F v
  let T := transitionSaturatedThreshold r x b σ i s
  let u := fun j => s j • U (i j)
  let g := gaussianFaceExit u
  have hx₀ := zero_lt_one.trans_le hx
  have hband := hBand v
  have hpos (j) : 0 < T v j := by
    have h := (abs_le.mp (hband j)).1
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    change 0 < transitionSaturatedThreshold r x b σ i s v j
    linarith only [h, hcx, hx₀]
  obtain ⟨hu, _⟩ := localFace_signed_unit_gap U i s hU hs hi hGap
  obtain ⟨hInt, hW⟩ := localFace_coordinate_witnesses U i s (T v) honto hs hi hpos
  have hReg := actualFacet_residualThresholdRegularity u (T v) hInt hW
  have hg := transitionFaceExit_gradient u (T v) hu hReg
  have hT : DifferentiableAt ℝ T v := (transitionSaturatedThreshold_contDiff hr.le hr'
    x b σ i s (k := 1)).differentiable (by decide) v
  have hPoint (p : Fin d ⊕ Fin d) : |fderiv ℝ F v (transitionSaturatedInputBasis p)| ≤
      ∑ j, |gaussianThresholdFirst u (T v) j| *
        |(fderiv ℝ T v (transitionSaturatedInputBasis p)) j| := by
    rw [show F = g ∘ T from rfl, fderiv_comp v hg.differentiableAt hT, hg.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, abs_neg,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs
      (fun j : Fin m => gaussianThresholdFirst u (T v) j *
        (fderiv ℝ T v (transitionSaturatedInputBasis p)) j) Finset.univ)
  have hInner (j) : (∑ p : Fin d ⊕ Fin d, |(fderiv ℝ T v (transitionSaturatedInputBasis p)) j|)
      ≤ 2 * K := by
    let L (p : Fin d ⊕ Fin d) := |(fderiv ℝ T v (transitionSaturatedInputBasis p)) j|
    have hEq : (∑ p : Fin 1 → Fin d ⊕ Fin d, L (p 0)) = ∑ p, L p :=
      Fintype.sum_equiv (Equiv.funUnique _ _) _ _ (fun _ => rfl)
    have hJ := transitionSaturatedThreshold_coordinateJet_sum_le (k := 1) hr hr' x b σ i s v j
    simp only [iteratedFDeriv_one_apply, Function.comp_apply] at hJ
    change (∑ p, L p) ≤ _
    rw [← hEq]
    exact hJ.trans (mul_le_mul_of_nonneg_left (hD x b σ i s hx hb' hσ' hs v) (by norm_num))
  have hOuter' := (hOuter U i s (T v) x honto hU hs hi hGap hx₀ hband).1
  have hF : 0 ≤ F v := measureReal_nonneg
  refine (Finset.sum_le_sum (fun p _ => hPoint p)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, |gaussianThresholdFirst u (T v) j| * (2 * K) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hInner j) (abs_nonneg _)
    _ ≤ (A * F v * (1 + x)) * (2 * K) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hOuter' (by positivity)
    _ ≤ _ := by
      calc
        _ = 2 * K * (A * F v * (1 + x)) := by ring
        _ ≤ (2 * K + 1) * (A * F v * (1 + x)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

/-- The entrywise gradient estimate with a common radius for the base
threshold and standard-deviation perturbations. -/
theorem transitionSaturatedExit_relative_coordinateGradient {c r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hrc : r ≤ c / 192) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → (∀ j, |b j - x| ≤ r * x) → (∀ j, |σ j - 1| ≤ r) →
      let F := transitionSaturatedExit U i s r x b σ
      ∀ v, (∑ p : Fin d ⊕ Fin d, |fderiv ℝ F v (transitionSaturatedInputBasis p)|) ≤ C * (1 + x) * F v := by
  have hr' : r < 1 / 2 := by linarith only [hrc, hc₁]
  obtain ⟨C, hC, hRel⟩ := transitionSaturatedExit_relative_coordinateGradient_of_band hc hc₁ hr hr'
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b σ x honto hU hs hi hGap hx hb hσ
  have hx₀ := zero_lt_one.trans_le hx
  have hB (j : Fin m) : |b j| ≤ 2 * x := by
    have h := abs_le.mp (hb j)
    have hrx := mul_le_mul_of_nonneg_right hr'.le hx₀.le
    exact abs_le.mpr ⟨by linarith only [h.1, hrx, hx₀], by linarith only [h.2, hrx, hx₀]⟩
  have hS (j : Fin m) : (1 / 2 : ℝ) ≤ σ j := by linarith only [(abs_le.mp (hσ j)).1, hr']
  exact hRel U i s b σ x honto hU hs hi hGap hx hB hS
    (transitionSaturatedThreshold_mem_band hr hx₀ hc₁ hrc b σ i s hb hσ hs)

end

end ModerateDeviations
