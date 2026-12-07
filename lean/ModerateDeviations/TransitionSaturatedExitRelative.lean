import ModerateDeviations.TransitionSaturatedExitOuterNorm

/-! The globally saturated conditional test satisfies the relative
derivative hypotheses for multiplicative replacement. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The exact saturated Gaussian exit is positive and C³, and all three
Fréchet derivative norms have the printed relative bounds uniformly. -/
theorem transitionSaturatedExit_relative_iteratedFDeriv_of_band {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ C ≥ 1, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Fin m → Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j| ≤ 2 * x) → (∀ j, 1 / 2 ≤ σ j) →
      (∀ v j, |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x) →
      let F := transitionSaturatedExit U i s r x b σ
      ContDiff ℝ 3 F ∧ (∀ v, 0 < F v) ∧
        (∀ v, ‖fderiv ℝ F v‖ ≤ C * (1 + x) * F v) ∧
        ∀ v k, 1 ≤ k → k ≤ 3 →
          ‖iteratedFDeriv ℝ k F v‖ ≤ C * (1 + x) ^ k * F v := by
  obtain ⟨D, hD, hChain⟩ := transitionSaturatedExit_iteratedFDeriv_of_outer_band hr hr' hc₁
  obtain ⟨A, hA, hOuter⟩ := transitionGaussianFaceExit_relative_iteratedFDeriv ha hc hc₁
  let C := 6 * A * D ^ 3
  have hC : 1 ≤ C := by
    change 1 ≤ 6 * A * D ^ 3
    simpa only [one_mul] using one_le_mul_of_one_le_of_one_le
      (show (1 : ℝ) ≤ 6 * A by linarith) (one_le_pow₀ hD : 1 ≤ D ^ 3)
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b σ x j₀ honto hU hs hi hGap hx hScale hb hσ hBand F
  have hP := transitionGaussianFaceExit_contDiffOn_positive U i s honto hU hs hi
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨hSmooth, hJets⟩ := hChain U i s b σ x A hx hA hs hb hσ hBand hP
    (fun t ht k hk₀ hk₃ => hOuter U i s t x honto hU hs hi hGap hx₀ hScale ht k hk₀ hk₃)
  let u := fun j => s j • U (i j)
  let T := transitionSaturatedThreshold r x b σ i s
  obtain ⟨hu, _⟩ := localFace_signed_unit_gap U i s hU hs hi hGap
  have hPos (v) : 0 < F v := (normalSurvival_pos _).trans_le
    (transitionSaturatedExit_survival_le u (T v) j₀ (hu j₀))
  refine ⟨hSmooth, hPos, ?_, hJets⟩
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (by positivity)) (hPos v).le)
  intro w
  have h := (iteratedFDeriv ℝ 1 F v).le_opNorm (fun _ => w)
  simp only [iteratedFDeriv_one_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hJets v 1 le_rfl (by decide))
    (norm_nonneg _))

/-- Relative Fréchet bounds for the saturated test under the original
common radius convention. -/
theorem transitionSaturatedExit_relative_iteratedFDeriv {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hrc : r ≤ c / 192) :
    ∃ C ≥ 1, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Fin m → Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j - x| ≤ r * x) → (∀ j, |σ j - 1| ≤ r) →
      let F := transitionSaturatedExit U i s r x b σ
      ContDiff ℝ 3 F ∧ (∀ v, 0 < F v) ∧
        (∀ v, ‖fderiv ℝ F v‖ ≤ C * (1 + x) * F v) ∧
        ∀ v k, 1 ≤ k → k ≤ 3 →
          ‖iteratedFDeriv ℝ k F v‖ ≤ C * (1 + x) ^ k * F v := by
  have hr' : r < 1 / 2 := by linarith only [hrc, hc₁]
  obtain ⟨C, hC, hRel⟩ := transitionSaturatedExit_relative_iteratedFDeriv_of_band ha hc hc₁ hr hr'
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b σ x j₀ honto hU hs hi hGap hx hScale hb hσ
  have hx₀ := zero_lt_one.trans_le hx
  have hB (j : Fin m) : |b j| ≤ 2 * x := by
    have h := abs_le.mp (hb j)
    have hrx := mul_le_mul_of_nonneg_right hr'.le hx₀.le
    exact abs_le.mpr ⟨by linarith only [h.1, hrx, hx₀], by linarith only [h.2, hrx, hx₀]⟩
  have hS (j : Fin m) : (1 / 2 : ℝ) ≤ σ j := by linarith only [(abs_le.mp (hσ j)).1, hr']
  exact hRel U i s b σ x j₀ honto hU hs hi hGap hx hScale hB hS
    (transitionSaturatedThreshold_mem_band hr hx₀ hc₁ hrc b σ i s hb hσ hs)

end

end ModerateDeviations
