import ModerateDeviations.TransitionSaturatedExitFlatten

/-! Derivative estimates under the separate Appendix D.3 budgets. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The original face band, the saturation radius, and the conditional
standard-deviation error fit in the local band for the effective gap. -/
theorem transitionSaturatedThreshold_mem_D3_band {d m : ℕ}
    {c r x : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hr : 0 < r) (hrc : r ≤ c / 2048) (hx : 0 < x)
    (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m)
    (hb : ∀ j, |b j - x| ≤ (c / 192) * x)
    (hσ : ∀ j, |σ j - 1| ≤ c / 2048) (hs : ∀ j, |s j| = 1)
    (v : Vector d × Vector d) (j : Fin m) :
    |transitionSaturatedThreshold r x b σ i s v j - x| ≤ ((c / 4) / 12) * x :=
  transitionSaturatedThreshold_mem_band_of_budget hr hx (by linarith only [hc₁])
    (show 0 ≤ c / 192 by positivity) (show 0 ≤ c / 2048 by positivity)
    (by linarith only [hc, hrc]) b σ i s hb hσ hs v j

/-- The exact saturated joint Gaussian test has the relative derivative
bounds used in Appendix D.3, with coordinates in its two-block vector. -/
theorem transitionSaturatedExit_D3_relative {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hrc : r ≤ c / 2048) :
    ∃ C ≥ 1, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ), Fin m →
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c / 4) →
      1 ≤ x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j - x| ≤ (c / 192) * x) → (∀ j, |σ j - 1| ≤ c / 2048) →
      let F := transitionSaturatedExit U i s r x b σ ∘ transitionSaturatedSplit d
      ContDiff ℝ 3 F ∧ (∀ v, 0 < F v) ∧
        (∀ v, ‖fderiv ℝ F v‖ ≤ C * (1 + x) * F v) ∧
        (∀ v, (∑ j : Fin (d+d), ∑ k : Fin (d+d),
          |iteratedFDeriv ℝ 2 F v (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)|) ≤
            C * (1 + x) ^ 2 * F v) ∧
        ∀ v, ‖iteratedFDeriv ℝ 3 F v‖ ≤ C * (1 + x) ^ 3 * F v := by
  have hc' : 0 < c / 4 := by positivity
  have hc'₁ : c / 4 ≤ 1 := by linarith only [hc₁]
  have hr' : r < 1 / 2 := by linarith only [hrc, hc₁]
  obtain ⟨C₁, hC₁, hNorm⟩ :=
    transitionSaturatedExit_relative_iteratedFDeriv_of_band ha hc' hc'₁ hr hr'
  obtain ⟨C₂, hC₂, hEntry⟩ :=
    transitionSaturatedExit_relative_coordinateHessian_of_band hc' hc'₁ hr hr'
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans (le_max_left _ _), ?_⟩
  intro d m n U i s b σ x j₀ honto hU hs hi hGap hx hScale hb hσ F
  let G := transitionSaturatedExit U i s r x b σ
  let L := transitionSaturatedSplit d
  have hx₀ := zero_lt_one.trans_le hx
  have hB (j : Fin m) : |b j| ≤ 2 * x := by
    have h := abs_le.mp (hb j)
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    exact abs_le.mpr ⟨by linarith only [h.1, hcx, hx₀], by linarith only [h.2, hcx, hx₀]⟩
  have hS (j : Fin m) : 1 / 2 ≤ σ j := by linarith only [(abs_le.mp (hσ j)).1, hc₁]
  have hband := transitionSaturatedThreshold_mem_D3_band hc hc₁ hr hrc hx₀ b σ i s hb hσ hs
  obtain ⟨hG, hPos, hFirst, hJets⟩ :=
    hNorm U i s b σ x j₀ honto hU hs hi hGap hx hScale hB hS hband
  have hH := hEntry U i s b σ x honto hU hs hi hGap hx hB hS hband
  refine ⟨hG.comp L.contDiff, fun v => hPos (L v), ?_, ?_, ?_⟩
  · intro v
    refine (transitionSaturatedSplit_fderiv_norm_le (hG.differentiable (by decide)) v).trans
      ((hFirst (L v)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (hPos (L v)).le
  · intro v
    have hG₂ : ContDiff ℝ 2 G := hG.of_le (by decide)
    rw [show F = G ∘ L from rfl, transitionSaturatedSplit_coordinateHessian_sum hG₂]
    refine (hH (L v)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (hPos (L v)).le
  · intro v
    refine (transitionSaturatedSplit_iteratedFDeriv_norm_le hG v).trans
      ((hJets (L v) 3 (by decide) le_rfl).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (hPos (L v)).le

end

end ModerateDeviations
