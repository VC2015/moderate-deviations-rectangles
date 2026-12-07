import ModerateDeviations.TransitionSaturatedExitEntrywiseFirst
import ModerateDeviations.TransitionSaturatedExitEntrywiseThird

/-! All three entrywise bounds for the flattened Appendix D.3 test. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

open private transitionSaturatedSplit_single from ModerateDeviations.TransitionSaturatedExitFlatten in
/-- Flattening the joint vector reindexes the coordinate derivative sum
at every order. -/
theorem transitionSaturatedSplit_coordinateJet_sum {d k : ℕ}
    {F : Vector d × Vector d → ℝ} (hF : ContDiff ℝ k F) (v : Vector (d+d)) :
    (∑ p : Fin k → Fin (d+d),
      |iteratedFDeriv ℝ k (F ∘ transitionSaturatedSplit d) v (fun i => Pi.single (p i) 1)|) =
    ∑ p : Fin k → Fin d ⊕ Fin d,
      |iteratedFDeriv ℝ k F (transitionSaturatedSplit d v) (transitionSaturatedInputBasis ∘ p)| := by
  classical
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin k => finSumFinEquiv.symm))
  intro p
  rw [(transitionSaturatedSplit d).iteratedFDeriv_comp_right hF v le_rfl]
  change |iteratedFDeriv ℝ k F (transitionSaturatedSplit d v)
    (fun i => transitionSaturatedSplit d (Pi.single (p i) 1))| =
      |iteratedFDeriv ℝ k F (transitionSaturatedSplit d v)
        (fun i => transitionSaturatedInputBasis (finSumFinEquiv.symm (p i)))|
  simp only [transitionSaturatedSplit_single]

/-- Every printed coordinate derivative sum for the exact Appendix D.3
saturated Gaussian exit is bounded relative to that exit. -/
theorem transitionSaturatedExit_D3_relative_coordinateJets {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hrc : r ≤ c / 2048) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Function.Surjective (fun g : Vector (n + 1) => fun j => faceDot (U j) g) →
      (∀ j, vectorNormSq (U j) = 1) → (∀ j, |s j| = 1) →
      Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c / 4) →
      1 ≤ x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j - x| ≤ (c / 192) * x) → (∀ j, |σ j - 1| ≤ c / 2048) →
      let F := transitionSaturatedExit U i s r x b σ ∘ transitionSaturatedSplit d
      ∀ v (k : ℕ), 1 ≤ k → k ≤ 3 →
        (∑ p : Fin k → Fin (d+d), |iteratedFDeriv ℝ k F v (fun i => Pi.single (p i) 1)|) ≤
          C * (1 + x) ^ k * F v := by
  classical
  have hc' : 0 < c / 4 := by positivity
  have hc'₁ : c / 4 ≤ 1 := by linarith only [hc₁]
  have hr' : r < 1 / 2 := by linarith only [hrc, hc₁]
  obtain ⟨C₁, hC₁, hGrad⟩ :=
    transitionSaturatedExit_relative_coordinateGradient_of_band hc' hc'₁ hr hr'
  obtain ⟨C₂, hC₂, hHess⟩ :=
    transitionSaturatedExit_relative_coordinateHessian_of_band hc' hc'₁ hr hr'
  obtain ⟨C₃, hC₃, hThird⟩ :=
    transitionSaturatedExit_relative_coordinateThird_of_band ha hc' hc'₁ hr hr'
  let C := C₁ + C₂ + C₃
  refine ⟨C, by positivity, ?_⟩
  intro d m n U i s b σ x honto hU hs hi hGap hx hScale hb hσ F v k hk hk'
  let G := transitionSaturatedExit U i s r x b σ
  let T := transitionSaturatedThreshold r x b σ i s
  let L := transitionSaturatedSplit d
  let P : Set (Vector m) := {b | ∀ j, 0 < b j}
  have hx₀ := zero_lt_one.trans_le hx
  have hB (j : Fin m) : |b j| ≤ 2 * x := by
    have h := abs_le.mp (hb j)
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    exact abs_le.mpr ⟨by linarith only [h.1, hcx, hx₀], by linarith only [h.2, hcx, hx₀]⟩
  have hS (j : Fin m) : 1 / 2 ≤ σ j := by linarith only [(abs_le.mp (hσ j)).1, hc₁]
  have hband := transitionSaturatedThreshold_mem_D3_band hc hc₁ hr hrc hx₀ b σ i s hb hσ hs
  have hMap : Set.MapsTo T Set.univ P := by
    intro w _ j
    have h := (abs_le.mp (hband w j)).1
    have hcx := mul_le_mul_of_nonneg_right hc'₁ hx₀.le
    change 0 < transitionSaturatedThreshold r x b σ i s w j
    linarith only [h, hcx, hx₀]
  have hSmooth : ContDiff ℝ 3 G := contDiffOn_univ.mp
    ((transitionGaussianFaceExit_contDiffOn_positive U i s honto hU hs hi).comp
      (transitionSaturatedThreshold_contDiff hr.le hr' x b σ i s).contDiffOn hMap)
  have hG : ContDiff ℝ k G := hSmooth.of_le (by exact_mod_cast hk')
  rw [show F = G ∘ L from rfl, transitionSaturatedSplit_coordinateJet_sum hG]
  have hF : 0 ≤ F v := MeasureTheory.measureReal_nonneg
  have hC (B : ℝ) (hB' : B ≤ C) : B * (1 + x) ^ k * F v ≤ C * (1 + x) ^ k * F v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (by positivity)) hF
  interval_cases k
  · have hEq : (∑ p : Fin 1 → Fin d ⊕ Fin d,
        |iteratedFDeriv ℝ 1 G (L v) (transitionSaturatedInputBasis ∘ p)|) =
      ∑ p : Fin d ⊕ Fin d, |fderiv ℝ G (L v) (transitionSaturatedInputBasis p)| := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d ⊕ Fin d))
      intro p
      rw [iteratedFDeriv_one_apply]
      rfl
    rw [hEq]
    refine (hGrad U i s b σ x honto hU hs hi hGap hx hB hS hband (L v)).trans ?_
    simpa only [pow_one] using hC C₁ (by dsimp only [C]; linarith only [hC₂, hC₃])
  · exact (hHess U i s b σ x honto hU hs hi hGap hx hB hS hband (L v)).trans
      (hC C₂ (by dsimp only [C]; linarith only [hC₁, hC₃]))
  · exact (hThird U i s b σ x honto hU hs hi hGap hx hScale hB hS hband (L v)).trans
      (hC C₃ (by dsimp only [C]; linarith only [hC₁, hC₂]))

end

end ModerateDeviations
