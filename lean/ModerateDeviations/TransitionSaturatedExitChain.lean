import ModerateDeviations.TransitionSaturatedExitFirst
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Relative Fréchet chain rule for the actual saturated Gaussian exit. -/

namespace ModerateDeviations

open MeasureTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- Relative derivative bounds in the Gaussian threshold variables pass
through the exact saturation without a dimension-dependent constant. -/
theorem transitionSaturatedExit_iteratedFDeriv_of_outer_band {r c : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) (hc₁ : c ≤ 1) :
    ∃ D ≥ 1, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x A : ℝ),
      1 ≤ x → 1 ≤ A → (∀ j, |s j| = 1) →
      (∀ j, |b j| ≤ 2 * x) → (∀ j, 1 / 2 ≤ σ j) →
      (∀ v j, |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x) →
      let u := fun j => s j • U (i j)
      let P : Set (Vector m) := {t | ∀ j, 0 < t j}
      ContDiffOn ℝ 3 (gaussianFaceExit u) P →
      (∀ t, (∀ j, |t j - x| ≤ (c / 12) * x) →
        ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
          ‖iteratedFDerivWithin ℝ k (gaussianFaceExit u) P t‖ ≤ A * gaussianFaceExit u t * (1 + x) ^ k) →
      let F := transitionSaturatedExit U i s r x b σ
      ContDiff ℝ 3 F ∧ ∀ v k, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k F v‖ ≤ (6 * A * D ^ 3) * (1 + x) ^ k * F v := by
  obtain ⟨D₁, hD₁, hJets₁⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 0
  obtain ⟨D₂, hD₂, hJets₂⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 1
  obtain ⟨D₃, hD₃, hJets₃⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 2
  let D := 1 + D₁ + D₂ + D₃
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  refine ⟨D, hD, ?_⟩
  intro d m n U i s b σ x A hx hA hs hSb hSσ hBand u P hSmooth hOuter F
  let T := transitionSaturatedThreshold r x b σ i s
  let g := gaussianFaceExit u
  let z := 1 + x
  have hz : 1 ≤ z := by dsimp only [z]; linarith
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hP : IsOpen P := by
    simp only [P, setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))
  have hMaps : MapsTo T univ P := by
    intro v _
    intro j
    have h := (abs_le.mp (hBand v j)).1
    have hCx := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    linarith only [h, hCx, hx₀]
  have hT : ContDiff ℝ 3 T := transitionSaturatedThreshold_contDiff hr.le hr' x b σ i s
  have hF : F = g ∘ T := rfl
  refine ⟨hF ▸ contDiffOn_univ.mp (hSmooth.comp hT.contDiffOn hMaps), ?_⟩
  intro v k hk₀ hk₃
  rw [hF]
  have hp : 0 ≤ g (T v) := measureReal_nonneg
  have hOuterK (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j g P (T v)‖ ≤ A * g (T v) * z ^ k := by
    by_cases hj₀ : j = 0
    · subst j
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_nonneg hp]
      calc
        _ ≤ A * g (T v) := le_mul_of_one_le_left hp hA
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA) hp) (one_le_pow₀ hz)
    · exact (hOuter (T v) (hBand v) j (Nat.pos_of_ne_zero hj₀) (hj.trans hk₃)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hj) (mul_nonneg (zero_le_one.trans hA) hp))
  have hInnerK (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j T univ v‖ ≤ D ^ j := by
    rw [iteratedFDerivWithin_univ]
    have hDj : D ≤ D ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ hD hj₀
    have hj₃ := hj.trans hk₃
    interval_cases j
    · exact (hJets₁ x b σ i s hx hSb hSσ hs v).trans ((by dsimp only [D]; linarith) : D₁ ≤ D) |>.trans hDj
    · exact (hJets₂ x b σ i s hx hSb hSσ hs v).trans ((by dsimp only [D]; linarith) : D₂ ≤ D) |>.trans hDj
    · exact (hJets₃ x b σ i s hx hSb hSσ hs v).trans ((by dsimp only [D]; linarith) : D₃ ≤ D) |>.trans hDj
  have h := norm_iteratedFDerivWithin_comp_le hSmooth hT.contDiffOn
    (by exact_mod_cast hk₃) hP.uniqueDiffOn uniqueDiffOn_univ hMaps (mem_univ v) hOuterK hInnerK
  rw [iteratedFDerivWithin_univ] at h
  have hFact : (k.factorial : ℝ) ≤ 6 := by
    interval_cases k <;> norm_num
  have hPow : D ^ k ≤ D ^ 3 := pow_le_pow_right₀ hD hk₃
  calc
    _ ≤ (k.factorial : ℝ) * (A * g (T v) * z ^ k) * D ^ k := h
    _ ≤ 6 * (A * g (T v) * z ^ k) * D ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hFact (by positivity)) hPow (by positivity) (by positivity)
    _ = _ := by simp only [z, Function.comp_apply]; ring

/-- The common radius implies the threshold band required by the relative
Fréchet chain rule. -/
theorem transitionSaturatedExit_iteratedFDeriv_of_outer {r c : ℝ}
    (hr : 0 < r) (hc₁ : c ≤ 1) (hrc : r ≤ c / 192) :
    ∃ D ≥ 1, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x A : ℝ),
      1 ≤ x → 1 ≤ A → (∀ j, |s j| = 1) →
      (∀ j, |b j - x| ≤ r * x) → (∀ j, |σ j - 1| ≤ r) →
      let u := fun j => s j • U (i j)
      let P : Set (Vector m) := {t | ∀ j, 0 < t j}
      ContDiffOn ℝ 3 (gaussianFaceExit u) P →
      (∀ t, (∀ j, |t j - x| ≤ (c / 12) * x) →
        ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
          ‖iteratedFDerivWithin ℝ k (gaussianFaceExit u) P t‖ ≤ A * gaussianFaceExit u t * (1 + x) ^ k) →
      let F := transitionSaturatedExit U i s r x b σ
      ContDiff ℝ 3 F ∧ ∀ v k, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k F v‖ ≤ (6 * A * D ^ 3) * (1 + x) ^ k * F v := by
  have hr' : r < 1 / 2 := by linarith only [hrc, hc₁]
  obtain ⟨D, hD, hChain⟩ := transitionSaturatedExit_iteratedFDeriv_of_outer_band hr hr' hc₁
  refine ⟨D, hD, ?_⟩
  intro d m n U i s b σ x A hx hA hs hb hσ
  have hx₀ := zero_lt_one.trans_le hx
  have hSb (j : Fin m) : |b j| ≤ 2 * x := by
    have h := (abs_le.mp (hb j))
    have hrx := mul_le_mul_of_nonneg_right hr'.le hx₀.le
    exact abs_le.mpr ⟨by linarith only [h.1, hrx, hx₀], by linarith only [h.2, hrx, hx₀]⟩
  have hSσ (j : Fin m) : (1 / 2 : ℝ) ≤ σ j := by linarith only [(abs_le.mp (hσ j)).1, hr']
  exact hChain U i s b σ x A hx hA hs hSb hSσ
    (transitionSaturatedThreshold_mem_band hr hx₀ hc₁ hrc b σ i s hb hσ hs)

end

end ModerateDeviations
