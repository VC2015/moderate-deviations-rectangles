import ModerateDeviations.TransitionClippedSaturatedAverage
import ModerateDeviations.TransitionClippedRegularizedFactor
import ModerateDeviations.TransitionSaturatedExitD3

/-! The derivative budgets for the exact regularized saturated test. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion.SplitV4
open scoped Matrix

noncomputable section

/-- An onto baseline factor with the D.3 gap, deviation, and threshold
bounds supplies all derivative inputs of the actual flattened test. -/
theorem transitionClippedSaturatedDerivatives_of_baseline {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hrc : r ≤ c/2048) :
    ∃ C ≥ 1, ∀ {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (σ : Vector (d+1)),
    Function.Surjective A.mulVec →
    (∀ j, (A * A.transpose) j j = (σ j)^2) →
    (∀ j, |σ j-1| ≤ c/2048) →
    transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) (c/4) →
    ∀ (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ), I.Nonempty →
    ∀ {x : ℝ}, 1 ≤ x → a*dimensionLog (d+1) ≤ x^2 →
    (∀ f ∈ I, |b f-x| ≤ (c/192)*x) →
    TransitionClippedSaturatedDerivatives (transitionClippedGaussianTest_flat A σ I b r x) (1+x) C C C := by
  obtain ⟨C,hC,hTest⟩ := transitionSaturatedExit_D3_relative ha hc hc₁ hr hrc
  refine ⟨C,hC,?_⟩
  intro d A σ hA hAσ hDev hGap I b hI x hx hxScale hb
  let U := transitionStandardizedFactor A σ
  let i (j : Fin I.card) := (transitionEnumerateFace I j).1
  let s (j : Fin I.card) := transitionFaceSign (transitionEnumerateFace I j)
  let t (j : Fin I.card) := b (transitionEnumerateFace I j)
  let σ' (j : Fin I.card) := σ (i j)
  let j₀ : Fin I.card := ⟨0, Finset.card_pos.mpr hI⟩
  have hσ (j : Fin (d+1)) : 0 < σ j := by
    linarith only [hc₁, (abs_le.mp (hDev j)).1]
  have hU (j : Fin (d+1)) : vectorNormSq (U j) = 1 := by
    have h : (U * U.transpose) j j = 1 := by
      dsimp only [U]
      rw [transitionStandardizedFactor_gram, hAσ, pow_two,
        div_self (mul_ne_zero (hσ j).ne' (hσ j).ne')]
    simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using h
  have hs (j : Fin I.card) : |s j| = 1 := abs_transitionFaceSign (transitionEnumerateFace I j)
  have hi : Function.Injective (fun j => (i j,s j)) :=
    transitionFace_index_sign_injective.comp (transitionEnumerateFace_injective I)
  have hUGap (j k : Fin (d+1)) (hjk : j ≠ k) : |faceDot (U j) (U k)| ≤ 1-c/4 := by
    simpa only [faceDot, Matrix.mul_apply, Matrix.transpose_apply] using hGap j k hjk
  have hOnto := transition_standardized_factor_surjective A σ hσ hA
  obtain ⟨hSmooth,hPos,hFirst,hSecond,hThird⟩ := hTest U i s t σ' x j₀ hOnto hU hs hi hUGap hx hxScale
    (fun j => hb _ (transitionEnumerateFace_mem I j)) (fun j => hDev (i j))
  exact ⟨hSmooth,hPos,hFirst,hSecond,hThird⟩

end

end ModerateDeviations
