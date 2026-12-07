import ModerateDeviations.TransitionClippedGaussianEndpoint

/-! Matching the saturated test with the Gaussian probability on the corridor. -/

namespace ModerateDeviations

open RectangleCLT

noncomputable section

/-- On the actual mean and square-mean corridor the saturated test is
exactly the Gaussian exit with the shifted middle thresholds. -/
theorem transitionClippedGaussianTest_eq_exit_of_corridor {d : ℕ}
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (σ : Vector (d + 1)) (hσ : ∀ j, 0 < σ j)
    (I : Finset (TransitionFace (d + 1))) (b : TransitionFace (d + 1) → ℝ)
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (D V : Vector (d + 1))
    (hD : ∀ j, |D j| ≤ r * x) (hV : ∀ j, |V j - 1| ≤ r) :
    transitionClippedGaussianTest A σ I b r x (D, fun j => (1 + x) * (V j - 1)) =
      gaussianExitProbability (gaussianLaw A)
        (transitionRectangle I (fun f => b f * Real.sqrt (V f.1) - transitionSignedValue f D)) := by
  let z := 1 + x
  let A' := transitionStandardizedFactor A σ
  let b' (f : TransitionFace (d + 1)) := b f * Real.sqrt (V f.1) - transitionSignedValue f D
  have hz : 0 < z := by dsimp [z]; positivity
  have hScaled (j : Fin (d + 1)) : |z * (V j - 1)| ≤ r * z := by
    rw [abs_mul, abs_of_pos hz, mul_comm r z]
    exact mul_le_mul_of_nonneg_left (hV j) hz.le
  change transitionClippedGaussianTest A σ I b r x (D, fun j => z * (V j - 1)) =
    gaussianExitProbability (gaussianLaw A) (transitionRectangle I b')
  rw [← transitionStandardizedFactor_gaussianExit A σ hσ, transitionRectangle_gaussianExit_eq_faceExit]
  unfold transitionClippedGaussianTest transitionSaturatedExit
  congr 1
  funext j
  rw [transitionSaturatedThreshold_eq_of_corridor hr hx _ _ _ _ _ hD hScaled]
  let f := transitionEnumerateFace I j
  change (b f * Real.sqrt (1 + z * (V f.1 - 1) / z) - transitionFaceSign f * D f.1) / σ f.1 =
    b' f / σ f.1
  have hV' : 1 + z * (V f.1 - 1) / z = V f.1 := by
    rw [mul_div_cancel_left₀ _ hz.ne']
    ring
  rw [hV']
  simp only [b', transitionSignedValue_eq_sign_mul]

end

end ModerateDeviations
