import ModerateDeviations.TransitionBandCovarianceVariable
import ModerateDeviations.TransitionComparisonComposition

/-! The Gaussian part of the fixed-mask conditional comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4

noncomputable section

/-- The change from the corridor reference covariance and threshold to
either comparison covariance and threshold, measured in log exit units. -/
theorem transition_clipped_conditionalGaussian_log {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ),
      (∀ j, 1 / 4 ≤ (A * A.transpose) j j ∧ (A * A.transpose) j j ≤ 4) →
      (∀ j, 1 / 4 ≤ (B * B.transpose) j j ∧ (B * B.transpose) j j ≤ 4) →
      let σ (j : Fin d) := Real.sqrt ((A * A.transpose) j j)
      let τ (j : Fin d) := Real.sqrt ((B * B.transpose) j j)
      transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) c →
      transitionTwoSidedGap (transitionStandardizedFactor B τ * (transitionStandardizedFactor B τ).transpose) c →
      ∀ {x Δ : ℝ}, 1 ≤ x → 0 ≤ Δ → ∀ (I : Finset (TransitionFace d)) (b b' : TransitionFace d → ℝ),
      I.Nonempty →
      (∀ f ∈ I, |b f / σ f.1 - x| ≤ (c / 12) * x) →
      (∀ f ∈ I, |b' f / σ f.1 - x| ≤ (c / 12) * x) →
      (∀ f ∈ I, |b' f / τ f.1 - x| ≤ (c / 12) * x) →
      (∀ f ∈ I, |b' f - b f| ≤ Δ) →
      |Real.log (gaussianExitProbability (gaussianLaw B) (transitionRectangle I b') /
        gaussianExitProbability (gaussianLaw A) (transitionRectangle I b))| ≤
      C * ((1 + x) ^ 2 * matrixMaxEntryNorm (B * B.transpose - A * A.transpose) + x * Δ) := by
  obtain ⟨K, hK, hCov⟩ := transition_gaussian_band_covariance_variable_of_variance_bounds hc hc₁
  let L := 6 * Real.exp (3 / 2)
  let C := max K L
  refine ⟨C, hK.trans_le (le_max_left _ _), ?_⟩
  intro d A B hA hB σ τ hGapA hGapB x Δ hx hΔ I b b' hI hb hb' hbB hChange
  let A' := transitionStandardizedFactor A σ
  let B' := transitionStandardizedFactor B τ
  let a (f : TransitionFace d) := b f / σ f.1
  let a' (f : TransitionFace d) := b' f / σ f.1
  let b₁ (f : TransitionFace d) := b' f / τ f.1
  have hσ (j : Fin d) : (1 / 2 : ℝ) ≤ σ j :=
    Real.le_sqrt_of_sq_le (by nlinarith only [(hA j).1])
  have hτ (j : Fin d) : (1 / 2 : ℝ) ≤ τ j :=
    Real.le_sqrt_of_sq_le (by nlinarith only [(hB j).1])
  have hσ₀ (j : Fin d) : 0 < σ j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hσ j)
  have hτ₀ (j : Fin d) : 0 < τ j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hτ j)
  have hAd (j : Fin d) : (A' * A'.transpose) j j = 1 := by
    rw [transitionStandardizedFactor_gram A σ]
    have hSq : σ j ^ 2 = (A * A.transpose) j j := Real.sq_sqrt (by linarith only [(hA j).1])
    rw [← pow_two, hSq, div_self (by linarith only [(hA j).1] : (A * A.transpose) j j ≠ 0)]
  have hBd (j : Fin d) : (B' * B'.transpose) j j = 1 := by
    rw [transitionStandardizedFactor_gram B τ]
    have hSq : τ j ^ 2 = (B * B.transpose) j j := Real.sq_sqrt (by linarith only [(hB j).1])
    rw [← pow_two, hSq, div_self (by linarith only [(hB j).1] : (B * B.transpose) j j ≠ 0)]
  have hBand : ∀ t : ℝ, |t - x| ≤ (c / 12) * x → 0 ≤ t ∧ t ≤ 2 * x := by
    intro t ht
    have hcX := mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx)
    exact ⟨by linarith only [(abs_le.mp ht).1, hcX, hx], by linarith only [(abs_le.mp ht).2, hcX, hx]⟩
  have hDelta (f : TransitionFace d) (hf : f ∈ I) : |a' f - a f| ≤ 2 * Δ := by
    dsimp only [a, a']
    rw [← sub_div, abs_div, abs_of_pos (hσ₀ f.1)]
    have hΔ₂ : 0 ≤ 2 * Δ := by positivity
    have hSigma := mul_le_mul_of_nonneg_left (hσ f.1) hΔ₂
    exact (div_le_div_of_nonneg_right (hChange f hf) (hσ₀ f.1).le).trans
      ((div_le_iff₀ (hσ₀ f.1)).mpr (by nlinarith only [hSigma]))
  have hMove := transitionRectangle_gaussianExit_log_thresholdChange A' hAd hI hx
    (show 0 ≤ 2 * Δ by positivity) (fun f hf => hBand _ (hb f hf)) (fun f hf => hBand _ (hb' f hf)) hDelta
  have hChangeCov := hCov A B hA hB hGapA hGapB hx I b' hI hb' hbB
  let p := gaussianExitProbability (gaussianLaw A) (transitionRectangle I b)
  let p' := gaussianExitProbability (gaussianLaw A) (transitionRectangle I b')
  let q := gaussianExitProbability (gaussianLaw B) (transitionRectangle I b')
  have hpEq : p = gaussianExitProbability (gaussianLaw A') (transitionRectangle I a) :=
    (transitionStandardizedFactor_gaussianExit A σ hσ₀ I b).symm
  have hp'Eq : p' = gaussianExitProbability (gaussianLaw A') (transitionRectangle I a') :=
    (transitionStandardizedFactor_gaussianExit A σ hσ₀ I b').symm
  have hqEq : q = gaussianExitProbability (gaussianLaw B') (transitionRectangle I b₁) :=
    (transitionStandardizedFactor_gaussianExit B τ hτ₀ I b').symm
  have hp : 0 < p := by
    rw [hpEq]
    exact (Real.exp_pos _).trans_le
      (transitionRectangle_gaussianExit_exp_floor A' hAd hI hx (fun f hf => (hBand _ (hb f hf)).2))
  have hp' : 0 < p' := by
    rw [hp'Eq]
    exact (Real.exp_pos _).trans_le
      (transitionRectangle_gaussianExit_exp_floor A' hAd hI hx (fun f hf => (hBand _ (hb' f hf)).2))
  have hq : 0 < q := by
    rw [hqEq]
    exact (Real.exp_pos _).trans_le
      (transitionRectangle_gaussianExit_exp_floor B' hBd hI hx (fun f hf => (hBand _ (hbB f hf)).2))
  rw [← hpEq, ← hp'Eq] at hMove
  change |Real.log (q / p)| ≤ _
  have hLog : Real.log (q / p) = Real.log (q / p') + Real.log (p' / p) := by
    rw [Real.log_div hq.ne' hp.ne', Real.log_div hq.ne' hp'.ne', Real.log_div hp'.ne' hp.ne']
    ring
  rw [hLog]
  refine (abs_add_le _ _).trans ((add_le_add hChangeCov hMove).trans ?_)
  calc
    _ = K * ((1 + x) ^ 2 * matrixMaxEntryNorm (B * B.transpose - A * A.transpose)) + L * (x * Δ) := by
      dsimp [L]
      ring
    _ ≤ C * ((1 + x) ^ 2 * matrixMaxEntryNorm (B * B.transpose - A * A.transpose)) + C * (x * Δ) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (zero_le_one.trans hx) hΔ))
    _ = _ := by ring

/-- The two ordinary-sum exits and their Gaussian comparisons give a
relative conditional error after the denominator sandwich. -/
theorem transition_clipped_sandwich_relative {p pUpper pLower s sUpper sLower θ A D β : ℝ}
    (hp : 0 < p) (hpUpper : 0 < pUpper) (hpLower : 0 < pLower) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    (hSandwich : sUpper - β ≤ s ∧ s ≤ sLower + β)
    (hGauss : |Real.log (pUpper / p)| ≤ A * θ ∧ |Real.log (pLower / p)| ≤ A * θ)
    (hOrdinary : |sUpper / pUpper - 1| ≤ D * θ ∧ |sLower / pLower - 1| ≤ D * θ) :
    |s - p| ≤ ((A + D) * Real.exp A) * θ * p + β := by
  have hLo := transition_compose_clipped_relative hp hpUpper hθ hθ₁ hA hD hGauss.1 hOrdinary.1
  have hHi := transition_compose_clipped_relative hp hpLower hθ hθ₁ hA hD hGauss.2 hOrdinary.2
  have hr (y : ℝ) : y / p - 1 = (y - p) / p := by field_simp [hp.ne']
  rw [hr, abs_div, abs_of_pos hp] at hLo hHi
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ((div_le_iff₀ hp).mp hLo)).1, hSandwich.1],
    by linarith only [(abs_le.mp ((div_le_iff₀ hp).mp hHi)).2, hSandwich.2]⟩

end

end ModerateDeviations
