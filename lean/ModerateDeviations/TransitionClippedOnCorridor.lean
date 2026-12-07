import ModerateDeviations.TransitionClippedCorridorGeometry
import ModerateDeviations.TransitionClippedCorridorTest
import ModerateDeviations.TransitionInnerClippingFactors
import ModerateDeviations.TransitionInnerClippingRelative

/-! Applying the fixed-mask comparison on the deterministic corridor. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4

noncomputable section

/-- The inner corridor estimates imply the conditional sample comparison
with the actual saturated Gaussian test. The baseline factor may be a
positive definite perturbation of the conditional covariance mean. -/
theorem transition_clipped_conditional_on_corridor {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {n d : ℕ}, 2 ≤ n →
      ∀ (P : Fin n → Measure (Vector (d + 1))) [∀ i, IsProbabilityMeasure (P i)],
      ∀ {h v H m t x θ r : ℝ}, 0 ≤ h → 0 < H → 0 ≤ m → Real.log ((d + 1 : ℕ) : ℝ) ≤ H →
      0 ≤ t → t ≤ c / 2048 → 1 ≤ x → a * dimensionLog (d + 1) ≤ x ^ 2 → 0 ≤ θ → θ ≤ 1 →
      0 < r → r ≤ c / 2048 →
      (∀ i, ∀ᵐ y ∂P i, ‖y‖ ≤ v) → (∀ j, (∑ i, ∫ y, y j ^ 2 ∂P i) = 1) →
      ∀ (mask : Fin n → Bool), transitionInnerMaskWeight P h mask ≠ 0 →
      ∀ (bad : Fin n → Vector (d + 1)) (I : Finset (TransitionFace (d + 1))) (b : TransitionFace (d + 1) → ℝ),
      I.Nonempty → (∀ f ∈ I, |b f - x| ≤ (c / 192) * x) →
      let V := transitionInnerConditionalSquareSum P h mask bad
      let D := transitionInnerMaskShift P h mask bad
      let u := (m + 1) * H
      (∀ j, |V j - 1| ≤ r) → (∀ j, |D j| ≤ r * x) →
      2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u ≤ t →
      ∀ (R A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), (∀ j, R j j = 1) → transitionTwoSidedGap R c →
      (∀ j k, |(A * A.transpose) j k - R j k| ≤ c / 2048) →
      (∀ j k, |transitionInnerMaskCovariance P h mask j k - R j k| ≤ c / 2048) →
      (1 + x) ^ 2 * (matrixMaxEntryNorm (transitionInnerMaskCovariance P h mask - A * A.transpose) + 4 * t) ≤ θ →
      (let L := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
       let S := 1 / a + L
       oneSidedAdditiveConstant (c / 4) * (4 * S * Real.sqrt S) * (4 * h) * (1 + x) ^ 3 ≤ min θ (1 / 8)) →
      let σ (j : Fin (d + 1)) := Real.sqrt ((A * A.transpose) j j)
      let f := transitionClippedGaussianTest A σ I b r x (D, fun j => (1 + x) * (V j - 1))
      let Y := fun i g => selectConditionalArrays mask (bad, g) i
      |exitProbability (conditionalGoodProductLaw P h) (selfNormalizedSum Y) (transitionRectangle I b) - f| ≤
        C * θ * f + 2 * Real.exp (-(m * H)) := by
  obtain ⟨C, hC, hLocal⟩ := transitionInner_fixedMask_relative ha
    (show 0 < c / 4 by positivity) (show c / 4 ≤ 1 by linarith)
  refine ⟨C, hC, ?_⟩
  intro n d hn P iP h v H m t x θ r hh hH hm hd ht ht₁ hx hdX hθ hθ₁ hr hr₁ hBound hSecond
    mask hw bad I b hI hb V D u hV hD hRadius R A hR hGap hCloseA hCloseB hCost hOrd σ f Y
  obtain ⟨B, hB⟩ := transitionInnerMaskCovariance_factor_exists P hh mask
  have hx₀ := zero_le_one.trans hx
  have hDiagA (j : Fin (d + 1)) : 1 / 4 ≤ (A * A.transpose) j j ∧ (A * A.transpose) j j ≤ 4 := by
    have h := hCloseA j j
    rw [hR] at h
    exact ⟨by linarith only [(abs_le.mp h).1, hc₁], by linarith only [(abs_le.mp h).2, hc₁]⟩
  have hDiagB (j : Fin (d + 1)) : 1 / 4 ≤ (B * B.transpose) j j ∧ (B * B.transpose) j j ≤ 4 := by
    have h := hCloseB j j
    rw [hR] at h
    rw [hB]
    exact ⟨by linarith only [(abs_le.mp h).1, hc₁], by linarith only [(abs_le.mp h).2, hc₁]⟩
  have hσ (j : Fin (d + 1)) : 0 < σ j := Real.sqrt_pos.mpr (by linarith only [(hDiagA j).1])
  have hGapA := transition_clipped_standardized_factor_gap R A hc hc₁
    (by linarith : c / 2048 ≤ c / 4) hR hGap hCloseA
  have hGapB := transition_clipped_standardized_factor_gap R B hc hc₁
    (by linarith : c / 2048 ≤ c / 4) hR hGap (fun j k => hB.symm ▸ hCloseB j k)
  have hBRange (f : TransitionFace (d + 1)) (hf : f ∈ I) : 0 ≤ b f ∧ b f ≤ 2 * x := by
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx₀
    exact ⟨by linarith only [(abs_le.mp (hb f hf)).1, hcx, hx],
      by linarith only [(abs_le.mp (hb f hf)).2, hcx, hx]⟩
  have hVA (j : Fin (d + 1)) : 1 / 2 ≤ V j := by linarith only [(abs_le.mp (hV j)).1, hr₁, hc₁]
  have ht' : t ≤ 1 / 4 := by linarith
  let mid (f : TransitionFace (d + 1)) := b f * Real.sqrt (V f.1) - transitionSignedValue f D
  let edge (s : ℝ) (f : TransitionFace (d + 1)) := mid f + s * (4 * x * t)
  have hBand (F : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (hDiag : ∀ j, |(F * F.transpose) j j - 1| ≤ c / 2048)
      (s : ℝ) (hs : |s| ≤ 1) (f : TransitionFace (d + 1)) (hf : f ∈ I) :
      |edge s f / Real.sqrt ((F * F.transpose) f.1 f.1) - x| ≤ (c / 4 / 12) * x := by
    have hE (f : TransitionFace (d + 1)) (_ : f ∈ I) : |s * (4 * x * t)| ≤ 4 * x * t := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * x * t)]
      exact mul_le_of_le_one_left (by positivity) hs
    have h := (transition_clipped_standardized_face_band hc hc₁ hx₀ hr₁ ht₁ le_rfl I b
      (fun _ => s * (4 * x * t)) V D (fun j => (F * F.transpose) j j) hb hV hD hE hDiag f hf).1
    convert h using 1 <;> dsimp only [edge, mid] <;> ring
  have hDA (j : Fin (d + 1)) : |(A * A.transpose) j j - 1| ≤ c / 2048 := by
    simpa only [hR j] using hCloseA j j
  have hDB (j : Fin (d + 1)) : |(B * B.transpose) j j - 1| ≤ c / 2048 := by
    simpa only [hB, hR j] using hCloseB j j
  have hMid (f : TransitionFace (d + 1)) (hf : f ∈ I) : |mid f / σ f.1 - x| ≤ (c / 4 / 12) * x := by
    simpa only [edge, zero_mul, add_zero] using hBand A hDA 0 (by norm_num) f hf
  have hRel := hLocal hn (Nat.succ_pos d) P hh hH hm hd ht ht' hx hdX hθ hθ₁ hBound hSecond
    mask hw bad I b hI hBRange hVA hRadius A B hB hDiagA hDiagB hGapA hGapB hMid
    (fun s hs => hBand A hDA s hs.le) (fun s hs => hBand B hDB s hs.le)
    (by simpa only [hB] using hCost) hOrd
  have hFEq : f = gaussianExitProbability (gaussianLaw A) (transitionRectangle I mid) :=
    transitionClippedGaussianTest_eq_exit_of_corridor A σ hσ I b hr (zero_lt_one.trans_le hx) D V hD hV
  rw [hFEq]
  exact hRel

end

end ModerateDeviations
