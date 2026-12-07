import ModerateDeviations.TransitionInnerClippingSandwich
import ModerateDeviations.TransitionClippedConditionalRelative

/-! Relative error on a fixed observed inner-clipping mask. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4

noncomputable section

private theorem transition_gaussian_shifted_exit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (shift : Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    exitProbability (gaussianLaw A) (fun y => shift + y) (transitionRectangle I b) =
    gaussianExitProbability (gaussianLaw A) (transitionRectangle I (fun f => b f - transitionSignedValue f shift)) := by
  simp only [gaussianExitProbability, exitProbability, preimage_compl_transitionRectangle]
  congr 1
  ext y
  simp only [Set.mem_setOf_eq]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  rw [sub_lt_iff_lt_add]
  simp only [transitionSignedValue_eq_sign_mul, Pi.add_apply, mul_add, add_comm, id_eq]

/-- The conditional sample tail differs by relative order `θ` from the
Gaussian with baseline covariance, plus the denominator tail probability.
The corridor assumptions are the exact diagonal, gap, and threshold
estimates required by the two comparisons. -/
theorem transitionInner_fixedMask_relative {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {n d : ℕ}, 2 ≤ n → 0 < d → ∀
      (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
      {h v H m t x θ : ℝ}, 0 ≤ h → 0 < H → 0 ≤ m → Real.log (d : ℝ) ≤ H →
      0 ≤ t → t ≤ 1 / 4 → 1 ≤ x → a * dimensionLog d ≤ x ^ 2 → 0 ≤ θ → θ ≤ 1 →
      (∀ i, ∀ᵐ y ∂P i, ‖y‖ ≤ v) → (∀ j, (∑ i, ∫ y, y j ^ 2 ∂P i) = 1) →
      ∀ (mask : Fin n → Bool), transitionInnerMaskWeight P h mask ≠ 0 →
      ∀ (bad : Fin n → Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ),
      I.Nonempty → (∀ f ∈ I, 0 ≤ b f ∧ b f ≤ 2 * x) →
      let V := transitionInnerConditionalSquareSum P h mask bad
      let u := (m + 1) * H
      let shift := transitionInnerMaskShift P h mask bad
      (∀ j, 1 / 2 ≤ V j) → 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u ≤ t →
      ∀ (A B : Matrix (Fin d) (Fin d) ℝ), B * B.transpose = transitionInnerMaskCovariance P h mask →
      (∀ j, 1 / 4 ≤ (A * A.transpose) j j ∧ (A * A.transpose) j j ≤ 4) →
      (∀ j, 1 / 4 ≤ (B * B.transpose) j j ∧ (B * B.transpose) j j ≤ 4) →
      let σ (j : Fin d) := Real.sqrt ((A * A.transpose) j j)
      let τ (j : Fin d) := Real.sqrt ((B * B.transpose) j j)
      transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) c →
      transitionTwoSidedGap (transitionStandardizedFactor B τ * (transitionStandardizedFactor B τ).transpose) c →
      let mid (f : TransitionFace d) := b f * Real.sqrt (V f.1) - transitionSignedValue f shift
      let edge (sgn : ℝ) (f : TransitionFace d) := mid f + sgn * (4 * x * t)
      (∀ f ∈ I, |mid f / σ f.1 - x| ≤ (c / 12) * x) →
      (∀ sgn : ℝ, |sgn| = 1 → ∀ f ∈ I, |edge sgn f / σ f.1 - x| ≤ (c / 12) * x) →
      (∀ sgn : ℝ, |sgn| = 1 → ∀ f ∈ I, |edge sgn f / τ f.1 - x| ≤ (c / 12) * x) →
      (1 + x) ^ 2 * (matrixMaxEntryNorm (B * B.transpose - A * A.transpose) + 4 * t) ≤ θ →
      (let L := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
       let S := 1 / a + L
       oneSidedAdditiveConstant c * (4 * S * Real.sqrt S) * (4 * h) * (1 + x) ^ 3 ≤ min θ (1 / 8)) →
      let Y := fun i g => selectConditionalArrays mask (bad, g) i
      let p := gaussianExitProbability (gaussianLaw A) (transitionRectangle I mid)
      |exitProbability (conditionalGoodProductLaw P h) (selfNormalizedSum Y) (transitionRectangle I b) - p| ≤
        C * θ * p + 2 * Real.exp (-(m * H)) := by
  obtain ⟨K, hK, hGaussian⟩ := transition_clipped_conditionalGaussian_log hc hc₁
  let C := (K + 16) * Real.exp K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n d hn hd P iP h v H m t x θ hh hH hm hDim ht ht₁ hx hdX hθ hθ₁
    hBound hSecond mask hw bad I b hI hb V u shift hV hRadius A B hB hAd hBd σ τ hAg hBg
    mid edge hMid hEdgeA hEdgeB hCost hOrdRate Y p
  have hx₀ := zero_le_one.trans hx
  let Δ := 4 * x * t
  let bEdge (sign : ℝ) (f : TransitionFace d) := b f * Real.sqrt (V f.1) + sign * Δ
  let gExit (sign : ℝ) := gaussianExitProbability (gaussianLaw B) (transitionRectangle I (edge sign))
  let sExit (sign : ℝ) := exitProbability (conditionalGoodProductLaw P h) (sumVector Y) (transitionRectangle I (bEdge sign))
  let s := exitProbability (conditionalGoodProductLaw P h) (selfNormalizedSum Y) (transitionRectangle I b)
  have hσ : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.mpr (by linarith only [(hAd j).1])
  have hτ : ∀ j, 0 < τ j := fun j => Real.sqrt_pos.mpr (by linarith only [(hBd j).1])
  have hStdDiag (F : Matrix (Fin d) (Fin d) ℝ) (v : Vector d)
      (hVar : ∀ j, 0 < (F * F.transpose) j j) (hS : ∀ j, v j ^ 2 = (F * F.transpose) j j)
      (j : Fin d) : (transitionStandardizedFactor F v * (transitionStandardizedFactor F v).transpose) j j = 1 := by
    rw [transitionStandardizedFactor_gram, ← pow_two, hS, div_self (hVar j).ne']
  have hPos (F : Matrix (Fin d) (Fin d) ℝ) (v : Vector d) (hv : ∀ j, 0 < v j)
      (hDiag : ∀ j, (transitionStandardizedFactor F v * (transitionStandardizedFactor F v).transpose) j j = 1)
      (b' : TransitionFace d → ℝ) (hBand : ∀ f ∈ I, |b' f / v f.1 - x| ≤ (c / 12) * x) :
      0 < gaussianExitProbability (gaussianLaw F) (transitionRectangle I b') := by
    rw [← transitionStandardizedFactor_gaussianExit F v hv]
    refine (Real.exp_pos _).trans_le (transitionRectangle_gaussianExit_exp_floor _ hDiag hI hx (fun f hf => ?_))
    have hcX := mul_le_mul_of_nonneg_right hc₁ hx₀
    linarith only [(abs_le.mp (hBand f hf)).2, hcX, hx]
  have hp : 0 < p := hPos A σ hσ (hStdDiag A σ (fun j => by linarith only [(hAd j).1])
    (fun j => Real.sq_sqrt (by linarith only [(hAd j).1]))) mid hMid
  have hg (sign : ℝ) (hs : |sign| = 1) : 0 < gExit sign := hPos B τ hτ
    (hStdDiag B τ (fun j => by linarith only [(hBd j).1]) (fun j => Real.sq_sqrt (by linarith only [(hBd j).1])))
    (edge sign) (hEdgeB sign hs)
  have hGauss (sign : ℝ) (hs : |sign| = 1) : |Real.log (gExit sign / p)| ≤ K * θ := by
    refine (hGaussian A B hAd hBd hAg hBg hx (show 0 ≤ Δ by dsimp [Δ]; positivity) I mid (edge sign)
      hI hMid (hEdgeA sign hs) (hEdgeB sign hs) (fun f _ => ?_)).trans
      (mul_le_mul_of_nonneg_left ?_ hK.le)
    · change |mid f + sign * Δ - mid f| ≤ Δ
      rw [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_nonneg (by dsimp [Δ]; positivity)]
    · refine le_trans ?_ hCost
      dsimp only [Δ]
      have hPow : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx₀ (by linarith) 2
      have h := mul_le_mul_of_nonneg_right hPow (show 0 ≤ 4 * t by positivity)
      nlinarith only [h]
  have hGapB (j k : Fin d) (hjk : j ≠ k) :
      (Real.sqrt (transitionInnerMaskCovariance P h mask j j))⁻¹ *
        (Real.sqrt (transitionInnerMaskCovariance P h mask k k))⁻¹ *
          transitionInnerMaskCovariance P h mask j k ≤ 1 - c := by
    have h := (le_abs_self _).trans (hBg j k hjk)
    rw [transitionStandardizedFactor_gram] at h
    rw [← hB]
    exact (le_of_eq (by dsimp only [τ]; simp only [div_eq_mul_inv, mul_inv]; ring)).trans h
  have hbShift (sign : ℝ) (f : TransitionFace d) : bEdge sign f - transitionSignedValue f shift = edge sign f := by
    dsimp only [bEdge, edge, mid, Δ]
    ring
  have hOrd (sign : ℝ) (hs : |sign| = 1) : |sExit sign / gExit sign - 1| ≤ 16 * θ := by
    have hLocal := transitionInner_conditionalOrdinary_relative P h hh mask hn hd
      (fun j => hB ▸ (hBd j).1) ha hc hc₁ hx hdX hGapB bad I (bEdge sign) hI
      (fun f hf => by
        have hBand := (abs_le.mp (hEdgeB sign hs f hf)).2
        have hcX := mul_le_mul_of_nonneg_right hc₁ hx₀
        unfold transitionInnerStandardizedThreshold
        rw [← hB, hbShift]
        change edge sign f / τ f.1 ≤ 2 * x
        linarith only [hBand, hcX, hx]) B hB (le_min_iff.mp hOrdRate).2
    rw [transition_gaussian_shifted_exit, funext (hbShift sign)] at hLocal
    exact hLocal.trans (mul_le_mul_of_nonneg_left (le_min_iff.mp hOrdRate).1 (by norm_num))
  have hSand := transitionInner_conditional_denominator_sandwich (by omega : 0 < n) hd P hh hH hm hDim ht ht₁ hx₀
    hBound hSecond mask hw bad I b hb hV hRadius
  have hSand' : sExit 1 - 2 * Real.exp (-(m * H)) ≤ s ∧ s ≤ sExit (-1) + 2 * Real.exp (-(m * H)) := by
    simpa only [s, sExit, bEdge, Δ, one_mul, neg_mul, sub_eq_add_neg] using hSand
  exact transition_clipped_sandwich_relative hp (hg 1 (by norm_num)) (hg (-1) (by norm_num))
    hθ hθ₁ hK.le (by norm_num) (by positivity) hSand'
    ⟨hGauss 1 (by norm_num), hGauss (-1) (by norm_num)⟩
    ⟨hOrd 1 (by norm_num), hOrd (-1) (by norm_num)⟩

end

end ModerateDeviations
