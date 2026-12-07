import ModerateDeviations.TransitionClippedActualAverage
import ModerateDeviations.TransitionClippedOnCorridor
import ModerateDeviations.TransitionInnerClippingCorridor
import ModerateDeviations.TransitionInnerClippingStatistics
import ModerateDeviations.TransitionClippedSaturatedAverage
import RectangleCLTCompanion.SplitV4.LargeIncrementBudgets

/-! Integration of the conditional comparison on the actual clipped corridor. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set

noncomputable section

/-- The clipped estimate on the original sample space, from the numerical
corridor radii and the proved form of the averaged saturated comparison. -/
theorem transition_clipped_corridor_average {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} (Y : Fin n → Ω → Vector (d + 1)),
      2 ≤ n → (∀ i, Measurable (Y i)) → iIndepFun Y μ →
      ∀ {h v β M H m x r δ t θ L K : ℝ}, 0 < h → h ≤ v → 0 ≤ β → 0 ≤ M → 0 < H → 0 ≤ m →
      1 ≤ x → a * dimensionLog (d + 1) ≤ x ^ 2 → Real.log ((d + 1 : ℕ) : ℝ) ≤ H →
      0 < r → r ≤ c / 2048 → 0 ≤ δ → δ ≤ r / 2 → 0 ≤ t → t ≤ c / 2048 →
      0 ≤ θ → 1 ≤ L → L * θ ≤ 1 → 0 ≤ K →
      (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v) → (∑ i, ∫ y, ‖Y i y‖ ^ 3 ∂μ) ≤ β →
      (∀ j, (∑ i, (∫ y, Y i y j ∂μ) ^ 2) ≤ M) → (∀ j, (∑ i, ∫ y, Y i y j ^ 2 ∂μ) = 1) →
      let u := (m + 2) * H
      (∀ j, |∑ i, ∫ ω, Y i ω j ∂μ| +
        (2 * Real.sqrt u * Real.sqrt (4 * M + 10 * β / h) + 4 * v * u) ≤ r * x) →
      2 * Real.sqrt u * Real.sqrt (v * β) + 4 * v ^ 2 * u ≤ r →
      2 * Real.sqrt u * Real.sqrt (4 * h * β) + 4 * (2 * h ^ 2) * u ≤ δ →
      2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u ≤ t →
      ∀ (R A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), (∀ j, (R * R.transpose) j j = 1) →
      transitionTwoSidedGap (R * R.transpose) c →
      let Q₀ := transitionInnerBaselineCovariance μ Y h
      (∀ j k, |Q₀ j k - (R * R.transpose) j k| ≤ r / 2) →
      (∀ j k, |(A * A.transpose) j k - (R * R.transpose) j k| ≤ c / 2048) →
      (1 + x) ^ 2 * (δ + matrixMaxEntryNorm (Q₀ - A * A.transpose) + 4 * t) ≤ L * θ →
      (let Ctail := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
       let S := 1 / a + Ctail
       oneSidedAdditiveConstant (c / 4) * (4 * S * Real.sqrt S) * (4 * h) * (1 + x) ^ 3 ≤ min (L * θ) (1 / 8)) →
      ∀ (I : Finset (TransitionFace (d + 1))) (b : TransitionFace (d + 1) → ℝ),
      I.Nonempty → (∀ f ∈ I, |b f - x| ≤ (c / 192) * x) →
      let σ (j : Fin (d + 1)) := Real.sqrt ((A * A.transpose) j j)
      let F := transitionClippedGaussianTest A σ I b r x ∘ transitionClippedSaturatedStatistics μ Y h (1 + x)
      Measurable F →
      let p := gaussianExitProbability (gaussianLaw R) (transitionRectangle I b)
      |(∫ ω, F ω ∂μ) / p - 1| ≤ K * (θ + Real.exp (-(m * H)) / p) →
      |exitProbability μ (selfNormalizedSum Y) (transitionRectangle I b) / p - 1| ≤
        (6 * (C * L + K + C * L * K + 2)) * (θ + Real.exp (-(m * H)) / p) := by
  obtain ⟨C, hC, hLocal⟩ := transition_clipped_conditional_on_corridor ha hc hc₁
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ μ iμ n d Y hn hY hInd h v β M H m x r δ t θ L K hh hhv hβ hM hH hm hx hdX hDim
    hr hr₁ hδ hδ₁ ht ht₁ hθ hL hLθ hK hBound hThird hMean hSecond u hD0 hV0 hQ0 hT0 R A hR hGap Q₀
    hBase hCloseA hCost hOrd I b hI hb σ F hF p hAvg
  let P := fun i => μ.map (Y i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) := isProbabilityMeasure_map (hY i).aemeasurable
  let D (ω : Ω) (j : Fin (d + 1)) := ∑ i, transitionInnerD (P i) h (Y i ω) j
  let V (ω : Ω) (j : Fin (d + 1)) := ∑ i, transitionInnerV (P i) h (Y i ω) j
  let Q (ω : Ω) (j k : Fin (d + 1)) := ∑ i, transitionInnerQ (P i) h (Y i ω) j k
  let badSet := {ω | (∃ j, r * x < |D ω j|) ∨ (∃ j, r < |V ω j - 1|) ∨ (∃ j k, δ < |Q ω j k - Q₀ j k|)}
  let E := Real.exp (-(m * H))
  have hBad : μ.real badSet ≤ 6 * E :=
    transitionInner_corridor_failure (Nat.succ_pos d) Y hY hInd hh hhv hβ hM hH hm hDim hBound hThird hMean
      hSecond hD0 hV0 hQ0
  have hDmeas (j : Fin (d + 1)) : Measurable (fun ω => D ω j) := by
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply j).comp
      ((measurable_transitionInnerD (P i) h).comp (hY i)))
  have hVmeas (j : Fin (d + 1)) : Measurable (fun ω => V ω j) := by
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply j).comp
      ((measurable_transitionInnerV (P i) h).comp (hY i)))
  have hQmeas (j k : Fin (d + 1)) : Measurable (fun ω => Q ω j k) := by
    exact Finset.measurable_sum _ (fun i _ => (measurable_transitionInnerQ_apply (P i) h j k).comp (hY i))
  have hSet : MeasurableSet badSet := by
    simp only [badSet, setOf_or, setOf_exists]
    exact ((MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hDmeas j).abs).union
      ((MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ((hVmeas j).sub measurable_const).abs).union
        (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
          measurableSet_lt measurable_const ((hQmeas j k).sub measurable_const).abs)))
  have hPB (i : Fin n) : ∀ᵐ y ∂P i, ‖y‖ ≤ v :=
    (ae_map_iff (hY i).aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr (hBound i)
  have hPSecond (j : Fin (d + 1)) : (∑ i, ∫ y, y j ^ 2 ∂P i) = 1 := by
    calc
      _ = ∑ i, ∫ ω, Y i ω j ^ 2 ∂μ := Finset.sum_congr rfl (fun i _ =>
        integral_map (hY i).aemeasurable ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable)
      _ = 1 := hSecond j
  have hp : 0 < p := (Real.exp_pos _).trans_le
    (transitionRectangle_gaussianExit_exp_floor R hR hI hx (fun f hf => by
      have hcx := mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx)
      linarith only [(abs_le.mp (hb f hf)).2, hcx, hx]))
  have hF₁ (ω : Ω) : 0 ≤ F ω ∧ F ω ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hLE : θ ≤ L * θ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hθ
  have hAvg' : |(∫ ω, F ω ∂μ) / p - 1| ≤ K * (θ + (6 * E) / p) := by
    refine hAvg.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ θ) hK)
    exact div_le_div_of_nonneg_right (by dsimp [E]; linarith only [Real.exp_nonneg (-(m * H))]) hp.le
  have hRadius : 2 * Real.sqrt ((m + 1) * H) * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * ((m + 1) * H) ≤ t := by
    have hu : (m + 1) * H ≤ u := by dsimp [u]; nlinarith only [hH]
    exact (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by norm_num)) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hu (by positivity))).trans hT0
  have hConditional (ω : Ω) (hω : ω ∉ badSet) :
      let y : Fin n → Vector (d + 1) := fun i => Y i ω
      let mask := transitionInnerObservedMask P h y
      transitionInnerMaskWeight P h mask ≠ 0 →
      |exitProbability (conditionalGoodProductLaw P h)
        (selfNormalizedSum (fun i g => selectConditionalArrays mask (y, g) i)) (transitionRectangle I b) - F ω| ≤
        (C * L) * θ * F ω + 6 * E := by
    intro y mask hw
    let bad := maskedExceptionalArray mask y
    have hDS (j : Fin (d + 1)) : transitionInnerMaskShift P h mask bad j = D ω j :=
      (transitionInner_observed_mask_statistics P h y j j).1
    have hVS (j : Fin (d + 1)) : transitionInnerConditionalSquareSum P h mask bad j = V ω j :=
      (transitionInner_observed_mask_statistics P h y j j).2.1
    have hQS (j k : Fin (d + 1)) : transitionInnerMaskCovariance P h mask j k = Q ω j k :=
      (transitionInner_observed_mask_statistics P h y j k).2.2
    have hD' (j : Fin (d + 1)) : |transitionInnerMaskShift P h mask bad j| ≤ r * x := by
      rw [hDS]
      exact le_of_not_gt (fun hj => hω (Or.inl ⟨j, hj⟩))
    have hV' (j : Fin (d + 1)) : |transitionInnerConditionalSquareSum P h mask bad j - 1| ≤ r := by
      rw [hVS]
      exact le_of_not_gt (fun hj => hω (Or.inr (Or.inl ⟨j, hj⟩)))
    have hQ' (j k : Fin (d + 1)) : |transitionInnerMaskCovariance P h mask j k - Q₀ j k| ≤ δ := by
      rw [hQS]
      exact le_of_not_gt (fun hj => hω (Or.inr (Or.inr ⟨j, k, hj⟩)))
    have hCloseB (j k : Fin (d + 1)) : |transitionInnerMaskCovariance P h mask j k - (R * R.transpose) j k| ≤ c / 2048 :=
      (abs_sub_le _ _ _).trans ((add_le_add (hQ' j k) (hBase j k)).trans (by linarith only [hδ₁, hr₁]))
    have hDiff : matrixMaxEntryNorm (transitionInnerMaskCovariance P h mask - Q₀) ≤ δ := by
      apply (pi_norm_le_iff_of_nonneg hδ).mpr
      intro j
      apply (pi_norm_le_iff_of_nonneg hδ).mpr
      intro k
      exact (Real.norm_eq_abs _).trans_le (hQ' j k)
    have hCov : matrixMaxEntryNorm (transitionInnerMaskCovariance P h mask - A * A.transpose) ≤
        δ + matrixMaxEntryNorm (Q₀ - A * A.transpose) := by
      exact (matrixMaxEntryNorm_sub_le (transitionInnerMaskCovariance P h mask) Q₀
        (A * A.transpose)).trans (add_le_add_right hDiff _)
    have hLocalCost := (mul_le_mul_of_nonneg_left (add_le_add_right hCov (4 * t)) (sq_nonneg (1 + x))).trans hCost
    have hResult := hLocal hn P hh.le hH hm hDim ht ht₁ hx hdX (mul_nonneg (zero_le_one.trans hL) hθ) hLθ
      hr hr₁ hPB hPSecond mask hw bad I b hI hb hV' hD' hRadius (R * R.transpose) A hR hGap hCloseA hCloseB hLocalCost hOrd
    have hYeq (i : Fin n) (g : Fin n → Vector (d + 1)) :
        selectConditionalArrays mask (bad, g) i = selectConditionalArrays mask (y, g) i := by
      cases hi : mask i <;> simp [selectConditionalArrays, maskedExceptionalArray, bad, hi]
    have hFval : transitionClippedGaussianTest A σ I b r x
        (transitionInnerMaskShift P h mask bad,
          fun j => (1 + x) * (transitionInnerConditionalSquareSum P h mask bad j - 1)) = F ω := by
      have hFAt : F ω = transitionClippedGaussianTest A σ I b r x
          (D ω, fun j => (1 + x) * (V ω j - 1)) := by
        simp only [F, Function.comp_apply, transitionClippedSaturatedStatistics]
        congr 2
        funext j
        simp [sumVector, transitionInnerShiftRows, P, D]
      rw [hFAt]
      simp only [show transitionInnerMaskShift P h mask bad = D ω from funext hDS, hVS]
    simp_rw [hYeq] at hResult
    rw [hFval] at hResult
    have hE : 2 * E ≤ 6 * E := by dsimp [E]; linarith only [Real.exp_nonneg (-(m * H))]
    simpa only [mul_assoc] using hResult.trans (add_le_add_left hE (C * (L * θ) * F ω))
  have hResult := transition_clipped_relative_of_actual_averages Y hY hInd P rfl h (transitionRectangle I b)
    hF hF₁ hSet hp hθ (hLE.trans hLθ) (mul_nonneg hC.le (zero_le_one.trans hL)) (by positivity)
    hK hBad hConditional hAvg'
  have hKPos : 0 ≤ C * L + K + C * L * K + 2 := by positivity
  calc
    _ ≤ (C * L + K + C * L * K + 2) * (θ + (6 * E) / p) := hResult
    _ ≤ (C * L + K + C * L * K + 2) * (6 * (θ + E / p)) :=
      mul_le_mul_of_nonneg_left (by rw [mul_add, ← mul_div_assoc]; linarith only [hθ]) hKPos
    _ = _ := by dsimp only [E]; ring

end

end ModerateDeviations
