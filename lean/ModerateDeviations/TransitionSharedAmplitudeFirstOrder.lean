import ModerateDeviations.TransitionSharedAmplitudeMixture
import ModerateDeviations.TransitionSharedAmplitudeNoMark
import ModerateDeviations.TransitionSharedAmplitudeBoundary

/-! First-order sampling deficit at the printed shared-amplitude scale. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology

noncomputable section

set_option maxHeartbeats 500000 in
/-- At a fixed positive Gaussian exit level, the actual shared-amplitude
sampling ratio has the first-order coefficient in the manuscript. -/
theorem sharedAmplitudeSample_maximumExit_firstOrder_fixed_significance
    {d : ℕ → ℕ} {B x : ℕ → ℝ} {q lam : ℝ}
    {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    (hQ : 2 < q) (hQ₃ : q ≤ 3) (hLam : 0 < lam)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hx : Tendsto x atTop atTop)
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 0))
    (hMark : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = sharedAmplitudeRate n (B n) q (x n))
    (kind : MaximumKind) (t : ℝ)
    (hCount : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam)) :
    Tendsto (fun n =>
      (maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n) - 1) /
          sharedAmplitudeRate n (B n) q (x n))
      atTop (𝓝 (transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t) - 1)) := by
  let s := fun n : ℕ => (n : ℝ) * (p n).toReal
  let R := fun n : ℕ => sharedAmplitudeRate n (B n) q (x n)
  let e := fun n : ℕ => rademacherRelativeTailError n (x n)
  have hs : Tendsto s atTop (𝓝 0) := hRate.congr' (hMark.mono (fun _ hn => hn.symm))
  have hsPos : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hMark, hB, eventually_gt_atTop (0 : ℕ), hx.eventually_ge_atTop 1]
      with n hn hBn hN hX
    change (n : ℝ) * (p n).toReal > 0
    rw [hn]
    unfold sharedAmplitudeRate
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hBn) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _)
  have hpPos : ∀ᶠ n in atTop, 0 < (p n).toReal := by
    filter_upwards [hsPos] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  have hRem : Tendsto (fun n => e n / s n) atTop (𝓝 0) := by
    refine (sharedAmplitude_scalarRemainder_div_rate_tendsto hQ hQ₃ hB hx hRate).congr' ?_
    filter_upwards [hMark] with n hn
    exact congrArg (fun r => e n / r) hn.symm
  have hErr : Tendsto e atTop (𝓝 0) := by
    refine (show Tendsto (fun n => e n / s n * s n) atTop (𝓝 0) from by
      simpa only [mul_zero] using hRem.mul hs).congr' ?_
    filter_upwards [hsPos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    have hBound := hErr.div_const moderateTailRemainderConstant
    rw [zero_div] at hBound
    apply squeeze_zero' _ _ hBound
    · exact Eventually.of_forall (fun n => by positivity)
    · filter_upwards [hx.eventually_ge_atTop 0] with n hx₀
      change x n ^ 4 / (n : ℝ) ≤ rademacherRelativeTailError n (x n) /
        moderateTailRemainderConstant
      unfold rademacherRelativeTailError
      rw [mul_comm, mul_div_cancel_right₀ _ transitionModerateTailRemainderConstant_pos.ne']
      exact le_add_of_nonneg_left (by positivity)
  have hBase := sharedAmplitudeCountExit_zero_relative_tendsto hx hD hs hsPos hRem kind t
  have hSig := transitionGaussianMaximumExit_tendsto kind hx hD hCount
  have hSigPos : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hLam))
  have hSmallRel := hs.div hSig hSigPos.ne'
  rw [zero_div] at hSmallRel
  have h := sharedAmplitudeSample_maximumExit_firstOrder_of_rate_small_relative hp hLam.le kind t
    hx hQuartic hD hCount hpPos hs hSmallRel hBase
  refine h.congr' ?_
  filter_upwards [hMark] with n hn
  rw [hn]


set_option maxHeartbeats 600000 in
/-- The actual shared-amplitude construction attains the first-order
transition deficit at the printed rate for both maxima, including at
vanishing Gaussian significance. -/
theorem sharedAmplitudeSample_maximumExit_firstOrder_printed
    {d : ℕ → ℕ} {B x : ℕ → ℝ} {q lam : ℝ}
    {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    (hQ : 2 < q) (hQ₃ : q ≤ 3) (hLam : 0 ≤ lam)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hx : Tendsto x atTop atTop)
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 0))
    (hMark : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = sharedAmplitudeRate n (B n) q (x n))
    (kind : MaximumKind) (t : ℝ)
    (hCount : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam)) :
    Tendsto (fun n =>
      (maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n) - 1) /
          sharedAmplitudeRate n (B n) q (x n))
      atTop (𝓝 (transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t) - 1)) := by
  let s := fun n : ℕ => (n : ℝ) * (p n).toReal
  let e := fun n : ℕ => rademacherRelativeTailError n (x n)
  let Q := fun n => maximumExit kind (standardGaussian (d n)) id (x n)
  let g := fun n k => transitionIndependentExit (d n)
    (sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)) / Q n
  have hs : Tendsto s atTop (𝓝 0) := hRate.congr' (hMark.mono (fun _ hn => hn.symm))
  have hsPos : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hMark, hB, eventually_gt_atTop (0 : ℕ), hx.eventually_ge_atTop 1]
      with n hn hBn hN hX
    change (n : ℝ) * (p n).toReal > 0
    rw [hn]
    unfold sharedAmplitudeRate
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hBn) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _)
  have hP : ∀ᶠ n in atTop, 0 < n ∧ 0 < (p n).toReal ∧ (p n).toReal ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hsPos] with n hn hs₀
    refine ⟨hn, pos_of_mul_pos_right hs₀ (Nat.cast_nonneg n), ?_⟩
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hp n).le
  have hRem : Tendsto (fun n => e n / s n) atTop (𝓝 0) := by
    refine (sharedAmplitude_scalarRemainder_div_rate_tendsto hQ hQ₃ hB hx hRate).congr' ?_
    filter_upwards [hMark] with n hn
    exact congrArg (fun r => e n / r) hn.symm
  have hBase := sharedAmplitudeCountExit_zero_relative_tendsto hx hD hs hsPos hRem kind t
  have hQuart := sharedAmplitude_quartic_of_rate_tendsto hQ hQ₃ hB hx hRate
  have hOne : Tendsto (fun n => g n 1) atTop (𝓝 (transitionIndependentExitLimit lam
      (sharedAmplitudeLimitingRatio t))) := by
    simpa only [g, Q, pow_one] using
      sharedAmplitudeCountExit_maximum_ratio_tendsto hx hQuart hD hLam kind 1 t hCount
  obtain ⟨C, A, hC, hA, hBound⟩ :=
    sharedAmplitudeCountExit_maximum_exponential_bound hx hQuart hD kind t
  have h := transitionBinomialMixture_firstOrder_exponential_tendsto hP hC hA hs hBase hOne hBound
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hMark] with n hn hM
  rw [sharedAmplitudeSample_maximumExit_binomial hn (p n) (hp n).le _ _
    (activationSigma_pos (hp n) _) kind, ← hM, Finset.sum_div]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  simp only [transitionBinomialWeight, g, transitionIndependentExit]
  rw [mul_div_assoc]

end

end ModerateDeviations
