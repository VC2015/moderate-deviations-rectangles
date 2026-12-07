import ModerateDeviations.SharpnessActivationSampling
import ModerateDeviations.SharpnessBoundedSlowScale

/-! The sampling tail of the bounded activation example at the slow-factor threshold. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT.Companion
open scoped ENNReal Topology

noncomputable section

/-- At the slow-factor bounded threshold, the actual sampling tail has
the same limiting ratio `e` to the scalar Gaussian tail. -/
theorem tendsto_activationBoundedSlow_sampling_survival_ratio {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0)) :
    let L := sharpnessBoundedSlowLevel w
    let x := sharpnessBoundedSlowThreshold w
    let p := activationVariantProbability L
    let hp (n : ℕ) : p n < 1 := activationVariantProbability_lt_one (sharpnessBoundedSlowLevel_lt w n)
    Tendsto (fun n => maximumExit .oneSided
      (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊ (p n) (hp n).le)
      (selfNormalizedSum (activationSampleRows (p n) 1)) (x n) /
        normalSurvival (x n)) atTop (𝓝 (Real.exp 1)) := by
  intro L x p hp
  obtain ⟨hL, hRate, hHalf, hx, _⟩ := sharpnessBoundedSlowScale_limits hw hSmall
  let L' := fun n : ℕ => L (n - 2)
  let x' := fun n : ℕ => x (n - 2)
  let p' := fun n : ℕ => p (n - 2)
  have hp' (n : ℕ) : p' n < 1 := hp (n - 2)
  have hCut (n : ℕ) : x n ^ 2 ≤ L n := by
    have hv : 0 ≤ sharpnessBoundedSlowFactor w n := zero_le_one.trans (le_max_left _ _)
    have hx₀ : 0 ≤ x n := div_nonneg (by positivity) hv
    have h := pow_le_pow_left₀ hx₀ (sharpnessBoundedSlowThreshold_le_sqrt w n) 2
    rwa [Real.sq_sqrt (sharpnessBoundedSlowLevel_pos w n).le] at h
  have hMeanEq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p' n).toReal = L' n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    change (n : ℝ) * (ENNReal.ofReal (L (n - 2) / ((n - 2 + 2 : ℕ) : ℝ))).toReal = L (n - 2)
    rw [Nat.sub_add_cancel hn, ENNReal.toReal_ofReal (div_nonneg
      (sharpnessBoundedSlowLevel_pos w (n - 2)).le hn₀.le)]
    field_simp [hn₀.ne']
    rfl
  have hSub := tendsto_sub_atTop_nat 2
  have hRate' : Tendsto (fun n => L' n / (n : ℝ)) atTop (𝓝 0) := by
    apply (hRate.comp hSub).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, L', L]
  have hHalf' : Tendsto (fun n => L' n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    apply (hHalf.comp hSub).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, L', L]
  have hSquare' : Tendsto (fun n => L' n ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h := hHalf'.pow 2
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)] at h
    exact h
  have hSize' : ∀ᶠ n : ℕ in atTop, 8 * L' n ≤ (n : ℝ) := by
    filter_upwards [hRate'.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    have hh := (div_le_iff₀ (Nat.cast_pos.mpr hn₀ : (0 : ℝ) < n)).mp hn
    linarith only [hh]
  have hBalance' : ∀ᶠ n in atTop, x' n * (1 : ℝ) * L' n / Real.sqrt (n : ℝ) = 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have h := sharpnessBoundedSlowBalance w (n - 2)
    rw [Nat.sub_add_cancel hn] at h
    simpa only [x', L', x, L, mul_one] using h
  have hScalar (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L' n →
        |activationSamplingScalarTail n k (x' n) 1 / standardNormalUpperTail (x' n) -
            Real.exp (1 * (k : ℝ) / L' n)| ≤ ε :=
    eventually_activation_retained_tail_ratio_at_threshold (a := fun _ => 1) (level := x')
      zero_le_one hε (hL.comp hSub) (hx.comp hSub)
      (Eventually.of_forall fun n => hCut (n - 2)) hRate' hSquare' hBalance'
  have h := activationSamplingTail_ratio_tendsto_of_uniform_threshold (a := fun _ => 1)
    (fun n => (hp' n).le) zero_le_one (hL.comp hSub) hMeanEq hSize'
    (Eventually.of_forall fun n => ⟨zero_le_one, activationSigma_pos (hp' n) 1⟩)
    (Eventually.of_forall fun n => sharpnessBoundedSlowThreshold_le_sqrt w (n - 2)) hScalar
  simpa only [Function.comp_apply, L', x', p', Nat.add_sub_cancel, one_mul] using
    h.comp (tendsto_add_atTop_nat 2)

/-- The bounded slow-factor sampling tail divided by its matched Gaussian
tail converges to the same constant as at the primary threshold. -/
theorem tendsto_activationBoundedSlow_sampling_to_Gaussian_ratio {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0)) :
    let L := sharpnessBoundedSlowLevel w
    let x := sharpnessBoundedSlowThreshold w
    let p := activationVariantProbability L
    let hp (n : ℕ) : p n < 1 := activationVariantProbability_lt_one (sharpnessBoundedSlowLevel_lt w n)
    Tendsto (fun n => maximumExit .oneSided
      (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊ (p n) (hp n).le)
      (selfNormalizedSum (activationSampleRows (p n) 1)) (x n) /
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessBoundedSlow_dimension_pos w n) (p n) (hp n).le 1
        (activationSigma_pos (hp n) 1)).gaussianTarget.real
          {z | x n < oneSidedMaximum (sharpnessBoundedSlow_dimension_pos w n) z})
      atTop (𝓝 (Real.exp (1 - Real.sqrt 2))) := by
  have h := (tendsto_activationBoundedSlow_sampling_survival_ratio hw hSmall).div
    (tendsto_sharpnessBoundedSlowGaussian_survival_ratio hw hSmall) (Real.exp_pos _).ne'
  rw [← Real.exp_sub] at h
  refine h.congr (fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (normalSurvival_pos _).ne']

end

end ModerateDeviations
