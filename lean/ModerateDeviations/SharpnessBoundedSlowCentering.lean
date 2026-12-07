import ModerateDeviations.SharpnessBoundedSlowScale
import ModerateDeviations.SharpnessActivationCentering

/-! Centered multiplier limit for the bounded activation example with a slow factor. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT
open scoped Topology ENNReal

noncomputable section

/-- The centered standardized multiplier tail has the same conditional limit
at the slow-factor threshold, in probability under the actual sample law. -/
theorem tendsto_activationBoundedSlow_centeredMultiplierRatio {w : ℕ → ℝ} {ε : ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0))
    (hε : 0 < ε) :
    let L := sharpnessBoundedSlowLevel w
    let x := sharpnessBoundedSlowThreshold w
    let p := activationVariantProbability L
    let hp (n : ℕ) : p n < 1 := activationVariantProbability_lt_one (sharpnessBoundedSlowLevel_lt w n)
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊ (p n) (hp n).le).real
      {s | ε < |(multiplierLaw true true (fun i => activationSampleRows (p n) 1 i s)).real
        (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (x n)).carrierᶜ /
          normalSurvival (x n) - Real.exp (Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  intro L x p hp
  obtain ⟨hL, hRate, hHalf, _, _⟩ := sharpnessBoundedSlowScale_limits hw hSmall
  have hMean (n : ℕ) : ((n + 2 : ℕ) : ℝ) * (p n).toReal = L n := by
    have hN : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [show p n = ENNReal.ofReal (L n / ((n + 2 : ℕ) : ℝ)) from rfl,
      ENNReal.toReal_ofReal (div_nonneg (sharpnessBoundedSlowLevel_pos w n).le hN.le)]
    field_simp [hN.ne']
    rfl
  have hCount : Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (p n) (hp n).le).real {s | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|})
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hL.inv_tendsto_atTop
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have h := activationSampleCount_relative_deviation_le (d := ⌊Real.exp (L n)⌋₊)
      (p n) (hp n).le (by rwa [hMean]) zero_lt_one
    simpa only [hMean, one_pow, inv_one, one_mul] using h
  have hN : ∀ᶠ n : ℕ in atTop, 0 < n + 2 := Eventually.of_forall fun _ => by omega
  have hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (1 : ℝ) :=
    Eventually.of_forall fun n => activationSigma_pos (hp n) 1
  have hActive : Tendsto (fun n => 8 * L n ^ 2 * (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (hHalf.pow 2).const_mul 8
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    apply h.congr
    intro n
    simp only [div_pow, Real.sq_sqrt (by positivity : 0 ≤ ((n + 2 : ℕ) : ℝ)), mul_one]
    ring
  exact activationCenteredMultiplierTail_ratio_tendsto_of_raw_at_threshold (fun n => (hp n).le)
    hL (Eventually.of_forall (sharpnessBoundedSlowThreshold_le_sqrt w)) hN hσ hRate (Real.exp_pos _)
    (fun _ => tendsto_activationBoundedSlow_rawMultiplierRatio hw hSmall)
    (fun _ => activationCenteringRadius_mul_level_tendsto_of_active
      (fun n => (hp n).le) (fun _ => zero_le_one) hL hN hRate hHalf hActive hCount)
    hCount hε

end

end ModerateDeviations
