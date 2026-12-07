import ModerateDeviations.SharpnessGaussianVariants
import ModerateDeviations.SharpnessActivationCentering

/-! Conditional multiplier limits for the bounded and sub-Weibull scales. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT
open scoped Topology ENNReal

noncomputable section

/-- The activation chance at sample size `n + 2` for level `L`. -/
def activationVariantProbability (L : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (L n / ((n + 2 : ℕ) : ℝ))

theorem activationVariantProbability_lt_one {L : ℕ → ℝ} {n : ℕ}
    (hN : L n < ((n + 2 : ℕ) : ℝ)) : activationVariantProbability L n < 1 := by
  rw [activationVariantProbability, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
  exact (div_lt_one (by positivity)).mpr hN

/-- Conditional multiplier tail at the activation level. The Boolean
argument selects centering of the standardized rows. -/
def activationVariantMultiplierRatio (centered : Bool) (L a : ℕ → ℝ) (n : ℕ)
    (s : Fin (n + 2) → ActivationRowState ⌊Real.exp (L n)⌋₊) : ℝ :=
  (multiplierLaw centered true
    (fun i => activationSampleRows (activationVariantProbability L n) (a n) i s)).real
    (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (Real.sqrt (L n))).carrierᶜ /
      normalSurvival (Real.sqrt (L n))

/-- The raw multiplier limit at sample sizes indexed by `n + 2`. -/
theorem tendsto_activationVariant_rawMultiplierRatio {L a : ℕ → ℝ} {κ ε : ℝ}
    (hL₀ : ∀ n, 0 ≤ L n) (hLN : ∀ n, L n < ((n + 2 : ℕ) : ℝ))
    (ha : ∀ n, 0 ≤ a n) (hL : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => L n / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 κ)) (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (activationVariantProbability L n) (activationVariantProbability_lt_one (hLN n)).le).real
      {s | ε < |activationVariantMultiplierRatio false L a n s -
        Real.exp (κ * Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  let L' := fun n : ℕ => L (n - 2)
  let a' := fun n : ℕ => a (n - 2)
  let p' := fun n : ℕ => activationVariantProbability L (n - 2)
  have hp' (n : ℕ) : p' n < 1 := activationVariantProbability_lt_one (hLN (n - 2))
  have hMeanEq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p' n).toReal = L' n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    change (n : ℝ) * (ENNReal.ofReal (L (n - 2) / ((n - 2 + 2 : ℕ) : ℝ))).toReal = L (n - 2)
    rw [Nat.sub_add_cancel hn, ENNReal.toReal_ofReal (div_nonneg (hL₀ _) hn₀.le)]
    field_simp [hn₀.ne']
  have hSmall' : Tendsto (fun n => L' n / (n : ℝ)) atTop (𝓝 0) := by
    apply (hSmall.comp (tendsto_sub_atTop_nat 2)).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, L']
  have hBalance' : Tendsto (fun n => Real.sqrt (L' n) * a' n * L' n / Real.sqrt (n : ℝ))
      atTop (𝓝 κ) := by
    apply (hBalance.comp (tendsto_sub_atTop_nat 2)).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, L', a']
  have h := activationRawMultiplierTail_ratio_tendsto_of_balance (fun n => (hp' n).le)
    (fun n => hL₀ (n - 2)) (fun n => ha (n - 2))
    (Eventually.of_forall fun n => activationSigma_pos (hp' n) (a' n))
    (hL.comp (tendsto_sub_atTop_nat 2)) hMeanEq hSmall' hBalance' hε
  simpa only [Function.comp_apply, L', a', p', Nat.add_sub_cancel, activationVariantMultiplierRatio]
    using h.comp (tendsto_add_atTop_nat 2)

/-- Bounded activation gives the conditional raw multiplier constant
`exp (sqrt (2 / π))` at the printed scale. -/
theorem tendsto_activationBounded_rawMultiplierRatio {ε : ℝ} (hε : 0 < ε) :
    let L := fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (activationVariantProbability L n)
      (activationVariantProbability_lt_one (sharpnessGaussianBoundedLevel_lt n)).le).real
      {s | ε < |activationVariantMultiplierRatio false L (fun _ => 1) n s -
        Real.exp (Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  obtain ⟨hL, hSmall, _, hBalance⟩ := sharpnessBoundedScale_limits
  simpa only [one_mul] using tendsto_activationVariant_rawMultiplierRatio
    (fun n => Real.rpow_nonneg (by positivity : 0 ≤ ((n + 2 : ℕ) : ℝ)) (1 / 3 : ℝ))
    sharpnessGaussianBoundedLevel_lt (fun _ => zero_le_one) hL hSmall hBalance hε

/-- Sub-Weibull activation gives the conditional raw multiplier constant
`exp (κ sqrt (2 / π))` at the printed scale. -/
theorem tendsto_activationWeibull_rawMultiplierRatio {γ κ ε : ℝ}
    (hγ : 1 ≤ γ) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    let L := sharpnessWeibullLevel γ
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (activationVariantProbability L n)
      (activationVariantProbability_lt_one (sharpnessGaussianWeibullLevel_lt hγ n)).le).real
      {s | ε < |activationVariantMultiplierRatio false L (sharpnessWeibullAmplitude γ κ) n s -
        Real.exp (κ * Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  obtain ⟨hL, hSmall, _, hBalance⟩ := sharpnessWeibullScale_limits (κ := κ) hγ
  exact tendsto_activationVariant_rawMultiplierRatio
    (fun n => (sharpnessGaussianWeibullLevel_pos γ n).le) (sharpnessGaussianWeibullLevel_lt hγ)
    (fun n => mul_nonneg hκ (Real.rpow_nonneg (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n + 2 by omega))) _)) hL hSmall hBalance hε

/-- Centering the data columns preserves the multiplier limit for both
activation variants at sample sizes `n + 2`. -/
theorem tendsto_activationVariant_centeredMultiplierRatio {L a : ℕ → ℝ} {κ ε : ℝ}
    (hL₀ : ∀ n, 0 ≤ L n) (hLN : ∀ n, L n < ((n + 2 : ℕ) : ℝ))
    (ha : ∀ n, 0 ≤ a n) (hL : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => L n / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hHalf : Tendsto (fun n => L n / Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 κ)) (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (activationVariantProbability L n) (activationVariantProbability_lt_one (hLN n)).le).real
      {s | ε < |activationVariantMultiplierRatio true L a n s -
        Real.exp (κ * Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  let p := activationVariantProbability L
  have hp (n : ℕ) : p n < 1 := activationVariantProbability_lt_one (hLN n)
  have hMean (n : ℕ) : ((n + 2 : ℕ) : ℝ) * (p n).toReal = L n := by
    have hN : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [show p n = ENNReal.ofReal (L n / ((n + 2 : ℕ) : ℝ)) from rfl,
      ENNReal.toReal_ofReal (div_nonneg (hL₀ n) hN.le)]
    field_simp [hN.ne']
  have hCount : Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (p n) (hp n).le).real {s | 1 ≤ |(activationSampleCount s : ℝ) / L n - 1|})
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hL.inv_tendsto_atTop
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have h := activationSampleCount_relative_deviation_le (d := ⌊Real.exp (L n)⌋₊)
      (p n) (hp n).le (by rwa [hMean]) zero_lt_one
    simpa only [hMean, one_pow, inv_one, one_mul] using h
  have hN : ∀ᶠ n : ℕ in atTop, 0 < n + 2 := Eventually.of_forall fun _ => by omega
  have hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n) :=
    Eventually.of_forall fun n => activationSigma_pos (hp n) (a n)
  exact activationCenteredMultiplierTail_ratio_tendsto_of_raw (fun n => (hp n).le)
    hL hN hσ hSmall (Real.exp_pos _)
    (fun _ => tendsto_activationVariant_rawMultiplierRatio hL₀ hLN ha hL hSmall hBalance)
    (fun _ => activationCenteringRadius_mul_level_tendsto_of_balance
      (fun n => (hp n).le) ha hL hN hSmall hHalf hBalance hCount)
    hCount hε

/-- Bounded activation gives the same conditional multiplier constant
after centering. -/
theorem tendsto_activationBounded_centeredMultiplierRatio {ε : ℝ} (hε : 0 < ε) :
    let L := fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (activationVariantProbability L n)
      (activationVariantProbability_lt_one (sharpnessGaussianBoundedLevel_lt n)).le).real
      {s | ε < |activationVariantMultiplierRatio true L (fun _ => 1) n s -
        Real.exp (Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  obtain ⟨hL, hSmall, hHalf, hBalance⟩ := sharpnessBoundedScale_limits
  simpa only [one_mul] using tendsto_activationVariant_centeredMultiplierRatio
    (fun n => Real.rpow_nonneg (by positivity : 0 ≤ ((n + 2 : ℕ) : ℝ)) (1 / 3 : ℝ))
    sharpnessGaussianBoundedLevel_lt (fun _ => zero_le_one) hL hSmall hHalf hBalance hε

/-- Sub-Weibull activation gives the same conditional multiplier constant
after centering. -/
theorem tendsto_activationWeibull_centeredMultiplierRatio {γ κ ε : ℝ}
    (hγ : 1 ≤ γ) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    let L := sharpnessWeibullLevel γ
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊
      (activationVariantProbability L n)
      (activationVariantProbability_lt_one (sharpnessGaussianWeibullLevel_lt hγ n)).le).real
      {s | ε < |activationVariantMultiplierRatio true L (sharpnessWeibullAmplitude γ κ) n s -
        Real.exp (κ * Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  obtain ⟨hL, hSmall, hHalf, hBalance⟩ := sharpnessWeibullScale_limits (κ := κ) hγ
  exact tendsto_activationVariant_centeredMultiplierRatio
    (fun n => (sharpnessGaussianWeibullLevel_pos γ n).le) (sharpnessGaussianWeibullLevel_lt hγ)
    (fun n => mul_nonneg hκ (Real.rpow_nonneg (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n + 2 by omega))) _)) hL hSmall hHalf hBalance hε

end

end ModerateDeviations
