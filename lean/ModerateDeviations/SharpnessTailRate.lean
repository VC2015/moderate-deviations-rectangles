import ModerateDeviations.SharpnessGaussianFiniteMoment
import ModerateDeviations.SharpnessActivationSampling
import RectangleCLTCompanion.NormalTailLog

/-! The logarithmic size of the tails in Appendix C.2. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT.Companion
open scoped Topology ENNReal

noncomputable section

/-- A positive limiting ratio to the standard normal tail fixes the
logarithmic decay rate at the activation scale. -/
theorem tendsto_log_tail_div_level_of_normalSurvival_ratio
    {L f : ℕ → ℝ} {c : ℝ} (hL : Tendsto L atTop atTop) (hc : 0 < c)
    (h : Tendsto (fun n => f n / normalSurvival (Real.sqrt (L n))) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (f n) / L n) atTop (𝓝 (-1 / 2)) := by
  let x n := Real.sqrt (L n)
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [hL.eventually_ge_atTop (max y 0 ^ 2)] with n hn
    exact (le_max_left y 0).trans (by
      simpa only [x, Real.sqrt_sq (le_max_right y 0)] using Real.sqrt_le_sqrt hn)
  have hNormal : Tendsto (fun n => Real.log (normalSurvival (x n)) / L n) atTop (𝓝 (-1 / 2)) := by
    refine (tendsto_log_standardNormalUpperTail_div_sq.comp hx).congr' ?_
    filter_upwards [hL.eventually_ge_atTop 0] with n hn
    change Real.log (normalSurvival (x n)) / (Real.sqrt (L n)) ^ 2 = _
    rw [Real.sq_sqrt hn]
  have hRatioLog : Tendsto (fun n => Real.log (f n / normalSurvival (x n))) atTop
      (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp h
  have hSmall : Tendsto (fun n => Real.log (f n / normalSurvival (x n)) / L n) atTop
      (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hRatioLog.mul hL.inv_tendsto_atTop
  have hPos : ∀ᶠ n in atTop, 0 < f n := by
    filter_upwards [h.eventually (eventually_gt_nhds hc)] with n hn
    exact (div_pos_iff_of_pos_right (normalSurvival_pos (x n))).mp hn
  have hBoth := hNormal.add hSmall
  rw [add_zero] at hBoth
  refine hBoth.congr' ?_
  filter_upwards [hPos] with n hn
  rw [Real.log_div hn.ne' (normalSurvival_pos (x n)).ne', ← add_div,
    add_sub_cancel]

/-- The actual Gaussian sharpness tail is `exp(-(1/2+o(1)) L)` at the
finite-moment scale. -/
theorem tendsto_sharpnessFiniteMomentGaussian_log_survival_div_level
    {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) :
    let L := sharpnessFiniteMomentLevel q
    let p := sharpnessFiniteMomentActivation q
    let a := sharpnessFiniteMomentAmplitude q κ
    Tendsto (fun n =>
      Real.log ((activationSample_observations (n := n + 2) (by omega)
        (sharpnessFiniteMomentDimension_pos q n) (p n)
        (sharpnessFiniteMomentActivation_lt_one hq n).le (a n)
        (activationSigma_pos (sharpnessFiniteMomentActivation_lt_one hq n) (a n))).gaussianTarget.real
          {z | Real.sqrt (L n) < oneSidedMaximum (sharpnessFiniteMomentDimension_pos q n) z}) /
        L n) atTop (𝓝 (-1 / 2)) := by
  have hr : 0 < (q - 2) / (3 * q - 2) := div_pos (by linarith) (by linarith)
  have hN : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => show n ≤ n + 2 by omega) tendsto_id)
  exact tendsto_log_tail_div_level_of_normalSurvival_ratio ((tendsto_rpow_atTop hr).comp hN)
    (Real.exp_pos _) (tendsto_sharpnessFiniteMomentGaussian_survival_ratio hq hκ)

/-- The sampling tail has the same logarithmic decay rate as the actual
matched Gaussian, with a different multiplicative limit. -/
theorem activationSharpness_sampling_log_survival_div_level_tendsto
    {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let d := fun n => ⌊Real.exp (L n)⌋₊
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n => Real.log (maximumExit .oneSided
      (activationSampleLaw n (d n) (p n) (activationSharpnessProbability_le_one hq n))
      (selfNormalizedSum (activationSampleRows (p n) (a n))) (Real.sqrt (L n))) /
        L n) atTop (𝓝 (-1 / 2)) := by
  have hr : 0 < activationSharpnessExponent q := by
    unfold activationSharpnessExponent
    exact div_pos (by linarith) (by linarith)
  exact tendsto_log_tail_div_level_of_normalSurvival_ratio
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop) (Real.exp_pos _)
    (activationSharpness_sampling_ratio_tendsto hq hκ)

/-- Two positive normal-tail limits give the ratio of the two leading
constants, with the sign and coefficient used in Remark 2.11. -/
theorem tendsto_activationSampling_to_Gaussian_tail_ratio
    {L f g : ℕ → ℝ} {κ : ℝ}
    (hf : Tendsto (fun n => f n / normalSurvival (Real.sqrt (L n))) atTop
      (𝓝 (Real.exp κ)))
    (hg : Tendsto (fun n => g n / normalSurvival (Real.sqrt (L n))) atTop
      (𝓝 (Real.exp (Real.sqrt 2 * κ)))) :
    Tendsto (fun n => f n / g n) atTop (𝓝 (Real.exp (-(Real.sqrt 2 - 1) * κ))) := by
  have h := hf.div hg (Real.exp_pos _).ne'
  rw [← Real.exp_sub, show κ - Real.sqrt 2 * κ = -(Real.sqrt 2 - 1) * κ by ring] at h
  refine h.congr (fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (normalSurvival_pos _).ne']

/-- In the actual finite-moment activation construction, the sampling tail
divided by its matched Gaussian tail converges to the constant in Remark 2.11. -/
theorem activationSharpness_sampling_to_Gaussian_ratio_tendsto
    {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) :
    let L := sharpnessFiniteMomentLevel q
    let d := sharpnessFiniteMomentDimension q
    let p := sharpnessFiniteMomentActivation q
    let a := sharpnessFiniteMomentAmplitude q κ
    Tendsto (fun n =>
      maximumExit .oneSided
        (activationSampleLaw (n + 2) (d n) (p n) (sharpnessFiniteMomentActivation_lt_one hq n).le)
        (selfNormalizedSum (activationSampleRows (p n) (a n))) (Real.sqrt (L n)) /
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessFiniteMomentDimension_pos q n) (p n)
        (sharpnessFiniteMomentActivation_lt_one hq n).le (a n)
        (activationSigma_pos (sharpnessFiniteMomentActivation_lt_one hq n) (a n))).gaussianTarget.real
          {z | Real.sqrt (L n) < oneSidedMaximum (sharpnessFiniteMomentDimension_pos q n) z})
      atTop (𝓝 (Real.exp (-(Real.sqrt 2 - 1) * κ))) := by
  let L := sharpnessFiniteMomentLevel q
  let d := sharpnessFiniteMomentDimension q
  let p := sharpnessFiniteMomentActivation q
  let a := sharpnessFiniteMomentAmplitude q κ
  have hP (n : ℕ) : activationSharpnessProbability (n + 2) q = p n := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (activationSharpnessProbability_le_one hq (n + 2))),
      activationSharpnessProbability_eq_quotient (by omega)]
    rfl
  have hSample : Tendsto (fun n =>
      maximumExit .oneSided
        (activationSampleLaw (n + 2) (d n) (p n) (sharpnessFiniteMomentActivation_lt_one hq n).le)
        (selfNormalizedSum (activationSampleRows (p n) (a n))) (Real.sqrt (L n)) /
        normalSurvival (Real.sqrt (L n))) atTop (𝓝 (Real.exp κ)) := by
    have h := (activationSharpness_sampling_ratio_tendsto hq hκ).comp (tendsto_add_atTop_nat 2)
    apply h.congr
    intro n
    dsimp only [Function.comp_apply]
    have he := hP n
    simp only [he, L, d, a, sharpnessFiniteMomentLevel, sharpnessFiniteMomentDimension,
      sharpnessFiniteMomentAmplitude, activationSharpnessExponent]
    rfl
  exact tendsto_activationSampling_to_Gaussian_tail_ratio hSample
    (tendsto_sharpnessFiniteMomentGaussian_survival_ratio hq hκ)

/-- The actual finite-moment construction loses every positive one-sided
gap. Its off-diagonal correlations approach one. -/
theorem activationSharpness_correlation_tendsto_one
    {q κ : ℝ} (hq : 2 < q) {d : ℕ → ℕ}
    (j l : ∀ n : ℕ, Fin (d n)) (hDistinct : ∀ᶠ n in atTop, j n ≠ l n) :
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n => correlation (activationSampleLaw n (d n) (p n)
      (activationSharpnessProbability_le_one hq n)) (activationSampleRows (p n) (a n))
        (j n) (l n)) atTop (𝓝 1) := by
  let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
  let p := fun n => activationSharpnessProbability n q
  let a := fun n => κ * (p n).toReal ^ (-(1 / q))
  have hr : 0 < activationSharpnessExponent q := by
    unfold activationSharpnessExponent
    exact div_pos (by linarith) (by linarith)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hp := activationSharpnessProbability_tendsto_zero hq
  have hNum : Tendsto (fun n => 1 - (p n).toReal) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hAlt : Tendsto (fun n => (κ / L n) ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hL.inv_tendsto_atTop.const_mul κ).pow 2
  have hDen : Tendsto (fun n => activationVariance (p n) (a n)) atTop (𝓝 1) := by
    have h := hNum.add hAlt
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with n hn hLn
    have hAmp : a n * Real.sqrt (p n).toReal = κ / L n := by
      rw [activationSharpnessProbability_eq_quotient hn, Real.sqrt_div hLn.le]
      apply (eq_div_iff hLn.ne').mpr
      calc
        _ = Real.sqrt (L n) * a n * L n / Real.sqrt (n : ℝ) := by ring
        _ = _ := activationSharpness_threshold_balance hn hq κ
    change 1 - (p n).toReal + (κ / L n) ^ 2 = _
    rw [← hAmp, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, activationVariance,
      mul_comm ((a n) ^ 2)]
  have h := hNum.div hDen (by norm_num)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2, hDistinct, hp.eventually_lt_const zero_lt_one]
    with n hn hjl hpR
  have hpTop : p n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (activationSharpnessProbability_le_one hq n)
  have hp₁ : p n < 1 := (ENNReal.toReal_lt_toReal hpTop ENNReal.one_ne_top).mp
    (by simpa only [ENNReal.toReal_one] using hpR)
  rw [activationSample_correlation hn ((Nat.zero_le _).trans_lt (j n).isLt) (p n) (activationSharpnessProbability_le_one hq n)
    (a n) (activationSigma_pos hp₁ _) (j n) (l n), if_neg hjl]
  rfl

end

end ModerateDeviations
