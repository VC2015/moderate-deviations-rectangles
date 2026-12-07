import ModerateDeviations.SharpnessMultiplierVariants

/-! The bounded and sub-Weibull budgets of the activation examples. -/

namespace ModerateDeviations

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Every normalized row of the bounded activation example has unit envelope. -/
theorem activationBounded_normalizedRow_norm {d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) (s : ActivationRowState d) :
    ‖activationNormalizedRow p 1 s‖ = 1 := by
  have hσ : activationSigma p 1 = 1 := by simp [activationSigma, activationVariance]
  rw [activationNormalizedRow, hσ, inv_one, one_smul]
  have h := activationRow_norm hd s.1 (a := 1) (fun j => activationSign (s.2 j.succ))
    (activationSign_sq (s.2 0)) (fun j => activationSign_sq (s.2 j.succ))
  simpa only [activationUnscaledRow, abs_one, ite_self] using h

/-- The printed sub-Weibull activation rows obey a fixed exponential
moment budget of two, with the actual population normalization. -/
theorem eventually_sharpnessWeibull_envelope_le {γ κ : ℝ} (hγ : 1 ≤ γ) (hκ : 0 ≤ κ) :
    let L := sharpnessWeibullLevel γ
    let a := sharpnessWeibullAmplitude γ κ
    let p := activationVariantProbability L
    ∃ B > 0, ∀ᶠ n in atTop,
      let d := ⌊Real.exp (L n)⌋₊
      (∫ s, Real.exp ((‖activationNormalizedRow (p n) (a n) s‖ / B) ^ γ)
        ∂activationRowLaw d (p n)
          (activationVariantProbability_lt_one (sharpnessGaussianWeibullLevel_lt hγ n)).le) ≤ 2 := by
  let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
  let L := sharpnessWeibullLevel γ
  let a := sharpnessWeibullAmplitude γ κ
  let p := activationVariantProbability L
  let σ := fun n => activationSigma (p n) (a n)
  let B := max 4 (4 * κ)
  have hB4 : 4 ≤ B := le_max_left _ _
  have hBκ : 4 * κ ≤ B := le_max_right _ _
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le hB4
  refine ⟨B, hB, ?_⟩
  have hp (n : ℕ) : p n < 1 :=
    activationVariantProbability_lt_one (sharpnessGaussianWeibullLevel_lt hγ n)
  have hσ (n : ℕ) : 0 < σ n := activationSigma_pos (hp n) _
  have hN₀ (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hN : Tendsto N atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hpR (n : ℕ) : (p n).toReal = L n / N n :=
    ENNReal.toReal_ofReal (div_nonneg (sharpnessGaussianWeibullLevel_pos γ n).le (hN₀ n).le)
  obtain ⟨_, hSmall, _, _⟩ := sharpnessWeibullScale_limits (κ := κ) hγ
  have hPLim : Tendsto (fun n => (p n).toReal) atTop (𝓝 0) :=
    hSmall.congr (fun n => (hpR n).symm)
  have hLog : ∀ᶠ n in atTop, 1 ≤ Real.log (N n) :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have hPow : Tendsto (fun n => N n ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hN
  have hMargin : 0 < 2 - Real.exp (1 / 2) := by
    have h := Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9] :
      (1 / 2 : ℝ) < Real.log 2)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  filter_upwards [hLog, hPLim.eventually_le_const (by norm_num : (0 : ℝ) < 3 / 4),
    hPow.eventually_le_const hMargin] with n hLogN hSmallN hPowN
  have hσhalf : (1 / 2 : ℝ) ≤ σ n := by
    apply Real.le_sqrt_of_sq_le
    unfold activationVariance
    linarith only [hSmallN, mul_nonneg (ENNReal.toReal_nonneg (a := p n)) (sq_nonneg (a n))]
  have hBσ : 0 < B * σ n := mul_pos hB (hσ n)
  have hBσ₂ : 2 ≤ B * σ n := by
    nlinarith only [hB4, hσhalf, mul_nonneg (sub_nonneg.mpr hB4) (sub_nonneg.mpr hσhalf)]
  have hκσ : κ ≤ B * σ n / 2 := by
    nlinarith only [hBκ, hκ, mul_nonneg hB.le (sub_nonneg.mpr hσhalf)]
  have ha₀ : 0 ≤ a n := mul_nonneg hκ (Real.rpow_nonneg (zero_le_one.trans hLogN) _)
  have hD : 1 ≤ Real.log (N n) ^ (2 / γ) :=
    Real.one_le_rpow hLogN (div_nonneg (by norm_num) (zero_le_one.trans hγ))
  have hP : (p n).toReal ≤ N n ^ (-(2 / 3 : ℝ)) := by
    rw [hpR, show -(2 / 3 : ℝ) = (1 / 3 : ℝ) - 1 by norm_num,
      Real.rpow_sub (hN₀ n), Real.rpow_one]
    apply div_le_div_of_nonneg_right _ (hN₀ n).le
    exact Real.rpow_le_rpow (div_nonneg (hN₀ n).le (zero_le_one.trans hD))
      (div_le_self (hN₀ n).le hD) (by norm_num)
  have hHalfPow : (1 / 2 : ℝ) ^ γ ≤ 1 / 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hγ
  have hInactive : (1 / (B * σ n)) ^ γ ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow (by positivity) ?_ (zero_le_one.trans hγ)).trans hHalfPow
    exact (div_le_iff₀ hBσ).mpr (by linarith)
  have hActive : (a n / (B * σ n)) ^ γ ≤ Real.log (N n) / 2 := by
    have hA : a n / (B * σ n) ≤ (1 / 2 : ℝ) * Real.log (N n) ^ (1 / γ) := by
      change (κ * Real.log (N n) ^ (1 / γ)) / (B * σ n) ≤ _
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hBσ).mpr (by linarith))
        (Real.rpow_nonneg (zero_le_one.trans hLogN) _)
    calc
      _ ≤ ((1 / 2 : ℝ) * Real.log (N n) ^ (1 / γ)) ^ γ :=
        Real.rpow_le_rpow (div_nonneg ha₀ hBσ.le) hA (zero_le_one.trans hγ)
      _ = (1 / 2 : ℝ) ^ γ * Real.log (N n) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hLogN) _),
          ← Real.rpow_mul (zero_le_one.trans hLogN),
          div_mul_cancel₀ 1 (zero_lt_one.trans_le hγ).ne', Real.rpow_one]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hHalfPow (zero_le_one.trans hLogN)
        linarith only [h]
  have hDim : 0 < ⌊Real.exp (L n)⌋₊ := Nat.floor_pos.mpr
    (Real.exp_zero ▸ Real.exp_le_exp.mpr (sharpnessGaussianWeibullLevel_pos γ n).le)
  change (∫ s, Real.exp ((‖activationNormalizedRow (p n) (a n) s‖ / B) ^ γ)
    ∂activationRowLaw ⌊Real.exp (L n)⌋₊ (p n) (hp n).le) ≤ 2
  rw [activationNormalizedRow_integral_envelope hDim (p n) (hp n).le (a n) (hσ n)
    (fun x => Real.exp ((x / B) ^ γ))]
  change (1 - (p n).toReal) * Real.exp (((1 / σ n) / B) ^ γ) +
    (p n).toReal * Real.exp (((|a n| / σ n) / B) ^ γ) ≤ 2
  rw [abs_of_nonneg ha₀, div_div, div_div, mul_comm (σ n) B]
  have hI : (1 - (p n).toReal) * Real.exp ((1 / (B * σ n)) ^ γ) ≤ Real.exp (1 / 2) := by
    calc
      _ ≤ Real.exp ((1 / (B * σ n)) ^ γ) :=
        mul_le_of_le_one_left (Real.exp_nonneg _) (sub_le_self _ ENNReal.toReal_nonneg)
      _ ≤ _ := Real.exp_le_exp.mpr hInactive
  have hA : (p n).toReal * Real.exp ((a n / (B * σ n)) ^ γ) ≤ N n ^ (-(1 / 6 : ℝ)) := by
    calc
      _ ≤ N n ^ (-(2 / 3 : ℝ)) * Real.exp (Real.log (N n) / 2) :=
        mul_le_mul hP (Real.exp_le_exp.mpr hActive) (Real.exp_nonneg _) (Real.rpow_nonneg (hN₀ n).le _)
      _ = _ := by
        rw [show Real.log (N n) / 2 = Real.log (N n) * (1 / 2) by ring,
          ← Real.rpow_def_of_pos (hN₀ n), ← Real.rpow_add (hN₀ n)]
        norm_num
  linarith only [hI, hA, hPowN]

end

end ModerateDeviations
