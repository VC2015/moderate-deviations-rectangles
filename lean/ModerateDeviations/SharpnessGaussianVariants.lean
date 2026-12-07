import ModerateDeviations.SharpnessGaussianTail
import Mathlib.Data.Complex.ExponentialBounds

/-! Gaussian sharpness limits for the bounded and sub-Weibull parameter scales. -/

namespace ModerateDeviations

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

private theorem sharpnessGaussianVariant_dimension_pos {L : ℝ} (hL : 0 ≤ L) :
    0 < ⌊Real.exp L⌋₊ := by
  apply Nat.floor_pos.mpr
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr hL

private theorem sharpnessGaussianVariant_probability_lt_one {N L : ℝ}
    (hN : 0 < N) (hLN : L < N) : ENNReal.ofReal (L / N) < 1 := by
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
  exact (div_lt_one hN).mpr hLN

private theorem tendsto_sharpnessGaussianVariant_log_dimension_div
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => Real.log (⌊Real.exp (L n)⌋₊ : ℝ) / L n) atTop (𝓝 1) := by
  have hLo : Tendsto (fun n => 1 - Real.log 2 / L n) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hL.inv_tendsto_atTop.const_mul (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 0, (Real.tendsto_exp_atTop.comp hL).eventually_ge_atTop 2]
      with n hn hExp
    change 2 ≤ Real.exp (L n) at hExp
    have hf := Nat.lt_floor_add_one (Real.exp (L n))
    have hle : Real.exp (L n) / 2 ≤ (⌊Real.exp (L n)⌋₊ : ℝ) := by linarith
    have hlog := Real.log_le_log (by positivity : 0 < Real.exp (L n) / 2) hle
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
    exact (le_div_iff₀ hn).mpr (by have h := div_mul_cancel₀ (Real.log 2) hn.ne'; linarith)
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hf : 0 < (⌊Real.exp (L n)⌋₊ : ℝ) :=
      Nat.cast_pos.mpr (sharpnessGaussianVariant_dimension_pos hn.le)
    have hlog := Real.log_le_log hf (Nat.floor_le (Real.exp_nonneg (L n)))
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ hn).mpr (by simpa only [one_mul] using hlog)

private theorem tendsto_sharpnessGaussianVariant_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [show Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
  exact tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))

set_option maxHeartbeats 600000 in
/-- For activation probability `L/n`, the balance `x a L / sqrt n`
determines the Gaussian relative tail when `L/n → 0` and `x ≤ sqrt L`
eventually. The sequence is indexed by sample sizes `n + 2`. -/
theorem tendsto_sharpnessGaussian_survival_ratio_of_balance
    (L a x : ℕ → ℝ) {κ : ℝ} (hL₀ : ∀ n, 0 ≤ L n) (hLN : ∀ n, L n < ((n + 2 : ℕ) : ℝ))
    (ha : ∀ n, 0 ≤ a n) (hL : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => L n / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0))
    (hx : Tendsto x atTop atTop) (hxCut : ∀ᶠ n in atTop, x n ≤ Real.sqrt (L n))
    (hBalance : Tendsto (fun n => x n * a n * L n / Real.sqrt ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 κ)) :
    let p := fun n => ENNReal.ofReal (L n / ((n + 2 : ℕ) : ℝ))
    Tendsto (fun n =>
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessGaussianVariant_dimension_pos (hL₀ n)) (p n)
        (sharpnessGaussianVariant_probability_lt_one (by positivity) (hLN n)).le (a n)
        (activationSigma_pos (sharpnessGaussianVariant_probability_lt_one (by positivity) (hLN n))
          (a n))).gaussianTarget.real
          {z | x n < oneSidedMaximum (sharpnessGaussianVariant_dimension_pos (hL₀ n)) z}
        / normalSurvival (x n)) atTop (𝓝 (Real.exp (Real.sqrt 2 * κ))) := by
  let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
  let d := fun n => ⌊Real.exp (L n)⌋₊
  let p := fun n => ENNReal.ofReal (L n / N n)
  let u := fun n => a n * Real.sqrt ((p n).toReal)
  let V := fun n => activationVariance (p n) (a n)
  have hN₀ (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hp (n : ℕ) : p n < 1 := sharpnessGaussianVariant_probability_lt_one (hN₀ n) (hLN n)
  have hpR (n : ℕ) : (p n).toReal = L n / N n :=
    ENNReal.toReal_ofReal (div_nonneg (hL₀ n) (hN₀ n).le)
  have hu₀ (n : ℕ) : 0 ≤ u n := mul_nonneg (ha n) (Real.sqrt_nonneg _)
  have hpLim : Tendsto (fun n => (p n).toReal) atTop (𝓝 0) :=
    hSmall.congr (fun n => (hpR n).symm)
  have hLroot : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := tendsto_sharpnessGaussianVariant_sqrt_atTop.comp hL
  have hXuBalance : Tendsto (fun n => x n * u n * Real.sqrt (L n)) atTop (𝓝 κ) := by
    apply hBalance.congr
    intro n
    change x n * a n * L n / Real.sqrt (N n) =
      x n * (a n * Real.sqrt ((p n).toReal)) * Real.sqrt (L n)
    rw [hpR, Real.sqrt_div (hL₀ n)]
    have hS := Real.sq_sqrt (hL₀ n)
    rw [show x n * (a n * (Real.sqrt (L n) / Real.sqrt (N n))) * Real.sqrt (L n) =
      x n * a n * (Real.sqrt (L n)) ^ 2 / Real.sqrt (N n) by ring, hS]
  have hXu : Tendsto (fun n => x n * u n) atTop (𝓝 0) := by
    have h := hXuBalance.mul hLroot.inv_tendsto_atTop
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hLroot.eventually_gt_atTop 0] with n hn
    change x n * u n * Real.sqrt (L n) * (Real.sqrt (L n))⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hXu.mul hx.inv_tendsto_atTop
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    change x n * u n * (x n)⁻¹ = _
    rw [mul_comm (x n), mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  have huSq (n : ℕ) : u n ^ 2 = (p n).toReal * a n ^ 2 := by
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
  have hVeq (n : ℕ) : V n = 1 - (p n).toReal + u n ^ 2 := by
    rw [huSq n]
    rfl
  have hVLim : Tendsto V atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpLim).add (hu.pow 2)
    simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
    exact h.congr (fun n => (hVeq n).symm)
  have hVP (n : ℕ) : 0 < V n := Real.sqrt_pos.mp (activationSigma_pos (hp n) (a n))
  have hVroot : Tendsto (fun n => Real.sqrt (V n)) atTop (𝓝 1) :=
    Real.sqrt_one ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hVLim)
  have hLog := tendsto_sharpnessGaussianVariant_log_dimension_div hL
  have hDim : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(Real.tendsto_exp_atTop.comp hL).eventually_ge_atTop ((k : ℝ) + 1)] with n hn
    have hFloor := Nat.lt_floor_add_one (Real.exp (L n))
    exact_mod_cast (show (k : ℝ) ≤ (d n : ℝ) from by
      dsimp [Function.comp_def] at hn
      change (k : ℝ) ≤ (⌊Real.exp (L n)⌋₊ : ℝ)
      linarith)
  have hCut : ∀ᶠ n in atTop, x n ≤ Real.sqrt (2 * Real.log (d n : ℝ)) := by
    filter_upwards [hLog.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hL.eventually_gt_atTop 0, hxCut] with n hn hLn hxn
    refine hxn.trans (Real.sqrt_le_sqrt ?_)
    have h := (lt_div_iff₀ hLn).mp hn
    change (1 / 2 : ℝ) * L n < Real.log (d n : ℝ) at h
    linarith only [h]
  have hCommon (n : ℕ) : 0 ≤ 1 - (p n).toReal ∧ 1 - (p n).toReal ≤ V n := by
    have hP := (ENNReal.toReal_lt_toReal (ne_top_of_lt ((hp n).trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).mpr (hp n)
    rw [ENNReal.toReal_one] at hP
    exact ⟨sub_nonneg.mpr hP.le, by rw [hVeq n]; exact le_add_of_nonneg_right (sq_nonneg _)⟩
  have hScale : Tendsto (fun n => x n ^ 2 *
      (1 - Real.sqrt ((1 - (p n).toReal) / V n))) atTop (𝓝 0) := by
    have hTiny : Tendsto (fun n => (x n * u n) ^ 2 / V n) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
        (hXu.pow 2).div hVLim (by norm_num)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hTiny
    · have hy : Real.sqrt ((1 - (p n).toReal) / V n) ≤ 1 :=
        Real.sqrt_le_one.mpr ((div_le_one₀ (hVP n)).mpr (hCommon n).2)
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy)
    · let y := Real.sqrt ((1 - (p n).toReal) / V n)
      have hy₂ : y ^ 2 = (1 - (p n).toReal) / V n :=
        Real.sq_sqrt (div_nonneg (hCommon n).1 (hVP n).le)
      have hy₁ : y ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one₀ (hVP n)).mpr (hCommon n).2)
      have hy : 0 ≤ y := Real.sqrt_nonneg _
      change x n ^ 2 * (1 - y) ≤ _
      calc
        _ ≤ x n ^ 2 * (1 - y ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy₁)]) (sq_nonneg _)
        _ = _ := by
          have hdiff : V n - (1 - (p n).toReal) = u n ^ 2 := by rw [hVeq]; ring
          have hId : 1 - (1 - (p n).toReal) / V n =
              (V n - (1 - (p n).toReal)) / V n := by field_simp [(hVP n).ne']
          rw [hy₂, hId, hdiff]
          ring
  have hShift : Tendsto (fun n => x n *
      Real.sqrt ((p n).toReal * a n ^ 2 / V n) * Real.sqrt (2 * Real.log (d n : ℝ)))
      atTop (𝓝 (Real.sqrt 2 * κ)) := by
    have hLogS : Tendsto (fun n => Real.sqrt (2 * (Real.log (d n : ℝ) / L n))) atTop
        (𝓝 (Real.sqrt 2)) := by
      have h := hLog.const_mul 2
      simp only [mul_one] at h
      exact Real.continuous_sqrt.continuousAt.tendsto.comp h
    have h := (hXuBalance.mul hLogS).div hVroot (by norm_num)
    rw [div_one, mul_comm κ] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hB : Real.sqrt ((p n).toReal * a n ^ 2 / V n) = u n / Real.sqrt (V n) := by
      rw [← huSq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hu₀ n)]
    have hd₁ : (1 : ℝ) ≤ d n := by exact_mod_cast (sharpnessGaussianVariant_dimension_pos (hL₀ n))
    have hdLog : 0 ≤ 2 * Real.log (d n : ℝ) := by positivity
    change x n * u n * Real.sqrt (L n) * Real.sqrt (2 * (Real.log (d n : ℝ) / L n)) /
      Real.sqrt (V n) = _
    rw [hB, ← mul_div_assoc, Real.sqrt_div hdLog]
    field_simp [(Real.sqrt_pos.mpr hn).ne', (Real.sqrt_pos.mpr (hVP n)).ne']
    ring
  exact tendsto_sharpnessActivationGaussian_survival_ratio
    (fun n => sharpnessGaussianVariant_dimension_pos (hL₀ n)) hDim p hp a hx hCut hScale hShift

theorem sharpnessGaussianBoundedLevel_lt (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
  have hN : 1 < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 2 by omega)
  calc
    _ < ((n + 2 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
    _ = _ := Real.rpow_one _

/-- The bounded scale has a diverging count, a negligible count relative
to the square root of sample size, and balance one. -/
theorem sharpnessBoundedScale_limits :
    let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
    let L := fun n => N n ^ (1 / 3 : ℝ)
    Tendsto L atTop atTop ∧
    Tendsto (fun n => L n / N n) atTop (𝓝 0) ∧
    Tendsto (fun n => L n / Real.sqrt (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (L n) * (1 : ℝ) * L n / Real.sqrt (N n)) atTop (𝓝 1) := by
  let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
  let L := fun n => N n ^ (1 / 3 : ℝ)
  have hN₀ (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ n + 2 by omega) tendsto_id)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 3 : ℝ))).comp hN
  have hSmall : Tendsto (fun n => L n / N n) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 / 3 : ℝ))).comp hN
    apply h.congr
    intro n
    change N n ^ (-(2 / 3 : ℝ)) = N n ^ (1 / 3 : ℝ) / N n
    rw [show -(2 / 3 : ℝ) = (1 / 3 : ℝ) - 1 by norm_num,
      Real.rpow_sub (hN₀ n), Real.rpow_one]
  have hBalance : Tendsto (fun n => Real.sqrt (L n) * (1 : ℝ) * L n / Real.sqrt (N n))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun n => ?_)
    symm
    dsimp only [L]
    rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (hN₀ n).le,
      ← Real.rpow_add (hN₀ n), Real.sqrt_eq_rpow, ← Real.rpow_sub (hN₀ n)]
    norm_num
  have hHalf : Tendsto (fun n => L n / Real.sqrt (N n)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 6 : ℝ))).comp hN
    apply h.congr
    intro n
    change N n ^ (-(1 / 6 : ℝ)) = N n ^ (1 / 3 : ℝ) / Real.sqrt (N n)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (hN₀ n)]
    norm_num
  exact ⟨hL, hSmall, hHalf, hBalance⟩

/-- The bounded activation model gives the printed population Gaussian
relative tail limit at `x = n^(1/6)`. -/
theorem tendsto_sharpnessBoundedGaussian_survival_ratio :
    let L := fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
    let p := fun n => ENNReal.ofReal (L n / ((n + 2 : ℕ) : ℝ))
    let hp (n : ℕ) : p n < 1 := sharpnessGaussianVariant_probability_lt_one (by positivity)
      (sharpnessGaussianBoundedLevel_lt n)
    Tendsto (fun n =>
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessGaussianVariant_dimension_pos (show 0 ≤ L n by positivity)) (p n)
        (hp n).le 1 (activationSigma_pos (hp n) 1)).gaussianTarget.real
          {z | Real.sqrt (L n) < oneSidedMaximum
            (sharpnessGaussianVariant_dimension_pos (show 0 ≤ L n by positivity)) z}
        / normalSurvival (Real.sqrt (L n))) atTop (𝓝 (Real.exp (Real.sqrt 2))) := by
  let L := fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
  obtain ⟨hL, hSmall, _, hBalance⟩ := sharpnessBoundedScale_limits
  have h := tendsto_sharpnessGaussian_survival_ratio_of_balance L (fun _ => 1)
    (fun n => Real.sqrt (L n)) (fun n => by dsimp [L]; positivity) sharpnessGaussianBoundedLevel_lt
    (fun _ => zero_le_one) hL hSmall (tendsto_sharpnessGaussianVariant_sqrt_atTop.comp hL)
    (Eventually.of_forall fun _ => le_rfl) hBalance
  simpa only [mul_one] using h

/-- The logarithmically reduced activation scale in the sub-Weibull example. -/
def sharpnessWeibullLevel (γ : ℝ) (n : ℕ) : ℝ :=
  let N := ((n + 2 : ℕ) : ℝ)
  (N / Real.log N ^ (2 / γ)) ^ (1 / 3 : ℝ)

/-- The activated row amplitude in the sub-Weibull example. -/
def sharpnessWeibullAmplitude (γ κ : ℝ) (n : ℕ) : ℝ :=
  κ * Real.log ((n + 2 : ℕ) : ℝ) ^ (1 / γ)

theorem sharpnessGaussianWeibullLevel_pos (γ : ℝ) (n : ℕ) :
    0 < sharpnessWeibullLevel γ n := by
  have hN : 1 < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 2 by omega)
  have hLog : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos hN
  unfold sharpnessWeibullLevel
  positivity

theorem sharpnessGaussianWeibullLevel_lt {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) :
    sharpnessWeibullLevel γ n < ((n + 2 : ℕ) : ℝ) := by
  let N := ((n + 2 : ℕ) : ℝ)
  let D := Real.log N ^ (2 / γ)
  have hN₂ : (2 : ℝ) ≤ N := by change (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ); exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hN₀ : 0 < N := by linarith
  have hLog : 1 / 2 < Real.log N :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hN₂)
  have hLog₀ : 0 < Real.log N := by linarith
  have hγ₀ : 0 < γ := by linarith
  have hD : (1 / 4 : ℝ) < D := by
    by_cases h : 1 ≤ Real.log N
    · exact (by norm_num : (1 / 4 : ℝ) < 1).trans_le (Real.one_le_rpow h (by positivity))
    · calc
        _ < (Real.log N) ^ (2 : ℕ) := by nlinarith [sq_nonneg (Real.log N - 1 / 2)]
        _ = (Real.log N) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hLog₀ (le_of_not_ge h)
          ((div_le_iff₀ hγ₀).mpr (by linarith))
  have hD₀ : 0 < D := by linarith
  have hSquare : 4 ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 2)]
  have hProduct : 1 < D * N ^ 2 := by
    calc
      1 = (1 / 4 : ℝ) * 4 := by norm_num
      _ < D * 4 := mul_lt_mul_of_pos_right hD (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSquare hD₀.le
  have hBase : N / D < N ^ 3 := by
    apply (div_lt_iff₀ hD₀).mpr
    nlinarith [mul_lt_mul_of_pos_right hProduct hN₀]
  change (N / D) ^ (1 / 3 : ℝ) < N
  calc
    _ < (N ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (div_nonneg hN₀.le hD₀.le) hBase (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
      norm_num

/-- The sub-Weibull count diverges and is negligible relative to the
square root of sample size. Its multiplier balance is the amplitude
constant. -/
theorem sharpnessWeibullScale_limits {γ κ : ℝ} (hγ : 1 ≤ γ) :
    let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
    let L := sharpnessWeibullLevel γ
    let a := sharpnessWeibullAmplitude γ κ
    Tendsto L atTop atTop ∧
    Tendsto (fun n => L n / N n) atTop (𝓝 0) ∧
    Tendsto (fun n => L n / Real.sqrt (N n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (N n)) atTop (𝓝 κ) := by
  let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
  let D := fun n => Real.log (N n) ^ (2 / γ)
  let L := sharpnessWeibullLevel γ
  let a := sharpnessWeibullAmplitude γ κ
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hN₀ (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hLog₀ (n : ℕ) : 0 < Real.log (N n) := Real.log_pos (by
    change 1 < ((n + 2 : ℕ) : ℝ)
    exact_mod_cast (show 1 < n + 2 by omega))
  have hD₀ (n : ℕ) : 0 < D n := Real.rpow_pos_of_pos (hLog₀ n) _
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ n + 2 by omega) tendsto_id)
  have hD : ∀ᶠ n in atTop, 1 ≤ D n :=
    ((Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1).mono
      (fun n hn => Real.one_le_rpow hn (by positivity))
  have hDiv : Tendsto (fun n => D n / N n) atTop (𝓝 0) := by
    simpa only [D, Function.comp_apply, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (2 / γ) (s := 1) zero_lt_one).comp_tendsto hN).tendsto_div_nhds_zero
  have hBase : Tendsto (fun n => N n / D n) atTop atTop := by
    have hWithin : Tendsto (fun n => D n / N n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hDiv, Eventually.of_forall fun n => div_pos (hD₀ n) (hN₀ n)⟩
    exact (tendsto_inv_nhdsGT_zero.comp hWithin).congr (fun n => inv_div _ _)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 3 : ℝ))).comp hBase
  have hSmall : Tendsto (fun n => L n / N n) atTop (𝓝 0) := by
    have hPower : Tendsto (fun n => (N n) ^ (1 / 3 : ℝ) / N n) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 / 3 : ℝ))).comp hN
      apply h.congr
      intro n
      change (N n) ^ (-(2 / 3 : ℝ)) = _
      rw [show -(2 / 3 : ℝ) = (1 / 3 : ℝ) - 1 by norm_num, Real.rpow_sub (hN₀ n), Real.rpow_one]
    refine squeeze_zero' (Eventually.of_forall (fun n => div_nonneg
      (sharpnessGaussianWeibullLevel_pos γ n).le (hN₀ n).le)) ?_ hPower
    filter_upwards [hD] with n hn
    apply div_le_div_of_nonneg_right _ (hN₀ n).le
    change (N n / D n) ^ (1 / 3 : ℝ) ≤ (N n) ^ (1 / 3 : ℝ)
    exact Real.rpow_le_rpow (div_nonneg (hN₀ n).le (hD₀ n).le)
      (div_le_self (hN₀ n).le hn) (by norm_num)
  have hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (N n))
      atTop (𝓝 κ) := by
    refine tendsto_const_nhds.congr (fun n => ?_)
    symm
    have hRootD : Real.sqrt (D n) = Real.log (N n) ^ (1 / γ) := by
      dsimp only [D]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hLog₀ n).le]
      congr 1
      ring
    have hRootL : Real.sqrt (L n) * L n = Real.sqrt (N n / D n) := by
      calc
        _ = (L n) ^ ((1 / 2 : ℝ) + 1) := by
          rw [Real.rpow_add (sharpnessGaussianWeibullLevel_pos γ n), ← Real.sqrt_eq_rpow, Real.rpow_one]
        _ = _ := by
          change ((N n / D n) ^ (1 / 3 : ℝ)) ^ ((1 / 2 : ℝ) + 1) = _
          rw [← Real.rpow_mul (div_nonneg (hN₀ n).le (hD₀ n).le), Real.sqrt_eq_rpow]
          norm_num
    calc
      _ = κ * (Real.sqrt (L n) * L n) * Real.sqrt (D n) / Real.sqrt (N n) := by
        rw [hRootD]
        change Real.sqrt (L n) * (κ * Real.log (N n) ^ (1 / γ)) * L n / Real.sqrt (N n) = _
        ring
      _ = _ := by
        rw [hRootL, Real.sqrt_div (hN₀ n).le]
        field_simp [(Real.sqrt_pos.mpr (hD₀ n)).ne', (Real.sqrt_pos.mpr (hN₀ n)).ne']
  have hHalf : Tendsto (fun n => L n / Real.sqrt (N n)) atTop (𝓝 0) := by
    have hBound : Tendsto (fun n => (N n) ^ (1 / 3 : ℝ) / Real.sqrt (N n)) atTop (𝓝 0) :=
      sharpnessBoundedScale_limits.2.2.1
    refine squeeze_zero' (Eventually.of_forall (fun n => div_nonneg
      (sharpnessGaussianWeibullLevel_pos γ n).le (Real.sqrt_nonneg _))) ?_ hBound
    filter_upwards [hD] with n hn
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    change (N n / D n) ^ (1 / 3 : ℝ) ≤ (N n) ^ (1 / 3 : ℝ)
    exact Real.rpow_le_rpow (div_nonneg (hN₀ n).le (hD₀ n).le)
      (div_le_self (hN₀ n).le hn) (by norm_num)
  exact ⟨hL, hSmall, hHalf, hBalance⟩

/-- The printed sub-Weibull population Gaussian tail constant at the
threshold `sqrt L` with `L = (n / (log n)^(2/γ))^(1/3)`. -/
theorem tendsto_sharpnessWeibullGaussian_survival_ratio {γ κ : ℝ}
    (hγ : 1 ≤ γ) (hκ : 0 ≤ κ) :
    let L := sharpnessWeibullLevel γ
    let a := sharpnessWeibullAmplitude γ κ
    let p := fun n => ENNReal.ofReal (L n / ((n + 2 : ℕ) : ℝ))
    let hp (n : ℕ) : p n < 1 := sharpnessGaussianVariant_probability_lt_one (by positivity)
      (sharpnessGaussianWeibullLevel_lt hγ n)
    Tendsto (fun n =>
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessGaussianVariant_dimension_pos (sharpnessGaussianWeibullLevel_pos γ n).le) (p n)
        (hp n).le (a n) (activationSigma_pos (hp n) (a n))).gaussianTarget.real
          {z | Real.sqrt (L n) < oneSidedMaximum
            (sharpnessGaussianVariant_dimension_pos (sharpnessGaussianWeibullLevel_pos γ n).le) z}
        / normalSurvival (Real.sqrt (L n))) atTop (𝓝 (Real.exp (Real.sqrt 2 * κ))) := by
  let L := sharpnessWeibullLevel γ
  let a := sharpnessWeibullAmplitude γ κ
  obtain ⟨hL, hSmall, _, hBalance⟩ := sharpnessWeibullScale_limits (κ := κ) hγ
  exact tendsto_sharpnessGaussian_survival_ratio_of_balance L a (fun n => Real.sqrt (L n))
    (fun n => (sharpnessGaussianWeibullLevel_pos γ n).le) (sharpnessGaussianWeibullLevel_lt hγ)
    (fun n => mul_nonneg hκ (Real.rpow_nonneg (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ n + 2 by omega))) _)) hL hSmall
    (tendsto_sharpnessGaussianVariant_sqrt_atTop.comp hL) (Eventually.of_forall fun _ => le_rfl) hBalance

end

end ModerateDeviations
