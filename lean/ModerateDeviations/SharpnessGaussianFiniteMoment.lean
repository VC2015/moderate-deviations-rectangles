import ModerateDeviations.SharpnessGaussianTail

/-! The finite-moment parameter choice in the Gaussian part of Appendix C.2. -/

namespace ModerateDeviations

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- The finite-moment activation scale, indexed by sample sizes `n + 2`. -/
def sharpnessFiniteMomentLevel (q : ℝ) (n : ℕ) : ℝ :=
  ((n + 2 : ℕ) : ℝ) ^ ((q - 2) / (3 * q - 2))

def sharpnessFiniteMomentDimension (q : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.exp (sharpnessFiniteMomentLevel q n)⌋₊

def sharpnessFiniteMomentActivation (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (sharpnessFiniteMomentLevel q n / ((n + 2 : ℕ) : ℝ))

def sharpnessFiniteMomentAmplitude (q κ : ℝ) (n : ℕ) : ℝ :=
  κ * (sharpnessFiniteMomentActivation q n).toReal ^ (-(1 / q))

private theorem sharpnessFiniteMomentExponent_mem_Ioo {q : ℝ} (hq : 2 < q) :
    (q - 2) / (3 * q - 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

private theorem sharpnessFiniteMomentLevel_pos (q : ℝ) (n : ℕ) :
    0 < sharpnessFiniteMomentLevel q n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem sharpnessFiniteMomentDimension_pos (q : ℝ) (n : ℕ) :
    0 < sharpnessFiniteMomentDimension q n := by
  apply Nat.floor_pos.mpr
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (sharpnessFiniteMomentLevel_pos q n).le

theorem sharpnessFiniteMomentActivation_lt_one {q : ℝ} (hq : 2 < q) (n : ℕ) :
    sharpnessFiniteMomentActivation q n < 1 := by
  rw [sharpnessFiniteMomentActivation, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff
    (by norm_num : (0 : ℝ) < 1)]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [one_mul]
  unfold sharpnessFiniteMomentLevel
  calc
    _ < ((n + 2 : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast (show 1 < n + 2 by omega)) (sharpnessFiniteMomentExponent_mem_Ioo hq).2
    _ = _ := Real.rpow_one _

private theorem tendsto_log_natFloor_exp_div {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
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
    have hf : 0 < (⌊Real.exp (L n)⌋₊ : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.floor_pos.mpr (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hn.le))
    have hlog := Real.log_le_log hf (Nat.floor_le (Real.exp_nonneg (L n)))
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ hn).mpr (by simpa only [one_mul] using hlog)

set_option maxHeartbeats 650000 in
/-- For the finite-moment Bernoulli construction, the population Gaussian
maximum has the printed limiting relative tail `exp (sqrt 2 * κ)`. -/
theorem tendsto_sharpnessFiniteMomentGaussian_survival_ratio
    {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) :
    let L := sharpnessFiniteMomentLevel q
    let p := sharpnessFiniteMomentActivation q
    let a := sharpnessFiniteMomentAmplitude q κ
    Tendsto (fun n =>
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessFiniteMomentDimension_pos q n) (p n)
        (sharpnessFiniteMomentActivation_lt_one hq n).le (a n)
        (activationSigma_pos (sharpnessFiniteMomentActivation_lt_one hq n) (a n))).gaussianTarget.real
          {z | Real.sqrt (L n) < oneSidedMaximum (sharpnessFiniteMomentDimension_pos q n) z}
        / normalSurvival (Real.sqrt (L n))) atTop (𝓝 (Real.exp (Real.sqrt 2 * κ))) := by
  let r := (q - 2) / (3 * q - 2)
  let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
  let L := sharpnessFiniteMomentLevel q
  let d := sharpnessFiniteMomentDimension q
  let p := sharpnessFiniteMomentActivation q
  let a := sharpnessFiniteMomentAmplitude q κ
  let V := fun n => activationVariance (p n) (a n)
  have hr₀ : 0 < r := (sharpnessFiniteMomentExponent_mem_Ioo hq).1
  have hr₁ : r < 1 := (sharpnessFiniteMomentExponent_mem_Ioo hq).2
  have hN₀ (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ n + 2 by omega) tendsto_id)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop hr₀).comp hN
  have hL₀ (n : ℕ) : 0 < L n := sharpnessFiniteMomentLevel_pos q n
  have hpR (n : ℕ) : (p n).toReal = L n / N n :=
    ENNReal.toReal_ofReal (div_nonneg (hL₀ n).le (hN₀ n).le)
  have hpPow (n : ℕ) : (p n).toReal = N n ^ (r - 1) := by
    rw [hpR, Real.rpow_sub (hN₀ n), Real.rpow_one]
    rfl
  have hp₀ (n : ℕ) : 0 < (p n).toReal := hpR n ▸ div_pos (hL₀ n) (hN₀ n)
  have hP := (tendsto_rpow_neg_atTop (sub_pos.mpr hr₁)).comp hN
  have hpLim : Tendsto (fun n => (p n).toReal) atTop (𝓝 0) := by
    refine hP.congr (fun n => ?_)
    change N n ^ (-(1 - r)) = _
    rw [hpPow, neg_sub]
  have hAmp (n : ℕ) : a n * Real.sqrt (p n).toReal = κ / L n := by
    change (κ * (p n).toReal ^ (-(1 / q))) * Real.sqrt (p n).toReal = _
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add (hp₀ n), hpPow,
      ← Real.rpow_mul (hN₀ n).le]
    have he : (r - 1) * (-(1 / q) + 1 / 2) = -r := by
      dsimp [r]
      field_simp [show q ≠ 0 by linarith, show 3 * q - 2 ≠ 0 by linarith]
      ring
    rw [he, Real.rpow_neg (hN₀ n).le, div_eq_mul_inv]
    rfl
  have hVeq (n : ℕ) : V n = 1 - (p n).toReal + (κ / L n) ^ 2 := by
    rw [← hAmp, mul_pow, Real.sq_sqrt (hp₀ n).le]
    simp only [V, activationVariance, mul_comm (a n ^ 2) ((p n).toReal)]
  have hVLim : Tendsto V atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpLim).add
      (((hL.inv_tendsto_atTop).const_mul κ).pow 2)
    simp only [sub_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
    exact h.congr (fun n => by dsimp only [Pi.inv_apply]; rw [hVeq, div_eq_mul_inv])
  have hVP (n : ℕ) : 0 < V n := Real.sqrt_pos.mp
    (activationSigma_pos (sharpnessFiniteMomentActivation_lt_one hq n) (a n))
  have hVroot : Tendsto (fun n => Real.sqrt (V n)) atTop (𝓝 1) :=
    Real.sqrt_one ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hVLim)
  have hLog := tendsto_log_natFloor_exp_div hL
  have hDim : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(Real.tendsto_exp_atTop.comp hL).eventually_ge_atTop ((k : ℝ) + 1)] with n hn
    have hFloor := Nat.lt_floor_add_one (Real.exp (L n))
    exact_mod_cast (show (k : ℝ) ≤ (d n : ℝ) from by
      dsimp [Function.comp_def] at hn
      change (k : ℝ) ≤ (⌊Real.exp (L n)⌋₊ : ℝ)
      linarith)
  have hCut : ∀ᶠ n in atTop, Real.sqrt (L n) ≤ Real.sqrt (2 * Real.log (d n : ℝ)) := by
    filter_upwards [hLog.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn
    apply Real.sqrt_le_sqrt
    have hBound := (lt_div_iff₀ (hL₀ n)).mp hn
    change (1 / 2 : ℝ) * L n < Real.log (d n : ℝ) at hBound
    linarith only [hBound]
  have hScale : Tendsto (fun n => (Real.sqrt (L n)) ^ 2 *
      (1 - Real.sqrt ((1 - (p n).toReal) / V n))) atTop (𝓝 0) := by
    have hTiny : Tendsto (fun n => (κ ^ 2 / L n) / V n) atTop (𝓝 0) := by
      have h := (hL.inv_tendsto_atTop.const_mul (κ ^ 2)).div hVLim (by norm_num)
      simpa only [mul_zero, zero_mul, zero_div, div_eq_mul_inv, Pi.div_apply, Pi.mul_apply,
        Pi.inv_apply] using h
    refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) (Eventually.of_forall (fun n => ?_)) hTiny
    · have hP := (ENNReal.toReal_lt_toReal
        (ne_top_of_lt ((sharpnessFiniteMomentActivation_lt_one hq n).trans ENNReal.one_lt_top))
        ENNReal.one_ne_top).mpr (sharpnessFiniteMomentActivation_lt_one hq n)
      rw [ENNReal.toReal_one] at hP
      have hNum : 1 - (p n).toReal ≤ V n := by
        rw [hVeq n]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hOne : Real.sqrt ((1 - (p n).toReal) / V n) ≤ 1 :=
        Real.sqrt_le_one.mpr ((div_le_one₀ (hVP n)).mpr hNum)
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hOne)
    · let y := Real.sqrt ((1 - (p n).toReal) / V n)
      have hP := (ENNReal.toReal_lt_toReal
        (ne_top_of_lt ((sharpnessFiniteMomentActivation_lt_one hq n).trans ENNReal.one_lt_top))
        ENNReal.one_ne_top).mpr (sharpnessFiniteMomentActivation_lt_one hq n)
      rw [ENNReal.toReal_one] at hP
      have hy₂ : y ^ 2 = (1 - (p n).toReal) / V n :=
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hP.le) (hVP n).le)
      have hy₁ : y ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one₀ (hVP n)).mpr (by
        rw [hVeq]; exact le_add_of_nonneg_right (sq_nonneg _)))
      have hy : 0 ≤ y := Real.sqrt_nonneg _
      change (Real.sqrt (L n)) ^ 2 * (1 - y) ≤ _
      rw [Real.sq_sqrt (hL₀ n).le]
      calc
        _ ≤ L n * (1 - y ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy₁)]) (hL₀ n).le
        _ = _ := by
          have hdiff : V n - (1 - (p n).toReal) = (κ / L n) ^ 2 := by rw [hVeq]; ring
          have hId : 1 - (1 - (p n).toReal) / V n =
              (V n - (1 - (p n).toReal)) / V n := by
            field_simp [(hVP n).ne']
          rw [hy₂, hId, hdiff]
          field_simp [(hVP n).ne', (hL₀ n).ne']
          ring
  have hShift : Tendsto (fun n => Real.sqrt (L n) *
      Real.sqrt ((p n).toReal * a n ^ 2 / V n) * Real.sqrt (2 * Real.log (d n : ℝ)))
      atTop (𝓝 (Real.sqrt 2 * κ)) := by
    have hLogS : Tendsto (fun n => Real.sqrt (2 * (Real.log (d n : ℝ) / L n))) atTop
        (𝓝 (Real.sqrt 2)) := by
      have h := hLog.const_mul 2
      simp only [mul_one] at h
      exact Real.continuous_sqrt.continuousAt.tendsto.comp h
    have h := (hLogS.const_mul κ).div hVroot (by norm_num)
    rw [div_one, mul_comm κ] at h
    refine h.congr (fun n => ?_)
    have ha (n : ℕ) : 0 ≤ a n := mul_nonneg hκ (Real.rpow_nonneg (hp₀ n).le _)
    have hB : Real.sqrt ((p n).toReal * a n ^ 2 / V n) =
        (κ / L n) / Real.sqrt (V n) := by
      have hSq : (p n).toReal * a n ^ 2 = (a n * Real.sqrt (p n).toReal) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hp₀ n).le, mul_comm]
      rw [hSq, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (ha n) (Real.sqrt_nonneg _)), hAmp n]
    have hd₁ : (1 : ℝ) ≤ d n := by exact_mod_cast (sharpnessFiniteMomentDimension_pos q n)
    have hdLog : 0 ≤ 2 * Real.log (d n : ℝ) := by positivity
    change κ * Real.sqrt (2 * (Real.log (d n : ℝ) / L n)) / Real.sqrt (V n) =
      Real.sqrt (L n) * Real.sqrt ((p n).toReal * a n ^ 2 / V n) *
        Real.sqrt (2 * Real.log (d n : ℝ))
    rw [hB, ← mul_div_assoc, Real.sqrt_div hdLog]
    field_simp [(Real.sqrt_pos.mpr (hL₀ n)).ne', (Real.sqrt_pos.mpr (hVP n)).ne', (hL₀ n).ne']
    nth_rewrite 1 [← Real.sq_sqrt (hL₀ n).le]
    ring
  have hX : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := by
    have h : Tendsto Real.sqrt atTop atTop := by
      rw [show Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))
    exact h.comp hL
  exact tendsto_sharpnessActivationGaussian_survival_ratio (sharpnessFiniteMomentDimension_pos q)
    hDim p (sharpnessFiniteMomentActivation_lt_one hq) a hX hCut hScale hShift

end

end ModerateDeviations
