import ModerateDeviations.SharpnessMultiplierVariants

/-! The bounded activation example with a diverging slow factor. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT
open scoped Topology ENNReal

noncomputable section

/-- A finite-index modification keeps the slow factor between one and the
sixth root of the sample size. It is eventually the supplied factor. -/
def sharpnessBoundedSlowFactor (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  max 1 (min (w n) (((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)))

/-- The mean activation count at sample size `n + 2`. -/
def sharpnessBoundedSlowLevel (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * sharpnessBoundedSlowFactor w n

/-- The threshold giving unit balance with the slow-factor count. -/
def sharpnessBoundedSlowThreshold (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ) / sharpnessBoundedSlowFactor w n

private theorem sharpnessBoundedSlow_sample_gt_one (n : ℕ) : 1 < ((n + 2 : ℕ) : ℝ) := by
  exact_mod_cast (show 1 < n + 2 by omega)

private theorem sharpnessBoundedSlow_factor_bounds (w : ℕ → ℝ) (n : ℕ) :
    1 ≤ sharpnessBoundedSlowFactor w n ∧
      sharpnessBoundedSlowFactor w n ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
  unfold sharpnessBoundedSlowFactor
  exact ⟨le_max_left _ _, max_le
    (Real.one_le_rpow (sharpnessBoundedSlow_sample_gt_one n).le (by norm_num)) (min_le_right _ _)⟩

theorem sharpnessBoundedSlowLevel_pos (w : ℕ → ℝ) (n : ℕ) :
    0 < sharpnessBoundedSlowLevel w n := by
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (zero_lt_one.trans_le (sharpnessBoundedSlow_factor_bounds w n).1)

theorem sharpnessBoundedSlowLevel_lt (w : ℕ → ℝ) (n : ℕ) :
    sharpnessBoundedSlowLevel w n < ((n + 2 : ℕ) : ℝ) := by
  let N := ((n + 2 : ℕ) : ℝ)
  have hN : 1 < N := sharpnessBoundedSlow_sample_gt_one n
  have hN₀ : 0 < N := zero_lt_one.trans hN
  calc
    _ ≤ N ^ (1 / 3 : ℝ) * N ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left (sharpnessBoundedSlow_factor_bounds w n).2 (by positivity)
    _ = N ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN₀]; norm_num
    _ < N ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
    _ = _ := Real.rpow_one _

theorem eventually_sharpnessBoundedSlowFactor_eq {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, sharpnessBoundedSlowFactor w n = w n := by
  filter_upwards [hw.eventually_ge_atTop 1, hSmall.eventually_le_const zero_lt_one] with n hOne hCap
  have hN : 0 < ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have h := (div_le_one₀ hN).mp hCap
  rw [sharpnessBoundedSlowFactor, min_eq_left h, max_eq_right hOne]

theorem sharpnessBoundedSlowThreshold_le_sqrt (w : ℕ → ℝ) (n : ℕ) :
    sharpnessBoundedSlowThreshold w n ≤ Real.sqrt (sharpnessBoundedSlowLevel w n) := by
  let N := ((n + 2 : ℕ) : ℝ)
  let v := sharpnessBoundedSlowFactor w n
  have hv : 1 ≤ v := (sharpnessBoundedSlow_factor_bounds w n).1
  have hN : 0 < N := by dsimp [N]; positivity
  change N ^ (1 / 6 : ℝ) / v ≤ Real.sqrt (N ^ (1 / 3 : ℝ) * v)
  calc
    _ ≤ N ^ (1 / 6 : ℝ) := div_le_self (by positivity) hv
    _ = Real.sqrt (N ^ (1 / 3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]; norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hv)

theorem sharpnessBoundedSlowBalance (w : ℕ → ℝ) (n : ℕ) :
    sharpnessBoundedSlowThreshold w n * sharpnessBoundedSlowLevel w n /
      Real.sqrt ((n + 2 : ℕ) : ℝ) = 1 := by
  let N := ((n + 2 : ℕ) : ℝ)
  let v := sharpnessBoundedSlowFactor w n
  have hv : 0 < v := zero_lt_one.trans_le (sharpnessBoundedSlow_factor_bounds w n).1
  have hN : 0 < N := by dsimp [N]; positivity
  change N ^ (1 / 6 : ℝ) / v * (N ^ (1 / 3 : ℝ) * v) / Real.sqrt N = 1
  rw [show N ^ (1 / 6 : ℝ) / v * (N ^ (1 / 3 : ℝ) * v) =
    N ^ (1 / 6 : ℝ) * N ^ (1 / 3 : ℝ) by field_simp [hv.ne']; ring,
    ← Real.rpow_add hN, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_pos_of_pos hN (1 / 2 : ℝ) |>.ne']

/-- The slow-factor scale has the count and threshold limits needed for
the Gaussian comparison and the activation count estimates. -/
theorem sharpnessBoundedSlowScale_limits {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0)) :
    let N := fun n : ℕ => ((n + 2 : ℕ) : ℝ)
    let L := sharpnessBoundedSlowLevel w
    let x := sharpnessBoundedSlowThreshold w
    Tendsto L atTop atTop ∧ Tendsto (fun n => L n / N n) atTop (𝓝 0) ∧
      Tendsto (fun n => L n / Real.sqrt (N n)) atTop (𝓝 0) ∧
      Tendsto x atTop atTop ∧ Tendsto (fun n => x n ^ 2 / L n) atTop (𝓝 0) := by
  intro N L x
  let v := sharpnessBoundedSlowFactor w
  have hEq := eventually_sharpnessBoundedSlowFactor_eq hw hSmall
  have hV : Tendsto v atTop atTop := hw.congr' (hEq.mono fun _ h => h.symm)
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hN₀ (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hv (n : ℕ) : 0 < v n := zero_lt_one.trans_le (sharpnessBoundedSlow_factor_bounds w n).1
  have hR : Tendsto (fun n => v n / N n ^ (1 / 6 : ℝ)) atTop (𝓝 0) :=
    hSmall.congr' (hEq.mono fun n h => by change _ = sharpnessBoundedSlowFactor w n / _; rw [h])
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono (g := L) (f := fun n => N n ^ (1 / 3 : ℝ))
    · intro n
      exact le_mul_of_one_le_right (by positivity) (sharpnessBoundedSlow_factor_bounds w n).1
    · exact (tendsto_rpow_atTop (by norm_num : 0 < (1 / 3 : ℝ))).comp hN
  have hHalf : Tendsto (fun n => L n / Real.sqrt (N n)) atTop (𝓝 0) := by
    apply hR.congr
    intro n
    change v n / N n ^ (1 / 6 : ℝ) = N n ^ (1 / 3 : ℝ) * v n / Real.sqrt (N n)
    rw [mul_comm (N n ^ (1 / 3 : ℝ)), mul_div_assoc, Real.sqrt_eq_rpow,
      ← Real.rpow_sub (hN₀ n), show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6) by norm_num,
      Real.rpow_neg (hN₀ n).le, div_eq_mul_inv]
  have hOne : Tendsto (fun n => L n / N n) atTop (𝓝 0) := by
    have hS := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hN).mul hHalf
    simp only [zero_mul] at hS
    apply hS.congr
    intro n
    change N n ^ (-(1 / 2 : ℝ)) * (L n / Real.sqrt (N n)) = _
    rw [Real.rpow_neg (hN₀ n).le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr (hN₀ n)).ne', (hN₀ n).ne']
  have hRpos : ∀ᶠ n in atTop, v n / N n ^ (1 / 6 : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    Eventually.of_forall fun n => div_pos (hv n) (by positivity)
  have hx : Tendsto x atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hR, hRpos⟩)).congr ?_
    intro n
    exact inv_div _ _
  have hSquare : Tendsto (fun n => x n ^ 2 / L n) atTop (𝓝 0) := by
    have h := (hV.inv_tendsto_atTop).pow 3
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0)] at h
    apply h.congr
    intro n
    change (v n)⁻¹ ^ 3 = (N n ^ (1 / 6 : ℝ) / v n) ^ 2 / (N n ^ (1 / 3 : ℝ) * v n)
    rw [div_pow, ← Real.rpow_mul_natCast (hN₀ n).le,
      show (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num]
    field_simp [(hv n).ne', (Real.rpow_pos_of_pos (hN₀ n) (1 / 3 : ℝ)).ne']
    ring
  exact ⟨hL, hOne, hHalf, hx, hSquare⟩

theorem sharpnessBoundedSlow_dimension_pos (w : ℕ → ℝ) (n : ℕ) :
    0 < ⌊Real.exp (sharpnessBoundedSlowLevel w n)⌋₊ := by
  apply Nat.floor_pos.mpr
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (sharpnessBoundedSlowLevel_pos w n).le

/-- The population Gaussian tail has the same limit at the slow-factor threshold. -/
theorem tendsto_sharpnessBoundedSlowGaussian_survival_ratio {w : ℕ → ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0)) :
    let L := sharpnessBoundedSlowLevel w
    let x := sharpnessBoundedSlowThreshold w
    let p := activationVariantProbability L
    let hp (n : ℕ) : p n < 1 := activationVariantProbability_lt_one (sharpnessBoundedSlowLevel_lt w n)
    Tendsto (fun n =>
      (activationSample_observations (n := n + 2) (by omega)
        (sharpnessBoundedSlow_dimension_pos w n) (p n) (hp n).le 1
        (activationSigma_pos (hp n) 1)).gaussianTarget.real
          {z | x n < oneSidedMaximum (sharpnessBoundedSlow_dimension_pos w n) z} /
        normalSurvival (x n)) atTop (𝓝 (Real.exp (Real.sqrt 2))) := by
  obtain ⟨hL, hRate, _, hx, _⟩ := sharpnessBoundedSlowScale_limits hw hSmall
  have hBalance : Tendsto (fun n => sharpnessBoundedSlowThreshold w n * (1 : ℝ) *
      sharpnessBoundedSlowLevel w n / Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [mul_one, sharpnessBoundedSlowBalance]
  simpa only [mul_one] using tendsto_sharpnessGaussian_survival_ratio_of_balance
    (sharpnessBoundedSlowLevel w) (fun _ => 1) (sharpnessBoundedSlowThreshold w)
    (fun n => (sharpnessBoundedSlowLevel_pos w n).le) (sharpnessBoundedSlowLevel_lt w)
    (fun _ => zero_le_one) hL hRate hx
    (Eventually.of_forall (sharpnessBoundedSlowThreshold_le_sqrt w)) hBalance

/-- The raw standardized multiplier tail has the same conditional limit
at the slow-factor threshold, in probability under the actual sample law. -/
theorem tendsto_activationBoundedSlow_rawMultiplierRatio {w : ℕ → ℝ} {ε : ℝ}
    (hw : Tendsto w atTop atTop)
    (hSmall : Tendsto (fun n => w n / ((n + 2 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) atTop (𝓝 0))
    (hε : 0 < ε) :
    let L := sharpnessBoundedSlowLevel w
    let x := sharpnessBoundedSlowThreshold w
    let p := activationVariantProbability L
    let hp (n : ℕ) : p n < 1 := activationVariantProbability_lt_one (sharpnessBoundedSlowLevel_lt w n)
    Tendsto (fun n => (activationSampleLaw (n + 2) ⌊Real.exp (L n)⌋₊ (p n) (hp n).le).real
      {s | ε < |(multiplierLaw false true (fun i => activationSampleRows (p n) 1 i s)).real
        (oneSidedMaximumRectangle ⌊Real.exp (L n)⌋₊ (x n)).carrierᶜ /
          normalSurvival (x n) - Real.exp (Real.sqrt (2 / Real.pi))|}) atTop (𝓝 0) := by
  intro L x p hp
  obtain ⟨hL, hRate, _, hx, _⟩ := sharpnessBoundedSlowScale_limits hw hSmall
  let L' := fun n : ℕ => L (n - 2)
  let x' := fun n : ℕ => x (n - 2)
  let p' := fun n : ℕ => p (n - 2)
  have hp' (n : ℕ) : p' n < 1 := hp (n - 2)
  have hCut (n : ℕ) : x n ^ 2 ≤ L n := by
    have hx₀ : 0 ≤ x n := div_nonneg (by positivity)
      (zero_le_one.trans (sharpnessBoundedSlow_factor_bounds w n).1)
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
  have hRate' : Tendsto (fun n => L' n / (n : ℝ)) atTop (𝓝 0) := by
    apply (hRate.comp (tendsto_sub_atTop_nat 2)).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn, L', L]
  have hBalance' : Tendsto (fun n => x' n * (1 : ℝ) * L' n / Real.sqrt (n : ℝ))
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have h := sharpnessBoundedSlowBalance w (n - 2)
    rw [Nat.sub_add_cancel hn] at h
    simpa only [x', L', x, L, mul_one] using h.symm
  have h := activationRawMultiplierTail_ratio_tendsto_of_threshold (fun n => (hp' n).le)
    (fun n => (sharpnessBoundedSlowLevel_pos w (n - 2)).le) (fun _ => zero_le_one)
    (Eventually.of_forall fun n => activationSigma_pos (hp' n) 1)
    (hL.comp (tendsto_sub_atTop_nat 2)) (hx.comp (tendsto_sub_atTop_nat 2))
    (Eventually.of_forall fun n => hCut (n - 2)) hMeanEq hRate' hBalance' hε
  simpa only [Function.comp_apply, L', x', p', Nat.add_sub_cancel, one_mul]
    using h.comp (tendsto_add_atTop_nat 2)

end

end ModerateDeviations
