import ModerateDeviations.TransitionSharedAmplitude

/-! The exact variance and moment comparisons in the shared-amplitude family. -/

namespace ModerateDeviations

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

private theorem sharedAmplitude_rate_div_size_tendsto_zero {R : ℕ → ℝ} {s : ℝ}
    (h : Tendsto R atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => R n / (n : ℝ)) atTop (𝓝 0) := by
  have hBase := h.mul ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
  simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hBase

/-- The Bernoulli marking probability at the printed scale. For initial
indices at which this would be at least one, use probability zero. -/
def sharedAmplitudeMarkProbability (n : ℕ) (B q x : ℝ) : ℝ≥0∞ :=
  let a := sharedAmplitudeRate n B q x / (n : ℝ)
  if a < 1 then ENNReal.ofReal a else 0

theorem sharedAmplitudeMarkProbability_lt_one (n : ℕ) (B q x : ℝ) :
    sharedAmplitudeMarkProbability n B q x < 1 := by
  dsimp only [sharedAmplitudeMarkProbability]
  split_ifs with h
  · exact ENNReal.ofReal_lt_one.mpr h
  · exact zero_lt_one

/-- The marking probability has exactly the expected count specified by
the paper, eventually along any sequence at a finite mark-count scale. -/
theorem sharedAmplitudeMarkProbability_mean_eq {B x : ℕ → ℝ} {q s : ℝ}
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hx : Tendsto x atTop atTop)
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (sharedAmplitudeMarkProbability n (B n) q (x n)).toReal =
        sharedAmplitudeRate n (B n) q (x n) := by
  have h := sharedAmplitude_rate_div_size_tendsto_zero hRate
  filter_upwards [h.eventually_lt_const zero_lt_one, hB, hx.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ)] with n hSmall hBn hX hn
  have hNonneg : 0 ≤ sharedAmplitudeRate n (B n) q (x n) := by
    unfold sharedAmplitudeRate
    positivity
  rw [sharedAmplitudeMarkProbability, if_pos hSmall,
    ENNReal.toReal_ofReal (div_nonneg hNonneg (Nat.cast_nonneg _)),
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

/-- The common population variance tends to one at either the small-rate
or the boundary scale. -/
theorem sharedAmplitude_variance_tendsto_one {B x : ℕ → ℝ} {p : ℕ → ℝ≥0∞}
    {q s t : ℝ} (hx : Tendsto x atTop atTop)
    (hMark : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = sharedAmplitudeRate n (B n) q (x n))
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 s)) :
    Tendsto (fun n => activationVariance (p n) (sharedAmplitudeSpike n t (x n))) atTop (𝓝 1) := by
  have hFirst := sharedAmplitude_rate_div_size_tendsto_zero hRate
  have hRaw := (hRate.mul (hx.inv_tendsto_atTop.pow 2)).mul_const (t ^ 2)
  have hSecond : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n) * t ^ 2 / x n ^ 2)
      atTop (𝓝 0) := by
    simp only [Pi.inv_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at hRaw
    refine hRaw.congr (fun n => ?_)
    rw [inv_pow, div_eq_mul_inv]
    ring
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hFirst).add hSecond
  rw [sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hMark, eventually_gt_atTop (0 : ℕ)] with n hX hn hN
  have h := (eq_div_iff (Nat.cast_pos.mpr hN : (0 : ℝ) < n).ne').2 ((mul_comm _ _).trans hn)
  exact (sharedAmplitude_spike_variance hN (p n) (t := t) hX h).symm

set_option maxHeartbeats 500000 in
/-- The exact normalized row-envelope moment is comparable to B^q at
both scales with constants depending only on the spike amplitude and q. -/
theorem sharedAmplitude_envelopeMoment_comparable {d : ℕ → ℕ} {B x : ℕ → ℝ}
    {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1) {q s t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hx : Tendsto x atTop atTop) (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hMark : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = sharedAmplitudeRate n (B n) q (x n))
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 s)) :
    ∀ᶠ n in atTop,
      (t ^ q / 2) * (B n) ^ q ≤
        (∫ z, ‖sharedAmplitudeNormalizedRow (p n) (sharedAmplitudeSpike n t (x n)) z‖ ^ q
          ∂activationRowLaw (d n) (p n) (hp n).le) ∧
      (∫ z, ‖sharedAmplitudeNormalizedRow (p n) (sharedAmplitudeSpike n t (x n)) z‖ ^ q
          ∂activationRowLaw (d n) (p n) (hp n).le) ≤
        2 * (1 + t ^ q) * (B n) ^ q := by
  let σ := fun n => activationSigma (p n) (sharedAmplitudeSpike n t (x n))
  have hVar := sharedAmplitude_variance_tendsto_one (t := t) hx hMark hRate
  have hSig : Tendsto σ atTop (𝓝 1) := by
    simpa only [σ, activationSigma, Real.sqrt_one] using hVar.sqrt
  have hSigQ : Tendsto (fun n => σ n ^ q) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)).tendsto.comp hSig
  filter_upwards [hSigQ.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
    hSigQ.eventually_le_const (by norm_num : (1 : ℝ) < 2), hx.eventually_gt_atTop 0,
    hB, hD, hMark, eventually_gt_atTop (0 : ℕ)] with n hLo hHi hX hBn hDn hM hN
  have hP := (eq_div_iff (Nat.cast_pos.mpr hN : (0 : ℝ) < n).ne').2 ((mul_comm _ _).trans hM)
  have hT : 0 ≤ sharedAmplitudeSpike n t (x n) := by
    unfold sharedAmplitudeSpike
    positivity
  have hp₁ : (p n).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hp n).le
  have hb : 1 ≤ (B n) ^ q := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hBn hq.le
  have hS := sharedAmplitude_rate_times_spike_rpow (B := B n) (q := q) hN hX ht.le
  have hA : 0 ≤ t ^ q * (B n) ^ q := by positivity
  have hDen : 0 < σ n ^ q := (by norm_num : (0 : ℝ) < 1 / 2).trans hLo
  have hMoment := sharedAmplitudeNormalizedRow_envelopeMoment hDn (p n) (hp n).le
    (sharedAmplitudeSpike n t (x n)) q (activationSigma_pos (hp n) _)
  rw [abs_of_nonneg hT, show (p n).toReal * sharedAmplitudeSpike n t (x n) ^ q = t ^ q * (B n) ^ q by
    rw [hP]; exact hS] at hMoment
  have hLo' : t ^ q * (B n) ^ q ≤ 1 - (p n).toReal + t ^ q * (B n) ^ q :=
    le_add_of_nonneg_left (sub_nonneg.mpr hp₁)
  have hHi' : 1 - (p n).toReal + t ^ q * (B n) ^ q ≤ (1 + t ^ q) * (B n) ^ q := by
    rw [add_mul, one_mul]
    linarith only [hb, ENNReal.toReal_nonneg (a := p n)]
  constructor
  · rw [hMoment, div_mul_eq_mul_div]
    change (t ^ q * (B n) ^ q) / 2 ≤
      (1 - (p n).toReal + t ^ q * (B n) ^ q) / (σ n ^ q)
    exact (div_le_div_of_nonneg_left hA hDen hHi).trans
      (div_le_div_of_nonneg_right hLo' hDen.le)
  · rw [hMoment]
    change (1 - (p n).toReal + t ^ q * (B n) ^ q) / (σ n ^ q) ≤ _
    calc
      _ ≤ ((1 + t ^ q) * (B n) ^ q) / (σ n ^ q) := div_le_div_of_nonneg_right hHi' hDen.le
      _ ≤ ((1 + t ^ q) * (B n) ^ q) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hLo.le
      _ = _ := by ring

end

end ModerateDeviations
