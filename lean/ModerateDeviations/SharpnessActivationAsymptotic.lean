import ModerateDeviations.SharpnessActivation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The finite-envelope budgets for the sharpness construction in Appendix C.2. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT
open scoped ENNReal Topology

noncomputable section

/-- The activation exponent for the finite-envelope construction. -/
def activationSharpnessExponent (q : ℝ) : ℝ := (q - 2) / (3 * q - 2)

private theorem activationSharpnessExponent_bounds {q : ℝ} (hq : 2 < q) :
    0 < activationSharpnessExponent q ∧ activationSharpnessExponent q < 1 := by
  unfold activationSharpnessExponent
  have hd : 0 < 3 * q - 2 := by linarith
  exact ⟨div_pos (sub_pos.mpr hq) hd, (div_lt_one hd).mpr (by linarith)⟩

/-- The activation probability is the finite-envelope scale divided by sample size. -/
def activationSharpnessProbability (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) ^ (activationSharpnessExponent q - 1))

theorem activationSharpnessProbability_le_one {q : ℝ} (hq : 2 < q) (n : ℕ) :
    activationSharpnessProbability n q ≤ 1 := by
  have he : activationSharpnessExponent q - 1 < 0 :=
    sub_neg.mpr (activationSharpnessExponent_bounds hq).2
  unfold activationSharpnessProbability
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow he.ne]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn' he.le

theorem activationSharpnessProbability_eq_quotient {n : ℕ} (hn : 0 < n) (q : ℝ) :
    (activationSharpnessProbability n q).toReal =
      (n : ℝ) ^ activationSharpnessExponent q / (n : ℝ) := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold activationSharpnessProbability
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn₀.le _), Real.rpow_sub hn₀, Real.rpow_one]

theorem activationSharpnessProbability_tendsto_zero {q : ℝ} (hq : 2 < q) :
    Tendsto (fun n => (activationSharpnessProbability n q).toReal) atTop (𝓝 0) := by
  have he : 0 < 1 - activationSharpnessExponent q :=
    sub_pos.mpr (activationSharpnessExponent_bounds hq).2
  have h := (tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hExp : -(1 - activationSharpnessExponent q) = activationSharpnessExponent q - 1 := by ring
  simpa only [Function.comp_apply, hExp, activationSharpnessProbability,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h

private theorem activationSharpnessProbability_strict {q : ℝ} (hq : 2 < q) {n : ℕ}
    (hn : 2 ≤ n) : 0 < (activationSharpnessProbability n q).toReal ∧
      activationSharpnessProbability n q < 1 := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ := zero_lt_one.trans hn₁
  have hNeg := sub_neg.mpr (activationSharpnessExponent_bounds hq).2
  have h : (n : ℝ) ^ (activationSharpnessExponent q - 1) < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow_of_neg zero_lt_one hn₁ hNeg
  unfold activationSharpnessProbability
  exact ⟨by rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn₀.le _)]; positivity,
    by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h⟩

/-- The row normalization and its exact qth envelope moment have the limits
claimed for the finite-envelope sharpness construction. -/
theorem activationSharpness_envelope_tendsto {d : ℕ → ℕ} {q κ : ℝ}
    (hq : 2 < q) (hκ : 0 ≤ κ) (hd : ∀ᶠ n in atTop, 0 < d n) :
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n =>
      ∫ s : ActivationRowState (d n), ‖activationNormalizedRow (p n) (a n) s‖ ^ q
        ∂activationRowLaw (d n) (p n) (activationSharpnessProbability_le_one hq n))
      atTop (𝓝 (1 + κ ^ q)) := by
  intro p a
  have hq₀ : 0 < q := by linarith only [hq]
  have he : 0 < 1 - 2 / q := sub_pos.mpr ((div_lt_one hq₀).mpr hq)
  have hπ : Tendsto (fun n => (p n).toReal) atTop (𝓝 0) :=
    activationSharpnessProbability_tendsto_zero hq
  have hSmall : Tendsto (fun n => κ ^ 2 * (p n).toReal ^ (1 - 2 / q)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow he.ne', mul_zero] using
      (hπ.rpow_const (Or.inr he.le)).const_mul (κ ^ 2)
  have hVar : Tendsto (fun n => activationVariance (p n) (a n)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hπ).add hSmall
    rw [sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hπ₀ : 0 < (p n).toReal := (activationSharpnessProbability_strict hq hn).1
    have hpow : (p n).toReal * (a n) ^ 2 = κ ^ 2 * (p n).toReal ^ (1 - 2 / q) := by
      dsimp only [a]
      rw [mul_pow, ← Real.rpow_two ((p n).toReal ^ (-(1 / q))), ← Real.rpow_mul hπ₀.le]
      calc
        _ = κ ^ 2 * ((p n).toReal ^ (1 : ℝ) * (p n).toReal ^ (-(1 / q) * 2)) := by
          rw [Real.rpow_one]; ring
        _ = _ := by
          rw [← Real.rpow_add hπ₀]
          congr 2
          ring
    unfold activationVariance
    rw [hpow]
  have hSigma : Tendsto (fun n => activationSigma (p n) (a n)) atTop (𝓝 1) := by
    simpa only [activationSigma, Real.sqrt_one] using hVar.sqrt
  have hDen : Tendsto (fun n => activationSigma (p n) (a n) ^ q) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hSigma.rpow_const (Or.inl one_ne_zero)
  have hNum : Tendsto (fun n => 1 - (p n).toReal + κ ^ q) atTop (𝓝 (1 + κ ^ q)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hπ).add_const (κ ^ q)
  have h := hNum.div hDen one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hd, eventually_ge_atTop (2 : ℕ)] with n hdn hn
  obtain ⟨hπ₀, hp₁⟩ := activationSharpnessProbability_strict hq hn
  exact (activationNormalizedRow_integral_rpow_envelope hdn (p n)
    (activationSharpnessProbability_le_one hq n) hq₀ hκ hπ₀
      (activationSigma_pos hp₁ _)).symm

/-- The exact balance between the activation amplitude and the rare threshold. -/
theorem activationSharpness_threshold_balance {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 2 < q)
    (κ : ℝ) :
    let L := (n : ℝ) ^ activationSharpnessExponent q
    let a := κ * (activationSharpnessProbability n q).toReal ^ (-(1 / q))
    Real.sqrt L * a * L / Real.sqrt (n : ℝ) = κ := by
  let b := activationSharpnessExponent q
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq₀ : 0 < q := by linarith
  have hden : 0 < 3 * q - 2 := by linarith
  have hExp : b * (1 / 2) + (b - 1) * (-(1 / q)) + b - 1 / 2 = 0 := by
    dsimp [b, activationSharpnessExponent]
    field_simp [hq₀.ne', hden.ne']
    ring
  simp only [activationSharpnessProbability, ENNReal.toReal_ofReal (Real.rpow_nonneg hn₀.le _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le]
  change (n : ℝ) ^ (b * (1 / 2)) * (κ * (n : ℝ) ^ ((b - 1) * (-(1 / q)))) *
    (n : ℝ) ^ b / (n : ℝ) ^ (1 / 2 : ℝ) = κ
  calc
    _ = κ * (((n : ℝ) ^ (b * (1 / 2)) * (n : ℝ) ^ ((b - 1) * (-(1 / q))) *
        (n : ℝ) ^ b) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = κ * (n : ℝ) ^ (b * (1 / 2) + (b - 1) * (-(1 / q)) + b - 1 / 2) := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, Real.rpow_sub hn₀]
    _ = κ := by rw [hExp, Real.rpow_zero, mul_one]

/-- Every row of the actual independent sample eventually meets the fixed
envelope moment bound of the sharpness example. -/
theorem eventually_activationSharpness_sample_moment_le
    {d : ℕ → ℕ} {q κ K : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) (hK : 1 + κ ^ q < K)
    (hd : ∀ᶠ n in atTop, 0 < d n) :
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    ∀ᶠ n in atTop, ∀ i : Fin n,
      (∫ s, ‖activationSampleRows (p n) (a n) i s‖ ^ q
        ∂activationSampleLaw n (d n) (p n) (activationSharpnessProbability_le_one hq n)) ≤ K := by
  intro p a
  have hBound := (activationSharpness_envelope_tendsto hq hκ hd).eventually_le_const hK
  filter_upwards [hBound, hd, eventually_ge_atTop (2 : ℕ)] with n hB hdn hn
  intro i
  obtain ⟨hπ₀, hπ₁⟩ := activationSharpnessProbability_strict hq hn
  have hσ := activationSigma_pos hπ₁ (a n)
  have hq₀ : 0 < q := by linarith
  rw [activationSample_integral_rpow_envelope hdn (p n)
    (activationSharpnessProbability_le_one hq n) hq₀ hκ hπ₀ hσ i,
    ← activationNormalizedRow_integral_rpow_envelope hdn (p n)
      (activationSharpnessProbability_le_one hq n) hq₀ hκ hπ₀ hσ]
  exact hB

end

end ModerateDeviations
