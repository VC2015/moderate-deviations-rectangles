import ModerateDeviations.SharpnessActivation

/-!
# The scalar Bernoulli-shock sample

The dimension-one sharpness construction adds a centered Bernoulli shock to
an independent fair sign and normalizes by the exact population deviation.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators ENNReal Topology
open Filter

noncomputable section

/-- Scalar unstandardized observation in the Bernoulli-shock sample. -/
def scalarShock (p A : ℝ) (s : ActivationRowState 1) : ℝ :=
  activationSign (s.2 0) + A * ((if s.1 then 1 else 0) - p)

/-- Population standard deviation of the additive shock observation. -/
def scalarShockSigma (p A : ℝ) : ℝ :=
  Real.sqrt (1 + A ^ 2 * p * (1 - p))

theorem one_le_scalarShockSigma {p A : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    1 ≤ scalarShockSigma p A := by
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ scalarShockSigma p A := Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg A) hp₀)
        (sub_nonneg.mpr hp₁)))

private theorem activationProbability_real_le_one {p : ℝ≥0∞} (hp : p ≤ 1) :
    p.toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp

private theorem integral_scalarShock_split {p : ℝ≥0∞} {hp : p ≤ 1}
    (f g : (Fin 2 → Bool) → ℝ) :
    (∫ s : ActivationRowState 1, (if s.1 then f s.2 else g s.2) ∂activationRowLaw 1 p hp) =
      (1 - p.toReal) * (∫ e, g e ∂activationPatternLaw 2) +
        p.toReal * (∫ e, f e ∂activationPatternLaw 2) := by
  unfold activationRowLaw
  rw [integral_prod _ Integrable.of_finite]
  have h (b : Bool) :
      (∫ e : Fin 2 → Bool, (if (b, e).1 then f (b, e).2 else g (b, e).2)
        ∂activationPatternLaw 2) =
        if b then ∫ e, f e ∂activationPatternLaw 2
        else ∫ e, g e ∂activationPatternLaw 2 := by
    cases b <;> simp
  simp_rw [h]
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp [PMF.bernoulli_apply, ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top, smul_eq_mul, add_comm]

private theorem integral_scalarShock_sign (f : ℝ → ℝ) :
    (∫ e : Fin 2 → Bool, f (activationSign (e 0)) ∂activationPatternLaw 2) =
      (f 1 + f (-1)) / 2 := by
  change (∫ e : Fin 2 → Bool, f (activationSign (e 0)) ∂copyMeasure 2
    (PMF.uniformOfFintype Bool).toMeasure) = _
  rw [integral_copy_eval _ _ 0 (f := fun b => f (activationSign b)) (measurable_of_finite _),
    PMF.integral_eq_sum, Fintype.sum_bool]
  norm_num [activationSign, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The four-point formula for integration against one row. -/
theorem integral_scalarShock_eq {p : ℝ≥0∞} (hp : p ≤ 1) (A : ℝ) (f : ℝ → ℝ) :
    (∫ s, f (scalarShock p.toReal A s) ∂activationRowLaw 1 p hp) =
      (1 - p.toReal) * ((f (1 - A * p.toReal) + f (-1 - A * p.toReal)) / 2) +
        p.toReal * ((f (1 + A * (1 - p.toReal)) + f (-1 + A * (1 - p.toReal))) / 2) := by
  have h (s : ActivationRowState 1) :
      f (scalarShock p.toReal A s) =
        if s.1 then f (activationSign (s.2 0) + A * (1 - p.toReal))
        else f (activationSign (s.2 0) - A * p.toReal) := by
    cases hs : s.1 <;> simp [scalarShock, hs, sub_eq_add_neg, mul_neg]
  simp_rw [h]
  rw [integral_scalarShock_split
    (fun e => f (activationSign (e 0) + A * (1 - p.toReal)))
    (fun e => f (activationSign (e 0) - A * p.toReal)),
    integral_scalarShock_sign (fun x => f (x - A * p.toReal)),
    integral_scalarShock_sign (fun x => f (x + A * (1 - p.toReal)))]

theorem integral_scalarShock_centered {p : ℝ≥0∞} (hp : p ≤ 1) (A : ℝ) :
    (∫ s, scalarShock p.toReal A s ∂activationRowLaw 1 p hp) = 0 := by
  change (∫ s, id (scalarShock p.toReal A s) ∂activationRowLaw 1 p hp) = 0
  rw [integral_scalarShock_eq hp A id]
  simp only [id_eq]
  ring

theorem integral_scalarShock_sq {p : ℝ≥0∞} (hp : p ≤ 1) (A : ℝ) :
    (∫ s, scalarShock p.toReal A s ^ 2 ∂activationRowLaw 1 p hp) =
      scalarShockSigma p.toReal A ^ 2 := by
  rw [integral_scalarShock_eq hp A (fun x => x ^ 2)]
  rw [scalarShockSigma, Real.sq_sqrt (by
    have h := mul_nonneg (mul_nonneg (sq_nonneg A) (ENNReal.toReal_nonneg (a := p)))
      (sub_nonneg.mpr (activationProbability_real_le_one hp))
    linarith)]
  ring

/-- The normalized observations, with orientation one or minus one. -/
def scalarShockRows {n : ℕ} (p : ℝ≥0∞) (A u : ℝ) (i : Fin n)
    (s : Fin n → ActivationRowState 1) : Vector 1 :=
  fun _ => u * scalarShock p.toReal A (s i) / scalarShockSigma p.toReal A

theorem scalarShockRows_observations {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : p ≤ 1)
    (A : ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    Observations (activationSampleLaw n 1 p hp) (scalarShockRows p A u) := by
  have hSigma : 0 < scalarShockSigma p.toReal A := lt_of_lt_of_le zero_lt_one
    (one_le_scalarShockSigma ENNReal.toReal_nonneg (activationProbability_real_le_one hp))
  have hMeas (i : Fin n) : Measurable (scalarShockRows p A u i) :=
    measurable_of_finite _
  refine ⟨hn, by decide, hMeas, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_copy_eval n (activationRowLaw 1 p hp)).comp
      (fun _ s _ => u * scalarShock p.toReal A s / scalarShockSigma p.toReal A)
      (fun _ => measurable_of_finite _)
  · intro i j
    change (∫ s, u * scalarShock p.toReal A (s i) / scalarShockSigma p.toReal A
      ∂copyMeasure n (activationRowLaw 1 p hp)) = 0
    rw [integral_copy_eval _ _ i
      (f := fun s : ActivationRowState 1 =>
        u * scalarShock p.toReal A s / scalarShockSigma p.toReal A)
      (measurable_of_finite _), integral_div, integral_const_mul,
      integral_scalarShock_centered hp, mul_zero, zero_div]
  · intro i j
    exact (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp
      (hMeas i)).aestronglyMeasurable).mpr Integrable.of_finite
  · intro j
    have hRow (i : Fin n) :
        (∫ s, scalarShockRows p A u i s j ^ 2 ∂activationSampleLaw n 1 p hp) = 1 := by
      change (∫ s, (u * scalarShock p.toReal A (s i) / scalarShockSigma p.toReal A) ^ 2
        ∂copyMeasure n (activationRowLaw 1 p hp)) = 1
      rw [integral_copy_eval _ _ i
        (f := fun s : ActivationRowState 1 =>
          (u * scalarShock p.toReal A s / scalarShockSigma p.toReal A) ^ 2)
        (measurable_of_finite _)]
      simp_rw [div_pow, mul_pow, hu, one_mul]
      rw [integral_div, integral_scalarShock_sq hp, div_self (pow_ne_zero _ hSigma.ne')]
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hRow, hn₀]

/-- The marginal moment envelope separates shocked rows from the fair-sign bulk. -/
theorem scalarShockRows_integral_rpow_le {n : ℕ} {p : ℝ≥0∞} (hp : p ≤ 1)
    {A u q : ℝ} (hA : 0 ≤ A) (hu : u ^ 2 = 1) (hq : 0 ≤ q) (i : Fin n) (j : Fin 1) :
    (∫ s, |scalarShockRows p A u i s j| ^ q ∂activationSampleLaw n 1 p hp) ≤
      (1 + A * p.toReal) ^ q + p.toReal * (1 + A) ^ q := by
  have hSigma := one_le_scalarShockSigma (A := A)
    ENNReal.toReal_nonneg (activationProbability_real_le_one hp)
  have hAbs : |u| = 1 := by
    have heq := (sq_abs u).trans hu
    nlinarith [abs_nonneg u, mul_nonneg (abs_nonneg u) (abs_nonneg u)]
  change (∫ s, |u * scalarShock p.toReal A (s i) / scalarShockSigma p.toReal A| ^ q
    ∂copyMeasure n (activationRowLaw 1 p hp)) ≤ _
  rw [integral_copy_eval _ _ i
    (f := fun s : ActivationRowState 1 =>
      |u * scalarShock p.toReal A s / scalarShockSigma p.toReal A| ^ q)
    (measurable_of_finite _)]
  calc
    _ ≤ ∫ s, |scalarShock p.toReal A s| ^ q ∂activationRowLaw 1 p hp := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro s
      dsimp only
      rw [abs_div, abs_mul, hAbs, one_mul, abs_of_nonneg (le_trans zero_le_one hSigma)]
      exact Real.rpow_le_rpow (by positivity) (div_le_self (abs_nonneg _) hSigma) hq
    _ = _ := integral_scalarShock_eq hp A (fun x => |x| ^ q)
    _ ≤ _ := by
      have hp₀ : 0 ≤ p.toReal := ENNReal.toReal_nonneg
      have hp₁ := activationProbability_real_le_one hp
      have hb₀ : 0 ≤ A * p.toReal := mul_nonneg hA hp₀
      have hb₁ : 0 ≤ A * (1 - p.toReal) := mul_nonneg hA (sub_nonneg.mpr hp₁)
      have hb₂ : A * (1 - p.toReal) ≤ A :=
        mul_le_of_le_one_right hA (sub_le_self 1 hp₀)
      have hLeftPos : |1 - A * p.toReal| ^ q ≤ (1 + A * p.toReal) ^ q := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hq
        calc
          |1 - A * p.toReal| ≤ |(1 : ℝ)| + |A * p.toReal| := abs_sub _ _
          _ = _ := by rw [abs_one, abs_of_nonneg hb₀]
      have hLeftNeg : |-1 - A * p.toReal| ^ q ≤ (1 + A * p.toReal) ^ q := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hq
        calc
          |-1 - A * p.toReal| ≤ |(-1 : ℝ)| + |A * p.toReal| := abs_sub _ _
          _ = _ := by rw [abs_neg, abs_one, abs_of_nonneg hb₀]
      have hr (x : ℝ) (hx : |x| = 1) :
          |x + A * (1 - p.toReal)| ^ q ≤ (1 + A) ^ q := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hq
        calc
          |x + A * (1 - p.toReal)| ≤ |x| + |A * (1 - p.toReal)| := abs_add_le _ _
          _ ≤ 1 + A := by rw [hx, abs_of_nonneg hb₁]; linarith
      have hm₁ : (1 - p.toReal) *
          ((|1 - A * p.toReal| ^ q + |-1 - A * p.toReal| ^ q) / 2) ≤
          (1 + A * p.toReal) ^ q :=
        (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hp₁)).trans
          (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (sub_le_self 1 hp₀))
      have hm₂ : p.toReal *
          ((|1 + A * (1 - p.toReal)| ^ q + |-1 + A * (1 - p.toReal)| ^ q) / 2) ≤
          p.toReal * (1 + A) ^ q :=
        mul_le_mul_of_nonneg_left (by linarith [hr 1 abs_one, hr (-1) (by norm_num)]) hp₀
      exact add_le_add hm₁ hm₂

/-- The Bernoulli parameter at sample size n. At all large n it is κ/n. -/
def scalarShockProbability (κ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (κ / n))

theorem scalarShockProbability_le_one (κ : ℝ) (n : ℕ) :
    scalarShockProbability κ n ≤ 1 := min_le_left _ _

theorem scalarShockProbability_toReal {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : κ ≤ n) :
    (scalarShockProbability κ n).toReal = κ / n := by
  rw [scalarShockProbability, min_eq_right, ENNReal.toReal_ofReal (by positivity)]
  exact ENNReal.ofReal_le_one.mpr (div_le_one_of_le₀ hn (by positivity))

/-- The shock amplitude, chosen so that the marginal q-moment spent on a
shock is asymptotic to ρ. -/
def scalarShockAmplitude (κ ρ q : ℝ) (n : ℕ) : ℝ :=
  (ρ / κ) ^ (1 / q) * (n : ℝ) ^ (1 / q)

/-- The critical scalar threshold corresponding to the shock amplitude. -/
def scalarShockLevel (κ ρ q : ℝ) (n : ℕ) : ℝ :=
  (κ / ρ) ^ (1 / q) * (n : ℝ) ^ ((q - 2) / (2 * q))

theorem scalarShockAmplitude_mul_level {κ ρ q : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    scalarShockAmplitude κ ρ q n * scalarShockLevel κ ρ q n = Real.sqrt n := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hCoef : (ρ / κ) ^ (1 / q) * (κ / ρ) ^ (1 / q) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show ρ / κ * (κ / ρ) = 1 by field_simp, Real.one_rpow]
  have hPower : 1 / q + (q - 2) / (2 * q) = 1 / 2 := by
    field_simp
    ring
  unfold scalarShockAmplitude scalarShockLevel
  rw [mul_mul_mul_comm, hCoef, one_mul, ← Real.rpow_add hN, hPower, Real.sqrt_eq_rpow]

theorem scalarShockProbability_mul_amplitude_rpow {κ ρ q : ℝ} (hκ : 0 < κ)
    (hρ : 0 < ρ) (hq : 0 < q) {n : ℕ} (hn : κ ≤ n) :
    (scalarShockProbability κ n).toReal * scalarShockAmplitude κ ρ q n ^ q = ρ := by
  have hN : 0 < (n : ℝ) := hκ.trans_le hn
  rw [scalarShockProbability_toReal hκ.le hn, scalarShockAmplitude,
    Real.mul_rpow (show 0 ≤ (ρ / κ) ^ (1 / q) by positivity)
      (show 0 ≤ (n : ℝ) ^ (1 / q) by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ ρ / κ), ← Real.rpow_mul hN.le,
    one_div_mul_cancel hq.ne', Real.rpow_one, Real.rpow_one]
  field_simp
  ring

/-- Every moment bound strictly above one contains a nontrivial Bernoulli-shock
array at the critical threshold. -/
theorem eventually_scalarShockRows_integral_rpow_le {κ ρ q K : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : 1 < q) (hBudget : 1 + ρ < K)
    {u : ℝ} (hu : u ^ 2 = 1) :
    ∀ᶠ n in atTop, ∀ (i : Fin n) (j : Fin 1),
      let p := scalarShockProbability κ n
      (∫ s, |scalarShockRows p (scalarShockAmplitude κ ρ q n) u i s j| ^ q
        ∂activationSampleLaw n 1 p (scalarShockProbability_le_one κ n)) ≤ K := by
  let p := scalarShockProbability κ
  let A := scalarShockAmplitude κ ρ q
  have hq₀ : 0 < q := by linarith
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge : ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) := hN.eventually_ge_atTop κ
  have hA : Tendsto A atTop atTop :=
    ((tendsto_rpow_atTop (one_div_pos.mpr hq₀)).comp hN).const_mul_atTop (by positivity)
  have hSmall : Tendsto (fun n => (p n).toReal * A n) atTop (𝓝 0) := by
    have he := one_div_lt_one_div_of_lt zero_lt_one hq
    simp only [div_one] at he
    have hc := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 1 / q)).comp hN).const_mul
      (κ * (ρ / κ) ^ (1 / q))
    rw [mul_zero] at hc
    refine hc.congr' ?_
    filter_upwards [hLarge] with n hn
    have hN₀ : 0 < (n : ℝ) := hκ.trans_le hn
    change (κ * (ρ / κ) ^ (1 / q)) * (n : ℝ) ^ (-(1 - 1 / q)) =
      (p n).toReal * A n
    rw [show -(1 - 1 / q) = 1 / q - 1 by ring,
      Real.rpow_sub hN₀, Real.rpow_one, scalarShockProbability_toReal hκ.le hn]
    dsimp only [A, scalarShockAmplitude]
    ring
  have hBase₀ : Tendsto (fun n => 1 + A n * (p n).toReal) atTop (𝓝 1) := by
    simpa only [add_zero, mul_comm] using hSmall.const_add 1
  have hBase₁ : Tendsto (fun n => 1 + (A n)⁻¹) atTop (𝓝 1) := by
    simpa using hA.inv_tendsto_atTop.const_add 1
  have hPow (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 1)) :
      Tendsto (fun n => b n ^ q) atTop (𝓝 1) := by
    simpa using (Real.continuousAt_rpow_const 1 q (Or.inl (by norm_num))).tendsto.comp hb
  have hSum := (hPow _ hBase₀).add ((hPow _ hBase₁).const_mul ρ)
  rw [mul_one] at hSum
  filter_upwards [hLarge, hSum.eventually_lt_const hBudget] with n hn hSumN i j
  have hAn : 0 < A n := by
    have hn₀ : 0 < (n : ℝ) := hκ.trans_le hn
    dsimp [A, scalarShockAmplitude]
    positivity
  apply (scalarShockRows_integral_rpow_le (scalarShockProbability_le_one κ n)
    hAn.le hu hq₀.le i j).trans
  have hEq : (p n).toReal * (1 + A n) ^ q = ρ * (1 + (A n)⁻¹) ^ q := by
    rw [show 1 + A n = A n * (1 + (A n)⁻¹) by
      field_simp
      ring,
      Real.mul_rpow hAn.le (by positivity), ← mul_assoc,
      scalarShockProbability_mul_amplitude_rpow hκ hρ hq₀ hn]
  change (1 + A n * (p n).toReal) ^ q + (p n).toReal * (1 + A n) ^ q ≤ K
  rw [hEq]
  exact hSumN.le

end
end ModerateDeviations
