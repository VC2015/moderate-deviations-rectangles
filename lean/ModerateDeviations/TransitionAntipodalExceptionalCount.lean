import ModerateDeviations.TransitionAntipodalScale

/-! Superpolynomial control of the exceptional activation counts in the
nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Filter
open scoped ENNReal Topology

noncomputable section

/-- The bad activation event under the actual sign and indicator product law
is eventually smaller than every fixed inverse power of the sample size. -/
theorem antipodalCount_exception_eventually_le_rpow {ν : ℝ} (hν : 0 < ν)
    (hp : ∀ n : ℕ, antipodalActivationProbability n ν ≤ 1) (m : ℕ → ℕ) (J : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (activationSampleLaw n (m n) (antipodalActivationProbability n ν) (hp n)).real
        {s | Real.log (n : ℝ) < (activationSampleCount s : ℝ)} ≤ (n : ℝ) ^ (-J) := by
  let L (n : ℕ) := Real.log (n : ℝ)
  let a (n : ℕ) := L n / ν
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atTop := by
    simpa only [a, div_eq_mul_inv, mul_comm] using hL.const_mul_atTop (inv_pos.mpr hν)
  have hLog : Tendsto (fun n => Real.log (a n)) atTop atTop := Real.tendsto_log_atTop.comp ha
  filter_upwards [ha.eventually_ge_atTop 1, hL.eventually_gt_atTop 0,
    hLog.eventually_ge_atTop (J + 1), eventually_gt_atTop (0 : ℕ)] with n haₙ hLn hAn hN
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hN
  have hpMean : (n : ℝ) * (antipodalActivationProbability n ν).toReal = ν := by
    rw [antipodalActivationProbability_toReal n hν.le]
    field_simp [hn.ne']
  have haν : a n * ν = L n := div_mul_cancel₀ _ hν.ne'
  have hCher := activationSampleCount_chernoff_le (n := n) (d := m n) (antipodalActivationProbability n ν) (hp n) haₙ
  rw [hpMean, haν] at hCher
  have hSub : {s : Fin n → ActivationRowState (m n) | Real.log (n : ℝ) < (activationSampleCount s : ℝ)} ⊆
      {s | L n ≤ (activationSampleCount s : ℝ)} := by
    intro s hs
    change L n < (activationSampleCount s : ℝ) at hs
    change L n ≤ (activationSampleCount s : ℝ)
    exact hs.le
  calc
    (activationSampleLaw n (m n) (antipodalActivationProbability n ν) (hp n)).real
        {s | Real.log (n : ℝ) < (activationSampleCount s : ℝ)} ≤ (activationSampleLaw n (m n) (antipodalActivationProbability n ν) (hp n)).real
        {s | L n ≤ (activationSampleCount s : ℝ)} :=
      measureReal_mono hSub
    _ ≤ Real.exp (-(a n * Real.log (a n) - a n + 1) * ν) := hCher
    _ ≤ Real.exp (-(L n * J)) := by
      apply Real.exp_le_exp.mpr
      have hC := mul_le_mul_of_nonneg_left hAn hLn.le
      rw [← haν] at hC ⊢
      nlinarith only [hC, hν]
    _ = (n : ℝ) ^ (-J) := by
      rw [Real.rpow_def_of_pos hn]
      unfold L
      congr 1
      ring

/-- The first moment of the centered count restricted to the same bad event
also decays faster than any fixed inverse power. -/
theorem antipodalCount_exception_integral_eventually_le_rpow {ν : ℝ} (hν : 0 < ν)
    (hν₁ : ν ≤ 1) (hp : ∀ n : ℕ, antipodalActivationProbability n ν ≤ 1) (m : ℕ → ℕ) (J : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (∫ s in {s | Real.log (n : ℝ) < (activationSampleCount s : ℝ)},
        |(activationSampleCount s : ℝ) - ν|
          ∂activationSampleLaw n (m n) (antipodalActivationProbability n ν) (hp n)) ≤ 2 * (n : ℝ) ^ (-J) := by
  filter_upwards [antipodalCount_exception_eventually_le_rpow hν hp m (J + 1),
    eventually_ge_atTop (1 : ℕ)] with n hMass hn
  let μ := activationSampleLaw n (m n) (antipodalActivationProbability n ν) (hp n)
  let E : Set (Fin n → ActivationRowState (m n)) := {s | Real.log (n : ℝ) < (activationSampleCount s : ℝ)}
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hAbs (s : Fin n → ActivationRowState (m n)) : |(activationSampleCount s : ℝ) - ν| ≤ 2 * (n : ℝ) := by
    have hCount : (activationSampleCount s : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le (s := Finset.univ) (p := fun i => (s i).1 = true)).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
    calc
      _ ≤ |(activationSampleCount s : ℝ)| + |ν| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hν]; linarith
  have hI : Integrable (fun s : Fin n → ActivationRowState (m n) => |(activationSampleCount s : ℝ) - ν|) (μ.restrict E) :=
    Integrable.of_finite
  change (∫ s in E, |(activationSampleCount s : ℝ) - ν| ∂μ) ≤ _
  calc
    _ ≤ ∫ _ in E, (2 * (n : ℝ)) ∂μ := integral_mono hI (integrable_const _) hAbs
    _ = 2 * (n : ℝ) * μ.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-(J + 1)) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by
      rw [mul_assoc]
      nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      congr 2
      ring

end

end ModerateDeviations
