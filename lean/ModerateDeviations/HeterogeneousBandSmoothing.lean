import ModerateDeviations.HeterogeneousBandCount
import ModerateDeviations.HeterogeneousGroupedScores

/-! The smoothing loss from a near-face count and an integrated energy bound. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- The same energy bound applies to every group, so the probability of a
softmax overshoot has no factor for the number of groups. -/
theorem groupedInnerScore_overshoot_measure_le_of_band_count
    {Ω C : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (group : C → Finset (Fin d)) (hGroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (x : Ω → Vector d) {K : Set Ω} (hK : MeasurableSet K)
    (v : Ω → ℝ) (hv : IntegrableOn v K μ) (hv₀ : ∀ ω ∈ K, 0 ≤ v ω)
    {A temp s u : ℝ} (hA : 0 < A) (hTemp : 2 * A ≤ temp) (hu : 0 < u)
    (hDef : ∀ ω ∈ K, ∀ c j, j ∈ group c →
      replacementScore (sign c j * x ω j) - replacementScore (bound c j) ≤ s)
    (hEnergy : (∫ ω in K, v ω ∂μ) ≤ 2 * μ.real K * Real.log (1 / μ.real K))
    (hCount : ∀ ω ∈ K, ∀ c r, 0 ≤ r →
      (((group c).filter (fun j => s - (replacementScore (sign c j * x ω j) -
        replacementScore (bound c j)) ≤ r)).card : ℝ) ≤
          Real.exp (A * (1 + r + v ω + Real.log (1 / μ.real K)))) :
    μ.real {ω | ω ∈ K ∧ ∃ c, s + u < groupedInnerScore (group c) (sign c) (bound c) (x ω) temp} ≤
      (1 + 4 * A) / (temp * u) := by
  let p := μ.real K
  let E : Set Ω := {ω | ω ∈ K ∧ ∃ c,
    s + u < groupedInnerScore (group c) (sign c) (bound c) (x ω) temp}
  have hT : 0 < temp := by linarith only [hA, hTemp]
  have htu := mul_pos hT hu
  have hE : E ⊆ K := fun _ h => h.1
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have hp₁ : p ≤ 1 := measureReal_le_one
  by_cases hp : 0 < p
  · let ell := Real.log (1 / p)
    let f : Ω → ℝ := fun ω => Real.log 2 + A * (1 + v ω + ell)
    have hpInv : 1 ≤ 1 / p := (le_div_iff₀ hp).mpr (by simpa only [one_mul] using hp₁)
    have hell : 0 ≤ ell := Real.log_nonneg hpInv
    have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog₂' : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hEntropy : p * ell ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hp)) hp₀
      have hInv : p * (1 / p - 1) = 1 - p := by field_simp
      rw [hInv] at h
      exact h.trans (sub_le_self _ hp₀)
    have hf₀ : 0 ≤ᵐ[μ.restrict K] f := (ae_restrict_mem hK).mono fun ω hω => by
      have h := hv₀ ω hω
      dsimp only [f]
      positivity
    have hV₁ : Integrable (fun ω => 1 + v ω) (μ.restrict K) := (integrable_const _).add hv
    have hV : Integrable (fun ω => 1 + v ω + ell) (μ.restrict K) := hV₁.add (integrable_const _)
    have hf : Integrable f (μ.restrict K) := (integrable_const _).add (hV.const_mul A)
    have hSub : E ⊆ {ω | temp * u ≤ f ω} := by
      rintro ω ⟨hω, c, hc⟩
      let z (j : Fin d) := replacementScore (sign c j * x ω j) - replacementScore (bound c j)
      let S := groupedScoreSum (group c) (sign c) (bound c) (x ω) temp
      have hS : 0 < S := groupedScoreSum_pos (hGroup c) _ _ _ _
      have hTerm : (∑ j ∈ group c, Real.exp (-(temp * (s - z j)))) =
          Real.exp (-(temp * s)) * S := by
        unfold S groupedScoreSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Real.exp_add]
        congr 1
        change -(temp * (s - z j)) = -(temp * s) + temp * z j
        ring
      have hSum := heterogeneous_softmax_le_of_band_count (group c) (fun j => s - z j) hA hTemp
        (fun j hj => sub_nonneg.mpr (hDef ω hω c j hj)) (hCount ω hω c)
      rw [hTerm] at hSum
      have hLog := Real.log_le_log (mul_pos (Real.exp_pos _) hS) hSum
      rw [Real.log_mul (Real.exp_ne_zero _) hS.ne', Real.log_exp,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hLog
      have hc' : (s + u) * temp < Real.log S := (lt_div_iff₀ hT).mp hc
      change temp * u ≤ Real.log 2 + A * (1 + v ω + ell)
      nlinarith only [hc', hLog]
    have hRest : (μ.restrict K).real E = μ.real E := by
      rw [Measure.real, Measure.restrict_apply' hK,
        Set.inter_eq_left.mpr hE]
      rfl
    have hMarkov := mul_meas_ge_le_integral_of_nonneg hf₀ hf (temp * u)
    apply (le_div_iff₀ htu).mpr
    rw [mul_comm, ← hRest]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hSub) htu.le).trans (hMarkov.trans ?_)
    change (∫ ω in K, Real.log 2 + A * (1 + v ω + ell) ∂μ) ≤ _
    have hIntegral : (∫ ω in K, Real.log 2 + A * (1 + v ω + ell) ∂μ) =
        p * Real.log 2 + A * (p + (∫ ω in K, v ω ∂μ) + p * ell) := by
      rw [integral_add (integrable_const _) (hV.const_mul A), integral_const_mul,
        integral_add hV₁ (integrable_const _), integral_add (integrable_const _) hv]
      simp only [setIntegral_const, smul_eq_mul, mul_one, p]
    have hEnergy' : (∫ ω in K, v ω ∂μ) ≤ 2 := by
      calc
        _ ≤ 2 * (p * ell) := hEnergy.trans_eq (by dsimp [p, ell]; ring)
        _ ≤ _ := by linarith only [hEntropy]
    have hLogP : p * Real.log 2 ≤ 1 := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp₁ hlog₂).trans
        (show 1 * Real.log 2 ≤ 1 by simpa only [one_mul] using hlog₂')
    rw [hIntegral]
    calc
      _ ≤ 1 + A * (1 + 2 + 1) := add_le_add
        hLogP
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp₁ hEnergy') hEntropy) hA.le)
      _ = _ := by ring
  · have hZero : p = 0 := le_antisymm (not_lt.mp hp) hp₀
    change μ.real E ≤ _
    rw [show μ.real E = 0 from le_antisymm ((measureReal_mono hE).trans_eq hZero) measureReal_nonneg]
    positivity

end

end ModerateDeviations
