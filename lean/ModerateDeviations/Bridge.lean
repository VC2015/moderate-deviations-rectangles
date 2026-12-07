import ModerateDeviations.Root
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ModerateDeviations

open MeasureTheory

/-- The two moments of the conditional replicated no-exit probability control
the mean-square error used in Appendix E. -/
theorem bridge_second_moment_bound {m₁ m₂ t ε : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₁ : |m₁ - t| ≤ ε) (h₂ : |m₂ - t ^ 2| ≤ ε) :
    m₂ - 2 * t * m₁ + t ^ 2 ≤ 3 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₁
  have hLow : 2 * t * (-ε) ≤ 2 * t * (m₁ - t) :=
    mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 (by positivity)
  have hScale : t * ε ≤ ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht₁ hε
  nlinarith only [hLow, hScale, (abs_le.mp h₂).2]

/-- Conditional bridge after the first- and second-moment comparisons in
Appendix E. The hypotheses concern the moments over samples of the conditional
product survival probability, with the multipliers already integrated out. -/
theorem bridge_relative_of_power_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {pHat : Ω → ℝ}
    (hMeas : Measurable pHat) (hRange : ∀ ω, 0 ≤ pHat ω ∧ pHat ω ≤ 1)
    {p ε δ : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hFirst : |(∫ ω, (1 - pHat ω) ^ replicationCount p ∂μ) -
      (1 - p) ^ replicationCount p| ≤ δ)
    (hSecond : |(∫ ω, (1 - pHat ω) ^ (2 * replicationCount p) ∂μ) -
      (1 - p) ^ (2 * replicationCount p)| ≤ δ) :
    μ.real {ω | ε < |pHat ω / p - 1|} ≤ 768 * δ / ε ^ 2 := by
  let k := replicationCount p
  let S : Ω → ℝ := fun ω => (1 - pHat ω) ^ k
  let t := (1 - p) ^ k
  have hPow (x : ℝ) : x ^ (2 * k) = (x ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have hSecond' : |(∫ ω, S ω ^ 2 ∂μ) - t ^ 2| ≤ δ := by
    change |(∫ ω, (1 - pHat ω) ^ (2 * k) ∂μ) - (1 - p) ^ (2 * k)| ≤ δ at hSecond
    simpa only [hPow, S, t] using hSecond
  have hUnitPow {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) : x ^ n ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hx hx₁ n
  have ht : 0 ≤ t := pow_nonneg (sub_nonneg.mpr hp₁) _
  have ht₁ : t ≤ 1 := hUnitPow (sub_nonneg.mpr hp₁) (by linarith) k
  have hS₀ (ω : Ω) : 0 ≤ S ω := pow_nonneg (sub_nonneg.mpr (hRange ω).2) _
  have hS₁ (ω : Ω) : S ω ≤ 1 :=
    hUnitPow (sub_nonneg.mpr (hRange ω).2) (by linarith [(hRange ω).1]) k
  have hMS : Measurable S := (measurable_const.sub hMeas).pow_const _
  have hI (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ ω, ‖f ω‖ ≤ 1) : Integrable f μ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hIS : Integrable S μ := hI S hMS (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hS₀ ω)]
    exact hS₁ ω)
  have hIS₂ : Integrable (fun ω => S ω ^ 2) μ := hI _ (hMS.pow_const 2) (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hUnitPow (hS₀ ω) (hS₁ ω) 2)
  let f : Ω → ℝ := fun ω => (S ω - t) ^ 2
  have hPoly : f = fun ω => S ω ^ 2 - 2 * t * S ω + t ^ 2 := by
    funext ω
    dsimp [f]
    ring
  have hLinear := hIS.const_mul (2 * t)
  have hIf : Integrable f μ := by
    rw [hPoly]
    exact (hIS₂.sub hLinear).add (integrable_const (t ^ 2))
  have hIntegral : (∫ ω, f ω ∂μ) ≤ 3 * δ := by
    have hSubInt : Integrable (fun ω => S ω ^ 2 - 2 * t * S ω) μ := hIS₂.sub hLinear
    have hSum : (∫ ω, S ω ^ 2 - 2 * t * S ω + t ^ 2 ∂μ) =
        (∫ ω, S ω ^ 2 - 2 * t * S ω ∂μ) + (∫ _ : Ω, t ^ 2 ∂μ) :=
      integral_add hSubInt (integrable_const _)
    have hDiff : (∫ ω, S ω ^ 2 - 2 * t * S ω ∂μ) =
        (∫ ω, S ω ^ 2 ∂μ) - (∫ ω, 2 * t * S ω ∂μ) :=
      integral_sub hIS₂ hLinear
    rw [hPoly, hSum, hDiff, integral_const_mul, integral_const,
      measureReal_univ_eq_one, one_smul]
    exact bridge_second_moment_bound ht ht₁ hFirst hSecond'
  have hSubset : {ω | ε < |pHat ω / p - 1|} ⊆ {ω | (ε / 16) ^ 2 ≤ f ω} := by
    intro ω hω
    have hCopies : ε / 16 < |S ω - t| := by
      by_contra hSmall
      have hroot := root hp hp₁ (hRange ω).1 (hRange ω).2
        (show ε / 16 ≤ 1 / 8 by linarith) (le_of_not_gt hSmall)
      change ε < |pHat ω / p - 1| at hω
      linarith
    change (ε / 16) ^ 2 ≤ (S ω - t) ^ 2
    rw [← sq_abs (S ω - t)]
    exact pow_le_pow_left₀ (by positivity) hCopies.le 2
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => show 0 ≤ f ω from sq_nonneg _) hIf ((ε / 16) ^ 2)
  calc
    _ ≤ μ.real {ω | (ε / 16) ^ 2 ≤ f ω} := measureReal_mono hSubset
    _ ≤ (3 * δ) / (ε / 16) ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < (ε / 16) ^ 2)).mpr
      rw [mul_comm]
      exact hMarkov.trans hIntegral
    _ = 768 * δ / ε ^ 2 := by field_simp [hε.ne'] <;> ring

end ModerateDeviations
