import ModerateDeviations.ContrastConcentration
import ModerateDeviations.SubWeibullCenteredSums

/-! Discharge the scalar concentration input for the manuscript's Eq. (3.2). -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

private theorem reduced_exponential_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hInt : Integrable (fun ω => Real.exp (|Y ω| ^ b)) μ)
    (hBound : (∫ ω, Real.exp (|Y ω| ^ b) ∂μ) ≤ 2) :
    Integrable (fun ω => Real.exp (|Y ω| ^ a)) μ ∧
      (∫ ω, Real.exp (|Y ω| ^ a) ∂μ) ≤ 2 * Real.exp 1 := by
  have hPoint (x : ℝ) : |x| ^ a ≤ 1 + |x| ^ b := by
    by_cases hx : 1 ≤ |x|
    · exact (Real.rpow_le_rpow_of_exponent_le hx hab).trans (le_add_of_nonneg_left zero_le_one)
    · have hpow := Real.rpow_le_rpow (abs_nonneg x) (le_of_not_ge hx) ha
      rw [Real.one_rpow] at hpow
      exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) b))
  have hExp (ω : Ω) : Real.exp (|Y ω| ^ a) ≤ Real.exp 1 * Real.exp (|Y ω| ^ b) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hPoint _)
  have hD := hInt.const_mul (Real.exp 1)
  have hMeas : Measurable (fun ω => Real.exp (|Y ω| ^ a)) := by fun_prop
  have hI := hD.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hExp ω)
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ ω, Real.exp 1 * Real.exp (|Y ω| ^ b) ∂μ := integral_mono_ae hI hD (ae_of_all _ hExp)
    _ = _ := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

/-- A single constant for the scalar raw second-moment and squared sample
mean bounds. The Orlicz exponent ranges over all `γ ≥ 1`. -/
def subWeibullContrastConstant (K : ℝ) : ℝ :=
  let C := subWeibullSumConstant (2 * Real.exp 1)
  K ^ 2 * (3 * C + 9 * C ^ 2)

private theorem subWeibullContrastConstant_nonneg (K : ℝ) : 0 ≤ subWeibullContrastConstant K := by
  unfold subWeibullContrastConstant subWeibullSumConstant
  positivity

/-- The one-dimensional concentration estimate used in Eq. (3.2) follows
from the stated Orlicz moment and the independent scalar sum estimate. -/
theorem subWeibullContrastConcentrationInput_of_orlicz {K γ : ℝ} (hK : 0 < K) (hγ : 1 ≤ γ) :
    SubWeibullContrastConcentrationInput K γ (subWeibullContrastConstant K) := by
  intro Ω _ μ _ n Z hn hZ hInd hCenter _hLp hVariance hOrlicz t ht htN
  let W : Fin n → Ω → ℝ := fun i ω => Z i ω / K
  let U : Fin n → Ω → ℝ := fun i ω => (W i ω) ^ 2
  let r := min (γ / 2) 1
  let M := 2 * Real.exp 1
  let C := subWeibullSumConstant M
  let A := subWeibullContrastConstant K
  let ρ := Real.sqrt (t / (n : ℝ))
  let J := ρ + t ^ (2 / γ) / (n : ℝ)
  have hnNat : 0 < n := by omega
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hnNat
  have ht₀ : 0 < t := by linarith only [ht]
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have hC : 0 ≤ C := by dsimp [C, subWeibullSumConstant]; positivity
  have hAmean : (3 * K * C) ^ 2 ≤ A := by
    change (3 * K * C) ^ 2 ≤ K ^ 2 * (3 * C + 9 * C ^ 2)
    nlinarith only [mul_nonneg (sq_nonneg K) hC]
  have hAsq : K ^ 2 * (3 * C) ≤ A := by
    change K ^ 2 * (3 * C) ≤ K ^ 2 * (3 * C + 9 * C ^ 2)
    nlinarith only [mul_nonneg (sq_nonneg K) (sq_nonneg C)]
  have hW (i : Fin n) : Measurable (W i) := (hZ i).div_const _
  have hU (i : Fin n) : Measurable (U i) := (hW i).pow_const _
  have hIndW : iIndepFun W μ := hInd.comp (fun _ z => z / K) (fun _ => measurable_id.div_const _)
  have hIndU : iIndepFun U μ := hIndW.comp (fun _ w => w ^ (2 : ℕ)) (fun _ => measurable_id.pow_const _)
  have hEnergyW (i : Fin n) (ω : Ω) : |W i ω| ^ γ = weibullEnergy K γ (Z i ω) := by
    simp only [W, weibullEnergy, abs_div, abs_of_pos hK]
  have hEnergyU (i : Fin n) (ω : Ω) : |U i ω| ^ (γ / 2) = weibullEnergy K γ (Z i ω) := by
    change |W i ω ^ 2| ^ (γ / 2) = _
    rw [abs_pow, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (W i ω)), show 2 * (γ / 2) = γ by ring]
    exact hEnergyW i ω
  have hMW (i : Fin n) : Integrable (fun ω => Real.exp (|W i ω| ^ (1 : ℝ))) μ ∧
      (∫ ω, Real.exp (|W i ω| ^ (1 : ℝ)) ∂μ) ≤ M := by
    apply reduced_exponential_moment (hW i) zero_le_one hγ
    · simpa only [hEnergyW] using (hOrlicz i).integrable_exp
    · simpa only [hEnergyW] using (hOrlicz i).integral_exp_le
  have hr₀ : (1 : ℝ) / 2 ≤ r := le_min (by linarith only [hγ]) (by norm_num)
  have hr₁ : r ≤ 1 := min_le_right _ _
  have hMU (i : Fin n) : Integrable (fun ω => Real.exp (|U i ω| ^ r)) μ ∧
      (∫ ω, Real.exp (|U i ω| ^ r) ∂μ) ≤ M := by
    apply reduced_exponential_moment (hU i) (by linarith only [hr₀]) (min_le_left _ _)
    · simpa only [hEnergyU] using (hOrlicz i).integrable_exp
    · simpa only [hEnergyU] using (hOrlicz i).integral_exp_le
  have hWtail := subWeibull_centered_sum_abs_tail hnNat W hW hIndW (r := 1)
    (by norm_num) le_rfl hM ht (fun i => (hMW i).1) (fun i => (hMW i).2)
  have hUtail := subWeibull_centered_sum_abs_tail hnNat U hU hIndU hr₀ hr₁ hM ht
    (fun i => (hMU i).1) (fun i => (hMU i).2)
  have hρ₀ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρSq : ρ ^ 2 = t / (n : ℝ) := Real.sq_sqrt (div_nonneg ht₀.le hn₀.le)
  have hρ₂ : ρ ≤ 2 := by
    change Real.sqrt (t / (n : ℝ)) ≤ 2
    have h : t / (n : ℝ) ≤ (2 : ℝ) ^ 2 := (div_le_iff₀ hn₀).mpr (by nlinarith only [htN, hn₀.le])
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num))
  have hlin : t ≤ 2 * (n : ℝ) * ρ := by
    have h := mul_le_mul_of_nonneg_left hρ₂ hρ₀
    have he : (n : ℝ) * (t / (n : ℝ)) = t := mul_div_cancel₀ _ hn₀.ne'
    have hle : ρ ^ 2 ≤ 2 * ρ := by nlinarith only [h]
    have h' := mul_le_mul_of_nonneg_left hle hn₀.le
    rw [hρSq, he] at h'
    linarith only [h']
  have hRoot : Real.sqrt ((n : ℝ) * t) = (n : ℝ) * ρ := by
    calc
      _ = Real.sqrt ((n : ℝ) ^ 2 * (t / (n : ℝ))) := by
        congr 1
        field_simp [hn₀.ne'] <;> ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn₀.le]
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hWsum (ω : Ω) : (∑ i, (W i ω - ∫ z, W i z ∂μ)) =
      ((n : ℝ) / K) * scalarSampleMean (fun i => Z i ω) := by
    have hMean (i : Fin n) : (∫ z, W i z ∂μ) = 0 := by
      simp only [W, integral_div, hCenter, zero_div]
    simp only [hMean, sub_zero, W, ← Finset.sum_div, scalarSampleMean]
    field_simp [hn₀.ne', hK.ne'] <;> ring
  have hUsum (ω : Ω) : (∑ i, (U i ω - ∫ z, U i z ∂μ)) =
      ((n : ℝ) / K ^ 2) * (scalarSampleSecondMoment (fun i => Z i ω) - 1) := by
    have hv : (∑ i, ∫ z, Z i z ^ 2 ∂μ) = (n : ℝ) := by
      have he : (∑ i, ∫ z, Z i z ^ 2 ∂μ) / (n : ℝ) = 1 := by
        simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hVariance
      exact ((div_eq_iff hn₀.ne').mp he).trans (one_mul _)
    simp only [U, W, div_pow, Finset.sum_sub_distrib, integral_div, ← Finset.sum_div, hv,
      scalarSampleSecondMoment]
    field_simp [hn₀.ne', hK.ne'] <;> ring
  have hUCmp : Real.sqrt ((n : ℝ) * t) + t ^ (1 / r) ≤ 3 * (n : ℝ) * J := by
    have hNJ : (n : ℝ) * J = (n : ℝ) * ρ + t ^ (2 / γ) := by
      dsimp [J]
      rw [mul_add, mul_div_cancel₀ _ hn₀.ne']
    have hNρ : 0 ≤ (n : ℝ) * ρ := mul_nonneg hn₀.le hρ₀
    have hPow : 0 ≤ t ^ (2 / γ) := Real.rpow_nonneg ht₀.le _
    by_cases hg : γ ≤ 2
    · have hrEq : 1 / r = 2 / γ := by
        dsimp [r]
        rw [min_eq_left (by linarith only [hg])]
        have hg₀ : γ ≠ 0 := by linarith only [hγ]
        field_simp
      rw [hrEq, hRoot, mul_assoc, hNJ]
      linarith only [hNρ, hPow]
    · have hrEq : r = 1 := min_eq_right (by linarith only [le_of_not_ge hg])
      rw [hrEq, div_one, Real.rpow_one, hRoot, mul_assoc, hNJ]
      linarith only [hlin, hPow]
  constructor
  · apply (measureReal_mono ?_).trans hUtail
    intro ω hω
    change A * J < |scalarSampleSecondMoment (fun i => Z i ω) - 1| at hω
    change C * (Real.sqrt ((n : ℝ) * t) + t ^ (1 / r)) < |∑ i, (U i ω - ∫ z, U i z ∂μ)|
    rw [hUsum, abs_mul, abs_of_pos (div_pos hn₀ (sq_pos_of_pos hK))]
    have hCross : C * (3 * (n : ℝ) * J) ≤ (n : ℝ) / K ^ 2 * (A * J) := by
      calc
        _ = (K ^ 2 * (3 * C)) * ((n : ℝ) / K ^ 2 * J) := by field_simp [hK.ne'] <;> ring
        _ ≤ A * ((n : ℝ) / K ^ 2 * J) := mul_le_mul_of_nonneg_right hAsq (by positivity)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hUCmp hC).trans_lt (hCross.trans_lt
      (mul_lt_mul_of_pos_left hω (div_pos hn₀ (sq_pos_of_pos hK))))
  · apply (measureReal_mono ?_).trans hWtail
    intro ω hω
    let m := scalarSampleMean (fun i => Z i ω)
    change A * (t / (n : ℝ)) < m ^ 2 at hω
    have hLarge : 3 * K * C * ρ < |m| := by
      apply lt_of_not_ge
      intro hBound
      have hle := pow_le_pow_left₀ (abs_nonneg m) hBound 2
      rw [sq_abs, mul_pow, hρSq] at hle
      have hScale := mul_le_mul_of_nonneg_right hAmean (div_nonneg ht₀.le hn₀.le)
      exact (not_lt_of_ge (hle.trans hScale)) hω
    change C * (Real.sqrt ((n : ℝ) * t) + t ^ (1 / (1 : ℝ))) < |∑ i, (W i ω - ∫ z, W i z ∂μ)|
    rw [hWsum, abs_mul, abs_of_pos (div_pos hn₀ hK), div_one, Real.rpow_one]
    have hFirst : C * (Real.sqrt ((n : ℝ) * t) + t) ≤ (n : ℝ) / K * (3 * K * C * ρ) := by
      rw [hRoot]
      have hh := mul_le_mul_of_nonneg_left hlin hC
      have he : (n : ℝ) / K * (3 * K * C * ρ) = C * (3 * (n : ℝ) * ρ) := by
        field_simp [hK.ne'] <;> ring
      rw [he]
      nlinarith only [hh]
    exact hFirst.trans_lt (mul_lt_mul_of_pos_left hLarge (div_pos hn₀ hK))

/-- Eq. (3.2) for the raw and centered Gaussian multiplier covariances.
Coordinates and both signed pairwise contrasts are controlled on the same
exceptional event, including those with zero population variance. -/
theorem Observations.multiplier_signedContrast_tail_subWeibull
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K γ u : ℝ} (hK : 0 < K) (hγ : 1 ≤ γ) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hEnvelope : ∀ v, 0 < sampleContrastVariance (correlation μ X) v →
      ∀ i, OrliczMomentBound μ (standardizedSampleContrast μ X v i) K γ) :
    let L := signedContrastLogScale d u
    μ.real {ω | ¬ ∀ centered : Bool,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) (4 * subWeibullContrastConstant K *
          (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ)))} ≤ 2 * Real.exp (-u) :=
  h.multiplier_signedContrast_tail_subWeibull_of_input hγ (subWeibullContrastConstant_nonneg K) hu hL
    (subWeibullContrastConcentrationInput_of_orlicz hK hγ) hEnvelope

end

end ModerateDeviations
