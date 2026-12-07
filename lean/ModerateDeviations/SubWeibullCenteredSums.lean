import ModerateDeviations.SubWeibullTruncatedMGF

/-! Centered sub-Weibull sum concentration with the variance and tail scales. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

private theorem subWeibull_cutoff_rate {n M u r : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hu : 1 ≤ u) (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) :
    let τ := (2 * (u + Real.log (n * M))) ^ (1 / r)
    u * τ ^ (1 - r) ≤ 4 * u ^ (1 / r) + 4 * Real.sqrt (6 * M) * Real.sqrt (n * u) := by
  let w := Real.log (n * M)
  let ρ := 2 * (u + w)
  let a := (1 / r) * (1 - r)
  have hx : 1 ≤ n * M := one_le_mul_of_one_le_of_one_le hn hM
  have hw : 0 ≤ w := Real.log_nonneg hx
  have hρ : 1 ≤ ρ := by dsimp [ρ]; linarith only [hu, hw]
  have hr : 0 < r := by linarith only [hr₀]
  have hu₀ : 0 < u := by linarith only [hu]
  have ha : 0 ≤ a := mul_nonneg (by positivity) (sub_nonneg.mpr hr₁)
  have ha_eq : a = (1 - r) / r := by dsimp [a]; ring
  have ha₁ : a ≤ 1 := by
    rw [ha_eq]
    exact (div_le_iff₀ hr).mpr (by linarith only [hr₀])
  have ha_add : 1 + a = 1 / r := by
    rw [ha_eq]
    field_simp [hr.ne'] <;> ring
  change u * (ρ ^ (1 / r)) ^ (1 - r) ≤ _
  rw [← Real.rpow_mul (by linarith only [hρ] : 0 ≤ ρ)]
  change u * ρ ^ a ≤ _
  by_cases hwu : w ≤ u
  · have hρu : ρ ≤ 4 * u := by dsimp [ρ]; linarith only [hwu]
    have h4 : (4 : ℝ) ^ a ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ha₁
    have huPow : u * u ^ a = u ^ (1 / r) := by
      calc
        _ = u ^ (1 : ℝ) * u ^ a := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hu₀, ha_add]
    have hBound : ρ ^ a ≤ 4 * u ^ a := by
      calc
        _ ≤ (4 * u) ^ a := Real.rpow_le_rpow (by positivity) hρu ha
        _ = (4 : ℝ) ^ a * u ^ a := Real.mul_rpow (by norm_num) hu₀.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu₀.le _)
    calc
      _ ≤ u * (4 * u ^ a) := mul_le_mul_of_nonneg_left hBound hu₀.le
      _ = 4 * u ^ (1 / r) := by rw [mul_left_comm, huPow]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have huw : u ≤ w := le_of_not_ge hwu
    have hρw : ρ ≤ 4 * w := by dsimp [ρ]; linarith only [huw]
    have hPow : ρ ^ a ≤ ρ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hρ ha₁
    have hw3 : w ^ 3 ≤ 6 * n * M := by
      have he := Real.pow_div_factorial_le_exp w hw 3
      have hLog : Real.exp w = n * M := Real.exp_log (by positivity)
      rw [hLog] at he
      norm_num at he
      linarith only [he]
    have hUW : u * w ≤ Real.sqrt (6 * M) * Real.sqrt (n * u) := by
      have hS₁ : Real.sqrt (6 * M) ^ 2 = 6 * M := Real.sq_sqrt (by positivity)
      have hS₂ : Real.sqrt (n * u) ^ 2 = n * u := Real.sq_sqrt (by positivity)
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow, hS₁, hS₂]
      have hA := mul_le_mul_of_nonneg_left huw (show 0 ≤ u * w ^ 2 by positivity)
      have hB := mul_le_mul_of_nonneg_left hw3 hu₀.le
      nlinarith only [hA, hB]
    calc
      _ ≤ u * (4 * w) := mul_le_mul_of_nonneg_left (hPow.trans hρw) hu₀.le
      _ ≤ 4 * Real.sqrt (6 * M) * Real.sqrt (n * u) := by
        have hh := mul_le_mul_of_nonneg_left hUW (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [hh]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Constant uniform over Weibull indices between one-half and one. -/
def subWeibullSumConstant (M : ℝ) : ℝ := 418 + 2 * Real.sqrt (1540 * M) + 32 * Real.sqrt (6 * M)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A two-sided centered-sum bound at the sharp sub-Weibull deviation scale.
The only distributional parameter is the bound `M` on each original
exponential moment. -/
theorem subWeibull_centered_sum_abs_tail {n : ℕ} (hn : 0 < n) (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {r M u : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1) (hM₁ : 1 ≤ M) (hu : 1 ≤ u)
    (hExp : ∀ i, Integrable (fun ω => Real.exp (|Y i ω| ^ r)) μ)
    (hM : ∀ i, (∫ ω, Real.exp (|Y i ω| ^ r) ∂μ) ≤ M) :
    μ.real {ω | subWeibullSumConstant M * (Real.sqrt ((n : ℝ) * u) + u ^ (1 / r)) <
        |∑ i, (Y i ω - ∫ z, Y i z ∂μ)|} ≤ 2 * Real.exp (-u) := by
  let x := (n : ℝ) * M
  let w := Real.log x
  let ρ := 2 * (u + w)
  let τ := ρ ^ (1 / r)
  let V := (n : ℝ) * (770 * M)
  let H := 2 * u
  let s := Real.sqrt (H / V)
  let p := (1 / 2) * τ ^ (r - 1)
  let t := min s p
  let a := 2 * (Real.sqrt (V * H) + 2 * H * τ ^ (1 - r))
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM₀ : 0 < M := by linarith only [hM₁]
  have hx₀ : 0 < x := mul_pos hn₀ hM₀
  have hx₁ : 1 ≤ x := one_le_mul_of_one_le_of_one_le hn₁ hM₁
  have hw₀ : 0 ≤ w := Real.log_nonneg hx₁
  have hu₀ : 0 < u := by linarith only [hu]
  have hρ₀ : 0 < ρ := by dsimp [ρ]; linarith only [hu, hw₀]
  have hr : 0 < r := by linarith only [hr₀]
  have hτ₀ : 0 < τ := Real.rpow_pos_of_pos hρ₀ _
  have hτPow : τ ^ r = ρ := by
    dsimp only [τ]
    rw [← Real.rpow_mul hρ₀.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hV : 0 < V := by dsimp [V]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have ht₀ : 0 ≤ t := le_min hs₀ hp₀
  have htP : t ≤ p := min_le_right _ _
  have hVar : V * t ^ 2 ≤ H := by
    have htsq := pow_le_pow_left₀ ht₀ (min_le_left s p) 2
    have hsSq : s ^ 2 = H / V := Real.sq_sqrt (div_nonneg hH.le hV.le)
    rw [hsSq] at htsq
    exact (mul_le_mul_of_nonneg_left htsq hV.le).trans_eq (mul_div_cancel₀ _ hV.ne')
  have hThresh : 2 * H ≤ t * a := by
    have hFirst : s * Real.sqrt (V * H) = H := by
      change Real.sqrt (H / V) * Real.sqrt (V * H) = H
      rw [← Real.sqrt_mul (div_nonneg hH.le hV.le), show H / V * (V * H) = H ^ 2 by
        field_simp [hV.ne'] <;> ring, Real.sqrt_sq hH.le]
    have hSec : p * (2 * H * τ ^ (1 - r)) = H := by
      have hPow : τ ^ (r - 1) * τ ^ (1 - r) = 1 := by
        rw [← Real.rpow_add hτ₀, show r - 1 + (1 - r) = (0 : ℝ) by ring, Real.rpow_zero]
      calc
        _ = H * (τ ^ (r - 1) * τ ^ (1 - r)) := by dsimp [p]; ring
        _ = _ := by rw [hPow, mul_one]
    rcases le_total s p with hsp | hps
    · have he : t = s := min_eq_left hsp
      rw [he]
      have hh : 0 ≤ s * (2 * H * τ ^ (1 - r)) := by positivity
      dsimp [a]
      nlinarith only [hFirst, hh]
    · have he : t = p := min_eq_right hps
      rw [he]
      have hh : 0 ≤ p * Real.sqrt (V * H) := by positivity
      dsimp [a]
      nlinarith only [hSec, hh]
  have hExpW : Real.exp w = x := Real.exp_log hx₀
  have hClipExp : Real.exp (-(τ ^ r)) = Real.exp (-H) / x ^ 2 := by
    rw [hτPow, show -ρ = -H + (-w + -w) by dsimp [ρ, H]; ring, Real.exp_add, Real.exp_add,
      Real.exp_neg w, hExpW]
    rw [div_eq_mul_inv, ← inv_pow, pow_two]
  have hClip : (n : ℝ) * M * Real.exp (-(τ ^ r)) ≤ Real.exp (-H) := by
    rw [hClipExp]
    change x * (Real.exp (-H) / x ^ 2) ≤ _
    have he : x * (Real.exp (-H) / x ^ 2) = Real.exp (-H) / x := by
      field_simp [hx₀.ne'] <;> ring
    rw [he]
    exact div_le_self (Real.exp_nonneg _) hx₁
  have hBias : (n : ℝ) * (386 * M * Real.exp (-(τ ^ r) / 2)) ≤ 386 * Real.sqrt ((n : ℝ) * u) := by
    have he : Real.exp (-(τ ^ r) / 2) = Real.exp (-u) / x := by
      rw [hτPow, show -ρ / 2 = -u + -w by dsimp [ρ]; ring, Real.exp_add, Real.exp_neg w, hExpW,
        div_eq_mul_inv]
    have he' : (n : ℝ) * (386 * M * (Real.exp (-u) / x)) = 386 * Real.exp (-u) := by
      dsimp [x]
      field_simp [hn₀.ne', hM₀.ne'] <;> ring
    rw [he, he']
    have hh : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu])
    have hnU : 1 ≤ (n : ℝ) * u := one_le_mul_of_one_le_of_one_le hn₁ hu
    have hSqrt : 1 ≤ Real.sqrt ((n : ℝ) * u) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnU
    linarith only [hh, hSqrt]
  have hThreshold : a + (n : ℝ) * (386 * M * Real.exp (-(τ ^ r) / 2)) ≤
      subWeibullSumConstant M * (Real.sqrt ((n : ℝ) * u) + u ^ (1 / r)) := by
    have hCut := subWeibull_cutoff_rate hn₁ hM₁ hu hr₀ hr₁
    change u * τ ^ (1 - r) ≤ _ at hCut
    have hSqrt : Real.sqrt (V * H) = Real.sqrt (1540 * M) * Real.sqrt ((n : ℝ) * u) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      dsimp [V, H]
      ring
    dsimp only [a, H, subWeibullSumConstant]
    rw [hSqrt]
    nlinarith only [hCut, hBias, show 0 ≤ u ^ (1 / r) by positivity,
      show 0 ≤ Real.sqrt (1540 * M) * u ^ (1 / r) by positivity,
      show 0 ≤ Real.sqrt (6 * M) * u ^ (1 / r) by positivity,
      show 0 ≤ Real.sqrt ((n : ℝ) * u) by positivity]
  have hTail := subWeibull_centered_sum_abs_tail_of_clipping Y hY hInd hr₀ hr₁ hτ₀.le ht₀ htP hExp hM
    (a := a)
  refine (measureReal_mono (fun ω hω => hThreshold.trans_lt hω)).trans (hTail.trans ?_)
  have hExpArg : (n : ℝ) * (770 * M * t ^ 2) - t * a ≤ -H := by
    change _ ≤ _
    dsimp only [V] at hVar
    nlinarith only [hVar, hThresh]
  have hSum : 2 * Real.exp ((n : ℝ) * (770 * M * t ^ 2) - t * a) +
      (n : ℝ) * M * Real.exp (-(τ ^ r)) ≤ 3 * Real.exp (-H) := by
    have hE := Real.exp_le_exp.mpr hExpArg
    linarith only [hE, hClip]
  refine hSum.trans ?_
  have hE : 2 ≤ Real.exp u := by linarith only [hu, Real.add_one_le_exp u]
  have hEneg : Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hE
  rw [show -H = -u + -u by dsimp [H]; ring, Real.exp_add]
  have hESq := mul_le_mul_of_nonneg_left hEneg (Real.exp_nonneg (-u))
  linarith only [hESq, Real.exp_nonneg (-u)]

end

end ModerateDeviations
