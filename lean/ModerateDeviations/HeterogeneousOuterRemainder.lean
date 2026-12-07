import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Arithmetic of the outer-test remainder split

For the heterogeneous replacement proof (Appendix C.3, label
`app:hetero`), the weighted moment controls the linear, quadratic,
and scalar-remainder magnitudes. This file proves the arithmetic
that follows the two analytic bounds for the outer test. The
small-moment premise is supplied by smooth Taylor estimates on
the positive region. The large-moment premise is supplied by
boundedness of the test and its quadratic polynomial.
-/

namespace ModerateDeviations

/-- Small moments absorb the cubic contribution, the mixed quadratic
terms, and the scalar remainder into the moment of order `q`. -/
theorem outerTaylor_small_error_le
    {q b U D A E R error : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hU : 1 ≤ U) (hD : 0 ≤ D)
    (hA₀ : 0 ≤ A) (hE₀ : 0 ≤ E)
    (hA : A ≤ U * b) (hE : E ≤ U * b ^ 2) (hR : R ≤ 4 * U * b ^ q)
    (hError : error ≤ D * (R + (A + E) ^ 3 + A * E + E ^ 2)) :
    error ≤ 14 * D * U ^ 3 * b ^ q := by
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hq₀ : 0 ≤ q := by linarith
  have hbq₀ : 0 ≤ b ^ q := Real.rpow_nonneg hb q
  have hb₂ : b ^ 2 ≤ b := by
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb₁)]
  have hb₃ : b ^ (3 : ℕ) ≤ b ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hb hb₁ hq₀ (by exact_mod_cast hq₃)
  have hb₄ : b ^ (4 : ℕ) ≤ b ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hb hb₁ hq₀ (by norm_num; linarith)
  have hU₂₃ : U ^ 2 ≤ U ^ 3 := pow_le_pow_right₀ hU (by decide)
  have hU₁₃ : U ≤ U ^ 3 := le_self_pow₀ hU (by decide)
  have hR' : R ≤ 4 * (U ^ 3 * b ^ q) := by
    calc
      R ≤ 4 * U * b ^ q := hR
      _ = 4 * (U * b ^ q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU₁₃ hbq₀) (by norm_num)
  have hCube : (A + E) ^ 3 ≤ 8 * (U ^ 3 * b ^ q) := by
    have hsum : A + E ≤ 2 * U * b := by
      linarith [mul_le_mul_of_nonneg_left hb₂ hU₀]
    calc
      _ ≤ (2 * U * b) ^ 3 := pow_le_pow_left₀ (add_nonneg hA₀ hE₀) hsum 3
      _ = 8 * (U ^ 3 * b ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb₃ (by positivity)) (by norm_num)
  have hCross : A * E ≤ U ^ 3 * b ^ q := by
    calc
      _ ≤ (U * b) * (U * b ^ 2) := mul_le_mul hA hE hE₀ (mul_nonneg hU₀ hb)
      _ = U ^ 2 * b ^ 3 := by ring
      _ ≤ _ := mul_le_mul hU₂₃ hb₃ (pow_nonneg hb _) (pow_nonneg hU₀ _)
  have hSquare : E ^ 2 ≤ U ^ 3 * b ^ q := by
    calc
      _ ≤ (U * b ^ 2) ^ 2 := pow_le_pow_left₀ hE₀ hE 2
      _ = U ^ 2 * b ^ 4 := by ring
      _ ≤ _ := mul_le_mul hU₂₃ hb₄ (pow_nonneg hb _) (pow_nonneg hU₀ _)
  calc
    error ≤ D * (R + (A + E) ^ 3 + A * E + E ^ 2) := hError
    _ ≤ D * (4 * (U ^ 3 * b ^ q) + 8 * (U ^ 3 * b ^ q) + U ^ 3 * b ^ q + U ^ 3 * b ^ q) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hR' hCube) hCross) hSquare) hD
    _ = _ := by ring

private theorem large_base_power_bounds {q t : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (ht : 1 / 16 ≤ t) : 1 ≤ 4096 * t ^ q ∧ t ≤ 4096 * t ^ q ∧ t ^ 2 ≤ 4096 * t ^ q := by
  have ht₀ : 0 ≤ t := by linarith
  have hq₀ : 0 ≤ q := by linarith
  by_cases ht₁ : t ≤ 1
  · have ht₃ : ((1 : ℝ) / 16) ^ 3 ≤ t ^ 3 :=
      pow_le_pow_left₀ (by norm_num) ht 3
    have hpow : t ^ (3 : ℕ) ≤ t ^ q := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' ht₀ ht₁ hq₀ (by exact_mod_cast hq₃)
    have h₁ : 1 ≤ 4096 * t ^ q := by norm_num at ht₃; linarith
    have h₂ : t ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ ht₀ ht₁ 2
    exact ⟨h₁, ht₁.trans h₁, h₂.trans h₁⟩
  · have ht₁' : 1 ≤ t := le_of_not_ge ht₁
    have h₁ : 1 ≤ t ^ q := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le ht₁' hq₀
    have h₂ : t ≤ t ^ q := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le ht₁' (show (1 : ℝ) ≤ q by linarith)
    have h₃ : t ^ 2 ≤ t ^ q := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le ht₁' hq₂
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 4096 by norm_num) (Real.rpow_nonneg ht₀ q)
    rw [one_mul] at h
    exact ⟨h₁.trans h, h₂.trans h, h₃.trans h⟩

/-- Large moments absorb the bounded test and the polynomial terms.
This only uses the lower cutoff for the scaled moment root. -/
theorem outerTaylor_large_error_le
    {q b U D A E error : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hb : 0 ≤ b) (hU : 1 ≤ U) (hD : 1 ≤ D) (hA₀ : 0 ≤ A)
    (hcut : 1 / (16 * U) ≤ b)
    (hA : A ≤ U * b) (hE : E ≤ U * b ^ 2)
    (hError : error ≤ 2 + D * (A + E + A ^ 2)) :
    error ≤ 20480 * D * U ^ q * b ^ q := by
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let t := U * b
  have ht : 1 / 16 ≤ t := by
    have h := (div_le_iff₀ (show 0 < 16 * U by positivity)).mp hcut
    dsimp [t]
    linarith
  have hE' : E ≤ t ^ 2 := by
    calc
      E ≤ U * b ^ 2 := hE
      _ ≤ U ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hU (by decide)) (sq_nonneg _)
      _ = _ := by dsimp [t]; ring
  have hA₂ : A ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hA₀ hA 2
  obtain ⟨h₀, h₁, h₂⟩ := large_base_power_bounds hq₂ hq₃ ht
  have htwo : (2 : ℝ) ≤ 2 * (4096 * t ^ q) := by linarith
  calc
    error ≤ 2 + D * (A + E + A ^ 2) := hError
    _ ≤ 2 + D * (t + t ^ 2 + t ^ 2) := add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hE') hA₂) hD₀) _
    _ ≤ D * (2 + t + t ^ 2 + t ^ 2) := by nlinarith only [hD]
    _ ≤ D * (2 * (4096 * t ^ q) + 4096 * t ^ q + 4096 * t ^ q + 4096 * t ^ q) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add htwo h₁) h₂) h₂) hD₀
    _ = 20480 * D * t ^ q := by ring
    _ = _ := by rw [show t ^ q = U ^ q * b ^ q from Real.mul_rpow hUpos.le hb]; ring

/-- Combined arithmetic after the analytic outer-test estimates in the
two moment regimes. Its common `U³` bound implies the printed
`U^(q+2)` bound on the stated range. -/
theorem weighted_outerTaylor_error_le
    {q B U D A E R error : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hB : 0 ≤ B) (hU : 1 ≤ U) (hD : 1 ≤ D) (hA₀ : 0 ≤ A) (hE₀ : 0 ≤ E)
    (hA : A ≤ U * B ^ (1 / q)) (hE : E ≤ U * B ^ (2 / q)) (hR : R ≤ 4 * U * B)
    (hSmall : B ^ (1 / q) ≤ 1 / (16 * U) →
      error ≤ D * (R + (A + E) ^ 3 + A * E + E ^ 2))
    (hLarge : 1 / (16 * U) ≤ B ^ (1 / q) → error ≤ 2 + D * (A + E + A ^ 2)) :
    error ≤ 20480 * D * U ^ 3 * B := by
  let b := B ^ (1 / q)
  have hq : 0 < q := by linarith
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hb : 0 ≤ b := Real.rpow_nonneg hB _
  have hbq : b ^ q = B := by
    dsimp [b]
    rw [← Real.rpow_mul hB, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hb₂ : b ^ (2 : ℕ) = B ^ (2 / q) := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    congr 1
    field_simp [hq.ne']
  have hE' : E ≤ U * b ^ 2 := by rwa [hb₂]
  have hR' : R ≤ 4 * U * b ^ q := by rwa [hbq]
  by_cases hcut : b ≤ 1 / (16 * U)
  · have hb₁ : b ≤ 1 := hcut.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    calc
      error ≤ 14 * D * U ^ 3 * b ^ q :=
        outerTaylor_small_error_le hq₂ hq₃ hb hb₁ hU hD₀ hA₀ hE₀ hA hE' hR' (hSmall hcut)
      _ ≤ _ := by rw [hbq]; gcongr; norm_num
  · have hcut' : 1 / (16 * U) ≤ b := le_of_not_ge hcut
    have hpow : U ^ q ≤ U ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hU (by exact_mod_cast hq₃)
    calc
      error ≤ 20480 * D * U ^ q * b ^ q :=
        outerTaylor_large_error_le hq₂ hq₃ hb hU hD hA₀ hcut' hA hE' (hLarge hcut')
      _ ≤ _ := by rw [hbq]; gcongr

end ModerateDeviations
