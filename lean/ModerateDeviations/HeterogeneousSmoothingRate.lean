import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smoothing parameters for the heterogeneous comparison

Appendix C.3 bounds an additive error using the transition width and the
softmax temperature. The constants in this optimization are uniform over
the sample size, the dimension, and the rectangle.
-/

noncomputable section

namespace ModerateDeviations

private theorem sq_mul_exp_neg_mul_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(c * x)) ≤ 4 / c ^ 2 := by
  have hy : 0 ≤ c * x / 2 := by positivity
  have hle : c * x / 2 ≤ Real.exp (c * x / 2) := by
    linarith only [Real.add_one_le_exp (c * x / 2)]
  have hsq := (sq_le_sq₀ hy (Real.exp_nonneg _)).mpr hle
  rw [pow_two (Real.exp _), ← Real.exp_add,
    show c * x / 2 + c * x / 2 = c * x by ring] at hsq
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hc)).mpr
  nlinarith only [hsq]

/-- A temperature of order `log (1/r)` and an inverse-square-root transition
width give the logarithmic additive rate. The larger rates use the bound one. -/
theorem heterogeneous_smoothing_rate {a C c tempMin : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ {r E : ℝ}, 0 < r → r ≤ 1 → E ≤ 1 →
      (∀ temp τ : ℝ, tempMin ≤ temp → 0 < τ → τ ≤ 1 →
        E ≤ C * (τ + 1 / (a * temp * τ) + τ⁻¹ ^ (3 : ℕ) * Real.exp (c * temp) * r)) →
      E ≤ D / Real.sqrt (Real.log (Real.exp 1 / r)) := by
  let B := max 1 (2 * c * max 1 tempMin)
  let K := C * (1 + 1 / a + 4 / c ^ 2)
  have hB : 1 ≤ B := le_max_left _ _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max (Real.sqrt (1 + B)) (K * Real.sqrt (4 * c)),
    (Real.sqrt_pos.mpr (by linarith only [hB])).trans_le (le_max_left _ _), ?_⟩
  intro r E hr hr₁ hE hsmoothed
  let x := -Real.log r
  have hx : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos hr.le hr₁)
  have hlog : Real.log (Real.exp 1 / r) = 1 + x := by
    rw [Real.log_div (Real.exp_ne_zero _) hr.ne', Real.log_exp]
    dsimp [x]
    ring
  have hroot : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith only [hx])
  rw [hlog]
  by_cases hsmall : x ≤ B
  · calc
      E ≤ 1 := hE
      _ ≤ Real.sqrt (1 + B) / Real.sqrt (1 + x) := by
        apply (le_div_iff₀ hroot).mpr
        rw [one_mul]
        exact Real.sqrt_le_sqrt (add_le_add_left hsmall _)
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hroot.le
  · let temp := x / (2 * c)
    let τ := 1 / Real.sqrt temp
    have hc₂ : 0 < 2 * c := by positivity
    have hx₁ : 1 ≤ x := hB.trans (le_of_not_ge hsmall)
    have htemplimit : max 1 tempMin ≤ temp := (le_div_iff₀ hc₂).mpr (by
      have hb' : 2 * c * max 1 tempMin ≤ B := le_max_right _ _
      rw [mul_comm]
      exact hb'.trans (le_of_not_ge hsmall))
    have htempMin : tempMin ≤ temp := (le_max_right _ _).trans htemplimit
    have htemp₁ : 1 ≤ temp := (le_max_left _ _).trans htemplimit
    have htemp : 0 < temp := zero_lt_one.trans_le htemp₁
    have htemproot : 0 < Real.sqrt temp := Real.sqrt_pos.mpr htemp
    have htempsq : (Real.sqrt temp) ^ 2 = temp := Real.sq_sqrt htemp.le
    have hτ : 0 < τ := one_div_pos.mpr htemproot
    have hτ₁ : τ ≤ 1 := by
      apply (div_le_iff₀ htemproot).mpr
      simpa using Real.sqrt_le_sqrt htemp₁
    have hxl : x = 2 * c * temp := by
      dsimp [temp]
      field_simp [hc.ne']
    have hr_exp : r = Real.exp (-x) := by
      dsimp [x]
      rw [neg_neg, Real.exp_log hr]
    have hlin : 1 / (a * temp * τ) = (1 / a) * τ := by
      have hlτ : temp * τ = Real.sqrt temp := by
        calc
          _ = (Real.sqrt temp) ^ 2 * τ := by rw [htempsq]
          _ = _ := by dsimp [τ]; field_simp
      rw [mul_assoc, hlτ]
      dsimp [τ]
      field_simp
    have hcubic : τ⁻¹ ^ (3 : ℕ) = τ * temp ^ 2 := by
      rw [show τ⁻¹ = Real.sqrt temp by simp [τ]]
      have h₄ : (Real.sqrt temp) ^ 4 = temp ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, htempsq]
      rw [show τ * temp ^ 2 = temp ^ 2 / Real.sqrt temp by dsimp [τ]; ring]
      apply (eq_div_iff htemproot.ne').mpr
      rw [← pow_succ, h₄]
    have hnonlinear : τ⁻¹ ^ (3 : ℕ) * Real.exp (c * temp) * r ≤ (4 / c ^ 2) * τ := by
      rw [hcubic, hr_exp, mul_assoc, ← Real.exp_add,
        show c * temp + -x = -(c * temp) by rw [hxl]; ring, mul_assoc, mul_comm (_ / _) τ]
      exact mul_le_mul_of_nonneg_left (sq_mul_exp_neg_mul_le hc htemp.le) hτ.le
    have hmain : E ≤ K * τ := calc
      E ≤ C * (τ + 1 / (a * temp * τ) + τ⁻¹ ^ (3 : ℕ) * Real.exp (c * temp) * r) :=
        hsmoothed temp τ htempMin hτ hτ₁
      _ ≤ C * (τ + (1 / a) * τ + (4 / c ^ 2) * τ) := by
        rw [hlin]
        exact mul_le_mul_of_nonneg_left (add_le_add_left hnonlinear _) hC
      _ = K * τ := by dsimp [K]; ring
    have hwidth : τ ≤ Real.sqrt (4 * c) / Real.sqrt (1 + x) := by
      apply (div_le_div_iff₀ htemproot hroot).mpr
      rw [one_mul, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [show 4 * c * temp = 2 * x by rw [hxl]; ring]
      linarith only [hx₁]
    calc
      E ≤ K * τ := hmain
      _ ≤ K * (Real.sqrt (4 * c) / Real.sqrt (1 + x)) := mul_le_mul_of_nonneg_left hwidth hK
      _ = (K * Real.sqrt (4 * c)) / Real.sqrt (1 + x) := (mul_div_assoc ..).symm
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hroot.le

/-- Under `L ≤ n` and `q ≤ 3`, the Gaussian endpoint factor is bounded by
the marginal moment rate. -/
theorem heterogeneous_gaussian_endpoint_rate {n L q : ℝ}
    (hL : 0 < L) (hLn : L ≤ n) (hq : q ≤ 3) :
    L ^ (3 / 2 : ℝ) / Real.sqrt n ≤ n ^ (1 - q / 2) * L ^ (q / 2) := by
  have hn : 0 < n := hL.trans_le hLn
  have hpow : (0 : ℝ) ≤ (3 - q) / 2 := by linarith only [hq]
  calc
    _ = L ^ (q / 2) * L ^ ((3 - q) / 2) / Real.sqrt n := by
      rw [← Real.rpow_add hL]
      congr 2
      ring
    _ ≤ L ^ (q / 2) * n ^ ((3 - q) / 2) / Real.sqrt n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hLn hpow) (Real.rpow_nonneg hL.le _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn, mul_comm]
      congr 2
      ring

/-- With the logarithm and marginal moment rate from Appendix C.3, smallness
of the rate absorbs the Gaussian endpoint term, the bad-denominator events,
and the polynomial endpoint remainder. -/
theorem heterogeneous_error_terms_le_rate {n d q c : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hc : 0 < c) :
    let L := Real.log (2 * Real.exp 1 * n * d)
    let r := n ^ (1 - q / 2) * L ^ (q / 2)
    r ≤ min 1 (Real.sqrt (c / 2)) →
    L ≤ n ∧ L ^ (3 / 2 : ℝ) / Real.sqrt n ≤ r ∧
      n * d * Real.exp (-(c * n)) ≤ (2 / c) * r ∧ n⁻¹ ^ (2 : ℕ) ≤ r := by
  let L := Real.log (2 * Real.exp 1 * n * d)
  let r := n ^ (1 - q / 2) * L ^ (q / 2)
  change r ≤ min 1 (Real.sqrt (c / 2)) → _
  intro hr
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have harg : 0 < 2 * Real.exp 1 * n * d := by positivity
  have hL₁ : 1 ≤ L := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    calc
      Real.exp 1 ≤ 2 * Real.exp 1 := by linarith only [Real.exp_nonneg 1]
      _ ≤ 2 * Real.exp 1 * n := le_mul_of_one_le_right (by positivity) hn
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hd
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hr₁ : r ≤ 1 := hr.trans (min_le_left _ _)
  have hLn : L ≤ n := by
    by_contra! h
    have hexp : 0 ≤ q / 2 - 1 := by linarith only [hq₂]
    have hrateL : L ^ (q / 2) = L ^ (q / 2 - 1) * L := calc
      _ = L ^ ((q / 2 - 1) + 1) := congrArg (fun k : ℝ => L ^ k) (by ring)
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
    have hr_eq : r = L * (L ^ (q / 2 - 1) / n ^ (q / 2 - 1)) := by
      dsimp only [r]
      rw [show 1 - q / 2 = -(q / 2 - 1) by ring, Real.rpow_neg hn₀.le, hrateL,
        div_eq_mul_inv (L ^ (q / 2 - 1)) (n ^ (q / 2 - 1))]
      ac_rfl
    have hratio : 1 ≤ L ^ (q / 2 - 1) / n ^ (q / 2 - 1) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mpr
      rw [one_mul]
      exact Real.rpow_le_rpow hn₀.le h.le hexp
    have hLr : L ≤ r := by
      rw [hr_eq]
      exact le_mul_of_one_le_right hL.le hratio
    exact (not_lt_of_ge (hLr.trans hr₁)) (hn.trans_lt h)
  have hEndpoint : L ^ (3 / 2 : ℝ) / Real.sqrt n ≤ r :=
    heterogeneous_gaussian_endpoint_rate hL hLn hq₃
  have hSplit : L ^ (3 / 2 : ℝ) = Real.sqrt L * L := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hL, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hrootRate : Real.sqrt (L / n) ≤ r := calc
    _ = Real.sqrt L / Real.sqrt n := Real.sqrt_div hL.le _
    _ ≤ (Real.sqrt L * L) / Real.sqrt n := by
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) hL₁) (Real.sqrt_nonneg _)
    _ ≤ r := by rwa [← hSplit]
  have hLsmall : L ≤ c * n / 2 := by
    have hSquare : L / n ≤ c / 2 := by
      have hsqrt : Real.sqrt (L / n) ≤ Real.sqrt (c / 2) :=
        hrootRate.trans (hr.trans (min_le_right _ _))
      exact (Real.sqrt_le_sqrt_iff (by positivity)).mp hsqrt
    have h := (div_le_iff₀ hn₀).mp hSquare
    linarith only [h]
  have hInvRate : n⁻¹ ≤ r := calc
    _ = 1 / n := (one_div _).symm
    _ ≤ 1 / Real.sqrt n := by
      have hsqrt : Real.sqrt n ≤ n := (Real.sqrt_le_left hn₀.le).mpr (by
        nlinarith only [mul_nonneg hn₀.le (sub_nonneg.mpr hn)])
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn₀) hsqrt
    _ ≤ L ^ (3 / 2 : ℝ) / Real.sqrt n := by
      exact div_le_div_of_nonneg_right (Real.one_le_rpow hL₁ (by norm_num)) (Real.sqrt_nonneg _)
    _ ≤ r := hEndpoint
  have hInv : n⁻¹ ≤ 1 := by
    simpa [one_div] using one_div_le_one_div_of_le zero_lt_one hn
  have hPoly : n⁻¹ ^ (2 : ℕ) ≤ r := by
    rw [pow_two]
    calc
      _ ≤ 1 * n⁻¹ := mul_le_mul_of_nonneg_right hInv (inv_nonneg.mpr hn₀.le)
      _ ≤ r := by simpa using hInvRate
  have hExpo : n * d * Real.exp (-(c * n)) ≤ (2 / c) * r := by
    have hnd : n * d ≤ Real.exp L := by
      have hExpOne : 1 ≤ 2 * Real.exp 1 := by
        linarith only [Real.add_one_le_exp 1]
      rw [Real.exp_log harg]
      calc
        n * d ≤ (2 * Real.exp 1) * (n * d) := le_mul_of_one_le_left (by positivity) hExpOne
        _ = _ := by ring
    have ht : 0 < c * n / 2 := by positivity
    have htExp : c * n / 2 ≤ Real.exp (c * n / 2) := by
      linarith only [Real.add_one_le_exp (c * n / 2)]
    calc
      _ ≤ Real.exp L * Real.exp (-(c * n)) := mul_le_mul_of_nonneg_right hnd (Real.exp_nonneg _)
      _ ≤ Real.exp (-(c * n / 2)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hLsmall])
      _ ≤ (c * n / 2)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ ht htExp
      _ = (2 / c) * n⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hInvRate (by positivity)
  exact ⟨hLn, hEndpoint, hExpo, hPoly⟩

end ModerateDeviations
