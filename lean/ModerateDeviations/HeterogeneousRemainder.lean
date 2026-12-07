import Mathlib

/-!
# Weighted remainder bounds for the heterogeneous row replacement

Appendix C.3 expands each exponential factor to order two before
aggregating with the original softmax weights. A cubic bound in the unit
interval and boundedness outside that interval give a remainder measured
in the available marginal moment order.
-/

namespace ModerateDeviations

open scoped BigOperators

/-- Upgrade a local cubic remainder to a global remainder of moment order
`q` by using the global bound on the function for inputs outside the unit interval. -/
theorem scalar_quadratic_remainder_le_rpow
    (f : ℝ → ℝ) {a b M q : ℝ} (hM : 1 ≤ M) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hf : ∀ u, |f u| ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hlocal : ∀ u, |u| ≤ 1 → |f u - 1 - a * u - b * u ^ 2| ≤ M * |u| ^ 3)
    (u : ℝ) :
    |f u - 1 - a * u - b * u ^ 2| ≤ 4 * M * |u| ^ q := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hq₀ : 0 ≤ q := by linarith
  by_cases hu : |u| ≤ 1
  · have hp : |u| ^ (3 : ℕ) ≤ |u| ^ q := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hu hq₀ (by simpa using hq₃)
    calc
      _ ≤ M * |u| ^ 3 := hlocal u hu
      _ ≤ M * |u| ^ q := mul_le_mul_of_nonneg_left hp hM₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hu₁ : 1 ≤ |u| := (le_of_not_ge hu)
    have hp₀ : 1 ≤ |u| ^ q := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hu₁ hq₀
    have hp₁ : |u| ≤ |u| ^ q := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hu₁ (show (1 : ℝ) ≤ q by linarith)
    have hp₂ : |u| ^ (2 : ℕ) ≤ |u| ^ q := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hu₁ hq₂
    have h₁ := abs_add (f u) (-1)
    have h₂ := abs_add (f u - 1) (-(a * u))
    have h₃ := abs_add (f u - 1 - a * u) (-(b * u ^ 2))
    simp only [← sub_eq_add_neg, abs_neg, abs_one, abs_mul, abs_pow] at h₁ h₂ h₃
    calc
      _ ≤ |f u| + 1 + |a| * |u| + |b| * |u| ^ 2 := by linarith
      _ ≤ M + M + M * |u| + M * |u| ^ 2 := add_le_add
        (add_le_add (add_le_add (hf u) hM) (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      _ ≤ M * |u| ^ q + M * |u| ^ q + M * |u| ^ q + M * |u| ^ q :=
        add_le_add (add_le_add (add_le_add
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₀ hM₀)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₀ hM₀))
          (mul_le_mul_of_nonneg_left hp₁ hM₀)) (mul_le_mul_of_nonneg_left hp₂ hM₀)
      _ = _ := by ring

/-- Jensen's inequality for the lower-order moments of a probability vector
of weights, including zero weights and vanishing increments. -/
theorem weighted_lower_power_moment_le {ι : Type*} [Fintype ι]
    (w h : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hrq : r ≤ q) :
    (∑ j, w j * |h j| ^ r) ≤ (∑ j, w j * |h j| ^ q) ^ (r / q) := by
  have hj := (Real.concaveOn_rpow (div_nonneg hr hq.le)
    ((div_le_iff₀ hq).mpr (by simpa using hrq))).le_map_sum
    (t := Finset.univ) (w := w) (p := fun j => |h j| ^ q)
    (fun j _ => hw j) hw₁ (fun j _ => Real.rpow_nonneg (abs_nonneg (h j)) q)
  have hp (j : ι) : (|h j| ^ q) ^ (r / q) = |h j| ^ r := by
    rw [← Real.rpow_mul (abs_nonneg _), ← mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']
  simpa only [smul_eq_mul, hp] using hj

private theorem abs_weighted_sum_le_factor {ι : Type*} [Fintype ι]
    (w f r : ι → ℝ) (M : ℝ) (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, |f j| ≤ M * r j) :
    |∑ j, w j * f j| ≤ M * ∑ j, w j * r j := by
  calc
    _ ≤ ∑ j, |w j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * (M * r j) := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hf j) (hw j))
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The weighted expansion `S = 1 + A + E + R`, using normalized weights. -/
theorem weighted_quadratic_expansion {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (w h a b : ι → ℝ) (hw₁ : ∑ j, w j = 1) :
    (∑ j, w j * f j (h j)) =
      1 + (∑ j, w j * (a j * h j)) + (∑ j, w j * (b j * h j ^ 2)) +
        ∑ j, w j * (f j (h j) - 1 - a j * h j - b j * h j ^ 2) := by
  calc
    _ = ∑ j, (w j + w j * (a j * h j) + w j * (b j * h j ^ 2) +
        w j * (f j (h j) - 1 - a j * h j - b j * h j ^ 2)) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by simp only [Finset.sum_add_distrib, hw₁]

/-- The weighted linear, quadratic, and remainder bounds in terms of the
`q`th weighted moment of the incoming scaled coordinates. -/
theorem weighted_quadratic_expansion_bounds {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (w h a b : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    {M q : ℝ} (hM : 1 ≤ M) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hf : ∀ j u, |f j u| ≤ M) (ha : ∀ j, |a j| ≤ M) (hb : ∀ j, |b j| ≤ M)
    (hlocal : ∀ j u, |u| ≤ 1 →
      |f j u - 1 - a j * u - b j * u ^ 2| ≤ M * |u| ^ 3) :
    let B := ∑ j, w j * |h j| ^ q
    |∑ j, w j * (a j * h j)| ≤ M * B ^ (1 / q) ∧
      |∑ j, w j * (b j * h j ^ 2)| ≤ M * B ^ (2 / q) ∧
      |∑ j, w j * (f j (h j) - 1 - a j * h j - b j * h j ^ 2)| ≤ 4 * M * B := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hq : 0 < q := by linarith
  have ha' (j : ι) : |a j * h j| ≤ M * |h j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha j) (abs_nonneg _)
  have hb' (j : ι) : |b j * h j ^ 2| ≤ M * |h j| ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply (abs_weighted_sum_le_factor w _ _ M hw ha').trans
    apply mul_le_mul_of_nonneg_left _ hM₀
    simpa only [Real.rpow_one] using
      weighted_lower_power_moment_le w h hw hw₁ hq (show (0 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) ≤ q by linarith)
  · apply (abs_weighted_sum_le_factor w _ _ M hw hb').trans
    apply mul_le_mul_of_nonneg_left _ hM₀
    simpa only [Real.rpow_two] using
      weighted_lower_power_moment_le w h hw hw₁ hq (by norm_num) hq₂
  · apply abs_weighted_sum_le_factor w _ _ (4 * M) hw
    intro j
    exact scalar_quadratic_remainder_le_rpow (f j) hM hq₂ hq₃ (hf j) (ha j) (hb j)
      (hlocal j) (h j)

/-- At small weighted moment, both the weighted sum and its quadratic
polynomial stay in the half-line where the logarithmic outer test is smooth. -/
theorem weighted_expansion_stays_positive {A E R M B q : ℝ}
    (hM : 1 ≤ M) (hB : 0 ≤ B) (hq : 2 ≤ q)
    (hsmall : B ^ (1 / q) ≤ 1 / (16 * M))
    (hA : |A| ≤ M * B ^ (1 / q)) (hE : |E| ≤ M * B ^ (2 / q))
    (hR : |R| ≤ 4 * M * B) :
    1 / 2 ≤ 1 + A + E ∧ 1 / 2 ≤ 1 + A + E + R := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hqpos : 0 < q := by linarith
  have hp : 0 < 1 / q := one_div_pos.mpr hqpos
  have hMscaled : 0 < 16 * M := by positivity
  have hB₁ : B ≤ 1 := by
    apply (Real.rpow_le_rpow_iff hB zero_le_one hp).mp
    rw [Real.one_rpow]
    exact hsmall.trans ((div_le_iff₀ hMscaled).mpr (by linarith))
  have hroot : M * B ^ (1 / q) ≤ 1 / 16 := by
    calc
      _ ≤ M * (1 / (16 * M)) := mul_le_mul_of_nonneg_left hsmall hMpos.le
      _ = _ := by field_simp [hMpos.ne'] <;> ring
  have hBroot : B ≤ B ^ (1 / q) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hB hB₁ hp.le
        (show 1 / q ≤ (1 : ℝ) by exact (div_le_iff₀ hqpos).mpr (by linarith))
  have hB₂ : B ^ (2 / q) ≤ B ^ (1 / q) :=
    Real.rpow_le_rpow_of_exponent_ge' hB hB₁ hp.le
      (div_le_div_of_nonneg_right (by norm_num) hqpos.le)
  have hA' := hA.trans hroot
  have hE' := hE.trans ((mul_le_mul_of_nonneg_left hB₂ hMpos.le).trans hroot)
  have hR' : |R| ≤ 4 * (1 / 16) := by
    calc
      _ ≤ 4 * M * B := hR
      _ ≤ 4 * M * B ^ (1 / q) := mul_le_mul_of_nonneg_left hBroot (by positivity)
      _ = 4 * (M * B ^ (1 / q)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by norm_num)
  constructor <;> linarith [neg_abs_le A, neg_abs_le E, neg_abs_le R]

end ModerateDeviations
