import Mathlib

open scoped BigOperators

namespace ModerateDeviations

/-- Pointwise splitting of a two-sided rectangle smoother into its upper and
lower components in the companion one-sided gap proof. -/
theorem oneSided_smoother_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (upper lower : Bool) :
    |1 / (1 + a + b) - (if upper && lower then 1 else 0)| ≤
      |1 / (1 + a) - (if upper then 1 else 0)| +
      |1 / (1 + b) - (if lower then 1 else 0)| := by
  have hab : 0 < 1 + a + b := by positivity
  have ha₁ : 0 < 1 + a := by positivity
  have hb₁ : 0 < 1 + b := by positivity
  have hU : 1 / (1 + a + b) ≤ 1 / (1 + a) :=
    one_div_le_one_div_of_le ha₁ (by linarith)
  have hL : 1 / (1 + a + b) ≤ 1 / (1 + b) :=
    one_div_le_one_div_of_le hb₁ (by linarith)
  have hz : 0 ≤ 1 / (1 + a + b) := by positivity
  have hza : 0 ≤ 1 / (1 + a) := by positivity
  have hzb : 0 ≤ 1 / (1 + b) := by positivity
  cases upper <;> cases lower
  · change |1 / (1 + a + b) - 0| ≤ |1 / (1 + a) - 0| + |1 / (1 + b) - 0|
    simp only [sub_zero, abs_of_nonneg hz, abs_of_nonneg hza, abs_of_nonneg hzb]
    exact hU.trans (le_add_of_nonneg_right hzb)
  · change |1 / (1 + a + b) - 0| ≤ |1 / (1 + a) - 0| + |1 / (1 + b) - 1|
    simp only [sub_zero, abs_of_nonneg hz, abs_of_nonneg hza]
    exact hU.trans (le_add_of_nonneg_right (abs_nonneg _))
  · change |1 / (1 + a + b) - 0| ≤ |1 / (1 + a) - 1| + |1 / (1 + b) - 0|
    simp only [sub_zero, abs_of_nonneg hz, abs_of_nonneg hzb]
    exact hL.trans (le_add_of_nonneg_left (abs_nonneg _))
  · change |1 / (1 + a + b) - 1| ≤ |1 / (1 + a) - 1| + |1 / (1 + b) - 1|
    have h1 (x : ℝ) (hx : 0 ≤ x) : |1 / (1 + x) - 1| = x / (1 + x) := by
      have hDen : 0 < 1 + x := by positivity
      have hLe : 1 / (1 + x) ≤ 1 := (div_le_iff₀ hDen).mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hLe)]
      field_simp [hDen.ne'] <;> ring
    rw [add_assoc 1 a b, h1 _ (add_nonneg ha hb), h1 _ ha, h1 _ hb, add_div]
    exact add_le_add
      (div_le_div_of_nonneg_left ha ha₁ (by linarith))
      (div_le_div_of_nonneg_left hb hb₁ (by linarith))

/-- The covariance contraction for a same-sign face Hessian uses only an
upper bound on off-diagonal correlations. The diagonal contribution is the
trace because each coordinate has variance one. -/
theorem oneSided_covariance_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R H : ι → ι → ℝ) {c : ℝ} (hc : c ≤ 1)
    (hGap : ∀ i j, i ≠ j → R i j ≤ 1 - c)
    (hOff : ∀ i j, i ≠ j → H i j ≤ 0)
    (hTrace : -(∑ x ∈ (Finset.univ : Finset (ι × ι)).filter (fun x => x.1 ≠ x.2),
      H x.1 x.2) ≤ ∑ i, H i i) :
    c * (∑ i, H i i) ≤ (∑ i, H i i) +
      ∑ x ∈ (Finset.univ : Finset (ι × ι)).filter (fun x => x.1 ≠ x.2),
        R x.1 x.2 * H x.1 x.2 := by
  let pairs := (Finset.univ : Finset (ι × ι)).filter (fun x => x.1 ≠ x.2)
  let trace := ∑ i, H i i
  let off := ∑ x ∈ pairs, H x.1 x.2
  have hOffSum : -trace ≤ off := by
    change -off ≤ trace at hTrace
    linarith
  have hScaled := mul_le_mul_of_nonneg_left hOffSum (sub_nonneg.mpr hc)
  have hWeighted : (1 - c) * off ≤ ∑ x ∈ pairs, R x.1 x.2 * H x.1 x.2 := by
    rw [show off = ∑ x ∈ pairs, H x.1 x.2 from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    exact mul_le_mul_of_nonpos_right (hGap x.1 x.2 hne) (hOff x.1 x.2 hne)
  change c * trace ≤ trace + ∑ x ∈ pairs, R x.1 x.2 * H x.1 x.2
  nlinarith only [hScaled, hWeighted]

end ModerateDeviations
