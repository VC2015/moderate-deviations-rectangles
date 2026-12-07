import ModerateDeviations.FiniteMoment

/-! The threshold shift caused by appending the discarded observations. -/

namespace ModerateDeviations

/-- The squared positive part bound with the paper's zero-denominator
convention, including when the retained coordinate is entirely zero. -/
theorem appended_selfNormalized_sq_le_of_nonneg
    {S Q Snew Qnew r : ℝ} (hQ : 0 ≤ Q) (hS : Q = 0 → S = 0)
    (hQnew : 0 ≤ Qnew) (hr : 0 ≤ r) (hNew : Snew ≤ Real.sqrt (r * Qnew)) :
    (max 0 (S + Snew)) ^ 2 / (Q + Qnew) ≤ (max 0 S) ^ 2 / Q + r := by
  rcases hQ.eq_or_lt with hzero | hpos
  · rw [hS hzero.symm, ← hzero, zero_add, zero_add, max_self, zero_pow (by decide), zero_div, zero_add]
    rcases hQnew.eq_or_lt with hnewzero | hnewpos
    · simpa only [← hnewzero, div_zero] using hr
    · apply (div_le_iff₀ hnewpos).mpr
      have hmax : max 0 Snew ≤ Real.sqrt (r * Qnew) := max_le (Real.sqrt_nonneg _) hNew
      exact (pow_le_pow_left₀ (le_max_left _ _) hmax 2).trans_eq
        (Real.sq_sqrt (mul_nonneg hr hQnew))
  · exact appended_selfNormalized_sq_le hpos hQnew hr hNew

/-- Exceeding a positive signed full-sample threshold forces a retained
exceedance at the square-root lowered threshold. -/
theorem retained_signed_score_exceeds_lowered_threshold
    {S Q Snew Qnew r b : ℝ} (hQ : 0 ≤ Q) (hS : Q = 0 → S = 0)
    (hQnew : 0 ≤ Qnew) (hr : 0 ≤ r) (hNew : Snew ≤ Real.sqrt (r * Qnew))
    (hb : 0 ≤ b) (hrb : r < b ^ 2) (hExit : b < (S + Snew) / Real.sqrt (Q + Qnew)) :
    Real.sqrt (b ^ 2 - r) < S / Real.sqrt Q := by
  have hFullPos : 0 < S + Snew := by
    by_contra! hNeg
    exact (not_le_of_gt hExit) ((div_nonpos_of_nonpos_of_nonneg hNeg (Real.sqrt_nonneg _)).trans hb)
  have hLeft : b ^ 2 < (max 0 (S + Snew)) ^ 2 / (Q + Qnew) := by
    have h := pow_lt_pow_left₀ (n := 2) hExit hb (by decide)
    simpa only [max_eq_right hFullPos.le, div_pow, Real.sq_sqrt (add_nonneg hQ hQnew)] using h
  have hAppended := appended_selfNormalized_sq_le_of_nonneg hQ hS hQnew hr hNew
  have hRight : b ^ 2 - r < (max 0 S) ^ 2 / Q := by linarith only [hLeft.trans_le hAppended]
  have hSpos : 0 < S := lt_of_not_ge fun hSnonpos => by
    rw [max_eq_left hSnonpos, zero_pow (by decide), zero_div] at hRight
    linarith only [hRight, hrb]
  apply (Real.sqrt_lt (sub_nonneg.mpr hrb.le) (div_nonneg hSpos.le (Real.sqrt_nonneg _))).mpr
  simpa only [max_eq_right hSpos.le, div_pow, Real.sq_sqrt hQ] using hRight

/-- The transition theorem's exact threshold tolerance and cutoff for a
small discard count leave the lowered threshold in the required band. -/
theorem transition_lowered_threshold_bounds {c x b r : ℝ} (hc₁ : c ≤ 1)
    (hx : 0 < x) (hb : |b - x| ≤ (c / 1024) * x)
    (hr : 0 ≤ r) (hr₁ : r ≤ (c / 2048) * x ^ 2) :
    0 < b ∧ r < b ^ 2 ∧
      0 ≤ b - Real.sqrt (b ^ 2 - r) ∧ b - Real.sqrt (b ^ 2 - r) ≤ 2 * r / x ∧
      |Real.sqrt (b ^ 2 - r) - x| ≤ (c / 512) * x := by
  have hcX := mul_le_mul_of_nonneg_right hc₁ hx.le
  have hbHalf : x / 2 ≤ b := by linarith only [hcX, (abs_le.mp hb).1, hx]
  have hbPos : 0 < b := (half_pos hx).trans_le hbHalf
  have hcSq := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg x)
  have hbSq := pow_le_pow_left₀ (half_pos hx).le hbHalf 2
  have hrb : r < b ^ 2 := by nlinarith only [hcSq, hbSq, hr₁, sq_pos_of_pos hx]
  let u := Real.sqrt (b ^ 2 - r)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu : u ≤ b :=
    (Real.sqrt_le_sqrt (sub_le_self (b ^ 2) hr)).trans_eq (Real.sqrt_sq hbPos.le)
  have hDiff : 0 ≤ b - u := sub_nonneg.mpr hu
  have hProduct : (b - u) * (b + u) = r := by
    have hSq : u ^ 2 = b ^ 2 - r := Real.sq_sqrt (sub_nonneg.mpr hrb.le)
    nlinarith only [hSq]
  have hShift : b - u ≤ 2 * r / x := by
    have hHalf : x / 2 ≤ b + u := hbHalf.trans (le_add_of_nonneg_right hu₀)
    have hm := mul_le_mul_of_nonneg_left hHalf hDiff
    rw [hProduct] at hm
    apply (le_div_iff₀ hx).mpr
    linarith only [hm]
  refine ⟨hbPos, hrb, hDiff, hShift, ?_⟩
  have hShiftBand : b - u ≤ (c / 1024) * x := by
    calc
      _ ≤ 2 * ((c / 2048) * x ^ 2) / x := hShift.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr₁ (by norm_num)) hx.le)
      _ = _ := by field_simp [hx.ne']; ring
  calc
    |u - x| ≤ |u - b| + |b - x| := abs_sub_le _ _ _
    _ ≤ (c / 1024) * x + (c / 1024) * x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hu)]
      exact add_le_add (by linarith only [hShiftBand]) hb
    _ = _ := by ring

end ModerateDeviations
