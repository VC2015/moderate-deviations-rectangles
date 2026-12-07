import ModerateDeviations.TransitionBandCovarianceVariable

/-! Standardized signed thresholds in the inner clipping corridor. -/

namespace ModerateDeviations

open RectangleCLT
open scoped Matrix

noncomputable section

theorem abs_sqrt_sub_one_le_abs_sub_one {a : ℝ} (ha : 0 ≤ a) :
    |Real.sqrt a - 1| ≤ |a - 1| := by
  have hProd : (Real.sqrt a - 1) * (Real.sqrt a + 1) = a - 1 := by
    nlinarith only [Real.sq_sqrt ha]
  have hs : 1 ≤ Real.sqrt a + 1 := by linarith only [Real.sqrt_nonneg a]
  rw [← hProd, abs_mul, abs_of_nonneg (zero_le_one.trans hs)]
  exact le_mul_of_one_le_right (abs_nonneg _) hs

/-- The original thresholds also meet the positivity and upper bound
required by the deterministic denominator sandwich. -/
theorem transition_clipped_original_threshold_bounds {c x b : ℝ} (hc : c ≤ 1) (hx : 0 ≤ x)
    (hb : |b - x| ≤ (c / 192) * x) : 0 ≤ b ∧ b ≤ 2 * x := by
  have h := mul_le_mul_of_nonneg_right (show c / 192 ≤ 1 by linarith only [hc]) hx
  exact ⟨by linarith only [h, (abs_le.mp hb).1],
    by linarith only [h, (abs_le.mp hb).2]⟩

/-- Standardizing a single signed sandwich threshold costs only the original
threshold deviation and the mean, square mean, sandwich and variance radii. -/
theorem transition_clipped_standardized_threshold_bound
    {c x r t ρ b s V q D e : ℝ} (hc : c ≤ 1) (hx : 0 ≤ x)
    (hρ : ρ ≤ 3 / 4)
    (hb : |b - x| ≤ (c / 192) * x) (hs : |s| = 1)
    (hV : |V - 1| ≤ r) (hD : |D| ≤ r * x) (hE : |e| ≤ 4 * x * t)
    (hq : |q - 1| ≤ ρ) :
    |(b * Real.sqrt V + e - s * D) / Real.sqrt q - x| ≤
      2 * (c / 192 + 3 * r + 4 * t + ρ) * x := by
  have hQ : 1 / 4 ≤ q := by linarith only [hρ, (abs_le.mp hq).1]
  have hq₀ : 0 < q := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hQ
  have hσ : 1 / 2 ≤ Real.sqrt q :=
    (Real.le_sqrt (by norm_num) hq₀.le).2 (by nlinarith only [hQ])
  have hσ₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ
  have hOld := transition_clipped_original_threshold_bounds hc hx hb
  have hMove1 : |b * (Real.sqrt V - 1)| ≤ 2 * x * r := by
    by_cases hV₀ : 0 ≤ V
    · rw [abs_mul, abs_of_nonneg hOld.1]
      exact mul_le_mul hOld.2 ((abs_sqrt_sub_one_le_abs_sub_one hV₀).trans hV)
        (abs_nonneg _) (by positivity)
    · have hr : 1 ≤ r := by linarith only [(abs_le.mp hV).1, lt_of_not_ge hV₀]
      rw [Real.sqrt_eq_zero_of_nonpos (lt_of_not_ge hV₀).le, zero_sub, mul_neg, mul_one,
        abs_neg, abs_of_nonneg hOld.1]
      exact hOld.2.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * x))
  have hMove2 : |s * D| ≤ r * x := by rwa [abs_mul, hs, one_mul]
  have hMove3 : |(Real.sqrt q - 1) * x| ≤ ρ * x := by
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right ((abs_sqrt_sub_one_le_abs_sub_one hq₀.le).trans hq) hx
  let B := c / 192 * x + 3 * r * x + 4 * x * t + ρ * x
  have hN : |b * Real.sqrt V + e - s * D - Real.sqrt q * x| ≤ B := by
    rw [show b * Real.sqrt V + e - s * D - Real.sqrt q * x =
      b * (Real.sqrt V - 1) + (b - x) + e - s * D - (Real.sqrt q - 1) * x by ring]
    have hA := (abs_add_le _ _).trans (add_le_add hMove1 hb)
    have hB := (abs_add_le _ _).trans (add_le_add hA hE)
    have hC := (abs_sub _ _).trans (add_le_add hB hMove2)
    have hh := (abs_sub _ _).trans (add_le_add hC hMove3)
    dsimp only [B]
    linarith only [hh]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hN
  rw [show (b * Real.sqrt V + e - s * D) / Real.sqrt q - x =
      (b * Real.sqrt V + e - s * D - Real.sqrt q * x) / Real.sqrt q by
    field_simp [hσ₀.ne'], abs_div, abs_of_pos hσ₀]
  apply (div_le_iff₀ hσ₀).2
  have hσB := mul_le_mul_of_nonneg_left hσ (show 0 ≤ 2 * B by positivity)
  refine hN.trans ?_
  have he : 2 * (c / 192 + 3 * r + 4 * t + ρ) * x = 2 * B := by
    dsimp only [B]
    ring
  rw [he]
  rw [show 2 * B * (1 / 2) = B by ring] at hσB
  exact hσB

/-- On the inner corridor, including either empirical denominator sandwich,
the exact shifted and standardized thresholds fit the local face band for
gap c/4. -/
theorem transition_clipped_standardized_threshold_band
    {c x r t ρ b s V q D e : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 ≤ x)
    (hr : r ≤ c / 2048) (ht : t ≤ c / 2048) (hρ : ρ ≤ c / 2048)
    (hb : |b - x| ≤ (c / 192) * x) (hs : |s| = 1)
    (hV : |V - 1| ≤ r) (hD : |D| ≤ r * x) (hE : |e| ≤ 4 * x * t)
    (hq : |q - 1| ≤ ρ) :
    |(b * Real.sqrt V + e - s * D) / Real.sqrt q - x| ≤ (c / 48) * x := by
  refine (transition_clipped_standardized_threshold_bound hc₁ hx
    (by linarith only [hc₁, hρ]) hb hs hV hD hE hq).trans ?_
  apply mul_le_mul_of_nonneg_right _ hx
  linarith only [hc, hr, ht, hρ]

/-- The two Gaussian marginal standard deviations on a near-unit covariance
lie in the interval required for the varying-variance band comparison. -/
theorem transition_clipped_stddev_bounds {c ρ q : ℝ} (hc : c ≤ 1) (hρ : ρ ≤ c / 2048)
    (hq : |q - 1| ≤ ρ) :
    (1 / 2 : ℝ) ≤ Real.sqrt q ∧ Real.sqrt q ≤ 2 := by
  have hq₀ : 0 ≤ q := by linarith only [hc, hρ, (abs_le.mp hq).1]
  constructor
  · exact (Real.le_sqrt (by norm_num) hq₀).2 (by linarith only [hc, hρ, (abs_le.mp hq).1])
  · exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith only [hc, hρ, (abs_le.mp hq).2]⟩

/-- Both selected denominator thresholds and the middle threshold are
covered by a single allowed signed error. -/
theorem transition_clipped_standardized_face_band {d : ℕ}
    {c x r t ρ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 ≤ x)
    (hr : r ≤ c / 2048) (ht : t ≤ c / 2048) (hρ : ρ ≤ c / 2048)
    (I : Finset (TransitionFace d)) (b e : TransitionFace d → ℝ) (V D q : Vector d)
    (hb : ∀ f ∈ I, |b f - x| ≤ (c / 192) * x)
    (hV : ∀ j, |V j - 1| ≤ r) (hD : ∀ j, |D j| ≤ r * x)
    (hE : ∀ f ∈ I, |e f| ≤ 4 * x * t) (hq : ∀ j, |q j - 1| ≤ ρ) :
    ∀ f ∈ I, let u := (b f * Real.sqrt (V f.1) + e f - transitionSignedValue f D) /
      Real.sqrt (q f.1)
    |u - x| ≤ (c / 48) * x ∧ u ≤ 2 * x := by
  intro f hf
  let u := (b f * Real.sqrt (V f.1) + e f - transitionSignedValue f D) / Real.sqrt (q f.1)
  have hU : |u - x| ≤ (c / 48) * x := by
    dsimp only [u]
    rw [transitionSignedValue_eq_sign_mul]
    exact transition_clipped_standardized_threshold_band hc hc₁ hx hr ht hρ (hb f hf)
      (abs_transitionFaceSign f) (hV f.1) (hD f.1) (hE f hf) (hq f.1)
  refine ⟨hU, ?_⟩
  have h := mul_le_mul_of_nonneg_right (show c / 48 ≤ 1 by linarith only [hc₁]) hx
  linarith only [(abs_le.mp hU).2, h]

/-- The same variance condition implies the lower square-mean bound in the
unstandardized denominator sandwich. -/
theorem transition_clipped_corridor_square_mean_ge_half {c r V : ℝ} (hc : c ≤ 1)
    (hr : r ≤ c / 2048) (hV : |V - 1| ≤ r) :
    (1 / 2 : ℝ) ≤ V := by
  linarith only [hc, hr, (abs_le.mp hV).1]

/-- Standardization multiplies either sandwich displacement by at most two. -/
theorem transition_clipped_standardized_sandwich_move {x t b e σ : ℝ}
    (hσ : 1 / 2 ≤ σ) (he : |e| ≤ 4 * x * t) :
    |(b + e) / σ - b / σ| ≤ 8 * x * t := by
  have hσ₀ : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ
  have hxt : 0 ≤ 4 * x * t := (abs_nonneg _).trans he
  rw [show (b + e) / σ - b / σ = e / σ by ring, abs_div, abs_of_pos hσ₀]
  apply (div_le_iff₀ hσ₀).2
  refine he.trans ?_
  calc
    _ = (8 * x * t) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hσ (by linarith only [hxt])

/-- Entrywise perturbations of size at most c/4 preserve a two-sided gap of
c/2 after standardizing the covariance. -/
theorem transition_nearUnit_standardized_gap {d : ℕ} (R Q : Matrix (Fin d) (Fin d) ℝ)
    {c δ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hδ : δ ≤ c / 4)
    (hDiag : ∀ j, R j j = 1) (hGap : transitionTwoSidedGap R c)
    (hClose : ∀ j k, |Q j k - R j k| ≤ δ) :
    transitionTwoSidedGap
      (fun j k => Q j k / (Real.sqrt (Q j j) * Real.sqrt (Q k k))) (c / 2) := by
  intro j k hjk
  have hOne : 0 < 1 - δ := by linarith only [hδ, hc₁]
  have hVar (l : Fin d) : 1 - δ ≤ Q l l := by
    have h := hClose l l
    rw [hDiag] at h
    linarith only [(abs_le.mp h).1]
  let s := Real.sqrt (1 - δ)
  have hs : 0 < s := Real.sqrt_pos.mpr hOne
  have hS (l : Fin d) : s ≤ Real.sqrt (Q l l) := Real.sqrt_le_sqrt (hVar l)
  have hProd : 1 - δ ≤ Real.sqrt (Q j j) * Real.sqrt (Q k k) := by
    rw [← Real.sq_sqrt hOne.le, pow_two]
    exact mul_le_mul (hS j) (hS k) hs.le (Real.sqrt_nonneg _)
  have hProd₀ := hOne.trans_le hProd
  have hRaw : |Q j k| ≤ 1 - c + δ := by
    have h := (abs_add_le (Q j k - R j k) (R j k)).trans
      (add_le_add (hClose j k) (hGap j k hjk))
    simpa only [sub_add_cancel, add_comm δ] using h
  change |Q j k / (Real.sqrt (Q j j) * Real.sqrt (Q k k))| ≤ _
  rw [abs_div, abs_of_pos hProd₀]
  apply (div_le_iff₀ hProd₀).2
  refine hRaw.trans ((show 1 - c + δ ≤ (1 - c / 2) * (1 - δ) from ?_).trans ?_)
  · have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hClose j k)
    nlinarith only [hδ, mul_nonneg hc.le hδ₀]
  · exact mul_le_mul_of_nonneg_left hProd (by linarith only [hc₁])

/-- The raw covariance corridor includes the entire segment between its
baseline and the observed covariance. -/
theorem transition_clipped_covariance_segment_close {d : ℕ}
    (R A B : Matrix (Fin d) (Fin d) ℝ) {s δ : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hA : ∀ j k, |A j k - R j k| ≤ δ) (hB : ∀ j k, |B j k - R j k| ≤ δ) :
    ∀ j k, |((1 - s) • A + s • B) j k - R j k| ≤ δ := by
  intro j k
  have hOne : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have he : ((1 - s) • A + s • B) j k - R j k =
      (1 - s) * (A j k - R j k) + s * (B j k - R j k) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ |(1 - s) * (A j k - R j k)| + |s * (B j k - R j k)| := abs_add_le _ _
    _ ≤ (1 - s) * δ + s * δ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hOne, abs_of_nonneg hs₀]
      exact add_le_add (mul_le_mul_of_nonneg_left (hA j k) hOne)
        (mul_le_mul_of_nonneg_left (hB j k) hs₀)
    _ = _ := by ring

/-- The covariance of the standardized Gaussian factor belongs to the same
two-sided gap class used by the local derivative and covariance results. -/
theorem transition_clipped_standardized_factor_gap {d : ℕ}
    (R A : Matrix (Fin d) (Fin d) ℝ) {c δ : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hδ : δ ≤ c / 4)
    (hDiag : ∀ j, R j j = 1) (hGap : transitionTwoSidedGap R c)
    (hClose : ∀ j k, |(A * A.transpose) j k - R j k| ≤ δ) :
    let σ := fun j => Real.sqrt ((A * A.transpose) j j)
    let U := transitionStandardizedFactor A σ
    transitionTwoSidedGap (U * U.transpose) (c / 4) := by
  intro σ U j k hjk
  have h := transition_nearUnit_standardized_gap R (A * A.transpose) hc hc₁ hδ hDiag hGap hClose
    j k hjk
  change |(transitionStandardizedFactor A σ *
    (transitionStandardizedFactor A σ).transpose) j k| ≤ _
  rw [transitionStandardizedFactor_gram]
  exact h.trans (by linarith only [hc])

end

end ModerateDeviations
