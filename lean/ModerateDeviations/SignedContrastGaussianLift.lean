import ModerateDeviations.SignedContrastUnequalMarginals

/-! A unit-diagonal Gaussian lift that retains relative accuracy of
raw signed contrasts when the marginal variances are unequal. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

/-- The adjustment of a marginal standard deviation from one. -/
def gaussianLiftDeviation {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : ℝ :=
  gaussianFactorMarginalStdDev B j - 1

/-- The complementary weight for the first independent Gaussian draw. -/
def gaussianLiftWeight {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : ℝ :=
  Real.sqrt (1 - (gaussianLiftDeviation B j)^2)

/-- Rowwise mixing of two independent copies of the normalized factor. -/
def gaussianFactorLift {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin (d+d)) ℝ :=
  let N := gaussianFactorMarginalNormalize B
  fun j => Fin.append (fun i => gaussianLiftWeight B j * N j i) (fun i => gaussianLiftDeviation B j * N j i)

/-- The lifted Gram entry is the normalized entry times the inner product
of the two rowwise mixing weights. -/
theorem gaussianFactorLift_gram_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) :
    (gaussianFactorLift B * (gaussianFactorLift B).transpose) j k =
      (gaussianFactorMarginalNormalize B * (gaussianFactorMarginalNormalize B).transpose) j k *
        (gaussianLiftWeight B j * gaussianLiftWeight B k + gaussianLiftDeviation B j * gaussianLiftDeviation B k) := by
  let N := gaussianFactorMarginalNormalize B
  let a := gaussianLiftWeight B
  let h := gaussianLiftDeviation B
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gaussianFactorLift, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]
  change (∑ i : Fin d, (a j * N j i) * (a k * N k i)) + (∑ i : Fin d, (h j * N j i) * (h k * N k i)) =
    (∑ i : Fin d, N j i * N k i) * (a j * a k + h j * h k)
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem gaussianLiftWeight_sq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ j, |gaussianLiftDeviation B j| ≤ 1) (j : Fin d) :
    (gaussianLiftWeight B j)^2 = 1-(gaussianLiftDeviation B j)^2 := by
  unfold gaussianLiftWeight
  apply Real.sq_sqrt
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hB j) 2
  rw [sq_abs, one_pow] at hh
  exact sub_nonneg.mpr hh

private theorem marginalNormalize_gram_diag {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ j, 0 < gaussianFactorMarginalStdDev B j) (j : Fin d) :
    (gaussianFactorMarginalNormalize B * (gaussianFactorMarginalNormalize B).transpose) j j = 1 := by
  have hSq : gaussianFactorMarginalStdDev B j ^ 2 = (B * B.transpose) j j :=
    Real.sq_sqrt (Real.sqrt_pos.mp (hB j)).le
  rw [gaussianFactorMarginalNormalize, scaledFactor_gram, ← hSq]
  field_simp [(hB j).ne']
  ring

/-- The Gaussian lift has unit marginal variances. -/
theorem gaussianFactorLift_gram_diag {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ j, 0 < gaussianFactorMarginalStdDev B j)
    (hDev : ∀ j, |gaussianLiftDeviation B j| ≤ 1) (j : Fin d) :
    (gaussianFactorLift B * (gaussianFactorLift B).transpose) j j = 1 := by
  rw [gaussianFactorLift_gram_apply, marginalNormalize_gram_diag B hB, one_mul, ← pow_two, ← pow_two,
    gaussianLiftWeight_sq B hDev]
  ring

/-- The exact signed-variance identity for the lift. The squared difference
of the two mixing weights restores the leading loss of normalization. -/
theorem signedPairVariance_gaussianLift {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ j, 0 < gaussianFactorMarginalStdDev B j)
    (hDev : ∀ j, |gaussianLiftDeviation B j| ≤ 1) (s : ℝ) (j k : Fin d) :
    let σ := gaussianFactorMarginalStdDev B
    let a := σ j - σ k
    let b := gaussianLiftWeight B j - gaussianLiftWeight B k
    let c := gaussianLiftWeight B j * gaussianLiftWeight B k + gaussianLiftDeviation B j * gaussianLiftDeviation B k
    let w := σ j * σ k
    let q := signedPairVariance (B * B.transpose) s j k
    let T := gaussianFactorLift B
    w * signedPairVariance (T * T.transpose) s j k = (q - a^2) * c + w * (a^2 + b^2) := by
  let σ := gaussianFactorMarginalStdDev B
  let a := σ j - σ k
  let b := gaussianLiftWeight B j - gaussianLiftWeight B k
  let c := gaussianLiftWeight B j * gaussianLiftWeight B k + gaussianLiftDeviation B j * gaussianLiftDeviation B k
  let w := σ j * σ k
  let q := signedPairVariance (B * B.transpose) s j k
  let T := gaussianFactorLift B
  let N := gaussianFactorMarginalNormalize B
  have hc : a^2 + b^2 = 2 * (1-c) := by
    unfold a b c
    have hh : σ j - σ k = gaussianLiftDeviation B j - gaussianLiftDeviation B k := by
      unfold gaussianLiftDeviation σ
      ring
    rw [hh]
    nlinarith only [gaussianLiftWeight_sq B hDev j, gaussianLiftWeight_sq B hDev k]
  have hRaw : w * signedPairVariance (N * N.transpose) s j k = q - a^2 :=
    signedPairVariance_marginalNormalize B hB s j k
  change w * signedPairVariance (T * T.transpose) s j k = (q - a^2) * c + w * (a^2 + b^2)
  rw [← hRaw, hc, signedPairVariance, gaussianFactorLift_gram_diag B hB hDev j,
    gaussianFactorLift_gram_diag B hB hDev k, gaussianFactorLift_gram_apply B j k,
    gaussianFactorLift_gram_apply B k j, signedPairVariance, marginalNormalize_gram_diag B hB j,
    marginalNormalize_gram_diag B hB k]
  unfold c
  ring

theorem gaussianLiftDeviation_abs_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (hB : ∀ j, |(B * B.transpose) j j - 1| ≤ δ) (j : Fin d) : |gaussianLiftDeviation B j| ≤ δ := by
  let σ := gaussianFactorMarginalStdDev B j
  have hSq : σ^2 = (B * B.transpose) j j :=
    Real.sq_sqrt (by simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]; positivity)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  change |σ - 1| ≤ δ
  calc
    _ ≤ |σ-1| * (σ + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hσ])
    _ = |(B * B.transpose) j j - 1| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ σ+1), ← abs_mul, ← hSq]
      congr 1
      ring
    _ ≤ _ := hB j

/-- The first mixing weight is bounded below when the marginal variances
are close to one. -/
theorem gaussianLiftWeight_ge_half {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/4) (hDev : ∀ j, |gaussianLiftDeviation B j| ≤ δ) (i : Fin d) :
    1/2 ≤ gaussianLiftWeight B i := by
  have hDev' (j : Fin d) : |gaussianLiftDeviation B j| ≤ 1 := (hDev j).trans (by linarith only [hδ₁])
  have hS := pow_le_pow_left₀ (abs_nonneg _) (hDev i) 2
  rw [sq_abs] at hS
  have hδSq := mul_nonneg hδ (show 0 ≤ 1/4-δ by linarith only [hδ₁])
  apply (sq_le_sq₀ (by norm_num) (show 0 ≤ gaussianLiftWeight B i from Real.sqrt_nonneg _)).mp
  rw [gaussianLiftWeight_sq B hDev' i]
  nlinarith only [hS, hδSq, hδ₁]

/-- The first mixing weight changes by a second-order amount between rows. -/
theorem gaussianLiftWeight_gap_sq_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/4) (hDev : ∀ j, |gaussianLiftDeviation B j| ≤ δ) (j k : Fin d) :
    (gaussianLiftWeight B j - gaussianLiftWeight B k)^2 ≤
      δ * (gaussianLiftDeviation B j - gaussianLiftDeviation B k)^2 := by
  let a := gaussianLiftWeight B
  let h := gaussianLiftDeviation B
  have hDev' (i : Fin d) : |h i| ≤ 1 := (hDev i).trans (by linarith only [hδ₁])
  have hSq (i : Fin d) : a i ^ 2 = 1 - (h i)^2 := gaussianLiftWeight_sq B hDev' i
  have ha (i : Fin d) : 1/2 ≤ a i := gaussianLiftWeight_ge_half B hδ hδ₁ hDev i
  have hAbs : |a j - a k| ≤ 2 * δ * |h j - h k| := by
    calc
      _ ≤ |a j - a k| * (a j + a k) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith only [ha j, ha k])
      _ = |h j - h k| * |h j + h k| := by
        rw [← abs_of_nonneg (by linarith only [ha j, ha k] : 0 ≤ a j + a k), ← abs_mul, ← abs_mul,
          show (a j-a k)*(a j+a k) = -((h j-h k)*(h j+h k)) by nlinarith only [hSq j, hSq k], abs_neg]
      _ ≤ |h j - h k| * (2*δ) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans ((add_le_add (hDev j) (hDev k)).trans_eq (by ring))) (abs_nonneg _)
      _ = _ := by ring
  have hS := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs, mul_pow, sq_abs] at hS
  refine hS.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith only [mul_nonneg hδ (show 0 ≤ 1-4*δ by linarith only [hδ₁])]

private theorem signedPairVariance_gram_nonneg_lift {m n : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ) (j k : Fin m) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    0 ≤ signedPairVariance (F * F.transpose) s j k := by
  rcases hs with rfl | rfl
  · have h := signedRepresentative_rowNorm_sq F false j k
    simp only [Bool.false_eq_true, if_false] at h
    rw [← h]
    exact sq_nonneg _
  · have h := signedRepresentative_rowNorm_sq F true j k
    simp only [if_true] at h
    rw [← h]
    exact sq_nonneg _

/-- With near-unit marginal variances, the Gaussian lift changes each
signed pair variance by at most a constant times its own raw variance. -/
theorem signedPairVariance_gaussianLift_distortion_le {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4)
    (hB : ∀ j, |(B * B.transpose) j j - 1| ≤ δ) (j k : Fin d) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    let T := gaussianFactorLift B
    |signedPairVariance (T * T.transpose) s j k - signedPairVariance (B * B.transpose) s j k| ≤
      8 * δ * signedPairVariance (B * B.transpose) s j k := by
  let σ := gaussianFactorMarginalStdDev B
  let a := σ j - σ k
  let w := σ j * σ k
  let q := signedPairVariance (B * B.transpose) s j k
  let N := gaussianFactorMarginalNormalize B
  let T := gaussianFactorLift B
  let q' := signedPairVariance (T * T.transpose) s j k
  let b := gaussianLiftWeight B j - gaussianLiftWeight B k
  let c := gaussianLiftWeight B j * gaussianLiftWeight B k + gaussianLiftDeviation B j * gaussianLiftDeviation B k
  change |q'-q| ≤ 8*δ*q
  have hσLo (i : Fin d) : 1 - δ ≤ (B * B.transpose) i i := by linarith only [(abs_le.mp (hB i)).1]
  have hσHi (i : Fin d) : (B * B.transpose) i i ≤ 1 + δ := by linarith only [(abs_le.mp (hB i)).2]
  have hσ (i : Fin d) : 0 < σ i := Real.sqrt_pos.mpr (by linarith only [hσLo i, hδ₁])
  have hw : 0 < w := mul_pos (hσ j) (hσ k)
  have hwLo : 1-δ ≤ w := by
    rw [← Real.mul_self_sqrt (by linarith only [hδ₁] : 0 ≤ 1-δ)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hσLo j)) (Real.sqrt_le_sqrt (hσLo k))
      (Real.sqrt_nonneg _) (hσ j).le
  have hwHi : w ≤ 1+δ := by
    rw [← Real.mul_self_sqrt (by positivity : 0 ≤ 1+δ)]
    exact mul_le_mul (Real.sqrt_le_sqrt (hσHi j)) (Real.sqrt_le_sqrt (hσHi k))
      (hσ k).le (Real.sqrt_nonneg _)
  have hwErr : |w-1| ≤ δ := abs_le.mpr ⟨by linarith only [hwLo], by linarith only [hwHi]⟩
  have hRaw : w * signedPairVariance (N * N.transpose) s j k = q-a^2 :=
    signedPairVariance_marginalNormalize B hσ s j k
  have hAq : a^2 ≤ q := by
    have hh := mul_nonneg hw.le (signedPairVariance_gram_nonneg_lift N j k hs)
    linarith only [hRaw, hh]
  have hq : 0 ≤ q := (sq_nonneg a).trans hAq
  have hAδ : a^2 ≤ δ := by
    have h := gaussianFactorMarginalStdDev_gap_sq_le B (by linarith only [hδ₁]) hB j k
    change a^2 ≤ 2 * δ^2 at h
    nlinarith only [h, mul_nonneg hδ (show 0 ≤ 1-2*δ by linarith only [hδ₁])]
  have hDev (i : Fin d) : |gaussianLiftDeviation B i| ≤ δ := gaussianLiftDeviation_abs_le B hB i
  have hDev' (i : Fin d) : |gaussianLiftDeviation B i| ≤ 1 := (hDev i).trans (by linarith only [hδ₁])
  have hBδ : b^2 ≤ δ*a^2 := by
    have h := gaussianLiftWeight_gap_sq_le B hδ hδ₁ hDev j k
    have hh : gaussianLiftDeviation B j - gaussianLiftDeviation B k = a := by
      unfold gaussianLiftDeviation a σ
      ring
    rwa [hh] at h
  have h2c : 2*(1-c) = a^2 + b^2 := by
    have hh : a = gaussianLiftDeviation B j - gaussianLiftDeviation B k := by
      unfold a σ gaussianLiftDeviation
      ring
    unfold b c
    rw [hh]
    nlinarith only [gaussianLiftWeight_sq B hDev' j, gaussianLiftWeight_sq B hDev' k]
  have hc₀ : 0 ≤ 1-c := by linarith only [h2c, sq_nonneg a, sq_nonneg b]
  have hcA : 1-c ≤ a^2 := by
    nlinarith only [h2c, hBδ, mul_nonneg (sq_nonneg a) (show 0 ≤ 1-δ by linarith only [hδ₁])]
  have hTerm₁ : |(q-a^2)*(c-1)| ≤ δ*q := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hAq), abs_sub_comm c 1, abs_of_nonneg hc₀]
    have h := mul_le_mul (show q-a^2 ≤ q by linarith only [sq_nonneg a]) (hcA.trans hAδ) hc₀ hq
    exact h.trans_eq (by ring)
  have hTerm₂ : |w*b^2| ≤ 2*δ*q := by
    rw [abs_of_nonneg (mul_nonneg hw.le (sq_nonneg _))]
    have hb := hBδ.trans (mul_le_mul_of_nonneg_left hAq hδ)
    exact (mul_le_mul (show w ≤ 2 by linarith only [hwHi, hδ₁]) hb (sq_nonneg _) (by norm_num)).trans_eq
      (by ring)
  have hTerm₃ : |(w-1)*(a^2-q)| ≤ δ*q := by
    rw [abs_mul, abs_sub_comm (a^2) q, abs_of_nonneg (sub_nonneg.mpr hAq)]
    exact mul_le_mul hwErr (by linarith only [sq_nonneg a]) (sub_nonneg.mpr hAq) hδ
  have hIdentity : w*q' = (q-a^2)*c + w*(a^2+b^2) := signedPairVariance_gaussianLift B hσ hDev' s j k
  have hExpand : w*(q'-q) = ((q-a^2)*(c-1) + w*b^2) + (w-1)*(a^2-q) := by
    linarith only [hIdentity]
  have hAbs : w * |q'-q| ≤ 4 * δ * q := by
    rw [← abs_of_pos hw, ← abs_mul, hExpand]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)) hTerm₃).trans_eq (by ring))
  have hHalf : 1/2 ≤ w := by linarith only [hwLo, hδ₁]
  have hh := (mul_le_mul_of_nonneg_right hHalf (abs_nonneg (q'-q))).trans hAbs
  linarith only [hh]

/-- Relative signed-contrast accuracy transfers to the unit-diagonal lift,
including any signed contrast whose population variance is zero. -/
theorem SignedContrastError.gaussianLift {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4) :
    SignedContrastError (gaussianFactorLift B * (gaussianFactorLift B).transpose)
      (A * A.transpose) (11 * δ) := by
  have hB (j : Fin d) : |(B * B.transpose) j j - 1| ≤ δ := by
    simpa only [hA, mul_one] using h.coordinate j
  have hσ (j : Fin d) : 0 < gaussianFactorMarginalStdDev B j := Real.sqrt_pos.mpr (by
    linarith only [(abs_le.mp (hB j)).1, hδ₁])
  have hDev (j : Fin d) : |gaussianLiftDeviation B j| ≤ 1 :=
    (gaussianLiftDeviation_abs_le B hB j).trans (by linarith only [hδ₁])
  constructor
  · intro j
    rw [gaussianFactorLift_gram_diag B hσ hDev, hA, sub_self, abs_zero, mul_one]
    positivity
  · intro j k hjk s hs
    let q := signedPairVariance (B * B.transpose) s j k
    let r := signedPairVariance (A * A.transpose) s j k
    have hr : 0 ≤ r := signedPairVariance_gram_nonneg_lift A j k hs
    have hDiff : |q-r| ≤ δ*r := h.pair j k hjk s hs
    have hq : q ≤ (1+δ)*r := by nlinarith only [(abs_le.mp hDiff).2]
    have hq' : q ≤ (5/4)*r := hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ₁]) hr)
    have hlift := signedPairVariance_gaussianLift_distortion_le B hδ hδ₁ hB j k hs
    have hBound := (abs_sub_le _ q r).trans (add_le_add hlift hDiff)
    exact hBound.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 8*δ))
      (δ*r)).trans_eq (by ring))

end

end ModerateDeviations
