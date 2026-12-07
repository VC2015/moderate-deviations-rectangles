import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The scales used in the clipped relative comparison of Appendix D.3. -/

namespace ModerateDeviations

noncomputable section

/-- The clipped envelope and inner cutoff give linear budgets in `θ` for
the conditional replacement, covariance fluctuation, and denominator error. -/
theorem transitionClipped_conditional_scales {H z β ε K : ℝ}
    (hH : 1 ≤ H) (hz : 0 < z) (hβ : 0 ≤ β) (hε : 0 < ε) (hK : 0 ≤ K)
    (hzH : z ^ 2 ≤ 4 * H) :
    let θ := β * (H / z) ^ 3
    let v := ε * z / H
    let h := K * β * H / z ^ 2
    θ ≤ 1 →
    h / v = (K / ε) * θ / H ∧
    h * z ^ 3 ≤ 16 * K * θ ∧
    z ^ 2 * Real.sqrt (h * β * H) ≤ 16 * Real.sqrt K * θ ∧
    z ^ 2 * (h ^ 2 * H) ≤ 16 * K ^ 2 * θ ∧
    z ^ 2 * (h * Real.sqrt H) ≤ 8 * K * θ ∧
    z ^ 2 * (β / v) ≤ 16 * θ / ε ∧ z * (β / v ^ 2) ≤ 4 * θ / ε ^ 2 ∧
    z ^ 2 * (z * β + z ^ 2 * v * β) ≤ 64 * (1 + 4 * ε) * θ := by
  intro θ v h hθ₁
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hβEq : β = θ * (z / H) ^ 3 := by dsimp only [θ]; field_simp [hH₀.ne', hz.ne']
  have hEq : h = K * θ * z / H ^ 2 := by
    dsimp only [h]
    rw [hβEq]
    field_simp [hH₀.ne', hz.ne']
    ring
  have hFour : z ^ 4 ≤ 16 * H ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg z) hzH 2
    nlinarith only [h]
  have hSix : z ^ 6 ≤ 64 * H ^ 3 := by
    have h := pow_le_pow_left₀ (sq_nonneg z) hzH 3
    nlinarith only [h]
  have hSqrt : z ≤ 2 * Real.sqrt H := by
    have hh := (Real.le_sqrt hz.le (by positivity : 0 ≤ 4 * H)).mpr hzH
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), h4] at hh
  have hCube : z ^ 3 ≤ 8 * H * Real.sqrt H := by
    have h := mul_le_mul hzH hSqrt hz.le (by positivity : 0 ≤ 4 * H)
    nlinarith only [h]
  have hθ₂ : θ ^ 2 ≤ θ := by nlinarith only [mul_nonneg hθ (sub_nonneg.mpr hθ₁)]
  have hRow : h * z ^ 3 ≤ 16 * K * θ := by
    rw [hEq]
    have hFour' : z ^ 4 / H ^ 2 ≤ 16 := (div_le_iff₀ (by positivity)).mpr hFour
    calc
      _ = (K * θ) * (z ^ 4 / H ^ 2) := by field_simp [hH₀.ne']; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hFour' (mul_nonneg hK hθ)]
  refine ⟨?_, hRow, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [h, v, θ]
    field_simp [hH₀.ne', hz.ne', hε.ne']
    ring
  · have hInside : h * β * H = K * (β * H / z) ^ 2 := by dsimp only [h]; field_simp [hz.ne']; ring
    rw [hInside, Real.sqrt_mul hK, Real.sqrt_sq (by positivity : 0 ≤ β * H / z)]
    rw [hβEq]
    have hFour' : z ^ 4 / H ^ 2 ≤ 16 := (div_le_iff₀ (by positivity)).mpr hFour
    calc
      _ = (Real.sqrt K * θ) * (z ^ 4 / H ^ 2) := by field_simp [hH₀.ne', hz.ne']; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hFour' (by positivity : 0 ≤ Real.sqrt K * θ)]
  · have hFour' : z ^ 4 / H ^ 3 ≤ 16 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hpow : H ^ 2 ≤ H ^ 3 := by nlinarith only [mul_nonneg (sq_nonneg H) (sub_nonneg.mpr hH)]
      linarith only [hFour, hpow]
    rw [hEq]
    calc
      _ = (K ^ 2 * θ ^ 2) * (z ^ 4 / H ^ 3) := by field_simp [hH₀.ne']; ring
      _ ≤ (K ^ 2 * θ ^ 2) * 16 := mul_le_mul_of_nonneg_left hFour' (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hθ₂ (sq_nonneg K)]
  · have hCube' : z ^ 3 * Real.sqrt H / H ^ 2 ≤ 8 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hCube (Real.sqrt_nonneg H)
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hH₀.le] at h
      nlinarith only [h]
    rw [hEq]
    calc
      _ = (K * θ) * (z ^ 3 * Real.sqrt H / H ^ 2) := by field_simp [hH₀.ne']; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hCube' (mul_nonneg hK hθ)]
  · calc
      _ = (θ / ε) * (z ^ 4 / H ^ 2) := by rw [hβEq]; dsimp only [v]; field_simp [hH₀.ne', hz.ne', hε.ne']; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hFour) (div_nonneg hθ hε.le)
        exact h.trans_eq (by ring)
  · calc
      _ = (θ / ε ^ 2) * (z ^ 2 / H) := by rw [hβEq]; dsimp only [v]; field_simp [hH₀.ne', hz.ne', hε.ne']; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hH₀).mpr hzH)
          (div_nonneg hθ (sq_nonneg ε))
        exact h.trans_eq (by ring)
  · have hvz : z * v ≤ 4 * ε := by
      dsimp only [v]
      apply (le_of_eq_of_le (by ring : z * (ε * z / H) = ε * (z ^ 2 / H)))
      simpa only [mul_comm ε (4 : ℝ)] using
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hH₀).mpr hzH) hε.le
    have hMain : β * z ^ 3 ≤ 64 * θ := by
      rw [hβEq]
      calc
        _ = θ * (z ^ 6 / H ^ 3) := by rw [div_pow]; ring
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hSix) hθ]
    calc
      _ = (β * z ^ 3) * (1 + z * v) := by ring
      _ ≤ (64 * θ) * (1 + 4 * ε) := mul_le_mul hMain (add_le_add_left hvz _) (by positivity) (by positivity)
      _ = _ := by ring

end

end ModerateDeviations
