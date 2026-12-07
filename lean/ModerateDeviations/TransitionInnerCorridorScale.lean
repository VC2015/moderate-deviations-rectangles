import ModerateDeviations.TransitionClippedScale

/-! Scaling of the mean and square-mean Bernstein corridor. -/

namespace ModerateDeviations

noncomputable section

/-- Uniform Bernstein radii after the inner cutoff has been substituted.
The two coefficients on the right can be made small by choosing `K` large,
`ε` small, and then `θ` small. -/
theorem transitionInnerCorridor_mean_square_scales {H z β ε K A : ℝ}
    (hH : 1 ≤ H) (hz : 0 < z) (hβ : 0 < β) (hε : 0 < ε) (hK : 0 < K) (hA : 0 ≤ A)
    (hzH : z ^ 2 ≤ 4 * H) :
    let θ := β * (H / z) ^ 3
    let v := ε * z / H
    let h := K * β * H / z ^ 2
    let u := A * H
    2 * Real.sqrt u * Real.sqrt (4 * (β / v) + 10 * β / h) + 4 * v * u + β / v ^ 2 ≤
      z * (2 * Real.sqrt A * Real.sqrt (4 * θ / ε + 10 / K) + 4 * ε * A + θ / ε ^ 2) ∧
    2 * Real.sqrt u * Real.sqrt (v * β) + 4 * v ^ 2 * u ≤
      8 * Real.sqrt (A * ε * θ) + 16 * A * ε ^ 2 := by
  intro θ v h u
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hβEq : β = θ * (z / H) ^ 3 := by dsimp only [θ]; field_simp [hH₀.ne', hz.ne']
  have hBeta : β / v ≤ (θ / ε) * (z ^ 2 / H) := by
    calc
      _ = ((θ / ε) * (z ^ 2 / H)) / H := by
        dsimp only [v]
        rw [hβEq]
        field_simp [hH₀.ne', hz.ne', hε.ne']
        ring
      _ ≤ _ := div_le_self (by positivity) hH
  have hInner : β / h = (z ^ 2 / H) / K := by
    dsimp only [h]
    field_simp [hH₀.ne', hz.ne', hK.ne', hβ.ne']
    ring
  have hSqr : 4 * (β / v) + 10 * β / h ≤ (z ^ 2 / H) * (4 * θ / ε + 10 / K) := by
    rw [mul_div_assoc, hInner]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hBeta (by norm_num)) _).trans_eq ?_
    ring
  have hMean : β / v ^ 2 ≤ z * (θ / ε ^ 2) := by
    calc
      _ = (z * (θ / ε ^ 2)) / H := by
        dsimp only [v]
        rw [hβEq]
        field_simp [hH₀.ne', hz.ne', hε.ne']
        ring
      _ ≤ _ := div_le_self (by positivity) hH
  have hMeanVar : 2 * Real.sqrt u * Real.sqrt (4 * (β / v) + 10 * β / h) ≤
      z * (2 * Real.sqrt A * Real.sqrt (4 * θ / ε + 10 / K)) := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSqr)
      (by positivity : 0 ≤ 2 * Real.sqrt u)
    refine h.trans_eq ?_
    dsimp only [u]
    rw [Real.sqrt_mul hA, Real.sqrt_mul (by positivity : 0 ≤ z ^ 2 / H),
      Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz.le]
    field_simp [(Real.sqrt_pos.mpr hH₀).ne']
    ring
  have hMeanLin : 4 * v * u = z * (4 * ε * A) := by
    dsimp only [v, u]
    field_simp [hH₀.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hMeanLin]
    exact (add_le_add (add_le_add_right hMeanVar _) hMean).trans_eq (by ring)
  · have hFour : z ^ 4 ≤ 16 * H ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg z) hzH 2
      nlinarith only [h]
    have hFour' : z ^ 4 / H ^ 3 ≤ 16 := by
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have h := mul_le_mul_of_nonneg_right hH (sq_nonneg H)
      nlinarith only [h, hFour]
    have hVar : u * (v * β) ≤ 16 * (A * ε * θ) := by
      calc
        _ = (A * ε * θ) * (z ^ 4 / H ^ 3) := by
          dsimp only [u, v]
          rw [hβEq]
          field_simp [hH₀.ne']
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hFour' (by positivity)).trans_eq (by ring)
    have hVVar : 2 * Real.sqrt u * Real.sqrt (v * β) ≤ 8 * Real.sqrt (A * ε * θ) := by
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      have hS := Real.sqrt_le_sqrt hVar
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (16 : ℝ)), h16,
        Real.sqrt_mul (by dsimp only [u]; positivity)] at hS
      nlinarith only [hS]
    have hVLin : 4 * v ^ 2 * u ≤ 16 * A * ε ^ 2 := by
      calc
        _ = (4 * A * ε ^ 2) * (z ^ 2 / H) := by
          dsimp only [v, u]
          field_simp [hH₀.ne']
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ((div_le_iff₀ hH₀).mpr hzH) (by positivity)).trans_eq (by ring)
    exact add_le_add hVVar hVLin

end

end ModerateDeviations
