import ModerateDeviations.HeterogeneousTaylor

/-!
# The global score bound in the heterogeneous row replacement

This is the bound on the exponential factors used outside the local
Taylor interval in Appendix C.3.
-/

noncomputable section

namespace ModerateDeviations

/-- The increasing score applied to each self-normalized coordinate. -/
def replacementScore (t : ℝ) : ℝ :=
  (t + Real.sqrt (1 + t ^ 2)) ^ 2 / 4

private theorem abs_lt_sqrt_one_add_sq (t : ℝ) :
    |t| < Real.sqrt (1 + t ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem replacementScore_monotone : Monotone replacementScore := by
  intro t s hts
  let a := Real.sqrt (1 + t ^ 2)
  let b := Real.sqrt (1 + s ^ 2)
  have ha : |t| < a := abs_lt_sqrt_one_add_sq t
  have hb : |s| < b := abs_lt_sqrt_one_add_sq s
  have ha₂ : a ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hb₂ : b ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hd : a - b ≤ s - t := by
    have hab : 0 < a + b := by linarith [abs_nonneg t, abs_nonneg s]
    apply (mul_le_mul_right hab).mp
    calc
      (a - b) * (a + b) = (s - t) * (-t - s) := by nlinarith only [ha₂, hb₂]
      _ ≤ (s - t) * (a + b) := mul_le_mul_of_nonneg_left
        (by linarith [neg_le_abs t, neg_le_abs s]) (sub_nonneg.mpr hts)
  change (t + a) ^ 2 / 4 ≤ (s + b) ^ 2 / 4
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact pow_le_pow_left₀ (by linarith [neg_le_abs t]) (by linarith) 2

private theorem addObservationRatio_le_sqrt_one_add_sq (t u : ℝ) :
    addObservationRatio t u ≤ Real.sqrt (1 + t ^ 2) := by
  unfold addObservationRatio
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  let m := Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + u ^ 2)
  change t + u ≤ m
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hm₂ : m ^ 2 = (1 + t ^ 2) * (1 + u ^ 2) := by
    dsimp only [m]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hsq : (t + u) ^ 2 ≤ m ^ 2 := by
    rw [hm₂]
    nlinarith only [sq_nonneg (t * u - 1)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hm)

/-- Adding one value increases the score by at most (3/2), uniformly in
the retained ratio and the incoming scaled value. -/
theorem replacementScore_addObservationRatio_sub_le (t u : ℝ) :
    replacementScore (addObservationRatio t u) - replacementScore t ≤ 3 / 2 := by
  by_cases ht : 0 ≤ t
  · let a := Real.sqrt (1 + t ^ 2)
    let b := Real.sqrt (1 + a ^ 2)
    have ha₂ : a ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hb₂ : b ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have hab : a ≤ b := by
      apply Real.sqrt_le_sqrt
      rw [ha₂]
      linarith
    have hta : t ≤ a := (le_abs_self t).trans (abs_lt_sqrt_one_add_sq t).le
    have hp : (b - t) * a ≤ 2 := by
      calc
        _ ≤ (b - t) * (b + t) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (hta.trans hab))
        _ = _ := by nlinarith only [ha₂, hb₂]
    have hgap : replacementScore a - replacementScore t ≤ 3 / 2 := by
      change (a + b) ^ 2 / 4 - (t + a) ^ 2 / 4 ≤ 3 / 2
      nlinarith only [ha₂, hb₂, hp]
    exact (sub_le_sub_right
      (replacementScore_monotone (addObservationRatio_le_sqrt_one_add_sq t u)) _).trans hgap
  · have ht₀ : t ≤ 0 := (lt_of_not_ge ht).le
    have hratio : addObservationRatio t u ≤ 1 := by
      unfold addObservationRatio
      apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      rw [one_mul]
      exact (add_le_of_nonpos_left ht₀).trans
        ((le_abs_self u).trans (abs_lt_sqrt_one_add_sq u).le)
    have hone : replacementScore 1 ≤ 3 / 2 := by
      have hroot : Real.sqrt (1 + (1 : ℝ) ^ 2) ≤ 17 / 12 :=
        Real.sqrt_le_iff.mpr (by norm_num)
      unfold replacementScore
      calc
        _ ≤ (1 + 17 / 12) ^ 2 / 4 :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (add_le_add_left hroot 1) 2) (by norm_num)
        _ ≤ _ := by norm_num
    have hscore : 0 ≤ replacementScore t := by unfold replacementScore; positivity
    linarith [replacementScore_monotone hratio]

/-- The global bound on either exponential factor used in a group score. -/
theorem replacement_exponential_le {ν temperature : ℝ} (hν : 0 ≤ ν) (hν₂ : ν ≤ 2)
    (hTemperature : 0 ≤ temperature) (t u : ℝ) :
    Real.exp (ν * temperature * (replacementScore (addObservationRatio t u) - replacementScore t)) ≤
      Real.exp (3 * temperature) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ν * temperature * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left
      (replacementScore_addObservationRatio_sub_le t u) (mul_nonneg hν hTemperature)
    _ ≤ 2 * temperature * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hν₂ hTemperature) (by norm_num)
    _ = _ := by ring

end ModerateDeviations
