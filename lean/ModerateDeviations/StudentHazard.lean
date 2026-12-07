import ModerateDeviations.HazardMaxima
import ModerateDeviations.StudentTransform

/-! Gaussian tail distortion from retaining the Student-scale cutoff. -/

namespace ModerateDeviations

open RectangleCLT

noncomputable section

private theorem studentInverse_le_two_mul {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 ≤ x) :
    studentInverse n x ≤ 2 * x := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hn)
  let D := (n : ℝ) - 1 + x ^ 2
  have hD : 0 < D := by dsimp [D]; linarith only [hn₂, sq_nonneg x]
  have hSqrt : Real.sqrt ((n : ℝ) / D) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    apply (div_le_iff₀ hD).mpr
    dsimp [D]
    linarith only [hn₂, sq_nonneg x]
  unfold studentInverse
  exact (mul_le_mul_of_nonneg_left hSqrt hx).trans_eq (mul_comm x 2)

/-- Compare the two standard Gaussian tails at a threshold and its Student
inverse, regardless of the direction of the displacement. -/
theorem normalSurvival_studentInverse_ratio_le {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 ≤ x) :
    normalSurvival (min x (studentInverse n x)) / normalSurvival (max x (studentInverse n x)) ≤
      Real.exp (4 * Real.exp (3 / 2) * (1 + x) ^ 4 / (n : ℝ)) := by
  let a := min x (studentInverse n x)
  let b := max x (studentInverse n x)
  have ha : 0 ≤ a := le_min hx (by unfold studentInverse; positivity)
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hb : b ≤ 2 * x := max_le (by linarith only [hx]) (studentInverse_le_two_mul hn hx)
  have hShift : b - a ≤ 2 * (1 + x) ^ 3 / (n : ℝ) := by
    change max _ _ - min _ _ ≤ _
    rw [max_sub_min_eq_abs]
    exact studentInverse_abs_sub_le hn hx
  have hRate : normalCumulativeHazard b - normalCumulativeHazard a ≤
      4 * Real.exp (3 / 2) * (1 + x) ^ 4 / (n : ℝ) := by
    calc
      _ ≤ Real.exp (3 / 2) * (1 + b) * (b - a) := normalCumulativeHazard_diff_le ha hab
      _ ≤ (Real.exp (3 / 2) * (2 * (1 + x))) * (2 * (1 + x) ^ 3 / (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hb]) (Real.exp_nonneg _))
          hShift (sub_nonneg.mpr hab) (by positivity)
      _ = _ := by ring
  calc
    _ = Real.exp (normalCumulativeHazard b - normalCumulativeHazard a) := by
      have hLog : normalCumulativeHazard b - normalCumulativeHazard a =
          Real.log (normalSurvival a / normalSurvival b) := by
        rw [Real.log_div (normalSurvival_pos a).ne' (normalSurvival_pos b).ne']
        unfold normalCumulativeHazard
        ring
      rw [hLog, Real.exp_log (div_pos (normalSurvival_pos a) (normalSurvival_pos b))]
    _ ≤ _ := Real.exp_le_exp.mpr hRate

/-- The one-sided Gaussian maximum tail ratio at the Student cutoff is
bounded by the same dimension-free distortion as the scalar Gaussian. -/
theorem gaussianOneSidedMaximum_studentInverse_ratio_le {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1)
    {x : ℝ} (hx : 0 ≤ x) :
    gaussianOneSidedMaximumTail hd A (min x (studentInverse n x)) /
      gaussianOneSidedMaximumTail hd A (max x (studentInverse n x)) ≤
        Real.exp (4 * Real.exp (3 / 2) * (1 + x) ^ 4 / (n : ℝ)) :=
  (gaussianOneSidedMaximum_hazard_ratio hd A hUnit
    ((min_le_left _ _).trans (le_max_left _ _))).trans (normalSurvival_studentInverse_ratio_le hn hx)

/-- The same distortion bound for the absolute Gaussian maximum. -/
theorem gaussianAbsoluteMaximum_studentInverse_ratio_le {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1)
    {x : ℝ} (hx : 0 ≤ x) :
    gaussianAbsoluteMaximumTail A (min x (studentInverse n x)) /
      gaussianAbsoluteMaximumTail A (max x (studentInverse n x)) ≤
        Real.exp (4 * Real.exp (3 / 2) * (1 + x) ^ 4 / (n : ℝ)) :=
  (gaussianAbsoluteMaximum_hazard_ratio hd A hUnit
    ((min_le_left _ _).trans (le_max_left _ _))).trans (normalSurvival_studentInverse_ratio_le hn hx)

end

end ModerateDeviations
