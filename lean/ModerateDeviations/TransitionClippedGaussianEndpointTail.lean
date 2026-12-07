import RectangleCLT.GaussianMaximum
import Mathlib.MeasureTheory.Measure.Real

/-! A Gaussian mean corridor bound using only an upper bound on the coordinate variances. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

/-- A centered Gaussian vector exits its maximum-norm corridor with probability at most
    the sum of the two scalar Gaussian tail bounds for each coordinate. -/
theorem gaussianLaw_norm_tail_le_of_diagonal_le {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hD : ∀ j, (D * D.transpose) j j ≤ v) :
    (gaussianLaw D).real {w | t < ‖w‖} ≤ (2 * d : ℝ) * Real.exp (-(t ^ 2) / (2 * v)) := by
  let μ := gaussianLaw D
  let s := t / v
  have hs : 0 ≤ s := div_nonneg ht hv.le
  have hExp (j : Fin d) : Real.exp (-s * t + s ^ 2 * (D * D.transpose) j j / 2) ≤
      Real.exp (-(t ^ 2) / (2 * v)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -s * t + s ^ 2 * v / 2 := by
        exact add_le_add_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hD j) (sq_nonneg s)) (by norm_num)) _
      _ = _ := by dsimp [s]; field_simp; ring
  let E (j : Fin d) : Set (Vector d) := {w | t ≤ w j} ∪ {w | w j ≤ -t}
  have hTail (j : Fin d) : μ.real (E j) ≤ 2 * Real.exp (-(t ^ 2) / (2 * v)) := by
    have hPlus := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun w : Vector d => w j)
      t hs (gaussianLaw_integrable_exp_coordinate D j s)
    have hMinus := measure_le_le_exp_mul_mgf (μ := μ) (X := fun w : Vector d => w j)
      (-t) (neg_nonpos.mpr hs) (gaussianLaw_integrable_exp_coordinate D j (-s))
    rw [gaussianLaw_mgf_coordinate, ← Real.exp_add] at hPlus
    rw [gaussianLaw_mgf_coordinate, ← Real.exp_add, neg_neg, mul_neg, ← neg_mul, neg_sq] at hMinus
    exact ((measureReal_union_le _ _).trans
      (add_le_add (hPlus.trans (hExp j)) (hMinus.trans (hExp j)))).trans_eq (by ring)
  have hContain : {w : Vector d | t < ‖w‖} ⊆ ⋃ j, E j := by
    intro w hw
    by_contra hn
    have hCoordinate (j : Fin d) : ‖w j‖ ≤ t := by
      have hNot : w ∉ E j := fun hj => hn (Set.mem_iUnion.mpr ⟨j, hj⟩)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_of_not_ge (fun h => hNot (Or.inr h)), le_of_not_ge (fun h => hNot (Or.inl h))⟩
    exact (not_le_of_gt hw) ((pi_norm_le_iff_of_nonneg ht).mpr hCoordinate)
  calc
    _ ≤ μ.real (⋃ j, E j) := measureReal_mono hContain
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin d, 2 * Real.exp (-(t ^ 2) / (2 * v)) := Finset.sum_le_sum fun j _ => hTail j
    _ = _ := by simp; ring

/-- Once the scalar Gaussian exponent pays for the dimension, the remaining exponent
    bounds the Gaussian corridor probability. -/
theorem gaussianLaw_norm_tail_le_exp_of_dimensionLog_le {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) {v t L : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hD : ∀ j, (D * D.transpose) j j ≤ v) (hBudget : dimensionLog d + L ≤ t ^ 2 / (2 * v)) :
    (gaussianLaw D).real {w | t < ‖w‖} ≤ Real.exp (-L) := by
  refine (gaussianLaw_norm_tail_le_of_diagonal_le D hv ht hD).trans ?_
  have hDimension : (2 * d : ℝ) ≤ Real.exp (dimensionLog d) := by
    by_cases hZero : d = 0
    · simp [hZero, dimensionLog]
    · have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZero)
      rw [dimensionLog, Real.exp_log (mul_pos (Real.exp_pos _) hd)]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hd.le
  calc
    _ ≤ Real.exp (dimensionLog d) * Real.exp (-(t ^ 2) / (2 * v)) :=
      mul_le_mul_of_nonneg_right hDimension (Real.exp_pos _).le
    _ = Real.exp (dimensionLog d + (-(t ^ 2) / (2 * v))) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hBudget])

end ModerateDeviations
