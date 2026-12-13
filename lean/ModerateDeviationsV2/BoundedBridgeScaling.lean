import ModerateDeviations.BoundedBridgeScaling
import ModerateDeviationsV2.BoundedBridgeConditional

namespace ModerateDeviations.V2

open MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

theorem conditionalSignPower_additive_of_empirical_floor {n d m : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (hm : 0 < m) (sample : Fin n → Vector d)
    (σ : Vector d) {b B : ℝ} (hb : 0 < b) (hFloor : ∀ j, b ≤ σ j)
    (hScale : ∀ j, σ j ^ 2 = (1 / (n : ℝ)) * (∑ i, sample i j ^ 2))
    (hBound : ∀ i, ‖sample i‖ ≤ B) (A : ClosedRectangle d) :
    |((copyMeasure n rademacherLaw).real
        (multiplierDraw false false sample ⁻¹' A.carrier)) ^ m -
      (1 - exitProbability (multiplierLaw false false sample) id A) ^ m| ≤
      cltConstant *
        (((B / b) * (2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ))) *
          dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (1 : ℝ)) := by
  let Y : Fin n → Vector d := fun i j => sample i j / σ j
  have hPos (j) : 0 < σ j := hb.trans_le (hFloor j)
  have hB : 0 ≤ B := (norm_nonneg (sample ⟨0, by omega⟩)).trans (hBound _)
  have hB' : 0 ≤ B / b := div_nonneg hB hb.le
  have hUnit (j) : (1 / (n : ℝ)) * (∑ i, Y i j ^ 2) = 1 := by
    dsimp only [Y]
    simp only [div_pow, ← Finset.sum_div, ← mul_div_assoc, ← hScale j]
    exact div_self (pow_ne_zero _ (hPos j).ne')
  have hBound' (i) : ‖Y i‖ ≤ B / b := by
    apply (pi_norm_le_iff_of_nonneg hB').mpr
    intro j
    rw [Real.norm_eq_abs, show Y i j = sample i j / σ j from rfl, abs_div, abs_of_pos (hPos j)]
    exact div_le_div₀ hB (by simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (sample i) j).trans (hBound i)) hb (hFloor j)
  let C := multiplierCoefficients false false Y
  have hPSD : (C * C.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose C
  obtain ⟨F, hF⟩ := gaussianComparison_factor_exists hPSD
  have hDiag (j) : (F * F.transpose) j j ≤ 1 := by
    rw [hF, Matrix.mul_apply]
    change (∑ i, C j i * C j i) ≤ 1
    calc
      _ = ∑ i, (Y i j) ^ 2 / (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [C, multiplierCoefficients, multiplierResidual, multiplierDenominator,
          Bool.false_eq_true, if_false, div_mul_div_comm,
          Real.mul_self_sqrt (Nat.cast_nonneg n), pow_two]
      _ ≤ _ := by rw [← Finset.sum_div, div_eq_inv_mul, ← one_div, hUnit j]
  have hWidth : gaussianMaximumMean F ≤ 2 * Real.sqrt (dimensionLog d) := by
    simpa only [one_mul] using gaussianMaximumMean_le_of_diagonal_le hd F zero_le_one hDiag
  let Q := bridgeScaleRectangle A σ hPos
  have hDraw (e : Vector n) (j : Fin d) : multiplierDraw false false Y e j =
      multiplierDraw false false sample e j / σ j := by
    simp only [multiplierDraw_apply, multiplierResidual, multiplierDenominator,
      Bool.false_eq_true, if_false, Y]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_div, div_div, mul_comm (σ j)]
  have hSet : multiplierDraw false false Y ⁻¹' Q.carrier =
      multiplierDraw false false sample ⁻¹' A.carrier := by
    ext e
    change multiplierDraw false false Y e ∈ Q.carrier ↔ multiplierDraw false false sample e ∈ A.carrier
    have hFun : multiplierDraw false false Y e =
        fun j => multiplierDraw false false sample e j / σ j := funext (hDraw e)
    rw [hFun]
    exact mem_bridgeScaleRectangle A σ hPos _
  have hExit : exitProbability (multiplierLaw false false Y) id Q =
      exitProbability (multiplierLaw false false sample) id A := by
    simp only [exitProbability, Set.preimage_id, multiplierLaw, Measure.real,
      Measure.map_apply (measurable_multiplierDraw_fixed false false _) (ClosedRectangle.measurableSet_carrier _).compl,
      Set.preimage_compl, hSet]
  have hComp := conditionalSignPower_additive_of_unit_empirical hn hd hm Y hUnit hB'
    hBound' F hF Q
  rw [hSet, hExit] at hComp
  exact hComp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_right hWidth _) hB')
          (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm hd))))
        (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
    cltConstant_pos.le)

end
end ModerateDeviations.V2
