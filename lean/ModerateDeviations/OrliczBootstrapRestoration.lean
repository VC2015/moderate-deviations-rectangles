import ModerateDeviations.OrliczBootstrapHazard

/-! Restoring the omitted observations in the actual conditional raw multiplier. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

/-- At a fixed sample the relative exceptional mass of the tilted weights
and the Gaussian hazard of the clipped vector control the full raw exit
at the original rectangle. -/
theorem rawMultiplier_hardTruncate_relative_of_boundedThresholds {n d : ℕ} (A : ClosedRectangle d)
    (lo hi : Vector d) (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    (τ : ℝ) (sample : Fin (n + 1) → Vector d) {v B M b : ℝ}
    (hv : 0 < v) (hB : 0 ≤ B) (hM : 0 ≤ M) (hb : 0 < b)
    (hDenom : ∀ j, 0 < multiplierDenominator false true sample j)
    (hFloor : ∀ j, b ≤ rawMultiplierEmpiricalScale (hardTruncatedMultiplierSample τ sample) j)
    (hCoeff : ∀ j i, |multiplierCoefficients false true sample j i| ≤ M)
    (hClippedCoeff : ∀ j i, |multiplierCoefficients false true (hardTruncatedMultiplierSample τ sample) j i| ≤ M)
    (hThreshold : ∀ j, hi j / rawMultiplierEmpiricalScale sample j ≤ B ∧
      -lo j / rawMultiplierEmpiricalScale sample j ≤ B)
    (hClippedThreshold :
      let η := hardMultiplierShift τ v sample
      let s := rawMultiplierEmpiricalScale (hardTruncatedMultiplierSample τ sample)
      ∀ j, (hi j + η) / s j ≤ B ∧ (-lo j + η) / s j ≤ B)
    (hSmall : multiplierTiltFailure (n + 1) v B M < 1) :
    let η := hardMultiplierShift τ v sample
    let z := Real.exp (3 / 2) * (1 + B) * (η / b)
    let δ := multiplierTiltFailure (n + 1) v B M
    let F := (multiplierLaw false false sample).real A.carrierᶜ
    let C := (multiplierLaw false false (hardTruncatedMultiplierSample τ sample)).real A.carrierᶜ
    ((1 - δ) / Real.exp z) * C ≤ F ∧ F ≤ (Real.exp z / (1 - δ)) * C := by
  let η := hardMultiplierShift τ v sample
  let z := Real.exp (3 / 2) * (1 + B) * (η / b)
  let δ := multiplierTiltFailure (n + 1) v B M
  let Y := hardTruncatedMultiplierSample τ sample
  let s := rawMultiplierEmpiricalScale Y
  let G := multiplierCoefficients false false Y
  let C := (multiplierLaw false false Y).real A.carrierᶜ
  have hDenomY (j : Fin d) : 0 < multiplierDenominator false true Y j := by
    have hj := hb.trans_le (hFloor j)
    change 0 < multiplierDenominator false true Y j / Real.sqrt (↑(n + 1) : ℝ) at hj
    exact (div_pos_iff.mp hj).elim And.left (fun h => False.elim (not_lt_of_ge (Real.sqrt_nonneg _) h.2))
  have hCouple := rawMultiplier_hardTruncate_relative_sandwich_of_boundedThresholds
    A lo hi hLo hHi τ sample hv hB hM hDenom hDenomY hCoeff hClippedCoeff hThreshold hClippedThreshold hSmall
  have hGram (j : Fin d) : (G * G.transpose) j j = (s j) ^ 2 := by
    change (G * G.transpose) j j =
      (multiplierDenominator false true Y j / Real.sqrt (↑(n + 1) : ℝ)) ^ 2
    rw [← multiplierCoefficients_raw_row_norm false Y j, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have hη : 0 ≤ η := by unfold η hardMultiplierShift; positivity
  have hZero : (A.shiftedRect 0).carrier = A.carrier := by
    ext x
    rw [A.mem_shiftedRect, A.mem_carrier]
    simp only [add_zero, sub_zero]
  have hClippedAtZero (j : Fin d) : (hi j + 0) / s j ≤ B ∧ (-lo j + 0) / s j ≤ B := by
    refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_right (add_le_add_left hη _) (hb.trans_le (hFloor j)).le).trans
        (hClippedThreshold j).1
    · exact (div_le_div_of_nonneg_right (add_le_add_left hη _) (hb.trans_le (hFloor j)).le).trans
        (hClippedThreshold j).2
  have hExpand := rectangularGaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    G A lo hi s hLo hHi hb hFloor hGram hB hη hClippedThreshold
  have hContract := rectangularGaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    G A lo hi s hLo hHi hb hFloor hGram hB (neg_nonpos.mpr hη) hClippedAtZero
  simp only [hZero, sub_zero, sub_neg_eq_add, zero_add] at hExpand hContract
  change C ≤ Real.exp z * (multiplierLaw false false Y).real (A.shiftedRect η).carrierᶜ at hExpand
  change (multiplierLaw false false Y).real (A.shiftedRect (-η)).carrierᶜ ≤ Real.exp z * C at hContract
  have hδpos : 0 < 1 - δ := sub_pos.mpr hSmall
  have hExpand' : C / Real.exp z ≤ (multiplierLaw false false Y).real (A.shiftedRect η).carrierᶜ :=
    (div_le_iff₀ (Real.exp_pos z)).mpr (by rw [mul_comm]; exact hExpand)
  exact ⟨(by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hExpand' hδpos.le).trans hCouple.1),
    hCouple.2.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hContract hδpos.le)⟩

end

end ModerateDeviations
