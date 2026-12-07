import ModerateDeviations.EnvelopeCentering
import ModerateDeviations.HazardDisplacements
import ModerateDeviations.HazardSingular
import ModerateDeviations.MultiplierNormalization
import ModerateDeviations.OrliczMultiplierCoupling

/-! Conditional comparison of centered and raw standardized multiplier maxima. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- The centering displacement of a normalized coefficient row is at most
twice the Euclidean length of its column-mean vector divided by the raw norm. -/
theorem multiplierCoefficients_centered_standardized_row_distance_le {n d : ℕ}
    (sample : Fin n → Vector d) (j : Fin d)
    (hD : 0 < multiplierDenominator false true sample j) :
    Real.sqrt (∑ i, (multiplierCoefficients true true sample j i -
      multiplierCoefficients false true sample j i) ^ 2) ≤
      2 * Real.sqrt (n : ℝ) * |multiplierSampleMean sample j| /
        multiplierDenominator false true sample j := by
  let Y : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm
    (fun i => multiplierResidual true sample i j)
  let Z : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm
    (fun i => multiplierResidual false sample i j)
  have hNorm (c : Bool) :
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => multiplierResidual c sample i j)‖ =
        multiplierDenominator c true sample j := by
    rw [EuclideanSpace.norm_eq]
    simp [multiplierDenominator, Real.norm_eq_abs, sq_abs]
  have hDiff : ‖Y - Z‖ = Real.sqrt (n : ℝ) * |multiplierSampleMean sample j| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Y, Z, PiLp.sub_apply, WithLp.equiv_symm_pi_apply, multiplierResidual,
      if_true, Bool.false_eq_true, if_false, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (abs_nonneg _)]
  have h := unitNormalization_sub_le Y Z (show 0 < ‖Z‖ by rwa [hNorm false])
  change ‖‖Y‖⁻¹ • Y - ‖Z‖⁻¹ • Z‖ ≤ 2 * ‖Y - Z‖ / ‖Z‖ at h
  rw [hDiff, show ‖Y‖ = _ from hNorm true, show ‖Z‖ = _ from hNorm false,
    EuclideanSpace.norm_eq] at h
  simpa only [Y, Z, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_pi_apply,
    Real.norm_eq_abs, sq_abs, multiplierCoefficients, div_eq_inv_mul, mul_assoc] using h

private theorem oneSidedMaximumRectangle_shiftedRect_carrier (d : ℕ) (x t : ℝ) :
    ((oneSidedMaximumRectangle d x).shiftedRect t).carrier =
      (oneSidedMaximumRectangle d (x + t)).carrier := by
  ext z
  simp [ClosedRectangle.mem_shiftedRect, ClosedRectangle.mem_carrier, oneSidedMaximumRectangle,
    ← EReal.coe_sub, ← EReal.coe_add, sub_le_iff_le_add]

/-- The raw standardized maximum has the one-sided Gaussian hazard bound.
All its raw denominators are positive, while the Gram matrix may be singular. -/
theorem standardizedRawMultiplier_maximum_tail_le_exp_mul {n d : ℕ}
    (sample : Fin n → Vector d) (hDen : ∀ j, 0 < multiplierDenominator false true sample j)
    {u v : ℝ} (huv : u ≤ v) :
    (multiplierLaw false true sample).real (oneSidedMaximumRectangle d u).carrierᶜ ≤
      Real.exp (Real.exp (3 / 2) * (1 + max v 0) * (v - u)) *
        (multiplierLaw false true sample).real (oneSidedMaximumRectangle d v).carrierᶜ := by
  rcases huv.eq_or_lt with rfl | huv
  · simp
  let C := multiplierCoefficients false true sample
  have hFace (x : ℝ) :
      (multiplierLaw false true sample).real (oneSidedMaximumRectangle d x).carrierᶜ =
        gaussianFaceExit C (fun _ => x) := by
    unfold multiplierLaw gaussianFaceExit
    rw [map_measureReal_apply (measurable_multiplierDraw_fixed false true sample)
      (oneSidedMaximumRectangle d x).measurableSet_carrier.compl]
    congr 1
    ext e
    simp [oneSidedMaximumRectangle, ClosedRectangle.mem_carrier, not_le,
      multiplierDraw, C, faceDot, Matrix.mulVec, dotProduct]
  have hRow (j : Fin d) : vectorNormSq (C j) = 1 := by
    simpa only [vectorNormSq, C, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      multiplierCoefficients_standardized_gram_diagonal false sample j (hDen j)
  rw [hFace u, hFace v]
  have hPos : 0 < Real.exp (3 / 2 : ℝ) * (1 + max v 0) * (v - u) := by
    have hv := le_max_right v (0 : ℝ)
    exact mul_pos (mul_pos (Real.exp_pos _) (by linarith)) (sub_pos.mpr huv)
  exact gaussianFaceExit_le_exp_mul_of_hazardBudget_singular C hRow (fun _ => v) (fun _ => u)
    hPos (fun _ => huv.le) (fun _ => normalCumulativeHazard_diff_le_positivePart huv.le)

/-- A shared multiplier draw gives the centered maximum's tails at the
paper's shifted thresholds and exceptional probability. -/
theorem standardizedMultiplier_maximum_centering_sandwich {n d : ℕ}
    (sample : Fin n → Vector d) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hRows : ∀ j, (∑ i, (multiplierCoefficients true true sample j i -
      multiplierCoefficients false true sample j i) ^ 2) ≤ b ^ 2) (x : ℝ) :
    let η := b * Real.sqrt (2 * s)
    let δ := 2 * (d : ℝ) * Real.exp (-s)
    let raw := multiplierLaw false true sample
    let c := multiplierLaw true true sample
    raw.real (oneSidedMaximumRectangle d (x + η)).carrierᶜ - δ ≤
      c.real (oneSidedMaximumRectangle d x).carrierᶜ ∧
    c.real (oneSidedMaximumRectangle d x).carrierᶜ ≤
      raw.real (oneSidedMaximumRectangle d (x - η)).carrierᶜ + δ := by
  let η := b * Real.sqrt (2 * s)
  let δ := 2 * (d : ℝ) * Real.exp (-s)
  let F := multiplierDraw true true sample
  let R := multiplierDraw false true sample
  let bad : Set (Vector n) := {e | η < ‖F e - R e‖}
  have hBad : (standardGaussian n).real bad ≤ δ := by
    let A := multiplierCoefficients true true sample - multiplierCoefficients false true sample
    have hA (e : Vector n) : A.mulVec e = F e - R e := Matrix.sub_mulVec _ _ _
    simpa only [δ, η, bad, hA] using standardGaussian_rectangular_norm_tail A hb hs hRows
  have hMove (e : Vector n) (he : e ∉ bad) (j : Fin d) : |F e j - R e j| ≤ η := by
    have h := norm_le_pi_norm (F e - R e) j
    exact (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using h :
      |F e j - R e j| ≤ ‖F e - R e‖).trans (le_of_not_gt he)
  have h := coupledExit_shiftedRect_sandwich (standardGaussian n)
    (oneSidedMaximumRectangle d x) F R bad hMove
  dsimp only at h
  rw [oneSidedMaximumRectangle_shiftedRect_carrier,
    oneSidedMaximumRectangle_shiftedRect_carrier, ← sub_eq_add_neg] at h
  have hMap (c : Bool) (t : ℝ) :
      (multiplierLaw c true sample).real (oneSidedMaximumRectangle d t).carrierᶜ =
        (standardGaussian n).real
          (multiplierDraw c true sample ⁻¹' (oneSidedMaximumRectangle d t).carrier)ᶜ :=
    map_measureReal_apply (measurable_multiplierDraw_fixed c true sample)
      (oneSidedMaximumRectangle d t).measurableSet_carrier.compl
  dsimp only
  simp only [hMap]
  exact ⟨(sub_le_sub_left ((measureReal_mono Set.inter_subset_right).trans hBad) _).trans h.1,
    h.2.trans (add_le_add_left ((measureReal_mono Set.inter_subset_right).trans hBad) _)⟩

/-- Shifting the raw maximum by the coupling radius costs the displayed
multiplicative hazard factor. The additive term is the Gaussian union bound. -/
theorem standardizedMultiplier_maximum_centering_relative {n d : ℕ}
    (sample : Fin n → Vector d) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hDen : ∀ j, 0 < multiplierDenominator false true sample j)
    (hRows : ∀ j, (∑ i, (multiplierCoefficients true true sample j i -
      multiplierCoefficients false true sample j i) ^ 2) ≤ b ^ 2) (x : ℝ) :
    let η := b * Real.sqrt (2 * s)
    let δ := 2 * (d : ℝ) * Real.exp (-s)
    let K := Real.exp (3 / 2) * (1 + max (x + η) 0) * η
    let A := (oneSidedMaximumRectangle d x).carrierᶜ
    let raw := (multiplierLaw false true sample).real A
    let c := (multiplierLaw true true sample).real A
    raw / Real.exp K - δ ≤ c ∧ c ≤ Real.exp K * raw + δ := by
  let η := b * Real.sqrt (2 * s)
  let K := Real.exp (3 / 2) * (1 + max (x + η) 0) * η
  have hη : 0 ≤ η := by positivity
  have h₁ := standardizedRawMultiplier_maximum_tail_le_exp_mul sample hDen
    (le_add_of_nonneg_right (a := x) hη)
  rw [add_sub_cancel_left] at h₁
  have h₂ := standardizedRawMultiplier_maximum_tail_le_exp_mul sample hDen (sub_le_self x hη)
  rw [sub_sub_cancel] at h₂
  have hK : Real.exp (Real.exp (3 / 2) * (1 + max x 0) * η) ≤ Real.exp K := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (max_le_max_right 0 (le_add_of_nonneg_right hη)) 1)
      (Real.exp_nonneg _)) hη
  obtain ⟨hL, hU⟩ := standardizedMultiplier_maximum_centering_sandwich sample hb hs hRows x
  exact ⟨(sub_le_sub_right ((div_le_iff₀ (Real.exp_pos K)).2 (by
      simpa only [K, η, mul_comm] using h₁)) _).trans hL,
    hU.trans (add_le_add_right (h₂.trans (mul_le_mul_of_nonneg_right hK (measureReal_nonneg))) _)⟩

end

end ModerateDeviations
