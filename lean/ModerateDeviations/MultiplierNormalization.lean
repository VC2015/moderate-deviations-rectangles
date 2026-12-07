import ModerateDeviations.Multipliers
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Radial normalization of Gaussian multiplier coefficient rows. -/

namespace ModerateDeviations

open RectangleCLT
open scoped BigOperators

noncomputable section

private theorem sum_div_sq {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, (f i / a) ^ 2) = (∑ i, f i ^ 2) / a ^ 2 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- For each centering choice, the norm of the unstandardized multiplier row
is its empirical standard deviation. -/
theorem multiplierCoefficients_raw_row_norm {n d : ℕ}
    (centered : Bool) (sample : Fin n → Vector d) (j : Fin d) :
    Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i) ^ 2) =
      multiplierDenominator centered true sample j / Real.sqrt (n : ℝ) := by
  let f := fun i => multiplierResidual centered sample i j
  let a := Real.sqrt (n : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hQ : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change Real.sqrt (∑ i, (f i / a) ^ 2) = Real.sqrt (∑ i, f i ^ 2) / a
  rw [sum_div_sq, Real.sqrt_div hQ, Real.sqrt_sq ha]

/-- An empirical standard deviation within one half of one makes the
standardized coefficient row well-defined with positive denominator. -/
theorem multiplierDenominator_pos_of_raw_row_norm {n d : ℕ} (hn : 0 < n)
    (centered : Bool) (sample : Fin n → Vector d) (j : Fin d)
    (hNorm : |Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i) ^ 2) - 1|
      ≤ 1 / 2) :
    0 < multiplierDenominator centered true sample j := by
  rw [multiplierCoefficients_raw_row_norm] at hNorm
  have hRaw : 0 < multiplierDenominator centered true sample j / Real.sqrt (n : ℝ) := by
    linarith only [(abs_le.mp hNorm).1]
  exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mp hRaw

theorem multiplierCoefficients_standardized_gram_diagonal {n d : ℕ}
    (centered : Bool) (sample : Fin n → Vector d) (j : Fin d)
    (hDenom : 0 < multiplierDenominator centered true sample j) :
    (multiplierCoefficients centered true sample *
      (multiplierCoefficients centered true sample).transpose) j j = 1 := by
  let f := fun i => multiplierResidual centered sample i j
  let Q : ℝ := ∑ i, f i ^ 2
  let b := Real.sqrt Q
  have hb : 0 < b := hDenom
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Matrix.mul_apply]
  change (∑ i, (f i / b) * (f i / b)) = 1
  simp only [← pow_two, sum_div_sq]
  change Q / b ^ 2 = 1
  rw [Real.sq_sqrt hQ]
  exact div_self (ne_of_gt ((Real.sqrt_pos.mp hb) : 0 < Q))

/-- Standardization moves the row radially by the absolute empirical
standard-deviation error. The identity applies to both centering choices. -/
theorem multiplierCoefficients_raw_standardized_row_distance {n d : ℕ} (hn : 0 < n)
    (centered : Bool) (sample : Fin n → Vector d) (j : Fin d)
    (hDenom : 0 < multiplierDenominator centered true sample j) :
    Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i -
        multiplierCoefficients centered true sample j i) ^ 2) =
      |Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i) ^ 2) - 1| := by
  rw [multiplierCoefficients_raw_row_norm]
  let f := fun i => multiplierResidual centered sample i j
  let Q : ℝ := ∑ i, f i ^ 2
  let a := Real.sqrt (n : ℝ)
  let b := Real.sqrt Q
  have ha : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hb : 0 < b := hDenom
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change Real.sqrt (∑ i, (f i / a - f i / b) ^ 2) = |b / a - 1|
  have hSq : (∑ i, (f i / a - f i / b) ^ 2) = Q * (1 / a - 1 / b) ^ 2 := by
    calc
      _ = ∑ i, f i ^ 2 * (1 / a - 1 / b) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hSq, Real.sqrt_mul hQ, Real.sqrt_sq_eq_abs]
  change b * |1 / a - 1 / b| = |b / a - 1|
  calc
    _ = |b * (1 / a - 1 / b)| := by rw [abs_mul, abs_of_pos hb]
    _ = _ := by
      congr 1
      field_simp [ha.ne', hb.ne'] <;> ring

private def rowVector {n : ℕ} (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 _).symm f

private theorem rowVector_distance {n : ℕ} (f g : Fin n → ℝ) :
    ‖rowVector f - rowVector g‖ = Real.sqrt (∑ i, (f i - g i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [rowVector, Real.norm_eq_abs, sq_abs]

/-- On the common concentration event, raw and standardized coefficient rows
of either centering lie within 4ε of their corrected row. -/
theorem multiplierCoefficients_corrected_row_bound {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (corrected : Bool → Matrix (Fin d) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hNorm : ∀ (centered : Bool) j,
      |Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i) ^ 2) - 1| ≤ ε)
    (hCorrection : ∀ (centered : Bool) j,
      Real.sqrt (∑ i, (multiplierCoefficients centered true sample j i - corrected centered j i) ^ 2)
        ≤ 3 * ε) :
    ∀ (centered standardized : Bool) j,
      (∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2) ≤
        (4 * ε) ^ 2 := by
  intro centered standardized j
  have hStd := hCorrection centered j
  have hRadius : 0 ≤ 4 * ε := by positivity
  have hNonneg : 0 ≤
      ∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← Real.sq_sqrt hNonneg]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hRadius).mpr
  cases standardized
  · have hDenom : 0 < multiplierDenominator centered true sample j :=
      multiplierDenominator_pos_of_raw_row_norm hn centered sample j ((hNorm centered j).trans hε₁)
    have hRaw := multiplierCoefficients_raw_standardized_row_distance hn centered sample j hDenom
    let a := rowVector (multiplierCoefficients centered false sample j)
    let b := rowVector (multiplierCoefficients centered true sample j)
    let z := rowVector (corrected centered j)
    have ha : ‖a - b‖ ≤ ε := by
      dsimp only [a, b]
      rw [rowVector_distance, hRaw]
      exact hNorm centered j
    have hb : ‖b - z‖ ≤ 3 * ε := by
      dsimp only [b, z]
      rw [rowVector_distance]
      exact hStd
    have hadd : a - z = (a - b) + (b - z) := by abel
    change Real.sqrt (∑ i, ((multiplierCoefficients centered false sample j) i - corrected centered j i) ^ 2)
      ≤ _
    calc
      _ = ‖a - z‖ := (rowVector_distance _ _).symm
      _ ≤ ‖a - b‖ + ‖b - z‖ := hadd ▸ norm_add_le _ _
      _ ≤ ε + 3 * ε := add_le_add ha hb
      _ = _ := by ring
  · exact hStd.trans (by linarith)

/-- Centering an unstandardized multiplier row moves it by exactly the
absolute sample mean of the column. -/
theorem multiplierCoefficients_centering_row_distance {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (j : Fin d) :
    Real.sqrt (∑ i, (multiplierCoefficients true false sample j i -
      multiplierCoefficients false false sample j i) ^ 2) = |multiplierSampleMean sample j| := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTerms : ∀ i, multiplierCoefficients true false sample j i -
      multiplierCoefficients false false sample j i =
        -(multiplierSampleMean sample j / Real.sqrt (n : ℝ)) := by
    intro i
    simp only [multiplierCoefficients, multiplierDenominator, multiplierResidual,
      Bool.false_eq_true, if_false, if_true, sub_div, sub_sub_cancel_left]
  simp only [hTerms, neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, Real.sq_sqrt hn'.le]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn'.ne', Real.sqrt_sq_eq_abs]

/-- If the raw empirical norms and column means concentrate, every centered
or standardized multiplier row is close to the raw unstandardized row. -/
theorem multiplierCoefficients_each_dist_raw_le {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hSmall : u + v ≤ 1 / 2)
    (hMean : ∀ j, |multiplierSampleMean sample j| ≤ u)
    (hNorm : ∀ j,
      |Real.sqrt (∑ i, (multiplierCoefficients false false sample j i) ^ 2) - 1| ≤ v)
    (centered standardized : Bool) (j : Fin d) :
    Real.sqrt (∑ i, (multiplierCoefficients centered standardized sample j i -
      multiplierCoefficients false false sample j i) ^ 2) ≤ 2 * u + v := by
  let r := rowVector (multiplierCoefficients false false sample j)
  let a := rowVector (multiplierCoefficients centered false sample j)
  let b := rowVector (multiplierCoefficients centered true sample j)
  have ha : ‖a - r‖ ≤ u := by
    cases centered
    · simpa only [a, r, sub_self, norm_zero] using hu
    · dsimp only [a, r]
      rw [rowVector_distance, multiplierCoefficients_centering_row_distance hn]
      exact hMean j
  have hZero : rowVector (fun _ : Fin n => 0) = 0 := rfl
  have hNormR : |‖r‖ - 1| ≤ v := by
    have h := rowVector_distance (multiplierCoefficients false false sample j) (fun _ => 0)
    simp only [hZero, sub_zero] at h
    change |‖rowVector (multiplierCoefficients false false sample j)‖ - 1| ≤ v
    rw [h]
    exact hNorm j
  have hNormA : |‖a‖ - 1| ≤ u + v := by
    calc
      _ ≤ |‖a‖ - ‖r‖| + |‖r‖ - 1| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add ((abs_norm_sub_norm_le a r).trans ha) hNormR
  have hNormA' : |Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i) ^ 2) - 1| ≤ u + v := by
    have h := rowVector_distance (multiplierCoefficients centered false sample j) (fun _ => 0)
    simp only [hZero, sub_zero] at h
    rw [← h]
    exact hNormA
  have hDen : 0 < multiplierDenominator centered true sample j :=
    multiplierDenominator_pos_of_raw_row_norm hn centered sample j (hNormA'.trans hSmall)
  have hab : ‖a - b‖ ≤ u + v := by
    dsimp only [a, b]
    rw [rowVector_distance, multiplierCoefficients_raw_standardized_row_distance hn _ _ _ hDen]
    exact hNormA'
  rw [← rowVector_distance]
  cases standardized
  · exact ha.trans (by linarith)
  · change ‖b - r‖ ≤ _
    rw [show b - r = (b - a) + (a - r) by abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_sub_rev b a]
      linarith)

end

end ModerateDeviations
