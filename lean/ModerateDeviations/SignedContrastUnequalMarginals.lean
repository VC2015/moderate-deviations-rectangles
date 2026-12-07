import ModerateDeviations.SignedContrastPairGapComparison
import ModerateDeviations.IntrinsicThresholdDeformation

/-! Signed-contrast comparison after marginal normalization, with an
explicit bound on the difference of the paired standard deviations. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1 Set
open scoped Matrix

noncomputable section

/-- Marginal standard deviations, including zero coordinates. -/
def gaussianFactorMarginalStdDev {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : ℝ :=
  Real.sqrt ((A * A.transpose) j j)

/-- The factor obtained by dividing each row by its own standard deviation. -/
def gaussianFactorMarginalNormalize {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  scaledFactor (fun j => (gaussianFactorMarginalStdDev A j)⁻¹) A

private theorem gaussianFactorMarginalNormalize_diag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, 0 < gaussianFactorMarginalStdDev A j) (j : Fin d) :
    (gaussianFactorMarginalNormalize A * (gaussianFactorMarginalNormalize A).transpose) j j = 1 := by
  have hSq : gaussianFactorMarginalStdDev A j ^ 2 = (A * A.transpose) j j :=
    Real.sq_sqrt (Real.sqrt_pos.mp (hA j)).le
  rw [gaussianFactorMarginalNormalize, scaledFactor_gram, ← hSq]
  field_simp [(hA j).ne']
  ring

/-- For either sign, the raw chord variance consists of the normalized
chord multiplied by the product of marginal standard deviations, plus
the squared difference of those two deviations. -/
theorem signedPairVariance_marginalNormalize {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, 0 < gaussianFactorMarginalStdDev A j) (s : ℝ) (j k : Fin d) :
    let σ := gaussianFactorMarginalStdDev A
    let N := gaussianFactorMarginalNormalize A
    (σ j * σ k) * signedPairVariance (N * N.transpose) s j k =
      signedPairVariance (A * A.transpose) s j k - (σ j - σ k)^2 := by
  let σ := gaussianFactorMarginalStdDev A
  let N := gaussianFactorMarginalNormalize A
  change (σ j * σ k) * signedPairVariance (N * N.transpose) s j k =
    signedPairVariance (A * A.transpose) s j k - (σ j - σ k)^2
  have hSq (i : Fin d) : σ i ^ 2 = (A * A.transpose) i i := Real.sq_sqrt (Real.sqrt_pos.mp (hA i)).le
  have hEntry (i l : Fin d) : (N * N.transpose) i l =
      (σ i)⁻¹ * (σ l)⁻¹ * (A * A.transpose) i l := scaledFactor_gram _ _ _ _
  rw [signedPairVariance, gaussianFactorMarginalNormalize_diag A hA j,
    gaussianFactorMarginalNormalize_diag A hA k, hEntry j k, hEntry k j,
    signedPairVariance, ← hSq j, ← hSq k]
  have hj : σ j ≠ 0 := (hA j).ne'
  have hk : σ k ≠ 0 := (hA k).ne'
  field_simp [hj, hk]
  ring

private theorem marginalStdDev_log_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (hB : ∀ j, |(B * B.transpose) j j - 1| ≤ δ) (j : Fin d) :
    |Real.log (gaussianFactorMarginalStdDev B j)| ≤ δ := by
  let x := (B * B.transpose) j j
  let σ := gaussianFactorMarginalStdDev B j
  have hX : |x - 1| ≤ δ := hB j
  have hx₁ : 1 / 2 ≤ x := by linarith only [(abs_le.mp hX).1, hδ₁]
  have hx : 0 < x := by linarith
  have hLo := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv, ← one_div, div_sub_one hx.ne'] at hLo
  have hDiv : (1 - x) / x ≤ 2 * δ := by
    apply (div_le_iff₀ hx).mpr
    nlinarith only [(abs_le.mp hX).1, mul_nonneg hδ (show 0 ≤ 2*x - 1 by linarith)]
  have hLog : |Real.log x| ≤ 2 * δ := by
    apply abs_le.mpr
    constructor <;> linarith only [hLo, hDiv, Real.log_le_sub_one_of_pos hx, (abs_le.mp hX).2, hδ]
  have hσ : σ^2 = x := Real.sq_sqrt hx.le
  rw [← hσ, Real.log_pow, abs_mul, show |((2 : ℕ) : ℝ)| = 2 by norm_num] at hLog
  exact (by linarith only [hLog] : |Real.log σ| ≤ δ)

/-- The original signed-contrast error remains linear after marginal
normalization if the squared standard-deviation mismatch is controlled
relative to each reference contrast. -/
theorem SignedContrastError.marginalNormalize_of_stdDev_gap {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} {δ L : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2) (hL : 0 ≤ L)
    (hGap : ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (gaussianFactorMarginalStdDev B j - gaussianFactorMarginalStdDev B k)^2 ≤
        L * δ * signedPairVariance (A * A.transpose) s j k) :
    SignedContrastError (gaussianFactorMarginalNormalize B * (gaussianFactorMarginalNormalize B).transpose)
      (A * A.transpose) (2 * (2 + L) * δ) := by
  let σ := gaussianFactorMarginalStdDev B
  let N := gaussianFactorMarginalNormalize B
  have hVar (j : Fin d) : |(B * B.transpose) j j - 1| ≤ δ := by
    simpa only [hA, mul_one] using h.coordinate j
  have hLow (j : Fin d) : 1 - δ ≤ (B * B.transpose) j j := by
    linarith only [(abs_le.mp (hVar j)).1]
  have hHigh (j : Fin d) : (B * B.transpose) j j ≤ 1 + δ := by
    linarith only [(abs_le.mp (hVar j)).2]
  have hσ (j : Fin d) : 0 < σ j := Real.sqrt_pos.mpr (by linarith only [hLow j, hδ₁])
  constructor
  · intro j
    rw [hA, gaussianFactorMarginalNormalize_diag B hσ, sub_self, abs_zero, mul_one]
    positivity
  · intro j k hjk s hs
    let r := signedPairVariance (A * A.transpose) s j k
    let q := signedPairVariance (B * B.transpose) s j k
    let qN := signedPairVariance (N * N.transpose) s j k
    let p := σ j * σ k
    let Δ := (σ j - σ k)^2
    have hp : 0 < p := mul_pos (hσ j) (hσ k)
    have hpLo : 1 - δ ≤ p := by
      have hSq := Real.mul_self_sqrt (by linarith only [hδ₁] : 0 ≤ 1 - δ)
      rw [← hSq]
      exact mul_le_mul (Real.sqrt_le_sqrt (hLow j)) (Real.sqrt_le_sqrt (hLow k))
        (Real.sqrt_nonneg _) (hσ j).le
    have hpHi : p ≤ 1 + δ := by
      have hSq := Real.mul_self_sqrt (by positivity : 0 ≤ 1 + δ)
      rw [← hSq]
      exact mul_le_mul (Real.sqrt_le_sqrt (hHigh j)) (Real.sqrt_le_sqrt (hHigh k))
        (hσ k).le (Real.sqrt_nonneg _)
    have hpAbs : |1 - p| ≤ δ := by
      apply abs_le.mpr
      constructor <;> linarith only [hpLo, hpHi]
    have hr : 0 ≤ r := by
      rcases hs with rfl | rfl
      · have hSquare := signedRepresentative_rowNorm_sq A false j k
        simp only [Bool.false_eq_true, if_false] at hSquare
        change 0 ≤ signedPairVariance (A * A.transpose) (-1) j k
        rw [← hSquare]
        exact sq_nonneg _
      · have hSquare := signedRepresentative_rowNorm_sq A true j k
        simp only [if_true] at hSquare
        change 0 ≤ signedPairVariance (A * A.transpose) 1 j k
        rw [← hSquare]
        exact sq_nonneg _
    have hEq : p * qN = q - Δ := signedPairVariance_marginalNormalize B hσ s j k
    have hScale : Δ ≤ L * δ * r := hGap j k hjk s hs
    have hAbs : |qN - r| * p ≤ (2 + L) * δ * r := by
      rw [← abs_of_pos hp, ← abs_mul, show (qN-r)*p = (q-r)-Δ+(1-p)*r by linarith only [hEq]]
      have hLast : |(1-p)*r| ≤ δ*r := by
        rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_right hpAbs hr
      have hΔ : |Δ| ≤ L*δ*r := by rwa [abs_of_nonneg (sq_nonneg _)]
      exact (abs_add_le _ _).trans ((add_le_add
        ((abs_sub _ _).trans (add_le_add (h.pair j k hjk s hs) hΔ)) hLast).trans_eq (by ring))
    have hpHalf : 1/2 ≤ p := by linarith only [hpLo, hδ₁]
    have hh := (mul_le_mul_of_nonneg_left hpHalf (abs_nonneg (qN-r))).trans hAbs
    change |qN-r| ≤ 2*(2+L)*δ*r
    linarith only [hh]

/-- With the stated control of the quadratic mismatch between marginal
standard deviations, the closed-rectangle comparison has a linear rate.
Only the threshold deformation term uses the original Gaussian width. -/
theorem signedContrast_gaussianClosedRectangle_of_stdDev_gap {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ L : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2) (hL : 0 ≤ L)
    (hGap : ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (gaussianFactorMarginalStdDev B j - gaussianFactorMarginalStdDev B k)^2 ≤
        L * δ * signedPairVariance (A * A.transpose) s j k) (Q : ClosedRectangle d) :
    |(gaussianLaw B).real Q.carrier - (gaussianLaw A).real Q.carrier| ≤
      (2 * (2 + L) * signedContrastPairComparisonConstant * dimensionLog d +
        gaussianRectangleMultiplicativeConstant * (gaussianMaximumMean A)^2) * δ := by
  let σ := gaussianFactorMarginalStdDev B
  let N := gaussianFactorMarginalNormalize B
  let c (j : Fin d) := -Real.log (σ j)
  let Q' := multiplicativeThresholdRectangle Q c
  have hVar (j : Fin d) : |(B * B.transpose) j j - 1| ≤ δ := by
    simpa only [hA, mul_one] using h.coordinate j
  have hσ (j : Fin d) : 0 < σ j := Real.sqrt_pos.mpr (by linarith only [(abs_le.mp (hVar j)).1, hδ₁])
  have hN : ∀ j, (N * N.transpose) j j = 1 := gaussianFactorMarginalNormalize_diag B hσ
  have hErr : SignedContrastError (N * N.transpose) (A * A.transpose) (2 * (2 + L) * δ) :=
    h.marginalNormalize_of_stdDev_gap hA hδ hδ₁ hL hGap
  have hMass : (gaussianLaw N).real Q'.carrier = (gaussianLaw B).real Q.carrier := by
    rw [show gaussianLaw N = (gaussianLaw B).map (diagonalScale (fun j => (σ j)⁻¹)) from
      (gaussianLaw_map_diagonalScale _ _).symm,
      map_measureReal_apply (measurable_diagonalScale _) Q'.measurableSet_carrier]
    congr 1
    ext x
    change diagonalScale (fun j => (σ j)⁻¹) x ∈ Q'.carrier ↔ x ∈ Q.carrier
    rw [show Q' = multiplicativeThresholdRectangle Q c from rfl, mem_multiplicativeThresholdRectangle]
    have hX : (fun j => diagonalScale (fun j => (σ j)⁻¹) x j / Real.exp (c j)) = x := by
      funext j
      change (σ j)⁻¹ * x j / Real.exp (-Real.log (σ j)) = x j
      rw [Real.exp_neg, Real.exp_log (hσ j)]
      field_simp [(hσ j).ne']
    rw [hX]
  have hDistance := signedContrast_gaussianComparison_unit hd A N hErr hA hN (by positivity)
  have hQ' := (rectangleError_le_rectangleDistance (gaussianLaw N) id A Q'.toRect).trans hDistance
  have hQ₁ : |(gaussianLaw N).real Q'.carrier - (gaussianLaw A).real Q'.carrier| ≤
      signedContrastPairComparisonConstant * dimensionLog d * (2 * (2 + L) * δ) := hQ'
  have hThreshold := gaussianClosedRectangle_multiplicativeThreshold_le hd A hA Q c hδ
    (fun j => by simpa only [c, abs_neg] using marginalStdDev_log_le B hδ hδ₁ hVar j)
  rw [hMass] at hQ₁
  exact ((abs_sub_le _ ((gaussianLaw A).real Q'.carrier) _).trans
    (add_le_add hQ₁ hThreshold)).trans_eq (by ring)

/-- The same comparison holds for every rectangle endpoint convention. -/
theorem signedContrast_gaussianComparison_of_stdDev_gap {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ L : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2) (hL : 0 ≤ L)
    (hGap : ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (gaussianFactorMarginalStdDev B j - gaussianFactorMarginalStdDev B k)^2 ≤
        L * δ * signedPairVariance (A * A.transpose) s j k) :
    rectangleDistance (gaussianLaw B) id A ≤
      (2 * (2 + L) * signedContrastPairComparisonConstant * dimensionLog d +
        gaussianRectangleMultiplicativeConstant * (gaussianMaximumMean A)^2) * δ := by
  apply rectangleDistance_le
  intro R
  apply rectangle_abs_probability_le_of_closedBox hd (gaussianLaw B) (gaussianLaw A) _ R
  intro lo hi
  by_cases hBox : ∀ j, lo j ≤ hi j
  · let Q : ClosedRectangle d :=
      ⟨fun j => (lo j : EReal), fun j => (hi j : EReal), fun j => EReal.coe_le_coe_iff.mpr (hBox j)⟩
    have hSet : Q.carrier = (Rect.closedBox lo hi).carrier := by
      ext x
      simp [Q, Rect.carrier, Rect.closedBox, Set.mem_pi, forall_and]
      rfl
    simpa only [hSet] using signedContrast_gaussianClosedRectangle_of_stdDev_gap hd A B h hA hδ hδ₁ hL hGap Q
  · push_neg at hBox
    obtain ⟨j, hj⟩ := hBox
    have hEmpty : (Rect.closedBox lo hi).carrier = ∅ := by
      apply Set.subset_empty_iff.mp
      intro x hx
      have hh := hx j (Set.mem_univ j)
      exact (not_le_of_gt hj) (hh.1.trans hh.2)
    rw [hEmpty, measureReal_empty, measureReal_empty, sub_self, abs_zero]
    exact (abs_nonneg _).trans (signedContrast_gaussianClosedRectangle_of_stdDev_gap hd A B h hA hδ hδ₁ hL
      hGap ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩)

/-- Marginal variance accuracy alone bounds the quadratic mismatch in
standard deviations by `2 δ²`. -/
theorem gaussianFactorMarginalStdDev_gap_sq_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hδ₁ : δ ≤ 1/2)
    (hB : ∀ j, |(B * B.transpose) j j - 1| ≤ δ) (j k : Fin d) :
    (gaussianFactorMarginalStdDev B j - gaussianFactorMarginalStdDev B k)^2 ≤ 2 * δ^2 := by
  let σ := gaussianFactorMarginalStdDev B
  let v (i : Fin d) := (B * B.transpose) i i
  have hv (i : Fin d) : 1 / 2 ≤ v i := by linarith only [(abs_le.mp (hB i)).1, hδ₁]
  have hσ (i : Fin d) : Real.sqrt (1/2) ≤ σ i := Real.sqrt_le_sqrt (hv i)
  have hProd : 1/2 ≤ σ j * σ k := by
    rw [← Real.mul_self_sqrt (show 0 ≤ (1/2 : ℝ) by norm_num)]
    exact mul_le_mul (hσ j) (hσ k) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSq (i : Fin d) : σ i ^ 2 = v i := Real.sq_sqrt (by linarith only [hv i])
  have hSum : 2 ≤ (σ j + σ k)^2 := by nlinarith only [hSq j, hSq k, hv j, hv k, hProd]
  have hDiff : |v j - v k| ≤ 2*δ := by
    calc
      _ ≤ |v j - 1| + |v k - 1| := by
        rw [abs_sub_comm (v k) 1]
        exact abs_sub_le (v j) 1 (v k)
      _ ≤ δ + δ := add_le_add (hB j) (hB k)
      _ = _ := by ring
  have hDiffSq := pow_le_pow_left₀ (abs_nonneg _) hDiff 2
  rw [sq_abs, (show v j = σ j ^ 2 from (hSq j).symm),
    (show v k = σ k ^ 2 from (hSq k).symm)] at hDiffSq
  have hBound := mul_le_mul_of_nonneg_left hSum (sq_nonneg (σ j - σ k))
  change (σ j - σ k)^2 ≤ 2 * δ^2
  nlinarith only [hBound, hDiffSq]

/-- A signed reference variance of at least `2 δ` is sufficient for the
unequal-marginal comparison, with mismatch coefficient one. -/
theorem signedContrast_gaussianComparison_of_reference_pairVariance {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/2)
    (hPair : ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
      2 * δ ≤ signedPairVariance (A * A.transpose) s j k) :
    rectangleDistance (gaussianLaw B) id A ≤
      (6 * signedContrastPairComparisonConstant * dimensionLog d +
        gaussianRectangleMultiplicativeConstant * (gaussianMaximumMean A)^2) * δ := by
  have hVar (j : Fin d) : |(B * B.transpose) j j - 1| ≤ δ := by
    simpa only [hA, mul_one] using h.coordinate j
  have hGap (j k : Fin d) (hjk : j ≠ k) (s : ℝ) (hs : s = -1 ∨ s = 1) :
      (gaussianFactorMarginalStdDev B j - gaussianFactorMarginalStdDev B k)^2 ≤
        1 * δ * signedPairVariance (A * A.transpose) s j k := by
    refine (gaussianFactorMarginalStdDev_gap_sq_le B hδ₁ hVar j k).trans ?_
    exact (show 2 * δ^2 = 1 * δ * (2 * δ) by ring).trans_le
      (mul_le_mul_of_nonneg_left (hPair j k hjk s hs) (by positivity))
  simpa only [show (2 : ℝ) * (2 + 1) = 6 by norm_num] using
    signedContrast_gaussianComparison_of_stdDev_gap hd A B h hA hδ hδ₁ zero_le_one hGap

end

end ModerateDeviations
