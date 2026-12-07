import ModerateDeviations.SignedContrastGaussianLift
import ModerateDeviations.SignedContrastWidth
import RectangleCLTArxivV1.GaussianAdditionWidth
import RectangleCLTArxivV1.TransfersBounded

/-! The probability comparison between the Gaussian law with unequal
marginal variances and its unit-diagonal Gaussian lift. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1 Set
open scoped Matrix

noncomputable section

private theorem gaussianRectangleDistance_swap_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    rectangleDistance (gaussianLaw A) id B ≤ rectangleDistance (gaussianLaw B) id A := by
  apply rectangleDistance_le
  intro R
  simpa only [rectangleError, Set.preimage_id, abs_sub_comm] using
    rectangleError_le_rectangleDistance (gaussianLaw B) id A R

private theorem abs_log_le_of_abs_sub_one_le {x δ : ℝ} (hx : 1 / 2 ≤ x)
    (hδ : 0 ≤ δ) (h : |x - 1| ≤ δ) : |Real.log x| ≤ 2 * δ := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hLo := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [Real.log_inv, ← one_div, div_sub_one hx₀.ne'] at hLo
  have hRat : (1 - x) / x ≤ 2 * δ := by
    apply (div_le_iff₀ hx₀).mpr
    nlinarith only [(abs_le.mp h).1, mul_nonneg hδ (show 0 ≤ 2*x - 1 by linarith only [hx])]
  apply abs_le.mpr
  constructor <;> linarith only [hLo, hRat, Real.log_le_sub_one_of_pos hx₀, (abs_le.mp h).2, hδ]

/-- Positive coordinate scaling of a unit-diagonal Gaussian changes its
rectangle law by the proved multiplicative threshold bound. -/
theorem gaussianPositiveScale_rectangleDistance_le {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A * A.transpose) j j = 1)
    (s : Vector d) (hs : ∀ j, 0 < s j) {D : ℝ} (hD : 0 ≤ D) (hLog : ∀ j, |Real.log (s j)| ≤ D) :
    rectangleDistance (gaussianLaw (scaledFactor s A)) id A ≤
      gaussianRectangleMultiplicativeConstant * D * (gaussianMaximumMean A)^2 := by
  let c : Vector d := fun j => - Real.log (s j)
  have hC (j : Fin d) : |c j| ≤ D := by simpa only [c, abs_neg] using hLog j
  have hBox (Q : ClosedRectangle d) :
      (gaussianLaw (scaledFactor s A)).real Q.carrier =
      (gaussianLaw A).real (multiplicativeThresholdRectangle Q c).carrier := by
    rw [← gaussianLaw_map_diagonalScale, map_measureReal_apply (measurable_diagonalScale _) Q.measurableSet_carrier]
    congr 1
    ext x
    rw [Set.mem_preimage, mem_multiplicativeThresholdRectangle]
    have hx : diagonalScale s x = fun j => x j / Real.exp (c j) := by
      funext j
      change s j * x j = x j / Real.exp (-Real.log (s j))
      rw [Real.exp_neg, Real.exp_log (hs j), div_inv_eq_mul, mul_comm]
    rw [hx]
  have hClosed (Q : ClosedRectangle d) :
      |(gaussianLaw (scaledFactor s A)).real Q.carrier - (gaussianLaw A).real Q.carrier| ≤
        gaussianRectangleMultiplicativeConstant * D * (gaussianMaximumMean A)^2 := by
    rw [hBox Q]
    exact gaussianClosedRectangle_multiplicativeThreshold_le hd A hA Q c hD hC
  apply rectangleDistance_le
  intro R
  apply rectangle_abs_probability_le_of_closedBox hd (gaussianLaw (scaledFactor s A)) (gaussianLaw A) _ R
  intro lo hi
  by_cases hEnds : ∀ j, lo j ≤ hi j
  · let Q : ClosedRectangle d :=
      ⟨fun j => (lo j : EReal), fun j => (hi j : EReal), fun j => EReal.coe_le_coe_iff.mpr (hEnds j)⟩
    have hCarrier : Q.carrier = (Rect.closedBox lo hi).carrier := by
      ext x
      simp [Q, Rect.carrier, Rect.closedBox, Set.mem_pi, forall_and]
      rfl
    simpa only [hCarrier] using hClosed Q
  · push_neg at hEnds
    obtain ⟨j, hj⟩ := hEnds
    have hEmpty : (Rect.closedBox lo hi).carrier = ∅ := by
      apply Set.subset_empty_iff.mp
      intro x hx
      have hh := hx j (Set.mem_univ j)
      exact (not_le_of_gt hj) (hh.1.trans hh.2)
    rw [hEmpty, measureReal_empty, measureReal_empty, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hClosed ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩)

/-- Constant for comparing a Gaussian with its lift at normalized width. -/
def gaussianLiftRectangleConstant : ℝ := 8 + 4 * gaussianRectangleMultiplicativeConstant

private theorem gaussianRectangleMultiplicativeConstant_nonneg_for_lift :
    0 ≤ gaussianRectangleMultiplicativeConstant := by
  unfold gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
  positivity

/-- A square factor of the lift has rectangle distance `O(δ g²)` from the
original law, with `g` the width of the marginally normalized Gaussian.
The result follows by conditioning on the independent added Gaussian and
bounding the two deterministic scale changes. -/
theorem gaussianLift_rectangleDistance_le {d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4)
    (hB : ∀ j, |(B * B.transpose) j j - 1| ≤ δ) :
    ∃ D : Matrix (Fin d) (Fin d) ℝ,
      D * D.transpose = gaussianFactorLift B * (gaussianFactorLift B).transpose ∧
      (∀ j, (D * D.transpose) j j = 1) ∧
      rectangleDistance (gaussianLaw B) id D ≤
        gaussianLiftRectangleConstant * δ * (gaussianMaximumMean (gaussianFactorMarginalNormalize B))^2 := by
  let σ := gaussianFactorMarginalStdDev B
  let a := gaussianLiftWeight B
  let e := gaussianLiftDeviation B
  let N := gaussianFactorMarginalNormalize B
  let U := scaledFactor a N
  let V := scaledFactor e N
  let T := gaussianFactorLift B
  let g := gaussianMaximumMean N
  let M := gaussianRectangleMultiplicativeConstant
  have hσδ (j : Fin d) : |σ j - 1| ≤ δ := gaussianLiftDeviation_abs_le B hB j
  have hσHalf (j : Fin d) : 1/2 ≤ σ j := by linarith only [(abs_le.mp (hσδ j)).1, hδ₁]
  have hσ (j : Fin d) : 0 < σ j := (by norm_num : (0 : ℝ) < 1/2).trans_le (hσHalf j)
  have he (j : Fin d) : |e j| ≤ δ := gaussianLiftDeviation_abs_le B hB j
  have heOne (j : Fin d) : |e j| ≤ 1 := (he j).trans (by linarith only [hδ₁])
  have haHalf (j : Fin d) : 1/2 ≤ a j := gaussianLiftWeight_ge_half B hδ hδ₁ he j
  have ha (j : Fin d) : 0 < a j := (by norm_num : (0 : ℝ) < 1/2).trans_le (haHalf j)
  have haSq (j : Fin d) : (a j)^2 = 1 - (e j)^2 := by
    change Real.sqrt (1 - (e j)^2) ^ 2 = _
    apply Real.sq_sqrt
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (heOne j) 2
    rw [sq_abs, one_pow] at hSq
    exact sub_nonneg.mpr hSq
  have haOne (j : Fin d) : a j ≤ 1 := (sq_le_sq₀ (ha j).le zero_le_one).mp (by
    rw [haSq j, one_pow]
    exact sub_le_self _ (sq_nonneg _))
  have haDiff (j : Fin d) : |a j - 1| ≤ δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (haOne j))]
    have heSq := pow_le_pow_left₀ (abs_nonneg _) (he j) 2
    rw [sq_abs] at heSq
    have haBound := mul_nonneg (ha j).le (sub_nonneg.mpr (haOne j))
    nlinarith only [haSq j, heSq, haBound, mul_nonneg hδ (show 0 ≤ 1-δ by linarith only [hδ₁])]
  have hN (j : Fin d) : (N * N.transpose) j j = 1 := by
    have hEq : (σ j)^2 = (B * B.transpose) j j := Real.sq_sqrt (Real.sqrt_pos.mp (hσ j)).le
    change (gaussianFactorMarginalNormalize B * (gaussianFactorMarginalNormalize B).transpose) j j = 1
    rw [gaussianFactorMarginalNormalize, scaledFactor_gram, ← hEq]
    change (σ j)⁻¹ * (σ j)⁻¹ * (σ j)^2 = 1
    field_simp [(hσ j).ne']
    ring
  have hPSD : (T * T.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose T
  obtain ⟨D, hD⟩ := gaussianComparison_factor_exists hPSD
  have hDunit (j : Fin d) : (D * D.transpose) j j = 1 := by
    rw [hD]
    exact gaussianFactorLift_gram_diag B hσ heOne j
  have hCov : D * D.transpose = U * U.transpose + V * V.transpose := by
    ext j k
    rw [hD]
    change (gaussianFactorLift B * (gaussianFactorLift B).transpose) j k =
      (scaledFactor a N * (scaledFactor a N).transpose) j k + (scaledFactor e N * (scaledFactor e N).transpose) j k
    rw [gaussianFactorLift_gram_apply, scaledFactor_gram, scaledFactor_gram]
    change (N * N.transpose) j k * (a j*a k + e j*e k) = _
    ring
  have hUvar (j : Fin d) : 1/4 ≤ (U * U.transpose) j j := by
    change 1/4 ≤ (scaledFactor a N * (scaledFactor a N).transpose) j j
    rw [scaledFactor_gram, hN, mul_one, ← pow_two, show (1/4 : ℝ) = (1/2)^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) (haHalf j) 2
  have hg : 0 ≤ g := gaussianMaximumMean_nonneg _
  have hUg : gaussianMaximumMean U ≤ g := by
    simpa only [one_mul] using gaussianMaximumMean_scaledFactor_le N a zero_le_one
      (fun j => (abs_of_nonneg (ha j).le).symm ▸ haOne j)
  have hVg : gaussianMaximumMean V ≤ δ*g := gaussianMaximumMean_scaledFactor_le N e hδ he
  have hAdd := gaussian_addition_factor_rectangleDistance_le hd U V D hCov
    (show 0 < (1/4 : ℝ) by norm_num) hUvar
  have hDU : rectangleDistance (gaussianLaw D) id U ≤ 8*δ*g^2 := by
    refine hAdd.trans ?_
    calc
      _ ≤ (2/(1/4 : ℝ)) * (g * (δ*g)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hUg hVg (gaussianMaximumMean_nonneg _) hg) (by norm_num)
      _ = _ := by ring
  have hNscale : scaledFactor σ N = B := scaledFactor_inverse σ (fun j => (hσ j).ne') B
  have hBN : rectangleDistance (gaussianLaw B) id N ≤ M * (2*δ) * g^2 := by
    rw [← hNscale]
    exact gaussianPositiveScale_rectangleDistance_le hd N hN σ hσ (by positivity)
      (fun j => abs_log_le_of_abs_sub_one_le (hσHalf j) hδ (hσδ j))
  have hUN : rectangleDistance (gaussianLaw U) id N ≤ M * (2*δ) * g^2 :=
    gaussianPositiveScale_rectangleDistance_le hd N hN a ha (by positivity)
      (fun j => abs_log_le_of_abs_sub_one_le (haHalf j) hδ (haDiff j))
  refine ⟨D, hD, hDunit, ?_⟩
  have hNU := (gaussianRectangleDistance_swap_le N U).trans hUN
  have hUD := (gaussianRectangleDistance_swap_le U D).trans hDU
  calc
    _ ≤ rectangleDistance (gaussianLaw B) id N +
        (rectangleDistance (gaussianLaw N) id U + rectangleDistance (gaussianLaw U) id D) :=
      (rectangleDistance_gaussian_triangle (gaussianLaw B) id N D).trans
        (add_le_add_left (rectangleDistance_gaussian_triangle (gaussianLaw N) id U D) _)
    _ ≤ M * (2*δ) * g^2 + (M * (2*δ) * g^2 + 8*δ*g^2) := add_le_add hBN (add_le_add hNU hUD)
    _ = _ := by unfold gaussianLiftRectangleConstant M g; ring


/-- The width-dependent additive comparison restricted to two unit diagonals.
This is the remaining Gaussian geometric input for the full comparison. -/
def SignedContrastUnitGaussianInput (C : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ j, (A * A.transpose) j j = 1) → (∀ j, (B * B.transpose) j j = 1) →
    SignedContrastError (B * B.transpose) (A * A.transpose) δ →
    rectangleDistance (gaussianLaw B) id A ≤ C * (gaussianMaximumMean A)^2 * δ

/-- The unit-diagonal width comparison implies the full signed-contrast
comparison, including arbitrary comparison variances and singular laws. -/
theorem signedContrastGaussianInput_of_unitDiagonal {C : ℝ} (hC : 0 ≤ C)
    (hUnit : SignedContrastUnitGaussianInput C) :
    SignedContrastGaussianInput (11*C + 16*gaussianLiftRectangleConstant + 16) := by
  intro d hd A B δ hδ hA hContrast
  let g := gaussianMaximumMean A
  let M := gaussianLiftRectangleConstant
  have hM : 0 ≤ M := by
    unfold M gaussianLiftRectangleConstant
    have := gaussianRectangleMultiplicativeConstant_nonneg_for_lift
    positivity
  have hg : 0 ≤ g := gaussianMaximumMean_nonneg _
  by_cases hδ₁ : δ ≤ 1/4
  · have hB (j : Fin d) : |(B * B.transpose) j j - 1| ≤ δ := by
      simpa only [hA, mul_one] using hContrast.coordinate j
    obtain ⟨D, hD, hDunit, hTransfer⟩ := gaussianLift_rectangleDistance_le hd B hδ hδ₁ hB
    have hLift := hContrast.gaussianLift hA hδ hδ₁
    have hDcontrast : SignedContrastError (D * D.transpose) (A * A.transpose) (11*δ) := by
      rw [hD]
      exact hLift
    have hDA := hUnit hd A D (11*δ) (by positivity) hA hDunit hDcontrast
    have hσHalf (j : Fin d) : 1/2 ≤ gaussianFactorMarginalStdDev B j := by
      have h := (abs_le.mp (gaussianLiftDeviation_abs_le B hB j)).1
      change -δ ≤ gaussianFactorMarginalStdDev B j - 1 at h
      linarith only [h, hδ₁]
    let N := gaussianFactorMarginalNormalize B
    have hNB : gaussianMaximumMean N ≤ 2 * gaussianMaximumMean B :=
      gaussianMaximumMean_standardized_le B (gaussianFactorMarginalStdDev B) hσHalf
    have hBG : gaussianMaximumMean B ≤ 2 * g := by
      have h := gaussianMaximumMean_le_of_signedContrastError A B hδ hContrast
      have hRoot : Real.sqrt (1 + δ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hδ₁])
      exact h.trans (mul_le_mul_of_nonneg_right hRoot hg)
    have hNwidth : gaussianMaximumMean N ≤ 4*g := by
      exact (hNB.trans (mul_le_mul_of_nonneg_left hBG (by norm_num))).trans_eq (by ring)
    have hNwidthSq := pow_le_pow_left₀ (gaussianMaximumMean_nonneg _) hNwidth 2
    have hLiftBound : rectangleDistance (gaussianLaw B) id D ≤ 16 * M * g^2 * δ := by
      apply hTransfer.trans
      exact (mul_le_mul_of_nonneg_left hNwidthSq (mul_nonneg hM hδ)).trans_eq (by ring)
    have hSum := (rectangleDistance_gaussian_triangle (gaussianLaw B) id D A).trans (add_le_add hLiftBound hDA)
    change rectangleDistance (gaussianLaw B) id A ≤ (11*C + 16*M + 16)*g^2*δ
    refine hSum.trans ?_
    have hExtra : 0 ≤ 16*g^2*δ := by positivity
    linarith only [hExtra]
  · have hHalf : 1/2 ≤ g := by
      refine le_trans ?_ (sqrt_two_div_pi_le_gaussianMaximumMean hd A hA)
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      apply (le_div_iff₀ Real.pi_pos).mpr
      nlinarith only [Real.pi_lt_four]
    have hgSq : 1/4 ≤ g^2 := by
      rw [← show ((1 : ℝ)/2)^2 = 1/4 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) hHalf 2
    have hQuarter : 1/4 ≤ δ := (lt_of_not_ge hδ₁).le
    apply (rectangleDistance_le_one _ _ _).trans
    change 1 ≤ (11*C + 16*M + 16)*g^2*δ
    calc
      _ = 16 * (1/4 : ℝ) * (1/4 : ℝ) := by norm_num
      _ ≤ 16*g^2*δ := mul_le_mul
        (mul_le_mul_of_nonneg_left hgSq (by norm_num)) hQuarter (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC, hM]) (sq_nonneg _)) hδ

end

end ModerateDeviations
