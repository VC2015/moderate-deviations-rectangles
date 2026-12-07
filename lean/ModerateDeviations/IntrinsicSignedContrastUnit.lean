import ModerateDeviations.IntrinsicPairMomentTube
import ModerateDeviations.SignedContrastWidth

/-! The intrinsic signed-contrast comparison for two unit-diagonal Gaussian laws. -/

namespace ModerateDeviations

open MeasureTheory Filter RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
  RectangleCLT.FaceSmoother RectangleCLT.GaussianTube RectangleCLTArxivV1
open scoped BigOperators Matrix Topology

noncomputable section

/-- A universal constant for comparison of covariances with equal unit marginals. -/
def intrinsicSignedContrastUnitConstant : ℝ := 3 * intrinsicPairMomentConstant + Real.pi

private theorem intrinsicSignedContrastUnitConstant_nonneg :
    0 ≤ intrinsicSignedContrastUnitConstant := by
  unfold intrinsicSignedContrastUnitConstant intrinsicPairMomentConstant
  positivity

private theorem signedContrast_abs_derivative_le_width {d : ℕ} (hd : 0 < d)
    (s : FaceSmoother d) (A B : Matrix (Fin d) (Fin d) ℝ) {δ t : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hA₀ : 0 < pairGap (A * A.transpose)) (hB₀ : 0 < pairGap (B * B.transpose))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |(1 / 2 : ℝ) * ∑ j, ∑ l, ((B * B.transpose) j l - (A * A.transpose) j l) *
        s.gaussianComparisonSecond A B t j l| ≤
      intrinsicSignedContrastUnitConstant * gaussianMaximumMean A ^ 2 * δ := by
  have hAP : (A * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
  have hBP : (B * B.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨P, hP⟩ := gaussianComparison_factor_exists (gaussianComparisonCovariance_posSemidef hAP hBP ht₀ ht₁)
  have hPdiag : ∀ j, (P * P.transpose) j j = 1 := by
    rw [hP]
    exact gaussianComparisonCovariance_unit_diagonal _ _ hA hB t
  have hP₀ : 0 < pairGap (P * P.transpose) := by
    rw [hP]
    exact pairGap_comparison_path_pos A B hA₀ hB₀ ht₀ ht₁
  have hdet (T : CompatibleFaceSets s.faces 2) :
      IsUnit ((normalMatrix (compatibleSetTuple T) P).transpose *
        normalMatrix (compatibleSetTuple T) P).det := by
    rw [normalMatrix_gram]
    apply isUnit_iff_ne_zero.mpr
    apply ne_of_gt
    refine hP₀.trans_le ((compatibleSetTuple T).gram_two_det_ge_pairGap ?_ hPdiag hP₀.le)
    intro j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hMom := gaussianFaceMomentSum_pair_div_le_width hd s P 0 hPdiag hdet
  have hPath : SignedContrastError (P * P.transpose) (A * A.transpose) (t * δ) := by
    rw [hP]
    exact h.of_reference_covariancePath ht₀
  have hWidth := gaussianMaximumMean_le_of_signedContrastError A P (mul_nonneg ht₀ hδ) hPath
  have hSq : gaussianMaximumMean P ^ 2 ≤ (3 / 2 : ℝ) * gaussianMaximumMean A ^ 2 := by
    calc
      _ ≤ (Real.sqrt (1 + t * δ) * gaussianMaximumMean A) ^ 2 :=
        pow_le_pow_left₀ (gaussianMaximumMean_nonneg P) hWidth 2
      _ = (1 + t * δ) * gaussianMaximumMean A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_right ht₁ hδ, hδ₁]) (sq_nonneg _)
  have hC : 0 ≤ intrinsicPairMomentConstant := by unfold intrinsicPairMomentConstant; positivity
  refine (signedContrast_covariance_derivative_le_pair_moments s A B P h hA hB hδ hδ₁ ht₀ ht₁ hP).trans ?_
  rw [s.gaussianFaceMomentSumAll_eq]
  calc
    _ = 2 * δ * (s.gaussianFaceMomentSum P 0 2 0 / s.bandwidth ^ 2) := by ring
    _ ≤ 2 * δ * (intrinsicPairMomentConstant * gaussianMaximumMean P ^ 2) :=
      mul_le_mul_of_nonneg_left hMom (by positivity)
    _ ≤ 2 * δ * (intrinsicPairMomentConstant * ((3 / 2 : ℝ) * gaussianMaximumMean A ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq hC) (by positivity)
    _ = (3 * intrinsicPairMomentConstant) * gaussianMaximumMean A ^ 2 * δ := by ring
    _ ≤ _ := by
      unfold intrinsicSignedContrastUnitConstant
      gcongr
      exact le_add_of_nonneg_right Real.pi_pos.le

private theorem signedContrast_gaussianComparison_smoother_gap_le_width {d : ℕ} (hd : 0 < d)
    (s : FaceSmoother d) (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hA₀ : 0 < pairGap (A * A.transpose)) (hB₀ : 0 < pairGap (B * B.transpose))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    |(∫ x, s.F x ∂gaussianLaw A) - (∫ y, s.F y ∂gaussianLaw B)| ≤
      intrinsicSignedContrastUnitConstant * gaussianMaximumMean A ^ 2 * δ := by
  have hh := abs_sub_le_integral_of_derivative_bound
    (s.continuous_gaussianComparisonExpectation A B).continuousOn
    (fun t ht => s.hasDerivAt_gaussianComparisonExpectation A B ht.1 ht.2)
    continuous_const.integrableOn_Icc
    (fun t ht => signedContrast_abs_derivative_le_width hd s A B h hA hB hA₀ hB₀ hδ hδ₁
      ht.1.le ht.2.le)
  rw [s.gaussianComparisonExpectation_zero, s.gaussianComparisonExpectation_one] at hh
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, abs_sub_comm] using hh

private theorem gaussianMaximumMean_le_scaled_sum {d : ℕ}
    (A B P : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : P * P.transpose = a ^ 2 • (A * A.transpose) + b ^ 2 • (B * B.transpose)) :
    gaussianMaximumMean P ≤ a * gaussianMaximumMean A + b * gaussianMaximumMean B := by
  let τ := (gaussianLaw A).prod (gaussianLaw B)
  let L (z : Vector d × Vector d) := ‖gaussianScaledSum a b z‖
  let R (z : Vector d × Vector d) := a * ‖z.1‖ + b * ‖z.2‖
  have hBound (z : Vector d × Vector d) : L z ≤ R z := by
    simpa only [L, R, gaussianScaledSum, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] using norm_add_le (a • z.1) (b • z.2)
  have hA : Integrable (fun z : Vector d × Vector d => ‖z.1‖) τ := by
    simpa only [mul_one] using (gaussianLaw_integrable_norm A).mul_prod
      (integrable_const (1 : ℝ) (μ := gaussianLaw B))
  have hB : Integrable (fun z : Vector d × Vector d => ‖z.2‖) τ := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := gaussianLaw A)).mul_prod
      (gaussianLaw_integrable_norm B)
  have hR : Integrable R τ := (hA.const_mul a).add (hB.const_mul b)
  have hL : Integrable L τ := hR.mono' (measurable_gaussianScaledSum a b).norm.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hBound z)
  have hMap := gaussianLaw_scaled_sum A B P a b hP
  unfold RectangleCLTArxivV1.gaussianMaximumMean
  rw [← hMap, integral_map (measurable_gaussianScaledSum a b).aemeasurable
    measurable_norm.aestronglyMeasurable]
  refine (integral_mono hL hR hBound).trans_eq ?_
  dsimp only [R, τ]
  rw [integral_add (hA.const_mul a) (hB.const_mul b), integral_const_mul, integral_const_mul]
  dsimp only [τ]
  simp only [integral_fun_fst (μ := gaussianLaw A) (ν := gaussianLaw B),
    integral_fun_snd (μ := gaussianLaw A) (ν := gaussianLaw B),
    measureReal_univ_eq_one, one_smul]

/-- An equal common ridge removes singular pairs in the smoother comparison
and converges to the original Gaussian width. -/
theorem signedContrast_gaussianComparison_smoother_unit_le_width {d : ℕ} (hd : 0 < d)
    (s : FaceSmoother d) (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    |(∫ x, s.F x ∂gaussianLaw A) - (∫ y, s.F y ∂gaussianLaw B)| ≤
      intrinsicSignedContrastUnitConstant * gaussianMaximumMean A ^ 2 * δ := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  let f (ε : ℝ) := |s.gaussianComparisonExpectation A I ε - s.gaussianComparisonExpectation B I ε|
  let g (ε : ℝ) := Real.sqrt (1 - ε) * gaussianMaximumMean A + Real.sqrt ε * gaussianMaximumMean I
  let k (ε : ℝ) := intrinsicSignedContrastUnitConstant * (g ε) ^ 2 * δ
  have hI : I * I.transpose = I := by simp [I]
  have hUnit (j : Fin d) : (I * I.transpose) j j = 1 := by simp [hI, I]
  have hAP : (A * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
  have hBP : (B * B.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  have hIP : (I * I.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose I
  have hRidge (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) : f ε ≤ k ε := by
    obtain ⟨Aε, hAε⟩ := gaussianComparison_factor_exists
      (gaussianComparisonCovariance_posSemidef hAP hIP hε.le hε₁)
    obtain ⟨Bε, hBε⟩ := gaussianComparison_factor_exists
      (gaussianComparisonCovariance_posSemidef hBP hIP hε.le hε₁)
    have hAεdiag : ∀ j, (Aε * Aε.transpose) j j = 1 := by
      rw [hAε]
      exact gaussianComparisonCovariance_unit_diagonal _ _ hA hUnit ε
    have hBεdiag : ∀ j, (Bε * Bε.transpose) j j = 1 := by
      rw [hBε]
      exact gaussianComparisonCovariance_unit_diagonal _ _ hB hUnit ε
    have hAεgap : 0 < pairGap (Aε * Aε.transpose) := by
      rw [hAε, hI]
      exact pairGap_identity_path_pos A hA hε hε₁
    have hBεgap : 0 < pairGap (Bε * Bε.transpose) := by
      rw [hBε, hI]
      exact pairGap_identity_path_pos B hB hε hε₁
    have hErr : SignedContrastError (Bε * Bε.transpose) (Aε * Aε.transpose) δ := by
      rw [hAε, hBε, hI]
      exact h.common_identity_path hδ hε.le hε₁
    have hWidth : gaussianMaximumMean Aε ≤ g ε := by
      apply gaussianMaximumMean_le_scaled_sum A I Aε (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (sub_nonneg.mpr hε₁), Real.sq_sqrt hε.le]
      exact hAε
    unfold f
    rw [gaussianComparisonExpectation_eq_integral s A I Aε hε.le hε₁ hAε,
      gaussianComparisonExpectation_eq_integral s B I Bε hε.le hε₁ hBε]
    refine (signedContrast_gaussianComparison_smoother_gap_le_width hd s Aε Bε hErr
      hAεdiag hBεdiag hAεgap hBεgap hδ hδ₁).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (gaussianMaximumMean_nonneg _) hWidth 2)
        intrinsicSignedContrastUnitConstant_nonneg) hδ
  have hCont : Continuous f :=
    ((s.continuous_gaussianComparisonExpectation A I).sub (s.continuous_gaussianComparisonExpectation B I)).abs
  have hK : Continuous k := by dsimp only [k, g]; fun_prop
  have hEventually : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, f ε ≤ k ε := by
    have hUpper : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < 1 := Iio_mem_nhds (by norm_num)
    have hLower : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
    filter_upwards [hLower, hUpper.filter_mono nhdsWithin_le_nhds] with ε hε hε₁
    exact hRidge ε hε hε₁.le
  have hh := le_of_tendsto_of_tendsto
    (hCont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hK.continuousWithinAt (s := Set.Ioi 0) (x := 0)) hEventually
  simpa only [f, k, g, s.gaussianComparisonExpectation_zero, sub_zero, Real.sqrt_one,
    one_mul, Real.sqrt_zero, zero_mul, add_zero] using hh

private theorem signedContrast_gaussianComparison_closedBox_le_width {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (lo hi : Vector d) :
    |(gaussianLaw A).real (Rect.closedBox lo hi).carrier -
      (gaussianLaw B).real (Rect.closedBox lo hi).carrier| ≤ intrinsicSignedContrastUnitConstant * gaussianMaximumMean A ^ 2 * δ := by
  have hL : 0 < Real.sqrt (dimensionLog d) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (log_exp_mul_nat_ge_one hd))
  let K : ℝ := ((Fintype.card (Face d) : ℝ) + 2) * Real.exp (3 / 2 : ℝ) * Real.sqrt (dimensionLog d)
  have hK : 0 < K := by unfold K; positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := ε / (2 * K)
  have hb : 0 < b := by unfold b; positivity
  let s := FaceSmoother.closedBox lo hi b hb
  have hEA := s.gaussian_integral_endpoint_error_le_gap_free hd A hA
  have hEB := s.gaussian_integral_endpoint_error_le_gap_free hd B hB
  have hSmooth := signedContrast_gaussianComparison_smoother_unit_le_width hd s A B h hA hB hδ hδ₁
  have hBox : {x : Vector d | s.Inside x} = (Rect.closedBox lo hi).carrier := by
    ext x
    exact FaceSmoother.closedBox_Inside lo hi b hb x
  rw [hBox] at hEA hEB
  have hBound : ((Fintype.card (Face d) : ℝ) + 2) * Real.exp (3 / 2 : ℝ) * b *
      Real.sqrt (dimensionLog d) = ε / 2 := by
    calc
      _ = b * K := by unfold K; ring
      _ = _ := by unfold b; field_simp [hK.ne']; ring
  rw [show s.bandwidth = b from rfl, hBound] at hEA hEB
  have ha := abs_le.mp hEA
  have hb' := abs_le.mp hEB
  have hc := abs_le.mp hSmooth
  apply abs_le.mpr
  constructor <;> linarith only [ha.1, ha.2, hb'.1, hb'.2, hc.1, hc.2]

/-- Linear signed-contrast comparison on all rectangles for two unit-diagonal
Gaussian covariances, including singular covariances and signed pairs. -/
theorem signedContrast_gaussianComparison_unit_width {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) :
    rectangleDistance (gaussianLaw B) id A ≤ intrinsicSignedContrastUnitConstant * gaussianMaximumMean A ^ 2 * δ := by
  by_cases hδ₁ : δ ≤ 1 / 2
  · apply rectangleDistance_le
    intro R
    have hr := rectangle_abs_probability_le_of_closedBox hd (gaussianLaw A) (gaussianLaw B)
      (signedContrast_gaussianComparison_closedBox_le_width hd A B h hA hB hδ hδ₁) R
    simpa only [rectangleError, id_eq, Set.setOf_mem_eq, abs_sub_comm] using hr
  · have hWidth := sqrt_two_div_pi_le_gaussianMaximumMean hd A hA
    have hWidthSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hWidth 2
    rw [Real.sq_sqrt (div_nonneg (by norm_num) Real.pi_pos.le)] at hWidthSq
    have hC : Real.pi ≤ intrinsicSignedContrastUnitConstant := by
      unfold intrinsicSignedContrastUnitConstant intrinsicPairMomentConstant
      exact le_add_of_nonneg_left (by positivity)
    have hBig : 1 ≤ intrinsicSignedContrastUnitConstant * gaussianMaximumMean A ^ 2 * δ := by
      calc
        _ = Real.pi * (2 / Real.pi) * (1 / 2 : ℝ) := by field_simp
        _ ≤ _ := mul_le_mul
          (mul_le_mul hC hWidthSq (by positivity) intrinsicSignedContrastUnitConstant_nonneg)
          (lt_of_not_ge hδ₁).le (by norm_num)
          (mul_nonneg intrinsicSignedContrastUnitConstant_nonneg (sq_nonneg _))
    exact (rectangleDistance_le_one _ _ _).trans hBig

end

end ModerateDeviations
