import ModerateDeviations.SignedContrastRidge
import RectangleCLT.GaussianComparisonGlobalEndpoint

/-! A linear signed-contrast rectangle comparison for unit marginal
variances. The positive pair gap enters only the geometric change of variables. -/

namespace ModerateDeviations

open MeasureTheory Filter RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
  RectangleCLT.FaceSmoother RectangleCLTArxivV1
open scoped BigOperators Matrix Topology

noncomputable section

/-- Constant in the dimension-logarithmic signed-contrast comparison. -/
def signedContrastPairComparisonConstant : ℝ := 8 * Real.exp 16

private theorem signedContrastPairComparisonConstant_ge_two : 2 ≤ signedContrastPairComparisonConstant := by
  unfold signedContrastPairComparisonConstant
  linarith only [Real.one_le_exp (show (0 : ℝ) ≤ 16 by norm_num)]

theorem pairGap_comparison_path_pos {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : 0 < pairGap (A * A.transpose)) (hB : 0 < pairGap (B * B.transpose))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 < pairGap (gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) t) := by
  let a := maxOffDiagonal (A * A.transpose)
  let b := maxOffDiagonal (B * B.transpose)
  have hA' : a < 1 := sub_pos.mp hA
  have hB' : b < 1 := sub_pos.mp hB
  have hMax : max a b < 1 := max_lt hA' hB'
  have hMax₀ : 0 ≤ max a b := (maxOffDiagonal_nonneg _).trans (le_max_left _ _)
  unfold pairGap
  apply sub_pos.mpr
  unfold maxOffDiagonal
  apply lt_of_le_of_lt _ hMax
  refine (Finset.fold_max_le _).mpr ⟨hMax₀, ?_⟩
  rintro ⟨j, k⟩ _
  by_cases h : j = k
  · simpa only [h, if_true] using hMax₀
  · simp only [h, if_false, gaussianComparisonCovariance_apply]
    calc
      _ ≤ (1 - t) * |(A * A.transpose) j k| + t * |(B * B.transpose) j k| := by
        simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀] using
          (abs_add_le ((1 - t) * (A * A.transpose) j k) (t * (B * B.transpose) j k))
      _ ≤ (1 - t) * max a b + t * max a b := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht₁)
          exact (abs_offDiagonal_le _ j k h).trans (by unfold pairGap; linarith only [le_max_left a b])
        · apply mul_le_mul_of_nonneg_left _ ht₀
          exact (abs_offDiagonal_le _ j k h).trans (by unfold pairGap; linarith only [le_max_right a b])
      _ = _ := by ring

/-- The actual Gaussian covariance path has a uniformly bounded smooth
rectangle derivative. There is no inverse pair-gap factor. -/
theorem signedContrast_abs_gaussianComparisonDerivative_le {d : ℕ} (hd : 0 < d)
    (s : FaceSmoother d) (A B : Matrix (Fin d) (Fin d) ℝ) {δ t : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hA₀ : 0 < pairGap (A * A.transpose)) (hB₀ : 0 < pairGap (B * B.transpose))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |(1 / 2 : ℝ) * ∑ j, ∑ l, ((B * B.transpose) j l - (A * A.transpose) j l) *
        s.gaussianComparisonSecond A B t j l| ≤ signedContrastPairComparisonConstant * dimensionLog d * δ := by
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
  have hLog : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one hd)
  have hMom := s.gaussianFaceMomentSum_div_le_pairGap hd P 0 (q := 2) (k := 0)
    (by decide) (by decide) hPdiag hP₀
  norm_num only [Nat.cast_ofNat, Nat.cast_one, pow_zero, one_mul, Nat.reduceAdd,
    Nat.cast_add, Real.sq_sqrt hLog] at hMom
  refine (signedContrast_covariance_derivative_le_pair_moments s A B P h hA hB hδ hδ₁ ht₀ ht₁ hP).trans ?_
  rw [s.gaussianFaceMomentSumAll_eq]
  calc
    _ = 2 * δ * (s.gaussianFaceMomentSum P 0 2 0 / s.bandwidth ^ 2) := by ring
    _ ≤ 2 * δ * (4 * dimensionLog d * Real.exp 16) := mul_le_mul_of_nonneg_left (by
      convert hMom using 2) (by positivity)
    _ = _ := by unfold signedContrastPairComparisonConstant; ring

/-- Integration of the determinant-weighted derivative along the actual
covariance path. -/
theorem signedContrast_gaussianComparison_smoother_gap_le {d : ℕ} (hd : 0 < d)
    (s : FaceSmoother d) (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hA₀ : 0 < pairGap (A * A.transpose)) (hB₀ : 0 < pairGap (B * B.transpose))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    |(∫ x, s.F x ∂gaussianLaw A) - (∫ y, s.F y ∂gaussianLaw B)| ≤
      signedContrastPairComparisonConstant * dimensionLog d * δ := by
  have hh := abs_sub_le_integral_of_derivative_bound
    (s.continuous_gaussianComparisonExpectation A B).continuousOn
    (fun t ht => s.hasDerivAt_gaussianComparisonExpectation A B ht.1 ht.2)
    continuous_const.integrableOn_Icc
    (fun t ht => signedContrast_abs_gaussianComparisonDerivative_le hd s A B h hA hB hA₀ hB₀ hδ hδ₁
      ht.1.le ht.2.le)
  rw [s.gaussianComparisonExpectation_zero, s.gaussianComparisonExpectation_one] at hh
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, abs_sub_comm] using hh

theorem pairGap_identity_path_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < pairGap (gaussianComparisonCovariance (A * A.transpose) 1 ε) := by
  unfold pairGap maxOffDiagonal
  apply sub_pos.mpr
  refine lt_of_le_of_lt ((Finset.fold_max_le (1 - ε)).mpr ⟨sub_nonneg.mpr hε₁, ?_⟩) (by linarith)
  rintro ⟨j,k⟩ _
  by_cases hjk : j = k
  · simpa only [hjk, if_true] using sub_nonneg.mpr hε₁
  · simp only [hjk, if_false, gaussianComparisonCovariance_apply, Matrix.one_apply, mul_zero, add_zero,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (gram_abs_entry_le_one A hA j k)
      (sub_nonneg.mpr hε₁)

theorem SignedContrastError.common_identity_path {d : ℕ}
    {S R : Matrix (Fin d) (Fin d) ℝ} {δ ε : ℝ} (h : SignedContrastError S R δ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    SignedContrastError (gaussianComparisonCovariance S 1 ε) (gaussianComparisonCovariance R 1 ε) δ := by
  have lift {a b c : ℝ} (hc : 0 ≤ c) (he : |b - a| ≤ δ * a) :
      |(1 - ε) * b + ε * c - ((1 - ε) * a + ε * c)| ≤ δ * ((1 - ε) * a + ε * c) := by
    rw [show (1 - ε) * b + ε * c - ((1 - ε) * a + ε * c) = (1 - ε) * (b - a) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁)]
    have hh := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hε₁)
    nlinarith only [hh, mul_nonneg hδ (mul_nonneg hε hc)]
  constructor
  · intro j
    simp only [gaussianComparisonCovariance_apply, Matrix.one_apply, if_true]
    exact lift zero_le_one (h.coordinate j)
  · intro j k hjk s hs
    simp only [signedPairVariance_gaussianComparisonCovariance]
    apply lift _ (h.pair j k hjk s hs)
    norm_num [signedPairVariance, Matrix.one_apply, hjk, hjk.symm]

theorem gaussianComparisonExpectation_eq_integral {d : ℕ} (s : FaceSmoother d)
    (A B P : Matrix (Fin d) (Fin d) ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hP : P * P.transpose = gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) ε) :
    s.gaussianComparisonExpectation A B ε = ∫ x, s.F x ∂gaussianLaw P := by
  have hGram : P * P.transpose = (Real.sqrt (1 - ε)) ^ 2 • (A * A.transpose) +
      (Real.sqrt ε) ^ 2 • (B * B.transpose) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hε₁), Real.sq_sqrt hε]
    exact hP
  rw [← gaussianLaw_scaled_sum A B P _ _ hGram,
    integral_map (measurable_gaussianScaledSum _ _).aemeasurable s.continuous_F.aestronglyMeasurable]
  rfl

/-- The same integrated bound extends through singular signed pairs by
applying the same identity ridge to the two covariance matrices. -/
theorem signedContrast_gaussianComparison_smoother_unit_le {d : ℕ} (hd : 0 < d)
    (s : FaceSmoother d) (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    |(∫ x, s.F x ∂gaussianLaw A) - (∫ y, s.F y ∂gaussianLaw B)| ≤
      signedContrastPairComparisonConstant * dimensionLog d * δ := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  let f (ε : ℝ) := |s.gaussianComparisonExpectation A I ε - s.gaussianComparisonExpectation B I ε|
  have hI : I * I.transpose = I := by simp [I]
  have hUnit (j : Fin d) : (I * I.transpose) j j = 1 := by simp [hI, I]
  have hAP : (A * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
  have hBP : (B * B.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  have hIP : (I * I.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose I
  have hRidge (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      f ε ≤ signedContrastPairComparisonConstant * dimensionLog d * δ := by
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
    unfold f
    rw [gaussianComparisonExpectation_eq_integral s A I Aε hε.le hε₁ hAε,
      gaussianComparisonExpectation_eq_integral s B I Bε hε.le hε₁ hBε]
    exact signedContrast_gaussianComparison_smoother_gap_le hd s Aε Bε hErr
      hAεdiag hBεdiag hAεgap hBεgap hδ hδ₁
  have hCont : Continuous f :=
    ((s.continuous_gaussianComparisonExpectation A I).sub (s.continuous_gaussianComparisonExpectation B I)).abs
  have hEventually : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      f ε ≤ signedContrastPairComparisonConstant * dimensionLog d * δ := by
    have hUpper : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < 1 := Iio_mem_nhds (by norm_num)
    have hLower : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
    filter_upwards [hLower, hUpper.filter_mono nhdsWithin_le_nhds] with ε hε hε₁
    exact hRidge ε hε hε₁.le
  have hh := le_of_tendsto (hCont.continuousWithinAt (s := Set.Ioi 0) (x := 0)) hEventually
  simpa only [f, s.gaussianComparisonExpectation_zero] using hh

private theorem signedContrast_gaussianComparison_closedBox_le {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 2) (lo hi : Vector d) :
    |(gaussianLaw A).real (Rect.closedBox lo hi).carrier -
      (gaussianLaw B).real (Rect.closedBox lo hi).carrier| ≤ signedContrastPairComparisonConstant * dimensionLog d * δ := by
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
  have hSmooth := signedContrast_gaussianComparison_smoother_unit_le hd s A B h hA hB hδ hδ₁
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
theorem signedContrast_gaussianComparison_unit {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ) {δ : ℝ}
    (h : SignedContrastError (B * B.transpose) (A * A.transpose) δ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hδ : 0 ≤ δ) :
    rectangleDistance (gaussianLaw B) id A ≤ signedContrastPairComparisonConstant * dimensionLog d * δ := by
  by_cases hδ₁ : δ ≤ 1 / 2
  · apply rectangleDistance_le
    intro R
    have hr := rectangle_abs_probability_le_of_closedBox hd (gaussianLaw A) (gaussianLaw B)
      (signedContrast_gaussianComparison_closedBox_le hd A B h hA hB hδ hδ₁) R
    simpa only [rectangleError, id_eq, Set.setOf_mem_eq, abs_sub_comm] using hr
  · have hLog : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one hd
    have hC := signedContrastPairComparisonConstant_ge_two
    have hBig : 1 ≤ signedContrastPairComparisonConstant * dimensionLog d * δ := by
      calc
        _ = 2 * 1 * (1 / 2 : ℝ) := by norm_num
        _ ≤ _ := by gcongr; exact le_of_lt (lt_of_not_ge hδ₁)
    exact (rectangleDistance_le_one _ _ _).trans hBig

end

end ModerateDeviations
