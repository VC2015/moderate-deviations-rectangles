import ModerateDeviations.SignedContrastPairGapComparison
import ModerateDeviations.IntrinsicThresholdDeformation

/-! A determinant-weighted pair estimate using the absolute Gaussian maximum. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.GaussianTube RectangleCLTArxivV1 Set
open scoped BigOperators ENNReal

noncomputable section

private theorem faceDot_normalMatrix_mulVec_le_maximum {p q : ℕ}
    (S : CompatibleFaceTuple p q) (A : Matrix (Fin p) (Fin p) ℝ)
    (z : Vector p) (a : Fin q → ℝ) {w : ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ w) :
    faceDot ((normalMatrix S A).mulVec a) z ≤ (q : ℝ) * w * ‖A.mulVec z‖ := by
  have hd : faceDot ((normalMatrix S A).mulVec a) z =
      ∑ i, a i * (faceSign (S.face i) * (A.mulVec z) (S.face i).1) := by
    simp only [faceDot, Matrix.mulVec, dotProduct, normalMatrix, signedRowNormal,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd]
  calc
    _ ≤ ∑ i : Fin q, w * ‖A.mulVec z‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hcoord : faceSign (S.face i) * (A.mulVec z) (S.face i).1 ≤ ‖A.mulVec z‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_faceSign, one_mul, ← Real.norm_eq_abs]
        exact norm_le_pi_norm _ _
      exact (mul_le_mul_of_nonneg_left hcoord (ha i).1).trans
        (mul_le_mul_of_nonneg_right (ha i).2 (norm_nonneg _))
    _ = _ := by simp [mul_assoc]

/-- The Gaussian density ratio on an outward tube depends on the largest
original coordinate projection. Positive coefficients with bounded size
allow us to use the original face normals. -/
theorem imageRatioWeight_one_le_exp_coordinateMaximum {p q : ℕ}
    (S : CompatibleFaceTuple p q) (s : FaceSmoother p)
    (A : Matrix (Fin p) (Fin p) ℝ) (r : Vector p) (w : ℝ)
    (hd : IsUnit ((normalMatrix S A).transpose * normalMatrix S A).det)
    (ze : CommonSamples p) :
    imageRatioWeight S s A r w (fun _ => 1) ze ≤
      Real.exp ((q : ℝ) * w * ‖A.mulVec ze.1‖) *
        (imageEvent S s A r w).indicator (fun _ => (1 : ℝ)) ze := by
  by_cases hz : ze ∈ imageEvent S s A r w
  · let v := imagePreimage S s A (r, ze)
    let d := (normalMatrix S A).mulVec (tube v)
    have hh := (imageEvent_iff_preimage S s A r w hd ze).mp hz
    have hm := map_inverse (normalMatrix S A) s.bandwidth_pos.ne' hh.1 hd
      (activeOffsets S s r) (Sum.elim ze.1 (fun i => ze.2.2 (S.face i)))
      (fun i => hh.2.1 (S.face i))
    change map (normalMatrix S A) s.bandwidth ze.2.1 (activeOffsets S s r) v = _ at hm
    have hb : base v = ze.1 - d := by
      apply eq_sub_iff_add_eq.mpr
      change base v + (normalMatrix S A).mulVec (tube v) = ze.1
      rw [← base_map, hm]
      rfl
    have hi := faceDot_normalMatrix_mulVec_le_maximum S A ze.1 (tube v)
      (fun i => ⟨(hh.2.2.1 i).1.le, (hh.2.2.1 i).2.le⟩)
    simp only [imageRatioWeight, Set.indicator_of_mem hz, mul_one]
    change standardGaussianDensity p (base v) / standardGaussianDensity p ze.1 ≤ _
    rw [hb, standardGaussianDensity_sub]
    apply (div_le_iff₀ (standardGaussianDensity_pos p ze.1)).mpr
    rw [mul_comm (standardGaussianDensity p ze.1)]
    apply mul_le_mul_of_nonneg_right _ (standardGaussianDensity_pos p ze.1).le
    exact Real.exp_le_exp.mpr
      ((sub_le_self _ (div_nonneg (vectorNormSq_nonneg d) (by norm_num))).trans hi)
  · simp [imageRatioWeight, hz]

private theorem integrable_coordinateMaximum_exp {p : ℕ} (hp : 1 ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    Integrable (fun z => Real.exp (t * ‖A.mulVec z‖)) (standardGaussian p) := by
  exact (integrable_map_measure
    ((measurable_norm.const_mul t).exp.aestronglyMeasurable)
    (measurable_mulVec A).aemeasurable).mp (gaussianLaw_integrable_exp_norm hp A t)

/-- Exact pair transport gives an exponential moment of the largest
original coordinate. The disjoint tube images remove the face count. -/
theorem sum_pairFaceMoment_mul_width_le_coordinateMaximum_exp {p : ℕ}
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (r : Vector p)
    (hp : 1 ≤ p) {w : ℝ} (hw : 0 ≤ w)
    (hd : ∀ T : CompatibleFaceSets s.faces 2,
      IsUnit ((normalMatrix (compatibleSetTuple T) A).transpose *
        normalMatrix (compatibleSetTuple T) A).det) :
    w ^ 2 * ((2 : ℕ).factorial : ℝ) *
      (∑ T : CompatibleFaceSets s.faces 2, faceMoment (compatibleSetTuple T) s A r 0) ≤
      ∫ z, Real.exp (2 * w * ‖A.mulVec z‖) ∂standardGaussian p := by
  classical
  let γ := (standardGaussian p).prod (exponentialRectangleLaw p)
  let E (z : Vector p) := Real.exp (2 * w * ‖A.mulVec z‖)
  let F (ze : CommonSamples p) := E ze.1
  have hE : Integrable E (standardGaussian p) := integrable_coordinateMaximum_exp hp A _
  have hF : Integrable F γ := by
    simpa only [mul_one] using hE.mul_prod
      (integrable_const (1 : ℝ) (μ := exponentialRectangleLaw p))
  have hF₀ (ze : CommonSamples p) : 0 ≤ F ze := Real.exp_nonneg _
  have hOne (T : CompatibleFaceSets s.faces 2) :
      w ^ 2 * ((2 : ℕ).factorial : ℝ) * faceMoment (compatibleSetTuple T) s A r 0 ≤
        ∫ e, F e * (imageEvent (compatibleSetTuple T) s A r w).indicator
          (fun _ => (1 : ℝ)) e ∂γ := by
    let S := compatibleSetTuple T
    let I (ze : CommonSamples p) := imageRatioWeight S s A r w (fun _ => 1) ze
    have hS (i : Fin 2) : S.face i ∈ s.faces := by
      apply T.property.1
      rw [← activeFaces_compatibleSetTuple T]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hIm (ze : CommonSamples p) : 0 ≤ I ze :=
      imageRatioWeight_nonneg S s A r w _ (fun _ => zero_le_one) ze
    have hIle (ze : CommonSamples p) :
        I ze ≤ F ze * (imageEvent S s A r w).indicator (fun _ => (1 : ℝ)) ze := by
      exact imageRatioWeight_one_le_exp_coordinateMaximum S s A r w (hd T) ze
    have hEvent : MeasurableSet (imageEvent S s A r w) :=
      (measurableSet_imageEvent_joint S s A w (hd T)).preimage
        (measurable_const.prodMk measurable_id)
    have hFI : Integrable (fun ze => F ze *
        (imageEvent S s A r w).indicator (fun _ => (1 : ℝ)) ze) γ := by
      convert hF.indicator hEvent using 1
      funext ze
      by_cases hz : ze ∈ imageEvent S s A r w <;> simp [hz]
    have hI : Integrable I γ := hFI.mono'
      (imageRatioWeight_measurable S s A r w _ measurable_const (hd T)).aestronglyMeasurable
      (ae_of_all _ fun ze => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hIm ze)] using hIle ze)
    have heq := lintegral_imageRatioWeight_eq_softFaceWeight S s A r (fun _ => 1)
      measurable_const (integrable_const 1) (fun _ => zero_le_one) hS hw (hd T)
      (normalMatrix_gram_det_nonneg S A)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hIm)] at heq
    have hright : 0 ≤ w ^ 2 *
        (((normalMatrix S A).transpose * normalMatrix S A).det / s.bandwidth ^ 2) *
        ((2 : ℕ).factorial : ℝ) *
        ∫ z, s.softFaceWeight (activeFaces S) (A.mulVec z + r) * 1 ∂standardGaussian p :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg w)
        (div_nonneg (normalMatrix_gram_det_nonneg S A) (sq_nonneg s.bandwidth)))
        (Nat.cast_nonneg _)) (integral_nonneg (fun z =>
          mul_nonneg (s.softFaceWeight_nonneg _ _) zero_le_one))
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (integral_nonneg hIm), ENNReal.toReal_ofReal hright] at hreal
    have hface : (∫ ze, I ze ∂γ) =
        w ^ 2 * ((2 : ℕ).factorial : ℝ) * faceMoment S s A r 0 := by
      rw [hreal]
      unfold faceMoment
      simp only [projectionPolynomial, pow_zero]
      ring
    rw [← hface]
    exact integral_mono hI hFI hIle
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun T _ => hOne T)).trans ?_
  calc
    _ ≤ ∫ e, F e ∂γ :=
      integral_sum_all_fixed_compatible_images_le_total s A r w hd γ F hF hF₀
    _ = _ := by
      simpa only [measureReal_univ_eq_one, one_smul, F, E, γ] using
        integral_fun_fst (μ := standardGaussian p) (ν := exponentialRectangleLaw p) E

/-- A scale controlled by the width of the signed Gaussian family. -/
def intrinsicPairTubeScale {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  36 * GenericChaining.gaussianMajorizingConstant * gaussianMaximumMean A + 42

theorem intrinsicPairTubeScale_pos {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    0 < intrinsicPairTubeScale A := by
  unfold intrinsicPairTubeScale
  have h := mul_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) GenericChaining.gaussianMajorizingConstant_pos.le)
    (gaussianMaximumMean_nonneg A)
  linarith

private theorem measure_coordinateMaximum_tail {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (hdiag : ∀ j, (A * A.transpose) j j = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    (standardGaussian p).real {z | intrinsicPairTubeScale A * t < ‖A.mulVec z‖} ≤
      Real.exp (-t) := by
  let a := signedVectors (factorRows A)
  have ha (i : SignedIndex p) : ‖a i‖ ≤ 1 := by
    cases i with
    | none => simp [a, signedVectors]
    | some i =>
      rcases i with ⟨b, j⟩
      have hs := factorRows_norm_sq A j
      rw [hdiag] at hs
      have h := (sq_eq_sq₀ (norm_nonneg (factorRows A j)) zero_le_one).mp
        (hs.trans (one_pow 2).symm)
      cases b <;> simpa [a, signedVectors] using h.le
  have hh := gaussianMaximum_upper_tail_of_width a none rfl ha ht
  have hwidth : GenericChaining.gaussianWidth a = gaussianMaximumMean A :=
    gaussianWidth_signedFactorRows A
  have hW (z : Vector p) : GenericChaining.gaussianMaximum a z = ‖A.mulVec z‖ := by
    unfold GenericChaining.gaussianMaximum
    simp only [a, signedGaussianLinear, gaussianLinear_factorRows, signedMaximum_eq_norm]
  simp only [hwidth, hW] at hh
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hh
  intro z hz
  simp only [mem_setOf_eq] at *
  refine lt_of_le_of_lt ?_ hz
  have hsqrt : Real.sqrt t ≤ t := by
    have ht₀ : 0 ≤ t := zero_le_one.trans ht
    have ht₂ : t ≤ t ^ 2 := by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht)]
    exact (Real.sqrt_le_iff).mpr ⟨ht₀, ht₂⟩
  have hC : 0 ≤ 36 * GenericChaining.gaussianMajorizingConstant * gaussianMaximumMean A :=
    mul_nonneg (mul_nonneg (by norm_num) GenericChaining.gaussianMajorizingConstant_pos.le)
      (gaussianMaximumMean_nonneg A)
  unfold intrinsicPairTubeScale
  linarith [mul_le_mul_of_nonneg_left ht hC]

private theorem coordinateMaximum_exp_tail_envelope {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (hdiag : ∀ j, (A * A.transpose) j j = 1)
    {x : ℝ} (hx : 1 < x) :
    (standardGaussian p).real
      {z | x < Real.exp (‖A.mulVec z‖ / (2 * intrinsicPairTubeScale A))} ≤
      Real.exp 2 * x ^ (-2 : ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  by_cases hxE : x ≤ Real.exp 1
  · refine (measureReal_le_one).trans ?_
    rw [Real.rpow_def_of_pos hx₀, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h := Real.log_le_log hx₀ hxE
    rw [Real.log_exp] at h
    linarith
  · have hxE' : Real.exp 1 < x := lt_of_not_ge hxE
    have hlog : 1 < Real.log x := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos _) hxE'
    have hScale : 0 < 2 * intrinsicPairTubeScale A := by
      have := intrinsicPairTubeScale_pos A
      positivity
    have heq :
        {z : Vector p | x < Real.exp (‖A.mulVec z‖ / (2 * intrinsicPairTubeScale A))} =
        {z | intrinsicPairTubeScale A * (2 * Real.log x) < ‖A.mulVec z‖} := by
      ext z
      simp only [mem_setOf_eq, ← Real.log_lt_iff_lt_exp hx₀, lt_div_iff₀ hScale]
      rw [show Real.log x * (2 * intrinsicPairTubeScale A) =
        intrinsicPairTubeScale A * (2 * Real.log x) by ring]
    rw [heq]
    refine (measure_coordinateMaximum_tail A hdiag (show 1 ≤ 2 * Real.log x by linarith)).trans ?_
    rw [Real.rpow_def_of_pos hx₀, show -(2 * Real.log x) = Real.log x * (-2) by ring]
    exact le_mul_of_one_le_left (Real.exp_nonneg _)
      (Real.one_le_exp_iff.mpr (by norm_num))

/-- A width-normalized exponential moment is bounded by a universal constant. -/
theorem gaussianCoordinateMaximum_exp_intrinsic_le {p : ℕ} (hp : 1 ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) (hdiag : ∀ j, (A * A.transpose) j j = 1) :
    (∫ z, Real.exp (‖A.mulVec z‖ / (2 * intrinsicPairTubeScale A)) ∂standardGaussian p) ≤
      1 + Real.exp 2 := by
  let γ := standardGaussian p
  let Y (z : Vector p) := Real.exp (‖A.mulVec z‖ / (2 * intrinsicPairTubeScale A))
  let T (x : ℝ) := γ.real {z | x < Y z}
  have hY : Integrable Y γ := by
    simpa only [Y, div_eq_inv_mul] using
      integrable_coordinateMaximum_exp hp A ((2 * intrinsicPairTubeScale A)⁻¹)
  have hTM : Measurable T := by
    apply Measurable.ennreal_toReal
    exact Antitone.measurable (fun _ _ h => measure_mono (fun _ hz => h.trans_lt hz))
  have hSmall : IntegrableOn T (Ioc (0 : ℝ) 1) (volume : Measure ℝ) := by
    have hConst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
      integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    apply hConst.mono' hTM.aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hEnv : IntegrableOn (fun x : ℝ => Real.exp 2 * x ^ (-2 : ℝ)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hLarge : IntegrableOn T (Ioi (1 : ℝ)) (volume : Measure ℝ) := by
    apply hEnv.mono' hTM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact coordinateMaximum_exp_tail_envelope A hdiag hx
  have hIntSmall : ∫ x in Ioc (0 : ℝ) 1, T x ≤ 1 := by
    calc
      _ ≤ ∫ _x in Ioc (0 : ℝ) 1, (1 : ℝ) := by
        apply integral_mono hSmall ((integrableOn_const).2 (Or.inr measure_Ioc_lt_top))
        intro x
        exact measureReal_le_one
      _ = 1 := by simp [setIntegral_const, measureReal_def, Real.volume_Ioc]
  have hIntLarge : ∫ x in Ioi (1 : ℝ), T x ≤ Real.exp 2 := by
    calc
      _ ≤ ∫ x in Ioi (1 : ℝ), Real.exp 2 * x ^ (-2 : ℝ) := by
        apply integral_mono_ae hLarge hEnv
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact coordinateMaximum_exp_tail_envelope A hdiag hx
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num
  change (∫ z, Y z ∂γ) ≤ _
  rw [hY.integral_eq_integral_meas_lt (ae_of_all _ (fun _ => Real.exp_nonneg _))]
  change (∫ x in Ioi (0 : ℝ), T x) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hSmall hLarge]
  exact add_le_add hIntSmall hIntLarge

/-- An explicit universal constant in the determinant-weighted pair estimate. -/
def intrinsicPairMomentConstant : ℝ :=
  16 * (1 + Real.exp 2) *
    (36 * GenericChaining.gaussianMajorizingConstant + 42 / Real.sqrt (2 / Real.pi)) ^ 2

/-- The actual Gaussian two-face moment divided by the squared bandwidth
is controlled by the square of the width of the original Gaussian. -/
theorem gaussianFaceMomentSum_pair_div_le_width {p : ℕ} (hp : 1 ≤ p)
    (s : FaceSmoother p) (A : Matrix (Fin p) (Fin p) ℝ) (r : Vector p)
    (hdiag : ∀ j, (A * A.transpose) j j = 1)
    (hd : ∀ T : CompatibleFaceSets s.faces 2,
      IsUnit ((normalMatrix (compatibleSetTuple T) A).transpose *
        normalMatrix (compatibleSetTuple T) A).det) :
    s.gaussianFaceMomentSum A r 2 0 / s.bandwidth ^ 2 ≤
      intrinsicPairMomentConstant * (gaussianMaximumMean A) ^ 2 := by
  let M := intrinsicPairTubeScale A
  let w := 1 / (4 * M)
  have hM : 0 < M := intrinsicPairTubeScale_pos A
  have hw : 0 < w := by dsimp [w]; positivity
  have hwNorm : 2 * w = (2 * M)⁻¹ := by dsimp [w]; field_simp; ring
  have hface := sum_pairFaceMoment_mul_width_le_coordinateMaximum_exp s A r hp hw.le hd
  rw [mul_assoc, ← s.gaussianFaceMomentSum_div_eq_factorial A r 2 0, hwNorm] at hface
  have h := hface.trans (by simpa only [M, div_eq_inv_mul] using
    gaussianCoordinateMaximum_exp_intrinsic_le hp A hdiag)
  have hBound : s.gaussianFaceMomentSum A r 2 0 / s.bandwidth ^ 2 ≤
      16 * (1 + Real.exp 2) * M ^ 2 := by
    calc
      _ ≤ (1 + Real.exp 2) / w ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hw)).mpr (by simpa only [mul_comm] using h)
      _ = _ := by dsimp [w]; field_simp; ring
  have hRoot : 0 < Real.sqrt (2 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hMaximum := sqrt_two_div_pi_le_gaussianMaximumMean hp A hdiag
  have hRatio : 42 ≤ (42 / Real.sqrt (2 / Real.pi)) * gaussianMaximumMean A := by
    calc
      _ = (42 / Real.sqrt (2 / Real.pi)) * Real.sqrt (2 / Real.pi) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hMaximum (div_nonneg (by norm_num) hRoot.le)
  have hScale : M ≤
      (36 * GenericChaining.gaussianMajorizingConstant + 42 / Real.sqrt (2 / Real.pi)) *
        gaussianMaximumMean A := by
    dsimp [M, intrinsicPairTubeScale]
    rw [add_mul]
    exact add_le_add_left hRatio _
  refine hBound.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hScale 2)
    (show 0 ≤ (16 : ℝ) * (1 + Real.exp 2) by positivity)).trans_eq ?_)
  unfold intrinsicPairMomentConstant
  ring

end

end ModerateDeviations
