import ModerateDeviations.IntrinsicRetainedMoments
import ModerateDeviations.IntrinsicGaussianRestorationWidth

/-! The equal-weight mixture and the matching Gaussian induce the same
second-moment metric on standardized linear contrasts. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private theorem integral_coordinateProduct_contrastMomentMixture {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (j k : Fin d) :
    (∫ x, x j * x k ∂h.contrastMomentMixture) = correlation μ X j k := by
  have hf : Measurable (fun x : Vector d => x j * x k) :=
    (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hi (i : Fin n) : Integrable (fun x : Vector d => x j * x k) (μ.map (X i)) :=
    (integrable_map_measure hf.aestronglyMeasurable (h.measurable i).aemeasurable).mpr
      ((h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k))
  rw [Observations.contrastMomentMixture, integral_equalWeightMixture _ hi,
    h.correlation_apply, one_div]
  simp_rw [integral_map (h.measurable _).aemeasurable hf.aestronglyMeasurable]

private theorem integrable_coordinateProduct_contrastMomentMixture {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (j k : Fin d) :
    Integrable (fun x : Vector d => x j * x k) h.contrastMomentMixture := by
  have hf : Measurable (fun x : Vector d => x j * x k) :=
    (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hi (i : Fin n) : Integrable (fun x : Vector d => x j * x k) (μ.map (X i)) :=
    (integrable_map_measure hf.aestronglyMeasurable (h.measurable i).aemeasurable).mpr
      ((h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k))
  have hn : n ≠ 0 := by have := h.sampleSize; omega
  exact (integrable_finset_sum_measure.mpr (fun i _ => hi i)).smul_measure (by simp [hn])

private def contrastLinearForm {d : ℕ} (c x : Vector d) : ℝ := ∑ j, c j * x j

private theorem integral_contrastLinearForm_sq {d : ℕ} (ν : Measure (Vector d))
    (hInt : ∀ j k : Fin d, Integrable (fun x : Vector d => x j * x k) ν)
    (c : Vector d) :
    (∫ x, contrastLinearForm c x ^ 2 ∂ν) =
      ∑ j, ∑ k, c j * c k * ∫ x, x j * x k ∂ν := by
  have hExpand (x : Vector d) : contrastLinearForm c x ^ 2 =
      ∑ j, ∑ k, (c j * c k) * (x j * x k) := by
    rw [contrastLinearForm, pow_two, Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  simp_rw [hExpand]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _
    (fun k _ => (hInt j k).const_mul _))]
  simp_rw [integral_finset_sum _ (fun k _ => (hInt _ k).const_mul _), integral_const_mul]

private def contrastLinearWeights {d : ℕ} (v : Fin d × Fin d) : Vector d :=
  if v.1 = v.2 then Pi.single v.1 1
  else if v.1 < v.2 then Pi.single v.1 1 + Pi.single v.2 1
  else Pi.single v.1 1 - Pi.single v.2 1

private theorem contrastLinearForm_single {d : ℕ} (j : Fin d) (x : Vector d) :
    contrastLinearForm (Pi.single j 1) x = x j := by
  simp [contrastLinearForm, Pi.single_apply, ite_mul]

private theorem contrastLinearForm_contrastLinearWeights {d : ℕ} (v : Fin d × Fin d)
    (x : Vector d) : contrastLinearForm (contrastLinearWeights v) x = sampleContrast v x := by
  unfold contrastLinearWeights sampleContrast
  split_ifs
  · exact contrastLinearForm_single _ _
  · simpa only [contrastLinearForm, Pi.add_apply, add_mul, Finset.sum_add_distrib] using
      congrArg₂ (· + ·) (contrastLinearForm_single v.1 x) (contrastLinearForm_single v.2 x)
  · simpa only [contrastLinearForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using
      congrArg₂ (· - ·) (contrastLinearForm_single v.1 x) (contrastLinearForm_single v.2 x)

private theorem contrastLinearForm_smul_sub {d : ℕ} (c e x : Vector d) (a b : ℝ) :
    contrastLinearForm (a • c - b • e) x =
      a * contrastLinearForm c x - b * contrastLinearForm e x := by
  simp only [contrastLinearForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

/-- The signed standardized linear contrasts have exactly the same
second-moment increments under the actual mixture and its Gaussian model. -/
theorem Observations.integral_contrastMomentCoordinate_signed_sub_sq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (v w : Fin d × Fin d) (a b : ℝ) :
    (∫ x, (a * contrastMomentCoordinate (correlation μ X) v x -
      b * contrastMomentCoordinate (correlation μ X) w x) ^ 2 ∂h.contrastMomentMixture) =
      ‖a • normalizedSignedContrastRows h.gaussianFactor (blockIndex v) -
        b • normalizedSignedContrastRows h.gaussianFactor (blockIndex w)‖ ^ 2 := by
  let R := correlation μ X
  let F := h.gaussianFactor
  let c := (a / Real.sqrt (sampleContrastVariance R v)) • contrastLinearWeights v -
    (b / Real.sqrt (sampleContrastVariance R w)) • contrastLinearWeights w
  have hc (x : Vector d) : contrastLinearForm c x =
      a * contrastMomentCoordinate R v x - b * contrastMomentCoordinate R w x := by
    simp only [c, contrastLinearForm_smul_sub, contrastLinearForm_contrastLinearWeights,
      contrastMomentCoordinate, div_eq_mul_inv]
    ring
  have hMatch : (∫ x, contrastLinearForm c x ^ 2 ∂h.contrastMomentMixture) =
      (∫ x, contrastLinearForm c x ^ 2 ∂gaussianLaw F) := by
    rw [integral_contrastLinearForm_sq _ (integrable_coordinateProduct_contrastMomentMixture h),
      integral_contrastLinearForm_sq _ (gaussianLaw_integrable_coordinate_product F)]
    simp_rw [integral_coordinateProduct_contrastMomentMixture h,
      gaussianLaw_integral_coordinate_product, show F * F.transpose = R from h.gaussianFactor_covariance]
    rfl
  change (∫ x, (a * contrastMomentCoordinate R v x -
    b * contrastMomentCoordinate R w x) ^ 2 ∂h.contrastMomentMixture) = _
  simp_rw [← hc]
  rw [hMatch]
  rw [show gaussianLaw F = (standardGaussian d).map F.mulVec from rfl,
    integral_map (measurable_mulVec F).aemeasurable]
  · simp_rw [hc]
    have hEval (p : Fin d × Fin d) (x : Vector d) :
        GenericChaining.gaussianLinear (normalizedSignedContrastRows F (blockIndex p)) x =
          contrastMomentCoordinate R p (F.mulVec x) := by
      simp only [normalizedSignedContrastRows, Equiv.symm_apply_apply,
        GenericChaining.gaussianLinear_smul, gaussianLinear_signedContrastCoefficient,
        contrastMomentCoordinate, ← h.gaussianFactor_covariance, F, R,
        ← signedContrastCoefficient_norm_sq, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv, mul_comm]
    simp_rw [← hEval, ← GenericChaining.gaussianLinear_smul, ← GenericChaining.gaussianLinear_sub]
    exact GenericChaining.gaussianLinear_integral_sq _
  · have hLin : Measurable (contrastLinearForm c) :=
      Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _
    exact (hLin.pow_const 2).aestronglyMeasurable

/-- Append the identically zero function to the standardized contrasts. -/
def contrastMomentCoordinateWithZero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (v : Option (Fin d × Fin d)) (x : Vector d) : ℝ :=
  v.elim 0 (fun w => contrastMomentCoordinate R w x)

/-- The corresponding Euclidean Gaussian coefficient class with a zero anchor. -/
def normalizedSignedContrastRowWithZero {d m : ℕ} (F : Matrix (Fin d) (Fin m) ℝ)
    (v : Option (Fin d × Fin d)) : EuclideanSpace ℝ (Fin m) :=
  v.elim 0 (fun w => normalizedSignedContrastRows F (blockIndex w))

theorem measurable_contrastMomentCoordinateWithZero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (v : Option (Fin d × Fin d)) : Measurable (contrastMomentCoordinateWithZero R v) := by
  cases v with
  | none => exact measurable_const
  | some w =>
    change Measurable (contrastMomentCoordinate R w)
    apply Measurable.div_const
    unfold sampleContrast
    split_ifs
    · exact measurable_pi_apply _
    · exact (measurable_pi_apply _).add (measurable_pi_apply _)
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The anchored contrast process has squared increment metric equally
given by its mixture second moments and Euclidean Gaussian coefficients. -/
theorem Observations.integral_contrastMomentCoordinateWithZero_sub_sq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (v w : Option (Fin d × Fin d)) :
    (∫ x, (contrastMomentCoordinateWithZero (correlation μ X) v x -
      contrastMomentCoordinateWithZero (correlation μ X) w x) ^ 2 ∂h.contrastMomentMixture) =
      ‖normalizedSignedContrastRowWithZero h.gaussianFactor v -
        normalizedSignedContrastRowWithZero h.gaussianFactor w‖ ^ 2 := by
  cases v with
  | none =>
    cases w with
    | none => simp [contrastMomentCoordinateWithZero, normalizedSignedContrastRowWithZero]
    | some w =>
      simpa [contrastMomentCoordinateWithZero, normalizedSignedContrastRowWithZero] using
        h.integral_contrastMomentCoordinate_signed_sub_sq w w 0 1
  | some v =>
    cases w with
    | none =>
      simpa [contrastMomentCoordinateWithZero, normalizedSignedContrastRowWithZero] using
        h.integral_contrastMomentCoordinate_signed_sub_sq v v 1 0
    | some w =>
      simpa [contrastMomentCoordinateWithZero, normalizedSignedContrastRowWithZero] using
        h.integral_contrastMomentCoordinate_signed_sub_sq v w 1 1

/-- For contrasts bounded in absolute value by `L`, the mixture second
moment of a squared-feature increment uses the same metric up to `2L`. -/
theorem Observations.integral_contrastMomentCoordinateWithZero_sq_sub_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {L : ℝ}
    (hBound : ∀ v, ∀ᵐ x ∂h.contrastMomentMixture,
      |contrastMomentCoordinateWithZero (correlation μ X) v x| ≤ L)
    (v w : Option (Fin d × Fin d)) :
    (∫ x, (contrastMomentCoordinateWithZero (correlation μ X) v x ^ 2 -
      contrastMomentCoordinateWithZero (correlation μ X) w x ^ 2) ^ 2 ∂h.contrastMomentMixture) ≤
      (2 * L) ^ 2 * ‖normalizedSignedContrastRowWithZero h.gaussianFactor v -
        normalizedSignedContrastRowWithZero h.gaussianFactor w‖ ^ 2 := by
  let f := contrastMomentCoordinateWithZero (correlation μ X) v
  let g := contrastMomentCoordinateWithZero (correlation μ X) w
  change (∫ x, (f x ^ 2 - g x ^ 2) ^ 2 ∂h.contrastMomentMixture) ≤ _
  have hf := measurable_contrastMomentCoordinateWithZero (correlation μ X) v
  have hg := measurable_contrastMomentCoordinateWithZero (correlation μ X) w
  letI : NeZero n := ⟨by have := h.sampleSize; omega⟩
  letI (i : Fin n) : IsProbabilityMeasure (μ.map (X i)) :=
    isProbabilityMeasure_map (h.measurable i).aemeasurable
  letI : IsProbabilityMeasure h.contrastMomentMixture := instIsProbabilityMeasureEqualWeightMixture _
  rw [← h.integral_contrastMomentCoordinateWithZero_sub_sq v w, ← integral_const_mul]
  apply integral_mono_ae
  · apply (integrable_const ((2 * L ^ 2) ^ 2)).mono'
      (((hf.pow_const 2).sub (hg.pow_const 2)).pow_const 2).aestronglyMeasurable
    filter_upwards [hBound v, hBound w] with x hx hy
    have hfx := pow_le_pow_left₀ (abs_nonneg (f x)) hx 2
    have hgx := pow_le_pow_left₀ (abs_nonneg (g x)) hy 2
    rw [sq_abs] at hfx hgx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f x ^ 2 - g x ^ 2)]
    apply pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    rw [abs_of_nonneg (sq_nonneg (f x)), abs_of_nonneg (sq_nonneg (g x))]
    linarith
  · apply ((integrable_const ((2 * L) ^ 2)).mono'
      (((hf.sub hg).pow_const 2).aestronglyMeasurable) ?_).const_mul
    filter_upwards [hBound v, hBound w] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f x - g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  · filter_upwards [hBound v, hBound w] with x hx hy
    change (f x ^ 2 - g x ^ 2) ^ 2 ≤ (2 * L) ^ 2 * (f x - g x) ^ 2
    calc
      _ = (f x + g x) ^ 2 * (f x - g x) ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs (f x + g x)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add _ _).trans (by linarith)) 2

end

end ModerateDeviations
