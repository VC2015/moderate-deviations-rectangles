import ModerateDeviations.OneSidedSmoothing
import RectangleCLT.RectangleSmoothing

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

private theorem inactive_pi {p : ℕ} (s : FaceSmoother p) (x : Vector p)
    (f : Face p) (hf : f ∉ s.faces) : (s.weights x).pi f = 0 := by
  classical
  simp [FaceWeights.pi, FaceSmoother.weights, hf]

/-- The off-diagonal entries of a same-sign smoother covariance are
nonpositive. This sign is what allows a one-sided correlation gap. -/
theorem sameSide_covarianceEntry_nonpos {p : ℕ} (s : FaceSmoother p) (side : Bool)
    (hSide : ∀ f ∈ s.faces, f.2 = side) (x : Vector p)
    (j k : Fin p) (hjk : j ≠ k) : (s.weights x).covarianceEntry j k ≤ 0 := by
  rw [FaceWeights.covarianceEntry_offDiagonal _ j k hjk]
  apply neg_nonpos.mpr
  cases side
  · have hv (l : Fin p) : (s.weights x).v l ≤ 0 := by
      have hf : (l, true) ∉ s.faces := fun h => Bool.noConfusion (hSide _ h)
      rw [FaceWeights.v, inactive_pi s x _ hf, zero_sub]
      exact neg_nonpos.mpr ((s.weights x).pi_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos (hv j) (hv k)
  · have hv (l : Fin p) : 0 ≤ (s.weights x).v l := by
      have hf : (l, false) ∉ s.faces := fun h => Bool.noConfusion (hSide _ h)
      rw [FaceWeights.v, inactive_pi s x _ hf, sub_zero]
      exact (s.weights x).pi_nonneg _
    exact mul_nonneg (hv j) (hv k)

/-- Unit diagonal and an upper bound on off-diagonal correlations control
the covariance contraction of a smoother with faces of one sign. -/
theorem sameSide_covarianceContraction_ge {p : ℕ} (s : FaceSmoother p) (side : Bool)
    (hSide : ∀ f ∈ s.faces, f.2 = side) (Q : Matrix (Fin p) (Fin p) ℝ) {c : ℝ}
    (hc : c ≤ 1) (hDiag : ∀ j, Q j j = 1)
    (hGap : ∀ j k, j ≠ k → Q j k ≤ 1 - c) (x : Vector p) :
    c * s.kappa x ≤ (s.weights x).covarianceContraction Q := by
  let w := s.weights x
  have hPoint (j k : Fin p) :
      (if j = k then w.covarianceEntry j j else 0) +
        (-(1 - c)) * (if j = k then 0 else |w.covarianceEntry j k|) ≤
      Q j k * w.covarianceEntry j k := by
    by_cases hjk : j = k
    · subst k
      simp [hDiag]
    · have hSign : w.covarianceEntry j k ≤ 0 :=
        sameSide_covarianceEntry_nonpos s side hSide x j k hjk
      have hCross := mul_le_mul_of_nonpos_right (hGap j k hjk) hSign
      simpa only [if_neg hjk, zero_add, abs_of_nonpos hSign, neg_mul, mul_neg, neg_neg]
        using hCross
  have hSum : (∑ j, ∑ k, ((if j = k then w.covarianceEntry j j else 0) +
      (-(1 - c)) * (if j = k then 0 else |w.covarianceEntry j k|))) ≤
      w.covarianceContraction Q :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hPoint j k
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    w.covarianceEntry_trace, ← Finset.mul_sum] at hSum
  change w.kappa + (-(1 - c)) * w.offDiagonalAbsSum ≤ w.covarianceContraction Q at hSum
  have hMass := mul_le_mul_of_nonneg_left w.offDiagonalAbsSum_le_kappa (sub_nonneg.mpr hc)
  change c * w.kappa ≤ w.covarianceContraction Q
  nlinarith only [hSum, hMass]

private theorem integrable_smoother_dot {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} {μ : Measure Ω} {W : Ω → Vector p}
    (hW : Measurable W) (hNorm : Integrable (fun ω => ‖W ω‖) μ)
    (s : FaceSmoother p) (r : Vector p) :
    Integrable (fun ω => ∑ j, W ω j * s.v (W ω + r) j) μ := by
  apply integrable_finset_sum Finset.univ
  intro j _
  have hCoord : Integrable (fun ω => W ω j) μ :=
    hNorm.mono' (((measurable_pi_apply j).comp hW).aestronglyMeasurable)
      (ae_of_all _ fun ω => norm_le_pi_norm (W ω) j)
  have hMul := hCoord.bdd_mul
    (((s.continuous_v j).measurable.comp (hW.add measurable_const)).aestronglyMeasurable)
    ⟨1, fun ω => by
      simpa only [Real.norm_eq_abs] using (s.weights (W ω + r)).abs_v_le_one j⟩
  simpa only [mul_comm] using hMul

/-- The bounded-sum expected curvature bound for actual same-sign faces. -/
theorem sameSide_bounded_expected_kappa_le {Ω : Type*} [MeasurableSpace Ω]
    {p n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Fin n → Ω → Vector p} {δ c : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ) (s : FaceSmoother p) (side : Bool)
    (hSide : ∀ f ∈ s.faces, f.2 = side) (r : Vector p)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hDiag : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (hGap : ∀ j k, j ≠ k → covariance μ (sumVector ξ) j k ≤ 1 - c) :
    (∫ ω, s.kappa (sumVector ξ ω + r) ∂μ) ≤
      (Real.exp (4 * δ / s.bandwidth) * s.bandwidth / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ := by
  let Q := covariance μ (sumVector ξ)
  have hS : Measurable (fun ω => sumVector ξ ω + r) := h.measurable_sum.add measurable_const
  have hCurv : c * (∫ ω, s.kappa (sumVector ξ ω + r) ∂μ) ≤
      ∫ ω, (s.weights (sumVector ξ ω + r)).covarianceContraction Q ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((s.integrable_kappa hS).const_mul _) (s.integrable_contraction hS Q)
      (fun ω => sameSide_covarianceContraction_ge s side hSide Q hc₁ hDiag hGap _)
  have hNorm : (∫ ω, ∑ j, sumVector ξ ω j * s.v (sumVector ξ ω + r) j ∂μ) ≤
      ∫ ω, ‖sumVector ξ ω‖ ∂μ :=
    integral_mono (integrable_smoother_dot h.measurable_sum h.integrable_norm_sum s r)
      h.integrable_norm_sum (fun ω => s.coordinate_dot_v_le_norm _ _)
  have hBound := (mul_le_mul_of_nonneg_left hCurv
    (div_nonneg (Real.exp_nonneg (-4 * δ / s.bandwidth)) s.bandwidth_pos.le)).trans
      ((h.integral_dot_v_ge_covariance_contraction s r).trans hNorm)
  have hExp : Real.exp (-4 * δ / s.bandwidth) = (Real.exp (4 * δ / s.bandwidth))⁻¹ := by
    rw [show -4 * δ / s.bandwidth = -(4 * δ / s.bandwidth) by ring, Real.exp_neg]
  rw [hExp] at hBound
  calc
    _ = (Real.exp (4 * δ / s.bandwidth) * s.bandwidth / c) *
        ((Real.exp (4 * δ / s.bandwidth))⁻¹ / s.bandwidth *
          (c * ∫ ω, s.kappa (sumVector ξ ω + r) ∂μ)) := by
      field_simp [hc.ne', s.bandwidth_pos.ne', Real.exp_ne_zero] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound
      (div_nonneg (mul_nonneg (Real.exp_nonneg _) s.bandwidth_pos.le) hc.le)

/-- Gaussian expected curvature for same-sign faces. The integration by
parts uses the matrix factor and applies to singular Gaussian laws. -/
theorem sameSide_gaussian_expected_kappa_le {p : ℕ}
    (s : FaceSmoother p) (side : Bool) (hSide : ∀ f ∈ s.faces, f.2 = side)
    (A : Matrix (Fin p) (Fin p) ℝ) (r : Vector p) {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hDiag : ∀ j, (A * A.transpose) j j = 1)
    (hGap : ∀ j k, j ≠ k → (A * A.transpose) j k ≤ 1 - c) :
    (∫ x, s.kappa (x + r) ∂gaussianLaw A) ≤
      (s.bandwidth / c) * ∫ x : Vector p, ‖x‖ ∂gaussianLaw A := by
  let Q := A * A.transpose
  let ν := gaussianLaw A
  let H := fun x : Vector p => s.potentialCoordinateHessian (x + r)
  have hS : Measurable (fun x : Vector p => x + r) := measurable_id.add_const r
  have hH (j k : Fin p) : Integrable (fun x => H x j k) ν := by
    simpa only [H, s.potentialCoordinateHessian_eq] using
      (s.integrable_covarianceEntry (μ := ν) hS j k).div_const s.bandwidth
  have hRow (j : Fin p) : Integrable (fun x => ∑ k, Q j k * H x j k) ν :=
    integrable_finset_sum Finset.univ (fun k _ => (hH j k).const_mul (Q j k))
  have hPoint (x : Vector p) : c / s.bandwidth * s.kappa (x + r) ≤
      ∑ j, ∑ k, Q j k * H x j k := by
    calc
      _ = (c * s.kappa (x + r)) / s.bandwidth := by ring
      _ ≤ (s.weights (x + r)).covarianceContraction Q / s.bandwidth :=
        div_le_div_of_nonneg_right
          (sameSide_covarianceContraction_ge s side hSide Q hc₁ hDiag hGap _) s.bandwidth_pos.le
      _ = _ := by
        simp_rw [H, s.potentialCoordinateHessian_eq, ← mul_div_assoc, ← Finset.sum_div]
        rfl
  have hIntegrated : c / s.bandwidth * (∫ x, s.kappa (x + r) ∂ν) ≤
      ∫ x, ∑ j, ∑ k, Q j k * H x j k ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono ((s.integrable_gaussian_kappa A r).const_mul _)
      (integrable_finset_sum Finset.univ (fun j _ => hRow j)) hPoint
  have hCoord (j : Fin p) : Integrable (fun x : Vector p => x j * s.v (x + r) j) ν := by
    have hMul := (gaussianLaw_integrable_coordinate A j).bdd_mul
      (((s.continuous_v j).measurable.comp hS).aestronglyMeasurable)
      ⟨1, fun x => by simpa only [Real.norm_eq_abs] using (s.weights (x + r)).abs_v_le_one j⟩
    simpa only [mul_comm] using hMul
  have hStein : (∫ x, ∑ j, ∑ k, Q j k * H x j k ∂ν) =
      ∫ x, ∑ j, x j * s.v (x + r) j ∂ν := by
    rw [integral_finset_sum Finset.univ (fun j _ => hRow j),
      integral_finset_sum Finset.univ (fun j _ => hCoord j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finset_sum Finset.univ (fun k _ => (hH j k).const_mul (Q j k))]
    simp only [integral_const_mul]
    exact (s.gaussian_potential_coordinate_stein A r j).symm
  rw [hStein] at hIntegrated
  have hNorm := integral_mono (integrable_finset_sum Finset.univ (fun j _ => hCoord j))
    (gaussianLaw_integrable_norm A) (fun x => s.coordinate_dot_v_le_norm x (x + r))
  calc
    _ = (s.bandwidth / c) * (c / s.bandwidth * ∫ x, s.kappa (x + r) ∂ν) := by
      field_simp [hc.ne', s.bandwidth_pos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hIntegrated.trans hNorm)
      (div_nonneg s.bandwidth_pos.le hc.le)

/-- Keep the offsets and bandwidth and retain only faces of the given sign. -/
def restrictSmootherSide {p : ℕ} (s : FaceSmoother p) (side : Bool) : FaceSmoother p :=
  { s with faces := s.faces.filter (fun f => f.2 = side) }

private theorem mem_restrictSmootherSide {p : ℕ} (s : FaceSmoother p) (side : Bool)
    (f : Face p) : f ∈ (restrictSmootherSide s side).faces ↔ f ∈ s.faces ∧ f.2 = side :=
  Finset.mem_filter

private theorem restrictSmootherSide_inside {p : ℕ} (s : FaceSmoother p) (x : Vector p) :
    s.Inside x ↔ (restrictSmootherSide s true).Inside x ∧ (restrictSmootherSide s false).Inside x := by
  constructor
  · intro h
    exact ⟨fun f hf => h f ((mem_restrictSmootherSide s true f).mp hf).1,
      fun f hf => h f ((mem_restrictSmootherSide s false f).mp hf).1⟩
  · rintro ⟨hUpper, hLower⟩ f hf
    cases he : f.2
    · exact hLower f ((mem_restrictSmootherSide s false f).mpr ⟨hf, he⟩)
    · exact hUpper f ((mem_restrictSmootherSide s true f).mpr ⟨hf, he⟩)

private theorem restrictSmootherSide_weight_sum {p : ℕ} (s : FaceSmoother p) (x : Vector p) :
    (s.weights x).T =
      ((restrictSmootherSide s true).weights x).T +
        ((restrictSmootherSide s false).weights x).T := by
  classical
  have hWeight (f : Face p) : (s.weights x).weight f =
      ((restrictSmootherSide s true).weights x).weight f +
        ((restrictSmootherSide s false).weights x).weight f := by
    obtain ⟨j, b⟩ := f
    cases b <;> simp [FaceSmoother.weights, mem_restrictSmootherSide,
      FaceSmoother.faceScore, restrictSmootherSide]
  unfold FaceWeights.T
  simp_rw [hWeight, Finset.sum_add_distrib]

/-- Split the error of the actual two-sided smoother into the errors of
its two same-sign parts. The face sets can include missing endpoints. -/
theorem actualSmoother_sameSide_split {p : ℕ} (s : FaceSmoother p) (x : Vector p) :
    |s.F x - s.indicator x| ≤
      |(restrictSmootherSide s true).F x - (restrictSmootherSide s true).indicator x| +
      |(restrictSmootherSide s false).F x - (restrictSmootherSide s false).indicator x| := by
  classical
  have hSplit := oneSided_smoother_split
    ((restrictSmootherSide s true).weights x).T_nonneg
    ((restrictSmootherSide s false).weights x).T_nonneg
    (decide ((restrictSmootherSide s true).Inside x))
    (decide ((restrictSmootherSide s false).Inside x))
  simpa only [FaceSmoother.F, FaceWeights.F, FaceSmoother.indicator, Bool.and_eq_true,
    decide_eq_true_eq, restrictSmootherSide_inside s x, restrictSmootherSide_weight_sum s x,
    add_assoc] using hSplit

/-- Integrating the split gives a bound by the expected curvature of the
two same-sign smoothers. -/
theorem integral_endpoint_error_sameSide_le
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (s : FaceSmoother p)
    (μ : Measure Ω) [IsFiniteMeasure μ] (W : Ω → Vector p) (hW : Measurable W) :
    |(∫ ω, s.F (W ω) ∂μ) - μ.real {ω | s.Inside (W ω)}| ≤
      2 * ((∫ ω, (restrictSmootherSide s true).kappa (W ω) ∂μ) +
           (∫ ω, (restrictSmootherSide s false).kappa (W ω) ∂μ)) := by
  classical
  let upper := restrictSmootherSide s true
  let lower := restrictSmootherSide s false
  have hSet : MeasurableSet {ω | s.Inside (W ω)} := s.measurableSet_Inside.preimage hW
  have hI : Integrable (fun ω => s.indicator (W ω)) μ := by
    simpa only [FaceSmoother.indicator, Set.indicator, Set.mem_setOf_eq] using
      (integrable_const (1 : ℝ) (μ := μ)).indicator hSet
  have hF : Integrable (fun ω => s.F (W ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (s.continuous_F.measurable.comp hW).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => s.norm_F_le_one _
  have hUpper := (upper.integrable_kappa (μ := μ) hW).const_mul (2 : ℝ)
  have hLower := (lower.integrable_kappa (μ := μ) hW).const_mul (2 : ℝ)
  rw [← s.integral_indicator_eq_probability μ W hW, ← integral_sub hF hI]
  calc
    _ ≤ ∫ ω, |s.F (W ω) - s.indicator (W ω)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ) (fun ω => s.F (W ω) - s.indicator (W ω))
    _ ≤ ∫ ω, 2 * upper.kappa (W ω) + 2 * lower.kappa (W ω) ∂μ :=
      integral_mono ((hF.sub hI).abs) (hUpper.add hLower) (fun ω =>
        (actualSmoother_sameSide_split s (W ω)).trans
          (add_le_add (upper.endpoint_error (W ω)) (lower.endpoint_error (W ω))))
    _ = _ := by rw [integral_add hUpper hLower, integral_const_mul, integral_const_mul, mul_add]

/-- The bounded observation endpoint cost for the one-sided gap. -/
theorem oneSided_bounded_endpoint_le {Ω : Type*} [MeasurableSpace Ω]
    {p n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Fin n → Ω → Vector p} {δ c : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ) (s : FaceSmoother p)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hDiag : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (hGap : ∀ j k, j ≠ k → covariance μ (sumVector ξ) j k ≤ 1 - c) :
    |(∫ ω, s.F (sumVector ξ ω) ∂μ) - μ.real {ω | s.Inside (sumVector ξ ω)}| ≤
      4 * ((Real.exp (4 * δ / s.bandwidth) * s.bandwidth / c) *
        ∫ ω, ‖sumVector ξ ω‖ ∂μ) := by
  have hEndpoint := integral_endpoint_error_sameSide_le s μ (sumVector ξ) h.measurable_sum
  have hSide (side : Bool) :
      (∫ ω, (restrictSmootherSide s side).kappa (sumVector ξ ω) ∂μ) ≤
        (Real.exp (4 * δ / s.bandwidth) * s.bandwidth / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ := by
    simpa only [restrictSmootherSide, add_zero] using
      sameSide_bounded_expected_kappa_le h (restrictSmootherSide s side) side
        (fun f hf => ((mem_restrictSmootherSide s side f).mp hf).2) 0 hc hc₁ hDiag hGap
  linarith only [hEndpoint, hSide true, hSide false]

/-- The Gaussian endpoint cost under just a one-sided gap. -/
theorem oneSided_gaussian_endpoint_le {p : ℕ} (s : FaceSmoother p)
    (A : Matrix (Fin p) (Fin p) ℝ) {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hDiag : ∀ j, (A * A.transpose) j j = 1)
    (hGap : ∀ j k, j ≠ k → (A * A.transpose) j k ≤ 1 - c) :
    |(∫ z, s.F z ∂gaussianLaw A) - (gaussianLaw A).real {z | s.Inside z}| ≤
      4 * ((s.bandwidth / c) * ∫ z : Vector p, ‖z‖ ∂gaussianLaw A) := by
  have hEndpoint := integral_endpoint_error_sameSide_le s (gaussianLaw A) id measurable_id
  have hSide (side : Bool) :
      (∫ z, (restrictSmootherSide s side).kappa z ∂gaussianLaw A) ≤
        (s.bandwidth / c) * ∫ z : Vector p, ‖z‖ ∂gaussianLaw A := by
    simpa only [restrictSmootherSide, add_zero] using
      sameSide_gaussian_expected_kappa_le (restrictSmootherSide s side) side
        (fun f hf => ((mem_restrictSmootherSide s side f).mp hf).2) A 0 hc hc₁ hDiag hGap
  simp only [id_eq] at hEndpoint
  linarith only [hEndpoint, hSide true, hSide false]

/-- Remove smoothing for any finite closed box under a one-sided gap.
The result retains both actual expected maxima and the exact bandwidth. -/
theorem oneSided_closedBox_error_le_smoothed {Ω : Type*} [MeasurableSpace Ω]
    {p n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Fin n → Ω → Vector p} {δ c t : ℝ}
    (h : BoundedIndependentHypotheses μ ξ δ)
    (A : Matrix (Fin p) (Fin p) ℝ) (hFactor : A * A.transpose = covariance μ (sumVector ξ))
    (hc : 0 < c) (hc₁ : c ≤ 1) (hDiag : ∀ j, covariance μ (sumVector ξ) j j = 1)
    (hGap : ∀ j k, j ≠ k → covariance μ (sumVector ξ) j k ≤ 1 - c)
    (lo hi : Vector p) (ht : 0 < t) :
    rectangleError μ (sumVector ξ) A (Rect.closedBox lo hi) ≤
      |(∫ ω, (FaceSmoother.closedBox lo hi t ht).F (sumVector ξ ω) ∂μ) -
        (∫ z, (FaceSmoother.closedBox lo hi t ht).F z ∂gaussianLaw A)| +
      4 * ((Real.exp (4 * δ / t) * t / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ) +
      4 * ((t / c) * ∫ z : Vector p, ‖z‖ ∂gaussianLaw A) := by
  let s := FaceSmoother.closedBox lo hi t ht
  have hBounded := oneSided_bounded_endpoint_le h s hc hc₁ hDiag hGap
  have hGaussian := oneSided_gaussian_endpoint_le s A hc hc₁
    (fun j => by rw [hFactor]; exact hDiag j)
    (fun j k hjk => by rw [hFactor]; exact hGap j k hjk)
  have hW : {ω | s.Inside (sumVector ξ ω)} = sumVector ξ ⁻¹' (Rect.closedBox lo hi).carrier := by
    ext ω
    exact FaceSmoother.closedBox_Inside lo hi t ht (sumVector ξ ω)
  have hG : {z | s.Inside z} = (Rect.closedBox lo hi).carrier := by
    ext z
    exact FaceSmoother.closedBox_Inside lo hi t ht z
  rw [hW] at hBounded
  rw [hG] at hGaussian
  have hSmooth := abs_le.mp (le_refl |(∫ ω, s.F (sumVector ξ ω) ∂μ) -
    (∫ z, s.F z ∂gaussianLaw A)|)
  unfold rectangleError
  change _ ≤ |(∫ ω, s.F (sumVector ξ ω) ∂μ) - (∫ z, s.F z ∂gaussianLaw A)| +
    4 * ((Real.exp (4 * δ / s.bandwidth) * s.bandwidth / c) * ∫ ω, ‖sumVector ξ ω‖ ∂μ) +
    4 * ((s.bandwidth / c) * ∫ z : Vector p, ‖z‖ ∂gaussianLaw A)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hBounded).1, (abs_le.mp hBounded).2,
    (abs_le.mp hGaussian).1, (abs_le.mp hGaussian).2, hSmooth.1, hSmooth.2]

end

end ModerateDeviations
