import ModerateDeviations.GaussianCopies
import GenericChaining.GaussianEmbedding

/-! Finite Gaussian comparison for tensor coefficient families. -/

namespace ModerateDeviations

open MeasureTheory GenericChaining Set
open scoped BigOperators InnerProductSpace

noncomputable section

/-- The coefficient array of a rank-one Gaussian matrix functional, in the
same coordinate ordering used by `splitGaussianSample`. -/
def gaussianTensorCoefficient {r s : ℕ}
    (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin (r * s)) :=
  (WithLp.equiv 2 (Fin (r * s) → ℝ)).symm
    (fun k => a (blockIndex.symm k).1 * b (blockIndex.symm k).2)

@[simp] theorem gaussianTensorCoefficient_apply {r s : ℕ}
    (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin s))
    (i : Fin r) (j : Fin s) :
    gaussianTensorCoefficient a b (blockIndex (i, j)) = a i * b j := by
  change a (blockIndex.symm (blockIndex (i, j))).1 *
    b (blockIndex.symm (blockIndex (i, j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem gaussianTensorCoefficient_norm {r s : ℕ}
    (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin s)) :
    ‖gaussianTensorCoefficient a b‖ = ‖a‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [← (blockIndex (k := r) (d := s)).sum_comp, Fintype.sum_prod_type]
  simp only [gaussianTensorCoefficient_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The flattened linear Gaussian functional is exactly the weighted sum
of the Gaussian row functionals. -/
theorem gaussianLinear_gaussianTensorCoefficient {r s : ℕ}
    (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin s))
    (g : Fin (r * s) → ℝ) :
    gaussianLinear (gaussianTensorCoefficient a b) g =
      ∑ i, a i * gaussianLinear b (splitGaussianSample g i) := by
  unfold gaussianLinear
  rw [← (blockIndex (k := r) (d := s)).sum_comp, Fintype.sum_prod_type]
  simp only [gaussianTensorCoefficient_apply, splitGaussianSample, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gaussianTensorCoefficient_sub {r s : ℕ}
    (a c : EuclideanSpace ℝ (Fin r)) (b d : EuclideanSpace ℝ (Fin s)) :
    gaussianTensorCoefficient a b - gaussianTensorCoefficient c d =
      gaussianTensorCoefficient (a - c) b + gaussianTensorCoefficient c (b - d) := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockIndex (k := r) (d := s)).surjective k
  simp only [PiLp.add_apply, PiLp.sub_apply, gaussianTensorCoefficient_apply]
  ring

private theorem gaussianTensorCoefficient_increment_sq_le {r s : ℕ}
    (a c : EuclideanSpace ℝ (Fin r)) (b d : EuclideanSpace ℝ (Fin s))
    {R S : ℝ} (hc : ‖c‖ ≤ R) (hb : ‖b‖ ≤ S) :
    ‖gaussianTensorCoefficient a b - gaussianTensorCoefficient c d‖ ^ 2 ≤
      2 * (S ^ 2 * ‖a - c‖ ^ 2 + R ^ 2 * ‖b - d‖ ^ 2) := by
  have h := norm_add_le (gaussianTensorCoefficient (a - c) b)
    (gaussianTensorCoefficient c (b - d))
  rw [← gaussianTensorCoefficient_sub, gaussianTensorCoefficient_norm,
    gaussianTensorCoefficient_norm] at h
  have hBound : ‖gaussianTensorCoefficient a b - gaussianTensorCoefficient c d‖ ≤
      ‖a - c‖ * S + R * ‖b - d‖ := h.trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans ?_
  nlinarith only [sq_nonneg (‖a - c‖ * S - R * ‖b - d‖)]

private theorem gaussianMaximum_append_scaled_prod {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {r s : ℕ}
    (a : I → EuclideanSpace ℝ (Fin r)) (b : J → EuclideanSpace ℝ (Fin s))
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (g : Fin r → ℝ) (h : Fin s → ℝ) :
    (⨆ p : I × J, gaussianLinear (c • a p.1) g + gaussianLinear (d • b p.2) h) =
      c * gaussianMaximum a g + d * gaussianMaximum b h := by
  simp only [gaussianLinear_smul, gaussianMaximum]
  apply le_antisymm
  · apply ciSup_le
    intro p
    exact add_le_add (mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range (fun i => gaussianLinear (a i) g)) p.1) hc)
      (mul_le_mul_of_nonneg_left
        (le_ciSup (Finite.bddAbove_range (fun j => gaussianLinear (b j) h)) p.2) hd)
  · obtain ⟨i, hi⟩ : ∃ i, gaussianLinear (a i) g = ⨆ i, gaussianLinear (a i) g :=
      exists_eq_ciSup_of_finite
    obtain ⟨j, hj⟩ : ∃ j, gaussianLinear (b j) h = ⨆ j, gaussianLinear (b j) h :=
      exists_eq_ciSup_of_finite
    rw [← hi, ← hj]
    exact le_ciSup (Finite.bddAbove_range (fun p : I × J =>
      c * gaussianLinear (a p.1) g + d * gaussianLinear (b p.2) h)) (i, j)

private theorem gaussianWidth_append_scaled_prod {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {r s : ℕ}
    (a : I → EuclideanSpace ℝ (Fin r)) (b : J → EuclideanSpace ℝ (Fin s))
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    gaussianWidth (fun p : I × J => appendEuclidean (c • a p.1) (d • b p.2)) =
      c * gaussianWidth a + d * gaussianWidth b := by
  rw [gaussianWidth_append_eq_integral_prod]
  simp_rw [gaussianMaximum_append_scaled_prod a b hc hd]
  let γ := (standardGaussian r).prod (standardGaussian s)
  have hg : Integrable (fun z => gaussianMaximum a z.1) γ := by
    simpa only [mul_one] using (gaussianMaximum_integrable a).mul_prod
      (integrable_const (1 : ℝ) (μ := standardGaussian s))
  have hh : Integrable (fun z => gaussianMaximum b z.2) γ := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := standardGaussian r)).mul_prod
      (gaussianMaximum_integrable b)
  rw [integral_add (hg.const_mul c) (hh.const_mul d), integral_const_mul, integral_const_mul]
  dsimp only [γ]
  simp only [integral_fun_fst (μ := standardGaussian r) (ν := standardGaussian s),
    integral_fun_snd (μ := standardGaussian r) (ν := standardGaussian s),
    measureReal_univ_eq_one, one_smul, gaussianWidth]

/-- Finite Chevet comparison for a rectangular standard-Gaussian matrix.
The factor radii multiply the Gaussian widths of the opposite families. -/
theorem gaussianWidth_tensor_le {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {r s : ℕ}
    (a : I → EuclideanSpace ℝ (Fin r)) (b : J → EuclideanSpace ℝ (Fin s))
    {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (ha : ∀ i, ‖a i‖ ≤ R) (hb : ∀ j, ‖b j‖ ≤ S) :
    gaussianWidth (fun p : I × J => gaussianTensorCoefficient (a p.1) (b p.2)) ≤
      Real.sqrt 2 * (S * gaussianWidth a + R * gaussianWidth b) := by
  let C := fun p : I × J =>
    appendEuclidean ((Real.sqrt 2 * S) • a p.1) ((Real.sqrt 2 * R) • b p.2)
  have hC : gaussianWidth C = Real.sqrt 2 * (S * gaussianWidth a + R * gaussianWidth b) := by
    dsimp only [C]
    rw [gaussianWidth_append_scaled_prod a b (by positivity) (by positivity)]
    ring
  rw [← hC]
  apply gaussianWidth_mono_of_increment_le
  intro p q
  refine (gaussianTensorCoefficient_increment_sq_le _ _ _ _ (ha q.1) (hb p.2)).trans_eq ?_
  dsimp only [C]
  rw [appendEuclidean_sub, appendEuclidean_norm_sq, ← smul_sub, ← smul_sub]
  simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Real.sqrt 2 * S by positivity),
    abs_of_nonneg (show 0 ≤ Real.sqrt 2 * R by positivity),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The tensor comparison is the expected maximum under independent Gaussian
matrix rows. This identity also fixes the coefficient and coordinate ordering. -/
theorem gaussianWidth_tensor_eq_copy_integral {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {r s : ℕ}
    (a : I → EuclideanSpace ℝ (Fin r)) (b : J → EuclideanSpace ℝ (Fin s)) :
    gaussianWidth (fun p : I × J => gaussianTensorCoefficient (a p.1) (b p.2)) =
      ∫ G, (⨆ p : I × J, ∑ i, a p.1 i * gaussianLinear (b p.2) (G i))
        ∂copyMeasure r (standardGaussian s) := by
  let F (G : Fin r → Fin s → ℝ) :=
    ⨆ p : I × J, ∑ i, a p.1 i * gaussianLinear (b p.2) (G i)
  have hF : Measurable F := by
    apply Measurable.iSup
    intro p
    exact Finset.measurable_sum _ fun i _ =>
      ((gaussianLinear_measurable (b p.2)).comp (measurable_pi_apply i)).const_mul (a p.1 i)
  show _ = ∫ G, F G ∂copyMeasure r (standardGaussian s)
  rw [← map_splitGaussianSample, integral_map measurable_splitGaussianSample.aemeasurable
    hF.aestronglyMeasurable]
  simp only [gaussianWidth, gaussianMaximum, F, gaussianLinear_gaussianTensorCoefficient]

private theorem gaussianMaximum_smul_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {s : ℕ} (b : I → EuclideanSpace ℝ (Fin s)) {c : ℝ} (hc : 0 ≤ c) (h : Fin s → ℝ) :
    gaussianMaximum (fun j => c • b j) h = c * gaussianMaximum b h := by
  simp only [gaussianMaximum, gaussianLinear_smul]
  apply le_antisymm
  · apply ciSup_le
    intro j
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range (fun j => gaussianLinear (b j) h)) j) hc
  · obtain ⟨j, hj⟩ : ∃ j, gaussianLinear (b j) h = ⨆ i, gaussianLinear (b i) h :=
      exists_eq_ciSup_of_finite
    rw [← hj]
    exact le_ciSup (Finite.bddAbove_range (fun j => c * gaussianLinear (b j) h)) j

private theorem gaussianWidth_smul_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {s : ℕ} (b : I → EuclideanSpace ℝ (Fin s)) {c : ℝ} (hc : 0 ≤ c) :
    gaussianWidth (fun j => c • b j) = c * gaussianWidth b := by
  simp_rw [gaussianWidth, gaussianMaximum_smul_nonneg b hc]
  exact integral_const_mul _ _

/-- For a fixed first coefficient, the matrix process has exactly the width
of the row family scaled by the first coefficient's Euclidean norm. -/
theorem gaussianWidth_tensor_fixed_left {J : Type*} [Fintype J] [Nonempty J]
    {r s : ℕ} (a : EuclideanSpace ℝ (Fin r)) (b : J → EuclideanSpace ℝ (Fin s)) :
    gaussianWidth (fun j => gaussianTensorCoefficient a (b j)) = ‖a‖ * gaussianWidth b := by
  rw [← gaussianWidth_smul_nonneg b (norm_nonneg a)]
  apply gaussianWidth_eq_of_increment_eq
  intro i j
  have h : gaussianTensorCoefficient a (b i) - gaussianTensorCoefficient a (b j) =
      gaussianTensorCoefficient a (b i - b j) := by
    ext k
    obtain ⟨⟨l, m⟩, rfl⟩ := (blockIndex (k := r) (d := s)).surjective k
    simp only [PiLp.sub_apply, gaussianTensorCoefficient_apply, mul_sub]
  rw [h, gaussianTensorCoefficient_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg a)]

/-- A finite family in the Euclidean unit ball can approximate every vector
of the ball to within one half while staying in the ball. -/
theorem exists_euclideanHalfNet (r : ℕ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin r)), U.Finite ∧
      (∀ y ∈ U, ‖y‖ ≤ 1) ∧
      ∀ y : EuclideanSpace ℝ (Fin r), ‖y‖ ≤ 1 → ∃ z ∈ U, ‖y - z‖ < 1 / 2 := by
  obtain ⟨U, hU, hFin, hCover⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) 1).finite_cover_balls
      (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨U, hFin, ?_, ?_⟩
  · intro y hy
    simpa only [Metric.mem_closedBall, dist_zero_right] using hU hy
  · intro y hy
    have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    rcases mem_iUnion.mp (hCover hmem) with ⟨z, hz⟩
    rcases mem_iUnion.mp hz with ⟨hzU, hzball⟩
    exact ⟨z, hzU, by simpa only [Metric.mem_ball, dist_eq_norm] using hzball⟩

/-- The maximum over a half-net controls the Euclidean norm with factor two. -/
theorem norm_le_two_mul_iSup_inner_of_halfNet {r : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] (a : J → EuclideanSpace ℝ (Fin r))
    (hNet : ∀ y : EuclideanSpace ℝ (Fin r), ‖y‖ ≤ 1 → ∃ j, ‖y - a j‖ < 1 / 2)
    (x : EuclideanSpace ℝ (Fin r)) :
    ‖x‖ ≤ 2 * (⨆ j, ⟪x, a j⟫_ℝ) := by
  by_cases hx : x = 0
  · subst x
    simp
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx₀.le),
      inv_mul_cancel₀ hx₀.ne']
  obtain ⟨j, hj⟩ := hNet y hy
  have hxy : ⟪x, y⟫_ℝ = ‖x‖ := by
    dsimp only [y]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hx₀.ne']
    ring
  have hApprox : ⟪x, y - a j⟫_ℝ ≤ ‖x‖ * (1 / 2) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hj.le hx₀.le)
  rw [inner_sub_right, hxy] at hApprox
  have hMax := le_ciSup (Finite.bddAbove_range (fun j => ⟪x, a j⟫_ℝ)) j
  linarith

/-- Diagonal real weights acting on a Euclidean vector. -/
def gaussianCoordinateWeight {r : ℕ} (w : Fin r → ℝ) (x : Fin r → ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  (WithLp.equiv 2 (Fin r → ℝ)).symm (fun i => w i * x i)

@[simp] theorem gaussianCoordinateWeight_apply {r : ℕ} (w x : Fin r → ℝ) (i : Fin r) :
    gaussianCoordinateWeight w x i = w i * x i := rfl

/-- The map taking a direction to its Gaussian row projections multiplied by
the specified deterministic weights. -/
def weightedGaussianRows {r s : ℕ} (w : Fin r → ℝ) (G : Fin r → Fin s → ℝ)
    (b : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin r) :=
  gaussianCoordinateWeight w (fun i => gaussianLinear b (G i))

theorem gaussianCoordinateWeight_norm_le {r : ℕ} (w : Fin r → ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    ‖gaussianCoordinateWeight w x‖ ≤ ‖w‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [PiLp.norm_sq_eq_of_L2, gaussianCoordinateWeight_apply, norm_mul,
    mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) 2) (sq_nonneg _)

theorem gaussianLinear_weightedGaussianRows {r s : ℕ} (w h : Fin r → ℝ)
    (G : Fin r → Fin s → ℝ) (b : EuclideanSpace ℝ (Fin s)) :
    gaussianLinear (weightedGaussianRows w G b) h =
      ∑ i, gaussianCoordinateWeight w h i * gaussianLinear b (G i) := by
  unfold gaussianLinear
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedGaussianRows, gaussianCoordinateWeight_apply, gaussianLinear]
  ring

theorem inner_weightedGaussianRows {r s : ℕ} (w : Fin r → ℝ)
    (G : Fin r → Fin s → ℝ) (b : EuclideanSpace ℝ (Fin s)) (a : EuclideanSpace ℝ (Fin r)) :
    ⟪weightedGaussianRows w G b, a⟫_ℝ =
      ∑ i, gaussianCoordinateWeight w a i * gaussianLinear b (G i) := by
  rw [real_inner_comm]
  have h := gaussianLinear_weightedGaussianRows w a G b
  rw [gaussianLinear_eq_inner] at h
  exact h

private theorem integral_norm_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (hSq : Integrable (fun x => f x ^ 2) μ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hF : Integrable f μ :=
    ((integrable_const (1 : ℝ)).add hSq).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h₀ x)]
        change f x ≤ 1 + f x ^ 2
        nlinarith only [sq_nonneg (f x - 1)])
  refine ⟨hF, ?_⟩
  let c := ∫ x, f x ∂μ
  have hfun : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
    funext x
    ring
  have hBound := integral_nonneg (μ := μ) (fun x => sq_nonneg (f x - c))
  have hAdd := integral_add (hSq.sub (hF.const_mul (2 * c))) (integrable_const (c ^ 2) (μ := μ))
  change (∫ x, f x ^ 2 - 2 * c * f x + c ^ 2 ∂μ) =
    (∫ x, f x ^ 2 - 2 * c * f x ∂μ) + (∫ _ : Ω, c ^ 2 ∂μ) at hAdd
  have hSub := integral_sub hSq (hF.const_mul (2 * c))
  change (∫ x, f x ^ 2 - 2 * c * f x ∂μ) =
    (∫ x, f x ^ 2 ∂μ) - (∫ x, 2 * c * f x ∂μ) at hSub
  rw [hfun, hAdd, hSub, integral_const_mul, integral_const, measureReal_univ_eq_one,
    one_smul] at hBound
  exact (Real.le_sqrt (integral_nonneg h₀) (integral_nonneg (fun x => sq_nonneg (f x)))).mpr
    (by change c ^ 2 ≤ _; nlinarith only [hBound])

/-- The expected Euclidean norm of a weighted standard Gaussian vector is
bounded by the Euclidean norm of its deterministic weight vector. -/
theorem gaussianCoordinateWeight_expectedNorm_le {r : ℕ} (w : Fin r → ℝ) :
    Integrable (fun h => ‖gaussianCoordinateWeight w h‖) (standardGaussian r) ∧
      (∫ h, ‖gaussianCoordinateWeight w h‖ ∂standardGaussian r) ≤
        ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ := by
  let e (i : Fin r) := (WithLp.equiv 2 (Fin r → ℝ)).symm (Pi.single i (1 : ℝ))
  have hEval (i : Fin r) (h : Fin r → ℝ) : gaussianLinear (e i) h = h i := by
    classical
    unfold gaussianLinear
    simp [e, Pi.single_apply, Finset.sum_ite_eq, eq_comm]
  have hUnit (i : Fin r) : ‖e i‖ ^ 2 = 1 := by
    classical
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e, Pi.single_apply, Finset.sum_ite_eq, eq_comm]
  have hSq (h : Fin r → ℝ) : ‖gaussianCoordinateWeight w h‖ ^ 2 =
      ∑ i, w i ^ 2 * (gaussianLinear (e i) h) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, gaussianCoordinateWeight_apply, Real.norm_eq_abs, sq_abs,
      mul_pow, hEval]
  have hInt : Integrable (fun h => ‖gaussianCoordinateWeight w h‖ ^ 2) (standardGaussian r) := by
    simp_rw [hSq]
    exact integrable_finset_sum _ fun i _ =>
      (gaussianLinear_integrable_pow (e i) 2).const_mul _
  have hMeas : Measurable (fun h => ‖gaussianCoordinateWeight w h‖) := by
    apply Measurable.norm
    exact (PiLp.continuous_equiv_symm 2 (fun _ : Fin r => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i : Fin r =>
        ((measurable_pi_apply i : Measurable (fun x : Fin r → ℝ => x i))).const_mul (w i))
  have h := integral_norm_le_sqrt_integral_sq hMeas (fun _ => norm_nonneg _) hInt
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp_rw [hSq]
  rw [integral_finset_sum _ (fun i _ => (gaussianLinear_integrable_pow (e i) 2).const_mul _)]
  simp only [integral_const_mul, gaussianLinear_integral_sq, hUnit, mul_one]
  have hn : ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ ^ 2 = ∑ i, w i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [← hn, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem gaussianLinear_coordinateWeight {r : ℕ} (w : Fin r → ℝ)
    (x : EuclideanSpace ℝ (Fin r)) (h : Fin r → ℝ) :
    gaussianLinear (gaussianCoordinateWeight w x) h = ⟪gaussianCoordinateWeight w h, x⟫_ℝ := by
  change (∑ i, h i * (w i * x i)) = ∑ i, x i * (w i * h i)
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem gaussianWidth_coordinateWeight_le {r : ℕ} {I : Type*}
    [Fintype I] [Nonempty I] (w : Fin r → ℝ) (a : I → EuclideanSpace ℝ (Fin r))
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    gaussianWidth (fun i => gaussianCoordinateWeight w (a i)) ≤
      ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ := by
  unfold gaussianWidth
  refine (integral_mono (gaussianMaximum_integrable _)
    (gaussianCoordinateWeight_expectedNorm_le w).1 ?_).trans
    (gaussianCoordinateWeight_expectedNorm_le w).2
  intro h
  unfold gaussianMaximum
  refine ciSup_le fun i => ?_
  rw [gaussianLinear_coordinateWeight]
  exact (real_inner_le_norm _ _).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _))

private theorem integrable_tensor_copy_maximum {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {r s : ℕ}
    (a : I → EuclideanSpace ℝ (Fin r)) (b : J → EuclideanSpace ℝ (Fin s)) :
    Integrable (fun G : Fin r → Fin s → ℝ =>
      ⨆ p : I × J, ∑ i, a p.1 i * gaussianLinear (b p.2) (G i))
      (copyMeasure r (standardGaussian s)) := by
  let F (G : Fin r → Fin s → ℝ) :=
    ⨆ p : I × J, ∑ i, a p.1 i * gaussianLinear (b p.2) (G i)
  have hF : Measurable F := by
    apply Measurable.iSup
    intro p
    exact Finset.measurable_sum _ fun i _ =>
      ((gaussianLinear_measurable (b p.2)).comp (measurable_pi_apply i)).const_mul (a p.1 i)
  change Integrable F _
  rw [← map_splitGaussianSample, integrable_map_measure hF.aestronglyMeasurable
    measurable_splitGaussianSample.aemeasurable]
  have hEq : F ∘ splitGaussianSample =
      gaussianMaximum (fun p : I × J => gaussianTensorCoefficient (a p.1) (b p.2)) := by
    funext G
    simp only [Function.comp_apply, F, gaussianMaximum, gaussianLinear_gaussianTensorCoefficient]
  rw [hEq]
  exact gaussianMaximum_integrable _

/-- Largest Euclidean norm among the weighted products of the Gaussian
matrix with the original finite family. -/
def weightedGaussianRowRadius {r s : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (w : Fin r → ℝ) (b : I → EuclideanSpace ℝ (Fin s)) (G : Fin r → Fin s → ℝ) : ℝ :=
  ⨆ j, ‖weightedGaussianRows w G (b j)‖

theorem weightedGaussianRowRadius_expected_le {r s : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (w : Fin r → ℝ) (b : I → EuclideanSpace ℝ (Fin s)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    Integrable (weightedGaussianRowRadius w b) (copyMeasure r (standardGaussian s)) ∧
      (∫ G, weightedGaussianRowRadius w b G ∂copyMeasure r (standardGaussian s)) ≤
        2 * Real.sqrt 2 * (‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ + ‖w‖ * gaussianWidth b) := by
  classical
  obtain ⟨U, hFin, hUnit, hNet⟩ := exists_euclideanHalfNet r
  letI : Fintype U := hFin.fintype
  haveI : Nonempty U := by
    obtain ⟨u, hu, _⟩ := hNet 0 (by simp)
    exact ⟨⟨u, hu⟩⟩
  let a (u : U) := gaussianCoordinateWeight w u.1
  let F (G : Fin r → Fin s → ℝ) :=
    ⨆ p : U × I, ∑ i, a p.1 i * gaussianLinear (b p.2) (G i)
  have hF : Integrable F (copyMeasure r (standardGaussian s)) := integrable_tensor_copy_maximum a b
  have hBound (G : Fin r → Fin s → ℝ) : weightedGaussianRowRadius w b G ≤ 2 * F G := by
    apply ciSup_le
    intro j
    apply (norm_le_two_mul_iSup_inner_of_halfNet (fun u : U => u.1) ?_ _).trans
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply ciSup_le
      intro u
      rw [inner_weightedGaussianRows]
      exact le_ciSup (Finite.bddAbove_range (fun p : U × I =>
        ∑ i, a p.1 i * gaussianLinear (b p.2) (G i))) (u, j)
    · intro y hy
      obtain ⟨u, hu, hdist⟩ := hNet y hy
      exact ⟨⟨u, hu⟩, hdist⟩
  have h₀ (G : Fin r → Fin s → ℝ) : 0 ≤ weightedGaussianRowRadius w b G := by
    let j : I := Classical.choice inferInstance
    exact (norm_nonneg _).trans (le_ciSup
      (Finite.bddAbove_range (fun j => ‖weightedGaussianRows w G (b j)‖)) j)
  have hMeas : Measurable (weightedGaussianRowRadius w b) := by
    apply Measurable.iSup
    intro j
    apply Measurable.norm
    apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin r => ℝ)).measurable.comp
    exact measurable_pi_lambda _ fun i =>
      ((gaussianLinear_measurable (b j)).comp (measurable_pi_apply i)).const_mul (w i)
  have hRad : Integrable (weightedGaussianRowRadius w b) (copyMeasure r (standardGaussian s)) :=
    (hF.const_mul 2).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun G => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ G)] using hBound G)
  refine ⟨hRad, (integral_mono hRad (hF.const_mul 2) hBound).trans ?_⟩
  rw [integral_const_mul, ← gaussianWidth_tensor_eq_copy_integral a b]
  have ha (u : U) : ‖a u‖ ≤ ‖w‖ := (gaussianCoordinateWeight_norm_le w _).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hUnit u.1 u.2) (norm_nonneg w))
  have hWid := gaussianWidth_tensor_le a b (norm_nonneg w) zero_le_one ha hb
  have hAw := gaussianWidth_coordinateWeight_le w (fun u : U => u.1) (fun u => hUnit u.1 u.2)
  calc
    _ ≤ 2 * (Real.sqrt 2 * (1 * gaussianWidth a + ‖w‖ * gaussianWidth b)) :=
      mul_le_mul_of_nonneg_left hWid (by norm_num)
    _ ≤ _ := by
      simp only [one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hAw _) (by positivity)

private theorem integrable_finite_iSup {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] {μ : Measure Ω} (F : I → Ω → ℝ)
    (hm : ∀ i, Measurable (F i)) (hI : ∀ i, Integrable (F i) μ) :
    Integrable (fun x => ⨆ i, F i x) μ := by
  classical
  apply (integrable_finset_sum (μ := μ) Finset.univ (fun i _ => (hI i).abs)).mono'
    (Measurable.iSup hm).aestronglyMeasurable
  apply ae_of_all
  intro x
  obtain ⟨i, hi⟩ : ∃ i, F i x = ⨆ i, F i x := exists_eq_ciSup_of_finite
  rw [← hi, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (F j x)) (Finset.mem_univ i)

private theorem integrable_gaussianLinear_copy_eval {r s : ℕ}
    (b : EuclideanSpace ℝ (Fin s)) (i : Fin r) :
    Integrable (fun G => gaussianLinear b (G i)) (copyMeasure r (standardGaussian s)) := by
  have h := gaussianLinear_integrable b
  rw [← map_copy_eval r (standardGaussian s) i] at h
  exact (integrable_map_measure (gaussianLinear_measurable b).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp h

private theorem gaussianWidth_tensor_fixed_left_eq_copy_integral {J : Type*}
    [Fintype J] [Nonempty J] {r s : ℕ} (a : EuclideanSpace ℝ (Fin r))
    (b : J → EuclideanSpace ℝ (Fin s)) :
    gaussianWidth (fun j => gaussianTensorCoefficient a (b j)) =
      ∫ G, (⨆ j, ∑ i, a i * gaussianLinear (b j) (G i)) ∂copyMeasure r (standardGaussian s) := by
  let F (G : Fin r → Fin s → ℝ) := ⨆ j, ∑ i, a i * gaussianLinear (b j) (G i)
  have hF : Measurable F :=
    Measurable.iSup (fun j => Finset.measurable_sum _ fun i _ =>
      ((gaussianLinear_measurable (b j)).comp (measurable_pi_apply i)).const_mul (a i))
  show _ = ∫ G, F G ∂copyMeasure r (standardGaussian s)
  rw [← map_splitGaussianSample, integral_map measurable_splitGaussianSample.aemeasurable
    hF.aestronglyMeasurable]
  simp only [gaussianWidth, gaussianMaximum, F, gaussianLinear_gaussianTensorCoefficient]

/-- Average conditional width of the weighted Gaussian image, bounded by
the original Gaussian width times the Euclidean norm of the weights. -/
theorem weightedGaussianRows_expectedWidth_le {r s : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] (w : Fin r → ℝ) (b : J → EuclideanSpace ℝ (Fin s)) :
    Integrable (fun G => gaussianWidth (fun j => weightedGaussianRows w G (b j)))
        (copyMeasure r (standardGaussian s)) ∧
      (∫ G, gaussianWidth (fun j => weightedGaussianRows w G (b j)) ∂copyMeasure r (standardGaussian s)) ≤
        ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ * gaussianWidth b := by
  let γ := copyMeasure r (standardGaussian s)
  let F (j : J) (P : (Fin r → Fin s → ℝ) × (Fin r → ℝ)) :=
    ∑ i, (w i * P.2 i) * gaussianLinear (b j) (P.1 i)
  have hF (j : J) : Measurable (F j) := by
    apply Finset.measurable_sum
    intro i _
    have hLeft : Measurable (fun P : (Fin r → Fin s → ℝ) × (Fin r → ℝ) => P.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hRight : Measurable (fun P : (Fin r → Fin s → ℝ) × (Fin r → ℝ) =>
        gaussianLinear (b j) (P.1 i)) :=
      (gaussianLinear_measurable (b j)).comp ((measurable_pi_apply i).comp measurable_fst)
    exact (hLeft.const_mul (w i)).mul hRight
  have hI (j : J) : Integrable (F j) (γ.prod (standardGaussian r)) := by
    apply integrable_finset_sum
    intro i _
    have hXi := RectangleCLT.standardGaussian_integrable_coordinate r i
    convert ((integrable_gaussianLinear_copy_eval (b j) i).mul_prod (hXi.const_mul (w i))) using 1
    · ext P
      ring
  have hMax := integrable_finite_iSup F hF hI
  have hWidth (G : Fin r → Fin s → ℝ) : gaussianWidth (fun j => weightedGaussianRows w G (b j)) =
      ∫ h, (⨆ j, F j (G, h)) ∂standardGaussian r := by
    unfold gaussianWidth gaussianMaximum
    simp only [F, gaussianLinear_weightedGaussianRows, gaussianCoordinateWeight_apply]
  have hFixed (h : Fin r → ℝ) : (∫ G, (⨆ j, F j (G, h)) ∂γ) =
      ‖gaussianCoordinateWeight w h‖ * gaussianWidth b := by
    rw [← gaussianWidth_tensor_fixed_left, gaussianWidth_tensor_fixed_left_eq_copy_integral]
    rfl
  refine ⟨by simpa only [hWidth] using hMax.integral_prod_left, ?_⟩
  change (∫ G, gaussianWidth (fun j => weightedGaussianRows w G (b j)) ∂γ) ≤ _
  simp_rw [hWidth]
  rw [← integral_prod _ hMax, integral_prod_symm _ hMax]
  simp_rw [hFixed, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (gaussianCoordinateWeight_expectedNorm_le w).2
    (gaussianWidth_nonneg _)

private theorem pi_norm_le_euclidean_norm {r : ℕ} (w : Fin r → ℝ) :
    ‖w‖ ≤ ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)

/-- The finite bilinear Gaussian maximum is integrable on the independent row sample product. -/
theorem integrable_weightedGaussianBilinear {r s : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (w : Fin r → ℝ) (b : I → EuclideanSpace ℝ (Fin s)) :
    Integrable (fun GH : (Fin r → Fin s → ℝ) × (Fin r → Fin s → ℝ) =>
      (⨆ p : I × I, ∑ i, w i * (gaussianLinear (b p.1) (GH.1 i) *
        gaussianLinear (b p.2) (GH.2 i))))
      ((copyMeasure r (standardGaussian s)).prod (copyMeasure r (standardGaussian s))) := by
  let γ := copyMeasure r (standardGaussian s)
  let F (p : I × I) (GH : (Fin r → Fin s → ℝ) × (Fin r → Fin s → ℝ)) :=
    ∑ i, w i * (gaussianLinear (b p.1) (GH.1 i) * gaussianLinear (b p.2) (GH.2 i))
  have hm (p : I × I) : Measurable (F p) := by
    apply Finset.measurable_sum
    intro i _
    have hL : Measurable (fun GH : (Fin r → Fin s → ℝ) × (Fin r → Fin s → ℝ) =>
        gaussianLinear (b p.1) (GH.1 i)) :=
      (gaussianLinear_measurable (b p.1)).comp ((measurable_pi_apply i).comp measurable_fst)
    have hR : Measurable (fun GH : (Fin r → Fin s → ℝ) × (Fin r → Fin s → ℝ) =>
        gaussianLinear (b p.2) (GH.2 i)) :=
      (gaussianLinear_measurable (b p.2)).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (hL.mul hR).const_mul (w i)
  have hI (p : I × I) : Integrable (F p) (γ.prod γ) := by
    exact integrable_finset_sum _ fun i _ =>
      ((integrable_gaussianLinear_copy_eval (b p.1) i).mul_prod
        (integrable_gaussianLinear_copy_eval (b p.2) i)).const_mul (w i)
  exact integrable_finite_iSup F hm hI

/-- The expected supremum of the decoupled weighted Gaussian bilinear
process is bounded by the Euclidean weight norm and the squared width. -/
theorem integral_weightedGaussianBilinear_le {r s : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (w : Fin r → ℝ) (b : I → EuclideanSpace ℝ (Fin s)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∫ GH : (Fin r → Fin s → ℝ) × (Fin r → Fin s → ℝ),
      (⨆ p : I × I, ∑ i, w i * (gaussianLinear (b p.1) (GH.1 i) *
        gaussianLinear (b p.2) (GH.2 i)))
      ∂(copyMeasure r (standardGaussian s)).prod (copyMeasure r (standardGaussian s))) ≤
      8 * ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖ * (1 + gaussianWidth b) ^ 2 := by
  let γ := copyMeasure r (standardGaussian s)
  let F (p : I × I) (GH : (Fin r → Fin s → ℝ) × (Fin r → Fin s → ℝ)) :=
    ∑ i, w i * (gaussianLinear (b p.1) (GH.1 i) * gaussianLinear (b p.2) (GH.2 i))
  have hMax : Integrable (fun GH => ⨆ p, F p GH) (γ.prod γ) :=
    integrable_weightedGaussianBilinear w b
  let Gwidth (G : Fin r → Fin s → ℝ) := gaussianWidth (fun j => weightedGaussianRows w G (b j))
  let g := gaussianWidth b
  let M := weightedGaussianRowRadius w b
  let W := ‖(WithLp.equiv 2 (Fin r → ℝ)).symm w‖
  have hg : 0 ≤ g := gaussianWidth_nonneg b
  have hW : 0 ≤ W := norm_nonneg _
  have hG := weightedGaussianRows_expectedWidth_le w b
  have hM := weightedGaussianRowRadius_expected_le w b hb
  have hCond (G : Fin r → Fin s → ℝ) :
      (∫ H, (⨆ p : I × I, F p (G, H)) ∂γ) ≤ Real.sqrt 2 * (Gwidth G + M G * g) := by
    let a := fun j => weightedGaussianRows w G (b j)
    have heq : (fun H => ⨆ p : I × I, F p (G, H)) =
        fun H => ⨆ p : I × I, ∑ i, a p.1 i * gaussianLinear (b p.2) (H i) := by
      funext H
      apply congrArg (iSup : (I × I → ℝ) → ℝ)
      funext p
      apply Finset.sum_congr rfl
      intro i _
      simp only [F, a, weightedGaussianRows, gaussianCoordinateWeight_apply]
      ring
    rw [heq, ← gaussianWidth_tensor_eq_copy_integral a b]
    have ha (j : I) : ‖a j‖ ≤ M G :=
      le_ciSup (Finite.bddAbove_range (fun j => ‖a j‖)) j
    have hM₀ : 0 ≤ M G := (norm_nonneg _).trans (ha (Classical.choice inferInstance))
    simpa only [one_mul] using gaussianWidth_tensor_le a b hM₀ zero_le_one ha hb
  change (∫ GH, (⨆ p, F p GH) ∂γ.prod γ) ≤ _
  rw [integral_prod _ hMax]
  have hOuter : Integrable (fun G => Real.sqrt 2 * (Gwidth G + M G * g)) γ :=
    (hG.1.add (hM.1.mul_const g)).const_mul (Real.sqrt 2)
  refine (integral_mono hMax.integral_prod_left hOuter hCond).trans ?_
  rw [integral_const_mul, integral_add hG.1 (hM.1.mul_const g), integral_mul_const]
  have hMoment :
      Real.sqrt 2 * ((∫ G, Gwidth G ∂γ) + (∫ G, M G ∂γ) * g) ≤
        Real.sqrt 2 * (W * g + (2 * Real.sqrt 2 * (W + ‖w‖ * g)) * g) :=
    mul_le_mul_of_nonneg_left (add_le_add hG.2 (mul_le_mul_of_nonneg_right hM.2 hg))
      (Real.sqrt_nonneg _)
  refine hMoment.trans ?_
  have hRoot : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hInf : ‖w‖ ≤ W := pi_norm_le_euclidean_norm w
  calc
    _ = Real.sqrt 2 * (W * g) + 4 * (W + ‖w‖ * g) * g := by
      have hTwo := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linear_combination (2 * (W + ‖w‖ * g) * g) * hTwo
    _ ≤ 2 * (W * g) + 4 * (W + W * g) * g :=
      add_le_add (mul_le_mul_of_nonneg_right hRoot (mul_nonneg hW hg))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_right hInf hg) W) (by norm_num)) hg)
    _ ≤ 8 * W * (1 + g) ^ 2 := by
      nlinarith only [hW, mul_nonneg hW hg, mul_nonneg hW (sq_nonneg g)]

end

end ModerateDeviations
