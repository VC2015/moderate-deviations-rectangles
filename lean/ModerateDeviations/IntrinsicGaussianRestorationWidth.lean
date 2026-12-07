import ModerateDeviations.CoveringGenericChaining
import ModerateDeviations.GaussianCopies
import ModerateDeviations.IntrinsicMultiplierRestoration
import ModerateDeviations.MultiplierNormalization

/-! Gaussian displacement bounds for restoration from signed representatives. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private theorem gaussianLinear_clusterGaussianRow {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin d) (g : Vector n) : GenericChaining.gaussianLinear (clusterGaussianRow F j) g =
      F.mulVec g j := by
  simp only [GenericChaining.gaussianLinear, clusterGaussianRow, WithLp.equiv_symm_pi_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Euclidean coefficient of the contrast indexed by `sampleContrast`. -/
def signedContrastCoefficient {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (v : Fin d × Fin d) : EuclideanSpace ℝ (Fin n) :=
  if v.1 = v.2 then clusterGaussianRow F v.1
  else if v.1 < v.2 then clusterGaussianRow F v.1 + clusterGaussianRow F v.2
  else clusterGaussianRow F v.1 - clusterGaussianRow F v.2

/-- Its evaluation is the coordinate, sum, or difference selected by `sampleContrast`. -/
theorem gaussianLinear_signedContrastCoefficient {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (v : Fin d × Fin d) (g : Vector n) :
    GenericChaining.gaussianLinear (signedContrastCoefficient F v) g =
      sampleContrast v (F.mulVec g) := by
  unfold signedContrastCoefficient sampleContrast
  split_ifs <;> simp only [GenericChaining.gaussianLinear_add,
    GenericChaining.gaussianLinear_sub, gaussianLinear_clusterGaussianRow]

/-- The coefficient norm squared is the contrast variance in the Gaussian Gram matrix. -/
theorem signedContrastCoefficient_norm_sq {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (v : Fin d × Fin d) : ‖signedContrastCoefficient F v‖ ^ 2 =
      sampleContrastVariance (F * F.transpose) v := by
  rcases v with ⟨j, l⟩
  unfold signedContrastCoefficient sampleContrastVariance
  dsimp only
  by_cases hEq : j = l
  · simp only [if_pos hEq]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ)]
    simp [clusterGaussianRow, Matrix.mul_apply, Real.norm_eq_abs, pow_two]
  · by_cases hLt : j < l
    · simpa [representativeValue, hEq, hLt] using signedRepresentative_rowNorm_sq F true j l
    · simpa [representativeValue, hEq, hLt] using signedRepresentative_rowNorm_sq F false j l

/-- Unit coefficient for a nonzero contrast, or zero for a vanishing contrast. -/
def normalizedSignedContrastRows {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin (d * d)) : EuclideanSpace ℝ (Fin n) :=
  let a := signedContrastCoefficient F (blockIndex.symm i)
  ‖a‖⁻¹ • a

/-- The mean maximum of the absolute standardized Gaussian contrasts. A zero
contrast contributes zero, and the maximum includes zero in dimension zero. -/
def standardizedSignedContrastWidth {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  GenericChaining.gaussianWidth (signedVectors (normalizedSignedContrastRows F))

/-- The width integrates the maximum of the absolute projected contrasts
scaled by their standard deviations. Division by zero contributes zero. -/
theorem standardizedSignedContrastWidth_eq_integral {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) :
    standardizedSignedContrastWidth F = ∫ g, ‖fun i : Fin (d * d) =>
      sampleContrast (blockIndex.symm i) (F.mulVec g) /
        Real.sqrt (sampleContrastVariance (F * F.transpose) (blockIndex.symm i))‖
      ∂standardGaussian n := by
  unfold standardizedSignedContrastWidth GenericChaining.gaussianWidth
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  simp only [GenericChaining.gaussianMaximum, signedGaussianLinear, signedMaximum_eq_norm]
  congr 1
  funext i
  simp only [normalizedSignedContrastRows, GenericChaining.gaussianLinear_smul,
    gaussianLinear_signedContrastCoefficient, ← signedContrastCoefficient_norm_sq,
    Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
  ring

private theorem normalizedSignedContrastRows_norm_le {n d : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin (d * d)) : ‖normalizedSignedContrastRows F i‖ ≤ 1 := by
  let a := signedContrastCoefficient F (blockIndex.symm i)
  change ‖‖a‖⁻¹ • a‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases ha : ‖a‖ = 0
  · simp [ha]
  · simp [ha]

private theorem signedRepresentative_residual_eq_smul {n d : ℕ}
    (F : Matrix (Fin d) (Fin n) ℝ) (j l : Fin d) (negative : Bool) :
    ∃ (v : Fin d × Fin d) (c : ℝ),
      clusterGaussianRow F j - representativeValue negative (clusterGaussianRow F l) =
        c • signedContrastCoefficient F v := by
  by_cases h : j = l
  · subst l
    cases negative
    · exact ⟨(j, j), 0, by simp [representativeValue]⟩
    · refine ⟨(j, j), 2, ?_⟩
      simp [representativeValue, signedContrastCoefficient, two_smul]
  · rcases lt_or_gt_of_ne h with hjl | hlj
    · cases negative
      · refine ⟨(l, j), -1, ?_⟩
        simp [representativeValue, signedContrastCoefficient, Ne.symm h, not_lt_of_gt hjl, neg_sub]
      · exact ⟨(j, l), 1, by simp [representativeValue, signedContrastCoefficient, h, hjl]⟩
    · cases negative
      · exact ⟨(j, l), 1, by simp [representativeValue, signedContrastCoefficient, h, not_lt_of_gt hlj]⟩
      · refine ⟨(l, j), 1, ?_⟩
        simp [representativeValue, signedContrastCoefficient, Ne.symm h, hlj, add_comm]

private theorem gaussianLinear_signedResidual {n d m : ℕ} (select : Fin m → Fin d)
    (rep : Fin d → Fin m) (negative : Fin d → Bool) (F : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin d) (g : Vector n) :
    GenericChaining.gaussianLinear
      (clusterGaussianRow F j - representativeValue (negative j)
        (clusterGaussianRow F (select (rep j)))) g =
      (F.mulVec g - signedExpandNetVector rep negative (retainedGaussianCoordinates select F g)) j := by
  cases h : negative j
  · simp [h, representativeValue, signedExpandNetVector, retainedGaussianCoordinates,
      GenericChaining.gaussianLinear_sub, gaussianLinear_clusterGaussianRow]
  · simp [h, representativeValue, signedExpandNetVector, retainedGaussianCoordinates,
      GenericChaining.gaussianLinear_add, gaussianLinear_clusterGaussianRow]

/-- The population restoration displacement is pointwise at most its row
radius times the maximum of the absolute standardized Gaussian contrasts. -/
theorem signedRepresentative_displacement_le_contrastMaximum {n d m : ℕ}
    (select : Fin m → Fin d) (rep : Fin d → Fin m) (negative : Fin d → Bool)
    (F : Matrix (Fin d) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hRows : ∀ j, ‖clusterGaussianRow F j - representativeValue (negative j)
      (clusterGaussianRow F (select (rep j)))‖ ≤ τ) (g : Vector n) :
    ‖F.mulVec g - signedExpandNetVector rep negative (retainedGaussianCoordinates select F g)‖ ≤
      τ * GenericChaining.gaussianMaximum (signedVectors (normalizedSignedContrastRows F)) g := by
  let M := GenericChaining.gaussianMaximum (signedVectors (normalizedSignedContrastRows F)) g
  have hM : 0 ≤ M := by
    have h := le_ciSup (Finite.bddAbove_range (fun j => GenericChaining.gaussianLinear
      (signedVectors (normalizedSignedContrastRows F) j) g)) none
    simpa [M, GenericChaining.gaussianMaximum, signedVectors] using h
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hτ hM)).2
  intro j
  rw [Real.norm_eq_abs, ← gaussianLinear_signedResidual]
  obtain ⟨v, c, hc⟩ := signedRepresentative_residual_eq_smul F j (select (rep j)) (negative j)
  let a := signedContrastCoefficient F v
  change _ = c • a at hc
  have hRadius := hRows j
  rw [hc, norm_smul, Real.norm_eq_abs] at hRadius
  rw [hc, GenericChaining.gaussianLinear_smul, abs_mul]
  by_cases ha : a = 0
  · simp [ha, mul_nonneg hτ hM]
  · have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hProjection : |GenericChaining.gaussianLinear (‖a‖⁻¹ • a) g| ≤ M := by
      rw [abs_le]
      have hsign (b : Bool) := le_ciSup (Finite.bddAbove_range (fun j =>
        GenericChaining.gaussianLinear (signedVectors (normalizedSignedContrastRows F) j) g))
          (some (b, blockIndex v))
      constructor
      · have hb := hsign false
        rw [show signedVectors (normalizedSignedContrastRows F) (some (false, blockIndex v)) =
          -(‖a‖⁻¹ • a) by simp [signedVectors, normalizedSignedContrastRows, a]] at hb
        simpa [M, GenericChaining.gaussianMaximum, ← neg_smul, GenericChaining.gaussianLinear_smul]
          using (neg_le_neg hb)
      · have hb := hsign true
        simpa [M, GenericChaining.gaussianMaximum, signedVectors, normalizedSignedContrastRows, a] using hb
    rw [GenericChaining.gaussianLinear_smul, abs_mul, abs_of_pos (inv_pos.mpr ha')] at hProjection
    calc
      _ = (|c| * ‖a‖) * (‖a‖⁻¹ * |GenericChaining.gaussianLinear a g|) := by
        field_simp [ha'.ne']
        ring
      _ ≤ τ * M := mul_le_mul hRadius hProjection (by positivity) hτ

/-- The mean maximum population displacement over all replicas is bounded by
its row radius times the original contrast width plus a replica term. -/
theorem replicated_signedRepresentative_displacement_mean_le {n d m k : ℕ} [NeZero k]
    (select : Fin m → Fin d) (rep : Fin d → Fin m) (negative : Fin d → Bool)
    (F : Matrix (Fin d) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hRows : ∀ j, ‖clusterGaussianRow F j - representativeValue (negative j)
      (clusterGaussianRow F (select (rep j)))‖ ≤ τ) :
    (∫ e, (⨆ r : Fin k, ‖F.mulVec (e r) -
      signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖)
      ∂copyMeasure k (standardGaussian n)) ≤
      τ * (standardizedSignedContrastWidth F + Real.sqrt (2 * Real.log (k : ℝ))) := by
  let a := signedVectors (normalizedSignedContrastRows F)
  let μ := copyMeasure k (standardGaussian n)
  let f (e : Fin k → Vector n) := ⨆ r : Fin k,
    ‖F.mulVec (e r) - signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖
  let g (e : Fin k → Vector n) := ⨆ r : Fin k, GenericChaining.gaussianMaximum a (e r)
  have ha (i : SignedIndex (d * d)) : ‖a i‖ ^ 2 ≤ 1 := by
    cases i with
    | none => simp [a, signedVectors]
    | some p =>
      obtain ⟨b, j⟩ := p
      cases b <;> simpa [a, signedVectors] using
        (pow_le_pow_left₀ (norm_nonneg (normalizedSignedContrastRows F j))
          (normalizedSignedContrastRows_norm_le F j) 2)
  have hμ (r : Fin k) : MeasurePreserving (fun e : Fin k → Vector n => e r) μ
      (GenericChaining.standardGaussian n) :=
    ⟨measurable_pi_apply r, map_copy_eval k (standardGaussian n) r⟩
  have hg : Integrable g μ :=
    GenericChaining.integrable_iSup_finite (fun r => ((hμ r).integrable_comp
      (GenericChaining.gaussianMaximum_measurable a).aestronglyMeasurable).2
      (GenericChaining.gaussianMaximum_integrable a))
  have hle (e : Fin k → Vector n) : f e ≤ τ * g e := by
    apply ciSup_le
    intro r
    exact (signedRepresentative_displacement_le_contrastMaximum select rep negative F hτ hRows
      (e r)).trans (mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range
        (fun r : Fin k => GenericChaining.gaussianMaximum a (e r))) r) hτ)
  have hf (e : Fin k → Vector n) : 0 ≤ f e := by
    let q (r : Fin k) := ‖F.mulVec (e r) -
      signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖
    exact (norm_nonneg _).trans (le_ciSup (Finite.bddAbove_range q) (0 : Fin k))
  have hm : Measurable f := by
    apply Measurable.iSup
    intro r
    have hmul : Measurable (fun e : Fin k → Vector n => F.mulVec (e r)) :=
      (continuous_const.matrix_mulVec continuous_id).measurable.comp (measurable_pi_apply r)
    refine (hmul.sub ?_).norm
    apply measurable_pi_lambda
    intro j
    cases h : negative j <;> simp only [signedExpandNetVector, retainedGaussianCoordinates, h,
      representativeValue, Bool.false_eq_true, if_false, if_true]
    · exact (measurable_pi_apply _).comp hmul
    · exact ((measurable_pi_apply _).comp hmul).neg
  have hfi : Integrable f μ := (hg.const_mul τ).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun e => by rw [Real.norm_of_nonneg (hf e)]; exact hle e))
  have hwidth := gaussianWidth_blockCoefficient_le (k := k) a ha
  rw [gaussianWidth_blockCoefficient_eq_copy_integral] at hwidth
  calc
    _ ≤ ∫ e, τ * g e ∂μ := integral_mono hfi (hg.const_mul τ) hle
    _ = τ * (∫ e, g e ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hwidth hτ
section Chaining

open GenericChaining
open scoped NNReal ENNReal

/-- A finite centered Gaussian maximum admits an exponential, dimension-free
upper tail with the Gaussian width as its location parameter. -/
theorem gaussianMaximum_upper_tail_of_width {T : Type*} [Fintype T] [Nonempty T] {n : ℕ}
    (a : T → EuclideanSpace ℝ (Fin n)) (t₀ : T) (h0 : a t₀ = 0) (ha : ∀ t, ‖a t‖ ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (GenericChaining.standardGaussian n).real {e | 36 * gaussianMajorizingConstant * gaussianWidth a +
      42 * Real.sqrt s < gaussianMaximum a e} ≤ Real.exp (-s) := by
  let X (t : T) := gaussianLinear (a t)
  let d := canonicalDist a
  have hR (t : T) : (d t t₀ : ℝ) ≤ 1 := by simpa [d, canonicalDist, h0] using ha t
  have h := subGaussian_anchoredOscillation_tail_of_gamma2 X d t₀ 1 (ε := 1) (by norm_num) hs
    (canonicalDist_self a) (canonicalDist_symm a) (canonicalDist_triangle a) hR
    (by simpa only [mul_one] using gaussianLinear_hasMixedTail a)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro e he
  have hMax : gaussianMaximum a e ≤ incrementMaximum X t₀ e := by
    apply ciSup_le
    intro t
    simpa only [X, h0, gaussianLinear_zero, sub_zero] using
      (le_abs_self (X t e - X t₀ e)).trans (increment_le_maximum X t₀ t e)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le he hMax)
  simp only [NNReal.coe_one, mul_one, one_mul]
  have hγ := gamma2_le_gaussianWidth a
  linarith only [hγ]

end Chaining

private theorem gaussianReal_square_mgf_quarter :
    mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) (1 / 4) = Real.sqrt 2 := by
  unfold mgf
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hDensity (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp ((1 / 4 : ℝ) * x ^ 2) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_ofNat, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, show -(x ^ 2) / 2 + 1 / 4 * x ^ 2 =
      -(x ^ 2) / (2 * 2) by ring]
    have hSqrt : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
      rw [show 2 * Real.pi * (2 : ℝ) = 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hSqrt, ← mul_assoc]
    congr 1
    field_simp
  simp_rw [smul_eq_mul, hDensity]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : NNReal) ≠ 0),
    mul_one]

/-- The Euclidean length of a standard Gaussian draw exceeds this explicit
radius with probability at most `exp (-s)`, also in dimension zero. -/
theorem standardGaussian_euclidean_tail {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    (standardGaussian n).real {e : Vector n |
      Real.sqrt (2 * (n : ℝ)) + 2 * Real.sqrt s < ‖(WithLp.equiv 2 (Vector n)).symm e‖} ≤
      Real.exp (-s) := by
  let X (i : Fin n) (e : Vector n) := e i ^ 2
  have hX : iIndepFun X (standardGaussian n) :=
    (GenericChaining.standardGaussian_coordinates_indep n).comp (fun _ x => x ^ 2)
      (fun _ => measurable_id.pow_const 2)
  have hm (i : Fin n) : Measurable (X i) := (measurable_pi_apply i).pow_const 2
  have hMGF (i : Fin n) : mgf (X i) (standardGaussian n) (1 / 4) = Real.sqrt 2 := by
    rw [← gaussianReal_square_mgf_quarter]
    unfold mgf
    rw [← GenericChaining.standardGaussian_coordinate_map i,
      integral_map (measurable_pi_apply i).aemeasurable
        ((measurable_const.mul (measurable_id.pow_const 2)).exp.aestronglyMeasurable)]
    rfl
  have hi (i : Fin n) : Integrable (fun e => Real.exp ((1 / 4 : ℝ) * X i e))
      (standardGaussian n) := mgf_pos_iff.mp (by rw [hMGF]; positivity)
  have hmgf := hX.mgf_sum hm Finset.univ (t := (1 / 4 : ℝ))
  have hmgfBound : mgf (∑ i, X i) (standardGaussian n) (1 / 4) ≤ Real.exp ((n : ℝ) / 2) := by
    rw [hmgf]
    simp_rw [hMGF]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hSqrt : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg 2) (Real.exp_pos _).le).mp
      rw [Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      norm_num
      exact (show (2 : ℝ) = 1 + 1 by norm_num).trans_le (Real.add_one_le_exp 1)
    calc
      _ ≤ Real.exp (1 / 2) ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hSqrt n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hnorm (e : Vector n) : (∑ i, X i) e = ‖(WithLp.equiv 2 (Vector n)).symm e‖ ^ 2 := by
    simp only [Finset.sum_apply, X]
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ)]
    simp [Real.norm_eq_abs]
  calc
    _ ≤ (standardGaussian n).real {e | 2 * (n : ℝ) + 4 * s ≤ (∑ i, X i) e} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro e he
      rw [Set.mem_setOf_eq, hnorm]
      have hSum : 0 ≤ Real.sqrt (2 * (n : ℝ)) + 2 * Real.sqrt s := by positivity
      have hSq := pow_le_pow_left₀ hSum (le_of_lt he) 2
      have hSqrtN := Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))
      have hSqrtS := Real.sq_sqrt hs
      nlinarith only [hSq, hSqrtN, hSqrtS,
        mul_nonneg (Real.sqrt_nonneg (2 * (n : ℝ))) (Real.sqrt_nonneg s)]
    _ ≤ Real.exp (-(1 / 4 : ℝ) * (2 * (n : ℝ) + 4 * s)) *
        mgf (∑ i, X i) (standardGaussian n) (1 / 4) :=
      measure_ge_le_exp_mul_mgf _ (by norm_num) (hX.integrable_exp_mul_sum hm (fun i _ => hi i))
    _ ≤ Real.exp (-s) := by
      refine (mul_le_mul_of_nonneg_left hmgfBound (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

/-- Every multiplier displacement is bounded by its row radius times the
Euclidean length of the noise, with no factor depending on the coordinates. -/
theorem signedRepresentative_displacement_le_euclidean {n d m : ℕ}
    (select : Fin m → Fin d) (rep : Fin d → Fin m) (negative : Fin d → Bool)
    (F : Matrix (Fin d) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hRows : ∀ j, ‖clusterGaussianRow F j - representativeValue (negative j)
      (clusterGaussianRow F (select (rep j)))‖ ≤ τ) (e : Vector n) :
    ‖F.mulVec e - signedExpandNetVector rep negative (retainedGaussianCoordinates select F e)‖ ≤
      τ * ‖(WithLp.equiv 2 (Vector n)).symm e‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hτ (norm_nonneg _))).2
  intro j
  rw [Real.norm_eq_abs, ← gaussianLinear_signedResidual, GenericChaining.gaussianLinear_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hRows j)
    (norm_nonneg _)).trans_eq (mul_comm _ _))

private theorem copyMeasure_exists_mem_le {n k : ℕ} (S : Set (Vector n))
    (hS : MeasurableSet S) {b : ℝ} (hBound : (standardGaussian n).real S ≤ b) :
    (copyMeasure k (standardGaussian n)).real {e | ∃ r, e r ∈ S} ≤ (k : ℝ) * b := by
  let μ := copyMeasure k (standardGaussian n)
  let E (r : Fin k) := (fun e : Fin k → Vector n => e r) ⁻¹' S
  have hEach (r : Fin k) : μ.real (E r) ≤ b := by
    have hmap : (μ.map (fun e => e r)).real S = (standardGaussian n).real S :=
      congrArg (fun ν : Measure (Vector n) => ν.real S) (map_copy_eval k (standardGaussian n) r)
    rw [Measure.real, Measure.map_apply (measurable_pi_apply r) hS] at hmap
    change (μ ((fun e : Fin k → Vector n => e r) ⁻¹' S)).toReal ≤ _
    rw [hmap]
    exact hBound
  change μ.real {e | ∃ r, e r ∈ S} ≤ _
  rw [show {e : Fin k → Vector n | ∃ r, e r ∈ S} = ⋃ r, E r by ext e; simp [E]]
  calc
    _ ≤ ∑ r, μ.real (E r) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _r : Fin k, b := Finset.sum_le_sum (fun r _ => hEach r)
    _ = _ := by simp

/-- With a common draw for each original and restored multiplier vector, the
exceptional probability scales with the number of replicas alone. -/
theorem replicated_signedRepresentative_coupling_euclidean_tail {n d m : ℕ} (k : ℕ)
    (select : Fin m → Fin d) (rep : Fin d → Fin m) (negative : Fin d → Bool)
    (F : Matrix (Fin d) (Fin n) ℝ) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hRows : ∀ j, ‖clusterGaussianRow F j - representativeValue (negative j)
      (clusterGaussianRow F (select (rep j)))‖ ≤ τ) :
    (copyMeasure k (standardGaussian n)).real {e | ∃ r,
      τ * (Real.sqrt (2 * (n : ℝ)) + 2 * Real.sqrt s) < ‖F.mulVec (e r) -
        signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖} ≤
      (k : ℝ) * Real.exp (-s) := by
  let R := Real.sqrt (2 * (n : ℝ)) + 2 * Real.sqrt s
  let S : Set (Vector n) := {e | R < ‖(WithLp.equiv 2 (Vector n)).symm e‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((PiLp.continuous_equiv_symm 2 (fun _ : Fin n => ℝ)).measurable.norm)
  refine (measureReal_mono (s₂ := {e : Fin k → Vector n | ∃ r, e r ∈ S}) ?_
    (measure_ne_top _ _)).trans (copyMeasure_exists_mem_le S hS (standardGaussian_euclidean_tail hs))
  rintro e ⟨r, hr⟩
  refine ⟨r, ?_⟩
  change R < ‖(WithLp.equiv 2 (Vector n)).symm (e r)‖
  exact lt_of_not_ge fun h => (not_lt_of_ge ((signedRepresentative_displacement_le_euclidean
    select rep negative F hτ hRows (e r)).trans (mul_le_mul_of_nonneg_left h hτ))) hr

/-- Width-sensitive population restoration uses the full standardized
contrast width and a union only over the independent replicas. -/
theorem replicated_signedRepresentative_coupling_width_tail {n d m : ℕ} (k : ℕ)
    (select : Fin m → Fin d) (rep : Fin d → Fin m) (negative : Fin d → Bool)
    (F : Matrix (Fin d) (Fin n) ℝ) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 1 ≤ s)
    (hRows : ∀ j, ‖clusterGaussianRow F j - representativeValue (negative j)
      (clusterGaussianRow F (select (rep j)))‖ ≤ τ) :
    (copyMeasure k (standardGaussian n)).real {e | ∃ r,
      τ * (36 * GenericChaining.gaussianMajorizingConstant * standardizedSignedContrastWidth F +
        42 * Real.sqrt s) < ‖F.mulVec (e r) -
          signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖} ≤
      (k : ℝ) * Real.exp (-s) := by
  let a := signedVectors (normalizedSignedContrastRows F)
  let R := 36 * GenericChaining.gaussianMajorizingConstant * standardizedSignedContrastWidth F +
    42 * Real.sqrt s
  let S : Set (Vector n) := {e | R < GenericChaining.gaussianMaximum a e}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (GenericChaining.gaussianMaximum_measurable a)
  have ha : ∀ t, ‖a t‖ ≤ 1 := by
    intro t
    cases t with
    | none => simp [a, signedVectors]
    | some p =>
      obtain ⟨b, j⟩ := p
      cases b <;> simpa [a, signedVectors] using normalizedSignedContrastRows_norm_le F j
  have hTail : (standardGaussian n).real S ≤ Real.exp (-s) :=
    gaussianMaximum_upper_tail_of_width a none rfl ha hs
  refine (measureReal_mono (s₂ := {e : Fin k → Vector n | ∃ r, e r ∈ S}) ?_
    (measure_ne_top _ _)).trans (copyMeasure_exists_mem_le S hS hTail)
  rintro e ⟨r, hr⟩
  refine ⟨r, ?_⟩
  change R < GenericChaining.gaussianMaximum a (e r)
  exact lt_of_not_ge fun h => (not_lt_of_ge ((signedRepresentative_displacement_le_contrastMaximum
    select rep negative F hτ hRows (e r)).trans (mul_le_mul_of_nonneg_left h hτ))) hr

/-- The restoration radius combines the sample Euclidean noise bound with
the population contrast-width bound. -/
def signedRestorationWidthRadius {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (τS τG s : ℝ) : ℝ :=
  τS * (Real.sqrt (2 * (n : ℝ)) + 2 * Real.sqrt s) +
    τG * (36 * GenericChaining.gaussianMajorizingConstant * standardizedSignedContrastWidth P +
      42 * Real.sqrt s)

/-- The comparison on the retained rectangles extends to the full rectangles
with the width-sensitive radii and the combined exception `2 k exp(-s)`. -/
theorem Observations.signedRestoration_width_additive_of_retained_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hk : 0 < k)
    (F : Matrix (Fin d) (Fin n) ℝ) (select : Fin m → Fin d) (rep : Fin d → Fin m)
    (negative : Fin d → Bool) (A : ClosedRectangle d) {τS τG s δ : ℝ}
    (hτS : 0 ≤ τS) (hτG : 0 ≤ τG) (hs : 1 ≤ s)
    (hRowsS : ∀ j, ‖clusterGaussianRow F j -
      representativeValue (negative j) (clusterGaussianRow F (select (rep j)))‖ ≤ τS)
    (hRowsG : ∀ j, ‖clusterGaussianRow h.gaussianFactor j -
      representativeValue (negative j) (clusterGaussianRow h.gaussianFactor (select (rep j)))‖ ≤ τG)
    (hComparison : RetainedReplicaComparison k select F h.gaussianFactor δ) :
    |(copyMeasure k (standardGaussian n)).real {e | ∀ r, F.mulVec (e r) ∈ A.carrier} -
      (observations_copyArray (k := k) h hk).gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤
      δ + 2 * (k : ℝ) * Real.exp (-s) +
        2 * signedRestorationWidthRadius (n := n) h.gaussianFactor τS τG s *
          (observations_copyArray (k := k) h hk).gaussianWidth := by
  have hSG : 0 ≤ standardizedSignedContrastWidth h.gaussianFactor := GenericChaining.gaussianWidth_nonneg _
  have hC := GenericChaining.gaussianMajorizingConstant_pos
  have hS := replicated_signedRepresentative_coupling_euclidean_tail k select rep negative F (s := s)
    hτS (by linarith) hRowsS
  have hG := replicated_signedRepresentative_coupling_width_tail k select rep negative
    h.gaussianFactor hτG hs hRowsG
  have hRestore := h.signedRestoration_additive_of_coupling hk F select rep negative A
    (by positivity) (by positivity) hS hG hComparison
  simpa only [signedRestorationWidthRadius, show δ + (k : ℝ) * Real.exp (-s) +
      (k : ℝ) * Real.exp (-s) = δ + 2 * (k : ℝ) * Real.exp (-s) by ring] using hRestore

/-- A retained rectangle comparison yields the width-sensitive relative
bound for the actual raw or centered multiplier law on a fixed sample. -/
theorem Observations.multiplier_relative_of_signedRepresentatives_width
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (sample : Fin n → Vector d) (centered : Bool) {τS τG s δ α : ℝ}
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τG)
    (hτS : 0 ≤ τS) (hτG : 0 ≤ τG) (hs : 1 ≤ s) (hα : 0 < α)
    (hRows : ∀ j, ‖clusterGaussianRow (multiplierCoefficients centered false sample) j -
      representativeValue (reps.negative j)
        (clusterGaussianRow (multiplierCoefficients centered false sample) (reps.representative j).val)‖ ≤ τS)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hComparison : RetainedReplicaComparison (replicationCount (gaussianExitProbability h.gaussianTarget A))
      (signedRetainedSelect reps) (multiplierCoefficients centered false sample) h.gaussianFactor δ)
    (hSmall :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      let η := signedRestorationWidthRadius (n := n) h.gaussianFactor τS τG s
      δ + 2 * (k : ℝ) * Real.exp (-s) + 2 * η * tailAdjustedWidth h.gaussianWidth α ≤ 1 / 8) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let η := signedRestorationWidthRadius (n := n) h.gaussianFactor τS τG s
    |gaussianExitProbability (multiplierLaw centered false sample) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (δ + 2 * (k : ℝ) * Real.exp (-s) + 2 * η * tailAdjustedWidth h.gaussianWidth α) := by
  have hSG : 0 ≤ standardizedSignedContrastWidth h.gaussianFactor := GenericChaining.gaussianWidth_nonneg _
  have hC := GenericChaining.gaussianMajorizingConstant_pos
  have hη : 0 ≤ signedRestorationWidthRadius (n := n) h.gaussianFactor τS τG s := by
    unfold signedRestorationWidthRadius
    positivity
  refine h.multiplier_relative_of_replicated_rectangle_bound sample centered hη hα A hEligible ?_ hSmall
  intro k hk
  exact h.signedRestoration_width_additive_of_retained_comparison hk
    (multiplierCoefficients centered false sample) (signedRetainedSelect reps) (signedRetainedIndex reps)
    reps.negative A hτS hτG hs
    (fun j => by simpa only [signedRetainedSelect_index] using hRows j)
    (fun j => by simpa only [signedRetainedSelect_index] using reps.close j) hComparison

/-- Every coordinate's log standard deviation is controlled by its signed
row displacement and the error in its representative's variance. -/
theorem signedRepresentative_abs_log_rowNorm_le {n d m : ℕ}
    (F : Matrix (Fin d) (Fin n) ℝ) (select : Fin m → Fin d) (rep : Fin d → Fin m)
    (negative : Fin d → Bool) {τ δ : ℝ} (hSmall : τ + δ ≤ 1 / 2)
    (hRows : ∀ j, ‖clusterGaussianRow F j -
      representativeValue (negative j) (clusterGaussianRow F (select (rep j)))‖ ≤ τ)
    (hVar : ∀ l, |‖clusterGaussianRow F (select l)‖ ^ 2 - 1| ≤ δ) (j : Fin d) :
    0 < ‖clusterGaussianRow F j‖ ∧ |Real.log ‖clusterGaussianRow F j‖| ≤ 2 * (τ + δ) := by
  let x := ‖clusterGaussianRow F j‖
  let y := ‖clusterGaussianRow F (select (rep j))‖
  have hy := norm_nonneg (clusterGaussianRow F (select (rep j)))
  have hRepNorm : ‖representativeValue (negative j) (clusterGaussianRow F (select (rep j)))‖ = y := by
    cases h : negative j <;> simp [representativeValue, h, y]
  have hxy := abs_norm_sub_norm_le (clusterGaussianRow F j)
    (representativeValue (negative j) (clusterGaussianRow F (select (rep j))))
  rw [hRepNorm] at hxy
  have hy₁ : |y - 1| ≤ δ := by
    calc
      _ ≤ |y - 1| * (y + 1) := by
        exact le_mul_of_one_le_right (abs_nonneg _) (by dsimp [y]; linarith)
      _ = |y ^ 2 - 1| := by
        rw [← abs_of_nonneg (show 0 ≤ y + 1 by positivity), ← abs_mul]
        congr 1
        ring
      _ ≤ _ := hVar (rep j)
  have hx₁ : |x - 1| ≤ τ + δ := (abs_sub_le x y 1).trans (add_le_add ((hxy.trans (hRows j))) hy₁)
  have hErr := (abs_nonneg (x - 1)).trans hx₁
  have hx₂ : 1 / 2 ≤ x := by linarith only [(abs_le.mp hx₁).1, hSmall]
  have hx : 0 < x := by linarith
  refine ⟨hx, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hInv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv, ← one_div, div_sub_one hx.ne'] at hInv
    have hDiv : (1 - x) / x ≤ 2 * (τ + δ) := by
      apply (div_le_iff₀ hx).mpr
      nlinarith only [(abs_le.mp hx₁).1, mul_nonneg hErr (show 0 ≤ 2 * x - 1 by linarith)]
    linarith only [hInv, hDiv]
  · linarith only [Real.log_le_sub_one_of_pos hx, (abs_le.mp hx₁).2, hErr]

/-- The actual standardized multiplier draw divides the raw or centered draw
by the Euclidean norm of its unstandardized coefficient row. -/
theorem multiplierDraw_standardized_eq_div_clusterRowNorm {n d : ℕ} (hn : 0 < n)
    (centered : Bool) (sample : Fin n → Vector d) (e : Vector n) (j : Fin d) :
    multiplierDraw centered true sample e j = multiplierDraw centered false sample e j /
      ‖clusterGaussianRow (multiplierCoefficients centered false sample) j‖ := by
  have hNorm : ‖clusterGaussianRow (multiplierCoefficients centered false sample) j‖ =
      Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [clusterGaussianRow, Real.norm_eq_abs]
  rw [hNorm, multiplierCoefficients_raw_row_norm, multiplierDraw_apply, multiplierDraw_apply]
  let a := Real.sqrt (n : ℝ)
  let b := multiplierDenominator centered true sample j
  let z := ∑ i, e i * multiplierResidual centered sample i j
  change z / b = z / a / (b / a)
  have ha : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [ha.ne', hb]

end

end ModerateDeviations
