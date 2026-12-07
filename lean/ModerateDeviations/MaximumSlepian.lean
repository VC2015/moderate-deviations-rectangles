import ModerateDeviations.MaximumReduction
import GenericChaining.GaussianEmbedding
import RectangleCLT.GaussianComparisonGlobalEndpoint

/-! Stochastic Slepian comparison for the one-sided maximum, including singular factors. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators

noncomputable section

private def singletonVector (x : ℝ) : Vector 1 := fun _ => x

private theorem measurable_singletonVector : Measurable singletonVector :=
  measurable_pi_iff.mpr (fun _ => measurable_id)

private theorem map_singletonVector :
    (gaussianReal 0 1).map singletonVector = standardGaussian 1 := by
  rw [← standardGaussian_map_eval 1 0,
    Measure.map_map measurable_singletonVector (measurable_pi_apply (0 : Fin 1))]
  have hcomp : singletonVector ∘ (fun x : Vector 1 => x 0) = id := by
    funext x j
    change x 0 = x j
    rw [Subsingleton.elim j (0 : Fin 1)]
  rw [hcomp, Measure.map_id]

private def jointGaussianSample {m : ℕ} (z : ℝ × Vector m) : Vector (1 + m) :=
  Fin.append (singletonVector z.1) z.2

private theorem map_jointGaussianSample (m : ℕ) :
    ((gaussianReal 0 1).prod (standardGaussian m)).map (@jointGaussianSample m) =
      standardGaussian (1 + m) := by
  let E := GenericChaining.gaussianSampleAppendEquiv 1 m
  have hprod : ((gaussianReal 0 1).prod (standardGaussian m)).map
      (Prod.map singletonVector (id : Vector m → Vector m)) =
        (standardGaussian 1).prod (standardGaussian m) := by
    rw [← Measure.map_prod_map _ _ measurable_singletonVector measurable_id,
      map_singletonVector, Measure.map_id]
  have hcomp : @jointGaussianSample m = E ∘ Prod.map singletonVector id := by
    funext z
    simpa only [E, Function.comp_apply, Prod.map_apply, id_eq] using
      (GenericChaining.gaussianSampleAppendEquiv_apply (singletonVector z.1) z.2).symm
  rw [hcomp, ← Measure.map_map E.measurable (measurable_singletonVector.prodMap measurable_id), hprod]
  exact (GenericChaining.gaussianSampleAppend_measurePreserving 1 m).map_eq

private theorem measurable_jointGaussianSample (m : ℕ) : Measurable (@jointGaussianSample m) := by
  have hm := (GenericChaining.gaussianSampleAppendEquiv 1 m).measurable.comp
    (measurable_singletonVector.prodMap (measurable_id : Measurable (id : Vector m → Vector m)))
  have hcomp : @jointGaussianSample m =
      (GenericChaining.gaussianSampleAppendEquiv 1 m) ∘ Prod.map singletonVector id := by
    funext z
    simpa only [Function.comp_apply, Prod.map_apply, id_eq] using
      (GenericChaining.gaussianSampleAppendEquiv_apply (singletonVector z.1) z.2).symm
  exact hcomp.symm ▸ hm

private def equicorrelatedFactor (m : ℕ) (c : ℝ) : Matrix (Fin m) (Fin (1 + m)) ℝ :=
  fun j => Fin.append (singletonVector (Real.sqrt (1 - c)))
    (fun k => if k = j then Real.sqrt c else 0)

private theorem equicorrelatedFactor_mulVec {m : ℕ} (c : ℝ) (z : ℝ × Vector m) :
    (equicorrelatedFactor m c).mulVec (jointGaussianSample z) = equicorrelatedGaussianVector c z := by
  funext j
  simp only [Matrix.mulVec, dotProduct, equicorrelatedFactor, jointGaussianSample,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one, singletonVector,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, equicorrelatedGaussianVector]

private theorem equicorrelatedFactor_gram_apply {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (j l : Fin m) :
    (equicorrelatedFactor m c * (equicorrelatedFactor m c).transpose) j l =
      if j = l then 1 else 1 - c := by
  classical
  simp only [equicorrelatedFactor, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Fin.sum_univ_one, singletonVector, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Real.mul_self_sqrt (sub_nonneg.mpr hc₁)]
  by_cases h : j = l
  · simp only [if_pos h, Real.mul_self_sqrt hc] <;> ring
  · simp only [if_neg h, mul_zero, add_zero]

/-- The explicit common-factor law has the Gaussian Gram matrix prescribed
by stochastic Slepian. -/
theorem equicorrelatedGaussianLaw_has_factor (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, equicorrelatedGaussianLaw m c = gaussianLaw B ∧
      ∀ j l, (B * B.transpose) j l = if j = l then 1 else 1 - c := by
  let D := equicorrelatedFactor m c
  have hpsd : (D * D.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose D
  obtain ⟨B, hB⟩ := gaussianComparison_factor_exists hpsd
  refine ⟨B, ?_, fun j l => ?_⟩
  · have hcomp : equicorrelatedGaussianVector (m := m) c = D.mulVec ∘ jointGaussianSample := by
      funext z
      exact (equicorrelatedFactor_mulVec c z).symm
    unfold equicorrelatedGaussianLaw
    rw [hcomp, ← Measure.map_map (measurable_rectangular_mulVec D) (measurable_jointGaussianSample m),
      map_jointGaussianSample]
    exact rectangularGaussianLaw_eq_gaussianLaw D B hB.symm
  · rw [hB]
    exact equicorrelatedFactor_gram_apply hc hc₁ j l

private def upperSmoother (d : ℕ) (x t : ℝ) (ht : 0 < t) : FaceSmoother d where
  faces := Finset.univ.filter (fun f => f.2 = true)
  offsets := fun _ => x
  bandwidth := t
  bandwidth_pos := ht

private theorem upperSmoother_inside {d : ℕ} (x t : ℝ) (ht : 0 < t) :
    {z | (upperSmoother d x t ht).Inside z} = (oneSidedMaximumRectangle d x).carrier := by
  ext z
  rw [ClosedRectangle.mem_carrier]
  change (∀ f ∈ (upperSmoother d x t ht).faces,
    FaceSmoother.normalDot f z - x ≤ 0) ↔ ∀ j, (⊥ : EReal) ≤ (z j : EReal) ∧
      (z j : EReal) ≤ (x : EReal)
  constructor
  · intro h j
    have hj := h (j, true) (by simp [upperSmoother])
    have hj' : z j - x ≤ 0 := by
      simpa only [FaceSmoother.normalDot, if_true] using hj
    exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (sub_nonpos.mp hj')⟩
  · intro h f hf
    rcases f with ⟨j, b⟩
    have hb : b = true := by simpa [upperSmoother] using hf
    subst b
    simpa only [FaceSmoother.normalDot, if_true] using
      sub_nonpos.mpr (EReal.coe_le_coe_iff.mp (h j).2)

private theorem upperSmoother_second_nonneg {d : ℕ} (x t : ℝ) (ht : 0 < t)
    (z : Vector d) {j l : Fin d} (hjl : j ≠ l) :
    0 ≤ (upperSmoother d x t ht).mixedSecondDerivativeF z j l := by
  let s := upperSmoother d x t ht
  have hNonneg (i : Fin d) : 0 ≤ (s.weights z).v i := by
    have hzero : (s.weights z).pi (i, false) = 0 := by
      simp [s, upperSmoother, FaceWeights.pi, FaceSmoother.weights]
    rw [FaceWeights.v, hzero, sub_zero]
    exact (s.weights z).pi_nonneg _
  change 0 ≤ s.mixedSecondDerivativeF z j l
  rw [s.mixedSecondDerivativeF_eq]
  simp only [FaceWeights.diagonalMass, if_neg hjl, sub_zero]
  exact mul_nonneg (div_nonneg (s.F_pos z).le (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (hNonneg j)) (hNonneg l))

private theorem upperSmoother_gaussian_integral_le {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hCov : ∀ j l, j ≠ l → (A * A.transpose) j l ≤ (B * B.transpose) j l)
    (x t : ℝ) (ht : 0 < t) :
    (∫ z, (upperSmoother d x t ht).F z ∂gaussianLaw A) ≤
      ∫ z, (upperSmoother d x t ht).F z ∂gaussianLaw B := by
  let s := upperSmoother d x t ht
  have hDifferentiable (v : ℝ) (hv : v ∈ interior (Set.Icc (0 : ℝ) 1)) :=
    s.hasDerivAt_gaussianComparisonExpectation A B
      ((show v ∈ Set.Ioo (0 : ℝ) 1 by simpa only [interior_Icc] using hv).1)
      ((show v ∈ Set.Ioo (0 : ℝ) 1 by simpa only [interior_Icc] using hv).2)
  have hDeriv (v : ℝ) (hv : v ∈ interior (Set.Icc (0 : ℝ) 1)) :
      0 ≤ deriv (s.gaussianComparisonExpectation A B) v := by
    rw [(hDifferentiable v hv).deriv]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro l _
    by_cases hjl : j = l
    · subst l
      simp only [hA, hB, sub_self, zero_mul, le_refl]
    · apply mul_nonneg (sub_nonneg.mpr (hCov j l hjl))
      exact integral_nonneg (fun z => upperSmoother_second_nonneg x t ht _ hjl)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (s.continuous_gaussianComparisonExpectation A B).continuousOn
    (fun v h => (hDifferentiable v h).differentiableAt.differentiableWithinAt) hDeriv
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  rwa [s.gaussianComparisonExpectation_zero, s.gaussianComparisonExpectation_one] at h

/-- Stochastic comparison of one-sided Gaussian maxima from entrywise
off-diagonal covariance order and equal unit variances. -/
theorem gaussianOneSidedMaximum_cdf_le_of_covariance {d : ℕ} (hd : 0 < d)
    (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (hB : ∀ j, (B * B.transpose) j j = 1)
    (hCov : ∀ j l, j ≠ l → (A * A.transpose) j l ≤ (B * B.transpose) j l) (x : ℝ) :
    (gaussianLaw A).real (oneSidedMaximumRectangle d x).carrier ≤
      (gaussianLaw B).real (oneSidedMaximumRectangle d x).carrier := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let K := ((Fintype.card (Face d) : ℝ) + 2) * Real.exp (3 / 2 : ℝ) *
    Real.sqrt (dimensionLog d)
  have hL : 0 < Real.sqrt (dimensionLog d) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (log_exp_mul_nat_ge_one hd))
  have hK : 0 < K := by dsimp only [K]; positivity
  let t := ε / (2 * K)
  have ht : 0 < t := by dsimp only [t]; positivity
  let s := upperSmoother d x t ht
  have hin : {z | s.Inside z} = (oneSidedMaximumRectangle d x).carrier :=
    upperSmoother_inside x t ht
  have hAerr := s.gaussian_integral_endpoint_error_le_gap_free hd A hA
  have hBerr := s.gaussian_integral_endpoint_error_le_gap_free hd B hB
  have hmono := upperSmoother_gaussian_integral_le A B hA hB hCov x t ht
  rw [hin] at hAerr hBerr
  have hεeq : ((Fintype.card (Face d) : ℝ) + 2) * Real.exp (3 / 2 : ℝ) *
      s.bandwidth * Real.sqrt (dimensionLog d) = ε / 2 := by
    have heq : ((Fintype.card (Face d) : ℝ) + 2) * Real.exp (3 / 2 : ℝ) *
        s.bandwidth * Real.sqrt (dimensionLog d) = K * t := by
      change _ = K * s.bandwidth
      dsimp only [K]
      ring
    rw [heq]
    dsimp only [t]
    field_simp [hK.ne'] <;> ring
  rw [hεeq] at hAerr hBerr
  change (∫ z, s.F z ∂gaussianLaw A) ≤ ∫ z, s.F z ∂gaussianLaw B at hmono
  linarith [(abs_le.mp hAerr).1, (abs_le.mp hBerr).2]

theorem slepianEquicorrelatedInput_proved : SlepianEquicorrelatedInput := by
  intro m hm c hc hc₁ A hA hCov x
  obtain ⟨B, hLaw, hB⟩ := equicorrelatedGaussianLaw_has_factor m hc.le hc₁
  rw [hLaw]
  change exitProbability (gaussianLaw B) id (oneSidedMaximumRectangle m x) ≤
    exitProbability (gaussianLaw A) id (oneSidedMaximumRectangle m x)
  rw [exitProbability_eq_one_sub _ _ measurable_id, exitProbability_eq_one_sub _ _ measurable_id]
  simp only [Set.preimage_id]
  apply sub_le_sub_left _ 1
  apply gaussianOneSidedMaximum_cdf_le_of_covariance hm A B hA
  · intro j
    rw [hB, if_pos rfl]
  · intro j l hjl
    rw [hB, if_neg hjl]
    exact hCov j l hjl

end

end ModerateDeviations
