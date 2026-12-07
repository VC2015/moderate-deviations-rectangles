import ModerateDeviations.HazardSingular
import ModerateDeviations.Model

/-! The equal-threshold comparisons and the scalar upper hazard bound. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The actual Gaussian upper tail of the one-sided maximum. -/
def gaussianOneSidedMaximumTail {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) : ℝ :=
  (gaussianLaw A).real {g | x < oneSidedMaximum hd g}

/-- The actual Gaussian upper tail of the absolute maximum. -/
def gaussianAbsoluteMaximumTail {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) : ℝ :=
  (gaussianLaw A).real {g | x < absoluteMaximum g}

private theorem gaussianOneSidedMaximumTail_eq_exists {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    gaussianOneSidedMaximumTail hd A x = (gaussianLaw A).real {g | ∃ j, x < g j} := by
  unfold gaussianOneSidedMaximumTail
  congr 1
  ext g
  rw [mem_setOf_eq, mem_setOf_eq, ← not_le, oneSidedMaximum, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies, not_forall, not_le]

private theorem gaussianAbsoluteMaximumTail_eq_exists {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    gaussianAbsoluteMaximumTail A x = (gaussianLaw A).real {g | ∃ j, x < |g j|} := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold gaussianAbsoluteMaximumTail
  congr 1
  ext g
  rw [mem_setOf_eq, mem_setOf_eq, ← not_le, absoluteMaximum, pi_norm_le_iff_of_nonempty]
  simp only [not_forall, not_le, Real.norm_eq_abs]

private theorem normalSurvival_le_gaussianLaw_event {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) (hUnit : (A * A.transpose) j j = 1)
    (x : ℝ) (E : Set (Vector d)) (hE : {g | x < g j} ⊆ E) :
    normalSurvival x ≤ (gaussianLaw A).real E := by
  have hMarginal : normalSurvival x = (gaussianLaw A).real {g | x < g j} := by
    unfold normalSurvival
    rw [← gaussianLaw_map_eval_eq_standard A j hUnit]
    exact map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioi
  rw [hMarginal]
  exact measureReal_mono hE (measure_ne_top _ _)

private theorem gaussianFaceExit_const_le_tail_ratio {m r : ℕ}
    (u : Fin m → Vector r) (hu : ∀ j, vectorNormSq (u j) = 1) {x y : ℝ} (hxy : x ≤ y) :
    gaussianFaceExit u (fun _ => x) ≤
      (normalSurvival x / normalSurvival y) * gaussianFaceExit u (fun _ => y) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp [div_self (normalSurvival_pos _).ne']
  let z := normalCumulativeHazard y - normalCumulativeHazard x
  have hMono : StrictMono normalCumulativeHazard :=
    strictMono_of_hasDerivAt_pos hasDerivAt_normalCumulativeHazard
      (fun t => div_pos (gaussianPDFReal_pos 0 1 t (by norm_num)) (normalSurvival_pos t))
  have hz : 0 < z := sub_pos.mpr (hMono hlt)
  have hExp : Real.exp z = normalSurvival x / normalSurvival y := by
    have he : z = Real.log (normalSurvival x) - Real.log (normalSurvival y) := by
      dsimp [z, normalCumulativeHazard]
      ring
    rw [he, Real.exp_sub, Real.exp_log (normalSurvival_pos x), Real.exp_log (normalSurvival_pos y)]
  rw [← hExp]
  exact gaussianFaceExit_le_exp_mul_of_hazardBudget_singular u hu
    (fun _ => y) (fun _ => x) hz (fun _ => hxy) (fun _ => le_rfl)

private theorem gaussianOneSidedMaximumTail_eq_faceExit {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    gaussianOneSidedMaximumTail hd A x = gaussianFaceExit A (fun _ => x) := by
  rw [gaussianOneSidedMaximumTail_eq_exists]
  have hMeas : MeasurableSet {g : Vector d | ∃ j, x < g j} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  exact map_measureReal_apply (μ := standardGaussian d) (measurable_mulVec A) hMeas

private def signedMaximumNormals {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Fin (d + d) → Vector d :=
  Fin.append A (fun j => -A j)

private theorem signedMaximumNormals_unit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) (i : Fin (d + d)) :
    vectorNormSq (signedMaximumNormals A i) = 1 := by
  have hRow (j : Fin d) : vectorNormSq (A j) = 1 := by
    simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hUnit j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [signedMaximumNormals, Fin.append_left] using hRow j
  · simpa only [signedMaximumNormals, Fin.append_right, vectorNormSq, Pi.neg_apply, neg_sq] using hRow j

private theorem gaussianAbsoluteMaximumTail_eq_faceExit {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    gaussianAbsoluteMaximumTail A x = gaussianFaceExit (signedMaximumNormals A) (fun _ => x) := by
  rw [gaussianAbsoluteMaximumTail_eq_exists hd]
  have hMeas : MeasurableSet {g : Vector d | ∃ j, x < |g j|} := by
    simp only [setOf_exists]
    refine MeasurableSet.iUnion (fun j => ?_)
    have hProjection : Measurable (fun g : Vector d => ‖g j‖) :=
      (measurable_pi_apply j).norm
    exact measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using hProjection)
  unfold gaussianLaw gaussianFaceExit
  rw [map_measureReal_apply (measurable_mulVec A) hMeas]
  congr 1
  ext g
  simp only [mem_preimage, mem_setOf_eq]
  have hLeft (j : Fin d) :
      faceDot (signedMaximumNormals A (Fin.castAdd d j)) g = A.mulVec g j := by
    simp only [signedMaximumNormals, Fin.append_left, faceDot, Matrix.mulVec, dotProduct]
  have hRight (j : Fin d) :
      faceDot (signedMaximumNormals A (Fin.natAdd d j)) g = -A.mulVec g j := by
    simp only [signedMaximumNormals, Fin.append_right, faceDot, Matrix.mulVec, dotProduct,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨j, hj⟩
    rw [abs_eq_max_neg, lt_max_iff] at hj
    rcases hj with h | h
    · exact ⟨Fin.castAdd d j, by rwa [hLeft]⟩
    · exact ⟨Fin.natAdd d j, by rwa [hRight]⟩
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.addCases (fun i h => ?_) (fun i h => ?_) j
    · rw [hLeft] at h
      exact ⟨i, h.trans_le (le_abs_self _)⟩
    · rw [hRight] at h
      exact ⟨i, h.trans_le (neg_le_abs _)⟩

/-- The equal-threshold Gaussian hazard ratio for the one-sided maximum. -/
theorem gaussianOneSidedMaximum_hazard_ratio {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1)
    {x y : ℝ} (hxy : x ≤ y) :
    gaussianOneSidedMaximumTail hd A x / gaussianOneSidedMaximumTail hd A y ≤
      normalSurvival x / normalSurvival y := by
  let j : Fin d := ⟨0, hd⟩
  have hp : 0 < gaussianOneSidedMaximumTail hd A y := by
    rw [gaussianOneSidedMaximumTail_eq_exists]
    exact (normalSurvival_pos y).trans_le
      (normalSurvival_le_gaussianLaw_event A j (hUnit j) y _ (fun g hg => ⟨j, hg⟩))
  apply (div_le_iff₀ hp).mpr
  rw [gaussianOneSidedMaximumTail_eq_faceExit, gaussianOneSidedMaximumTail_eq_faceExit]
  exact gaussianFaceExit_const_le_tail_ratio A
    (fun j => by simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      hUnit j) hxy

/-- The equal-threshold Gaussian hazard ratio for the absolute maximum. -/
theorem gaussianAbsoluteMaximum_hazard_ratio {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1)
    {x y : ℝ} (hxy : x ≤ y) :
    gaussianAbsoluteMaximumTail A x / gaussianAbsoluteMaximumTail A y ≤
      normalSurvival x / normalSurvival y := by
  let j : Fin d := ⟨0, hd⟩
  have hp : 0 < gaussianAbsoluteMaximumTail A y := by
    rw [gaussianAbsoluteMaximumTail_eq_exists hd]
    exact (normalSurvival_pos y).trans_le
      (normalSurvival_le_gaussianLaw_event A j (hUnit j) y _ (fun g hg =>
        ⟨j, (show y < g j from hg).trans_le (le_abs_self _)⟩))
  apply (div_le_iff₀ hp).mpr
  rw [gaussianAbsoluteMaximumTail_eq_faceExit hd, gaussianAbsoluteMaximumTail_eq_faceExit hd]
  exact gaussianFaceExit_const_le_tail_ratio (signedMaximumNormals A) (signedMaximumNormals_unit A hUnit) hxy

/-- The standard normal hazard grows at most linearly for nonnegative thresholds. -/
theorem normal_hazard_le_linear (b : ℝ) (hb : 0 ≤ b) :
    gaussianPDFReal 0 1 b / normalSurvival b ≤ Real.exp (3 / 2) * (1 + b) := by
  let h : ℝ := 1 / (1 + b)
  have hDen : 0 < 1 + b := by linarith
  have hh : 0 < h := by dsimp [h]; positivity
  have hOne : h ≤ 1 := (div_le_iff₀ hDen).mpr (by linarith)
  have hMul : (1 + b) * h = 1 := by
    dsimp only [h]
    exact mul_div_cancel₀ _ hDen.ne'
  have hBH : b * h ≤ 1 := by nlinarith [hh.le]
  let I := Ioc b (b + h)
  have hDensity (t : ℝ) (ht : t ∈ I) :
      Real.exp (-(3 / 2 : ℝ)) * gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 t := by
    have ht0 : 0 ≤ t := hb.trans ht.1.le
    have htSq := (sq_le_sq₀ ht0 (by linarith : 0 ≤ b + h)).mpr ht.2
    have hhSq := (sq_le_sq₀ hh.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hOne
    have hExp : -(3 / 2 : ℝ) + -(b ^ 2) / 2 ≤ -(t ^ 2) / 2 := by
      nlinarith [htSq, hhSq]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    calc
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 2 : ℝ) + -(b ^ 2) / 2) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
  have hVolume : volume.real I = h := by
    dsimp only [I]
    rw [Real.volume_real_Ioc_of_le (by linarith : b ≤ b + h)]
    ring
  have hTail : normalSurvival b = ∫ t in Ioi b, gaussianPDFReal 0 1 t := by
    unfold normalSurvival
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num), ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg 0 1)
  have hLower : Real.exp (-(3 / 2 : ℝ)) * gaussianPDFReal 0 1 b * h ≤ normalSurvival b := by
    calc
      _ ≤ ∫ t in I, gaussianPDFReal 0 1 t := by
        rw [← hVolume]
        exact setIntegral_ge_of_const_le measurableSet_Ioc (by dsimp [I]; simp)
          hDensity (integrable_gaussianPDFReal 0 1).integrableOn
      _ ≤ ∫ t in Ioi b, gaussianPDFReal 0 1 t :=
        setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
          (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) (ae_of_all _ (fun t ht => ht.1))
      _ = _ := hTail.symm
  have hExp : Real.exp (3 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  apply (div_le_iff₀ (normalSurvival_pos b)).mpr
  calc
    gaussianPDFReal 0 1 b =
        Real.exp (3 / 2) * (1 + b) * (Real.exp (-(3 / 2 : ℝ)) * gaussianPDFReal 0 1 b * h) := by
      symm
      calc
        _ = (Real.exp (3 / 2) * Real.exp (-(3 / 2 : ℝ))) *
          ((1 + b) * h) * gaussianPDFReal 0 1 b := by ring
        _ = _ := by rw [hExp, hMul, mul_one, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by positivity)

/-- Integrate the linear hazard bound over two nonnegative thresholds. -/
theorem normalCumulativeHazard_diff_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    normalCumulativeHazard y - normalCumulativeHazard x ≤
      (Real.exp (3 / 2) * (1 + y)) * (y - x) := by
  have hDiff : Differentiable ℝ normalCumulativeHazard :=
    fun t => (hasDerivAt_normalCumulativeHazard t).differentiableAt
  refine (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hDiff.continuous.continuousOn
    hDiff.differentiableOn ?_ x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  intro t ht
  have hMember := interior_subset ht
  rw [(hasDerivAt_normalCumulativeHazard t).deriv]
  exact (normal_hazard_le_linear t (hx.trans hMember.1)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hMember.2 _) (Real.exp_pos _).le)

end
end ModerateDeviations
