import ModerateDeviations.StudentCalibration
import ModerateDeviations.InferenceBounds
import RectangleCLTCompanion.SplitV4.GaussianMaximumLimits

/-! Actual Student group p-values and their conditional quantile events. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4
open Set Filter
open scoped BigOperators NNReal Topology

noncomputable section

private theorem continuous_gaussianNorm {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) :
    Continuous (fun z : Vector n => ‖A.mulVec z‖) := by
  apply Continuous.norm
  apply continuous_pi
  intro j
  exact continuous_faceDot_left (A j)

private theorem standardGaussian_open_pos {n : ℕ} {U : Set (Vector n)}
    (ho : IsOpen U) (hne : U.Nonempty) : 0 < standardGaussian n U := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  change 0 < (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) U
  exact ho.measure_pos _ hne

private theorem coordinate_attains_absMaximum {d : ℕ} [Nonempty (Fin d)] (x : Vector d) :
    ∃ j, |x j| = ‖x‖ := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => |x j|)
  refine ⟨j, le_antisymm ?_ ?_⟩
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro k
    rw [Real.norm_eq_abs, hj]
    exact le_ciSup (Finite.bddAbove_range fun k => |x k|) k

private theorem gaussianNorm_level_zero {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∃ j, A j ≠ 0) (t : ℝ) :
    standardGaussian n {z | ‖A.mulVec z‖ = t} = 0 := by
  obtain ⟨j₀, hj₀⟩ := hA
  letI : Nonempty (Fin d) := ⟨j₀⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hempty : {z | ‖A.mulVec z‖ = t} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hz
      exact (not_le_of_gt ht) (hz ▸ norm_nonneg _)
    rw [hempty, measure_empty]
  · refine measure_mono_null ?_ (standardGaussian_affine_hyperplane_zero (A j₀) hj₀ 0)
    intro z hz
    have h := norm_le_pi_norm (A.mulVec z) j₀
    change ‖A.mulVec z‖ = 0 at hz
    rw [hz, norm_le_zero_iff] at h
    exact h
  · let P (j : Fin d) : Set (Vector n) :=
      {z | faceDot (A j) z = t} ∪ {z | faceDot (A j) z = -t}
    let J := {j : Fin d // A j ≠ 0}
    have hNull : standardGaussian n (⋃ j : J, P j.val) = 0 := by
      apply measure_iUnion_null
      intro j
      exact measure_union_null (standardGaussian_affine_hyperplane_zero _ j.property _)
        (standardGaussian_affine_hyperplane_zero _ j.property _)
    refine measure_mono_null ?_ hNull
    intro z hz
    obtain ⟨j, hj⟩ := coordinate_attains_absMaximum (A.mulVec z)
    change ‖A.mulVec z‖ = t at hz
    rw [hz] at hj
    have hj' : A j ≠ 0 := by
      intro hj'
      have hzj : A.mulVec z j = 0 := by simp [Matrix.mulVec, dotProduct, hj']
      rw [hzj, abs_zero] at hj
      exact ht.ne' hj.symm
    apply mem_iUnion.mpr
    refine ⟨⟨j, hj'⟩, ?_⟩
    change |faceDot (A j) z| = t at hj
    by_cases hSign : 0 ≤ faceDot (A j) z
    · exact Or.inl (by simpa only [abs_of_nonneg hSign] using hj)
    · apply Or.inr
      change faceDot (A j) z = -t
      rw [abs_of_neg (lt_of_not_ge hSign)] at hj
      linarith only [hj]

private theorem gaussianNorm_Ioo_pos {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∃ j, A j ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    0 < (standardGaussian n).map (fun z : Vector n => ‖A.mulVec z‖) (Ioo x y) := by
  let f (z : Vector n) := ‖A.mulVec z‖
  have hf : Continuous f := continuous_gaussianNorm A
  rw [Measure.map_apply hf.measurable measurableSet_Ioo]
  apply standardGaussian_open_pos (isOpen_Ioo.preimage hf)
  obtain ⟨j, hj⟩ := hA
  have hPos : 0 < f (A j) := by
    have hEntry : ∃ i, A j i ≠ 0 := by
      by_contra! h
      exact hj (funext h)
    obtain ⟨i, hi⟩ := hEntry
    have hSum : 0 < ∑ i, (A j i) ^ 2 :=
      (sq_pos_of_ne_zero hi).trans_le <| Finset.single_le_sum
        (f := fun i => (A j i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have hEval : A.mulVec (A j) j = ∑ i, (A j i) ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, pow_two]
    have hBound := norm_le_pi_norm (A.mulVec (A j)) j
    rw [hEval, Real.norm_eq_abs, abs_of_pos hSum] at hBound
    exact hSum.trans_le hBound
  let c := ((x + y) / 2) / f (A j)
  have hc : 0 < c := div_pos (by linarith) hPos
  refine ⟨c • A j, ?_⟩
  have hEval : f (c • A j) = (x + y) / 2 := by
    simp only [f, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact div_mul_cancel₀ _ hPos.ne'
  change f (c • A j) ∈ Ioo x y
  rw [hEval]
  exact ⟨by linarith, by linarith⟩

private theorem continuous_cdf_of_noAtoms (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NoAtoms ν] : Continuous (cdf ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hNull : (cdf ν).measure {x} = 0 := by rw [measure_cdf, measure_singleton]
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hNull
  have hLeftLim : Function.leftLim (cdf ν) x = cdf ν x :=
    le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (sub_nonpos.mp hNull)
  have hLeft : ContinuousWithinAt (cdf ν) (Iic x) x :=
    continuousWithinAt_Iio_iff_Iic.mp ((monotone_cdf ν).continuousWithinAt_Iio_iff_leftLim_eq.mpr hLeftLim)
  have h := continuousWithinAt_union.mpr ⟨hLeft, (cdf ν).right_continuous x⟩
  rwa [Iic_union_Ici, continuousWithinAt_univ] at h

private theorem multiplierCoefficients_row_nonzero_of_variance {n d : ℕ}
    (sample : Fin n → Vector d) (j : Fin d)
    (hVar : columnSampleVariance (fun i => sample i j) ≠ 0) :
    multiplierCoefficients true true sample j ≠ 0 := by
  have hMean : multiplierSampleMean sample j = columnMean (fun i => sample i j) := by
    simp [multiplierSampleMean, columnMean, div_eq_mul_inv, mul_comm]
  let V := ∑ i, multiplierResidual true sample i j ^ 2
  have hV : V ≠ 0 := by
    intro hz
    apply hVar
    have hEq : (∑ i, (sample i j - columnMean (fun i => sample i j)) ^ 2) = V := by
      simp [V, multiplierResidual, hMean]
    rw [columnSampleVariance, hEq, hz, zero_div]
  have hVpos : 0 < V := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hV)
  have hDen : multiplierDenominator true true sample j ≠ 0 := (Real.sqrt_pos.mpr hVpos).ne'
  intro hRow
  apply hV
  apply Finset.sum_eq_zero
  intro i _
  have hEntry := congrFun hRow i
  change multiplierResidual true sample i j / multiplierDenominator true true sample j = 0 at hEntry
  rw [(div_eq_zero_iff.mp hEntry).resolve_right hDen, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The maximum of the absolute self-normalized column scores about the
candidate means, before application of the Student transformation. -/
def studentGroupRatio {n d : ℕ} (sample : Fin n → Vector d) (candidate : Vector d) : ℝ :=
  absoluteMaximum (fun j => columnRatioAbout (fun i => sample i j) (candidate j))

/-- The actual group multiplier p-value uses the weak conditional tail
and equals one when every sample variance vanishes. -/
def studentGroupPValue {n d : ℕ} (sample : Fin n → Vector d) (candidate : Vector d) : ℝ := by
  classical
  exact if ∀ j, columnSampleVariance (fun i => sample i j) = 0 then 1
    else (multiplierLaw true true sample).real {z | studentGroupRatio sample candidate ≤ absoluteMaximum z}

theorem studentGroupPValue_eq_one_of_zero_variances {n d : ℕ}
    (sample : Fin n → Vector d) (candidate : Vector d)
    (hZero : ∀ j, columnSampleVariance (fun i => sample i j) = 0) :
    studentGroupPValue sample candidate = 1 := by
  simp [studentGroupPValue, hZero]

/-- Outside the all-zero variance event, strict significance of the actual
group p-value is equivalent to strict exceedance of the real conditional
multiplier quantile. -/
theorem studentGroupPValue_strict_iff_quantile_exceedance {n d : ℕ}
    (sample : Fin n → Vector d) (candidate : Vector d)
    (hGroup : ¬ ∀ j, columnSampleVariance (fun i => sample i j) = 0)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    studentGroupPValue sample candidate < u ↔
      sInf {x | centeredAbsoluteMultiplierTail sample x ≤ u} < studentGroupRatio sample candidate := by
  classical
  let A := multiplierCoefficients true true sample
  let f (z : Vector n) := ‖A.mulVec z‖
  let ν := (standardGaussian n).map f
  have hf : Continuous f := continuous_gaussianNorm A
  have hA : ∃ j, A j ≠ 0 := by
    obtain ⟨j, hj⟩ := not_forall.mp hGroup
    exact ⟨j, multiplierCoefficients_row_nonzero_of_variance sample j hj⟩
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hf.measurable.aemeasurable
  letI : NoAtoms ν := ⟨fun x => by
    rw [show ν = (standardGaussian n).map f from rfl, Measure.map_apply hf.measurable (measurableSet_singleton x)]
    exact gaussianNorm_level_zero A hA x⟩
  let p := centeredAbsoluteMultiplierTail sample
  have hp (t : ℝ) : p t = ν.real (Ioi t) := by
    unfold p centeredAbsoluteMultiplierTail multiplierLaw absoluteMaximum
    rw [map_measureReal_apply (measurable_multiplierDraw_fixed true true sample)
      (measurableSet_lt measurable_const continuous_norm.measurable)]
    unfold ν
    rw [map_measureReal_apply hf.measurable measurableSet_Ioi]
    rfl
  have hPV : studentGroupPValue sample candidate = p (studentGroupRatio sample candidate) := by
    rw [studentGroupPValue, if_neg hGroup, hp]
    have hNoAtom : ν.real (Ici (studentGroupRatio sample candidate)) =
        ν.real (Ioi (studentGroupRatio sample candidate)) :=
      congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici.symm)
    rw [← hNoAtom]
    unfold ν
    rw [map_measureReal_apply hf.measurable measurableSet_Ici]
    unfold multiplierLaw absoluteMaximum
    rw [map_measureReal_apply (measurable_multiplierDraw_fixed true true sample)
      (measurableSet_le measurable_const continuous_norm.measurable)]
    rfl
  have hCDF (t : ℝ) : p t = 1 - cdf ν t := by
    rw [hp, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
  have hpCont : Continuous p := by
    rw [funext hCDF]
    exact continuous_const.sub (continuous_cdf_of_noAtoms ν)
  have hpZero : p 0 = 1 := by
    rw [hp, measureReal_def, measure_congr Ioi_ae_eq_Ici]
    have hNonneg : f ⁻¹' Ici 0 = univ := by ext z; simp [f]
    unfold ν
    rw [Measure.map_apply hf.measurable measurableSet_Ici, hNonneg, measure_univ, ENNReal.toReal_one]
  have hpNeg {t : ℝ} (ht : t < 0) : p t = 1 := by
    rw [hp, measureReal_def]
    have hNonneg : f ⁻¹' Ioi t = univ := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact ht.trans_le (norm_nonneg _)
    unfold ν
    rw [Measure.map_apply hf.measurable measurableSet_Ioi, hNonneg, measure_univ, ENNReal.toReal_one]
  have hpStrict : StrictAntiOn p (Ici 0) := by
    intro x hx y _ hxy
    have hpos : 0 < ν.real (Ioc x y) := ENNReal.toReal_pos
      ((gaussianNorm_Ioo_pos A hA hx hxy).trans_le (measure_mono Ioo_subset_Ioc_self)).ne'
      (measure_ne_top _ _)
    have hdisj : Disjoint (Ioc x y) (Ioi y) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
    rw [hp x, hp y, ← Ioc_union_Ioi_eq_Ioi hxy.le, measureReal_union hdisj measurableSet_Ioi]
    linarith only [hpos]
  have hLim : Tendsto p atTop (𝓝 0) := by
    rw [funext hCDF]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop ν)
  obtain ⟨z, hz⟩ := eventually_atTop.mp (hLim.eventually_lt_const hu)
  let b := max 0 z
  have hb : 0 ≤ b := le_max_left _ _
  have hbu : p b < u := hz b (le_max_right _ _)
  obtain ⟨c, hc, hcu⟩ := intermediate_value_Icc' hb hpCont.continuousOn
    (show u ∈ Icc (p b) (p 0) from ⟨hbu.le, hpZero ▸ hu'.le⟩)
  have hInf : sInf {t | p t ≤ u} = c := by
    let S := {t | p t ≤ u}
    have hcS : c ∈ S := hcu.le
    have hcBound : c ∈ lowerBounds S := by
      intro x hx
      change p x ≤ u at hx
      by_contra! hxc
      by_cases hxn : 0 ≤ x
      · exact (not_lt_of_ge hx) (hcu ▸ hpStrict hxn hc.1 hxc)
      · rw [hpNeg (lt_of_not_ge hxn)] at hx
        exact (not_le_of_gt hu') hx
    exact le_antisymm (csInf_le ⟨c, hcBound⟩ hcS) (le_csInf ⟨c, hcS⟩ hcBound)
  change studentGroupPValue sample candidate < u ↔ sInf {x | p x ≤ u} < _
  rw [hPV, hInf]
  exact strict_pvalue_iff_quantile_exceedance hpStrict (norm_nonneg _) hc.1 hcu

end

end ModerateDeviations
