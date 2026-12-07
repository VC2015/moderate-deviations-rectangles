import ModerateDeviations.HazardFaces
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! The finite interpolation path in normal cumulative hazard coordinates. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Filter
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators NNReal Topology

noncomputable section

private theorem normalSurvival_eq_integral_compl (t : ℝ) :
    normalSurvival t = 1 - ∫ x in Iic t, gaussianPDFReal 0 1 x := by
  have hNonneg : 0 ≤ ∫ x in Iic t, gaussianPDFReal 0 1 x :=
    integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x)
  unfold normalSurvival
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
    measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num), ENNReal.toReal_ofReal hNonneg]

theorem hasDerivAt_normalSurvival (t : ℝ) :
    HasDerivAt normalSurvival (-(gaussianPDFReal 0 1 t)) t := by
  have hDensity : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr
      (fun t => (hasDerivAt_standardRealGaussian_density t).continuousAt)
  have hCdf := hasDerivAt_integral_Iic_of_continuous_integrable
    (gaussianPDFReal 0 1) hDensity (integrable_gaussianPDFReal 0 1) t
  have hEq : normalSurvival = fun t => 1 - ∫ x in Iic t, gaussianPDFReal 0 1 x :=
    funext normalSurvival_eq_integral_compl
  rw [hEq]
  simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub hCdf

theorem normalSurvival_pos (t : ℝ) : 0 < normalSurvival t := by
  have hAnti : StrictAnti normalSurvival := strictAnti_of_hasDerivAt_neg hasDerivAt_normalSurvival
    (fun x => neg_neg_of_pos (gaussianPDFReal_pos 0 1 x (by norm_num)))
  have hNonneg : 0 ≤ normalSurvival (t + 1) := measureReal_nonneg
  exact hNonneg.trans_lt (hAnti (show t < t + 1 by linarith))

/-- The two open half-lines have equal standard Gaussian measure. -/
theorem normalSurvival_zero : normalSurvival 0 = 1 / 2 := by
  let ν := gaussianReal 0 1
  have hVar : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 := by
    apply NNReal.coe_injective
    norm_num
  have hNeg : ν.map (fun x : ℝ => -x) = ν := by
    simpa only [ν, neg_one_mul, mul_zero, hVar] using
      (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  have hPre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio, neg_pos]
  have hSides := congrArg (fun ρ : Measure ℝ => ρ.real (Ioi 0)) hNeg
  change (ν.map (fun x : ℝ => -x)).real (Ioi 0) = ν.real (Ioi 0) at hSides
  simp only [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hPre] at hSides
  change ν.real (Iio 0) = ν.real (Ioi 0) at hSides
  have hAtom : ν ({0} : Set ℝ) = 0 :=
    (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) (by simp)
  have hSubset : Iic (0 : ℝ) \ Iio 0 ⊆ {0} := by
    intro x hx
    exact le_antisymm hx.1 (le_of_not_gt hx.2)
  have hZero : ν.real (Iic 0 \ Iio 0) = 0 :=
    measureReal_mono_null hSubset (by simp only [Measure.real, hAtom, ENNReal.toReal_zero])
  have hDiff := measureReal_diff (μ := ν) (Iio_subset_Iic_self (a := (0 : ℝ))) measurableSet_Iio
  rw [hZero] at hDiff
  have hCompl := measureReal_compl (μ := ν) (s := Iic 0) measurableSet_Iic
  rw [compl_Iic, measureReal_univ_eq_one] at hCompl
  change ν.real (Ioi 0) = 1 / 2
  linarith only [hSides, hDiff, hCompl]

/-- Cumulative hazard of the standard normal upper tail. -/
def normalCumulativeHazard (t : ℝ) : ℝ := - Real.log (normalSurvival t)

theorem hasDerivAt_normalCumulativeHazard (t : ℝ) :
    HasDerivAt normalCumulativeHazard (gaussianPDFReal 0 1 t / normalSurvival t) t := by
  simpa only [normalCumulativeHazard, neg_div, neg_neg] using
    ((hasDerivAt_normalSurvival t).log (normalSurvival_pos t).ne').neg

private theorem normalCumulativeHazard_strictMono : StrictMono normalCumulativeHazard :=
  strictMono_of_hasDerivAt_pos hasDerivAt_normalCumulativeHazard
    (fun x => div_pos (gaussianPDFReal_pos 0 1 x (by norm_num)) (normalSurvival_pos x))

private theorem normalCumulativeHazard_continuous : Continuous normalCumulativeHazard :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_normalCumulativeHazard t).continuousAt)

private def inverseNormalHazard : ℝ → ℝ := Function.invFun normalCumulativeHazard

private theorem inverseNormalHazard_left (t : ℝ) :
    inverseNormalHazard (normalCumulativeHazard t) = t :=
  Function.leftInverse_invFun normalCumulativeHazard_strictMono.injective t

private theorem hasDerivAt_inverseNormalHazard {y : ℝ} (hy : y ∈ range normalCumulativeHazard) :
    HasDerivAt inverseNormalHazard
      (normalSurvival (inverseNormalHazard y) / gaussianPDFReal 0 1 (inverseNormalHazard y)) y := by
  let x := inverseNormalHazard y
  have hx : normalCumulativeHazard x = y := Function.invFun_eq hy
  have hMono := normalCumulativeHazard_strictMono
  have hNear : ∀ᶠ v in 𝓝 y, normalCumulativeHazard (inverseNormalHazard v) = v := by
    have hLeft : normalCumulativeHazard (x - 1) < y := by
      rw [← hx]
      exact hMono (by linarith)
    have hRight : y < normalCumulativeHazard (x + 1) := by
      rw [← hx]
      exact hMono (by linarith)
    filter_upwards [Ioo_mem_nhds hLeft hRight] with v hv
    obtain ⟨w, _, hw⟩ := intermediate_value_Icc (show x - 1 ≤ x + 1 by linarith)
      normalCumulativeHazard_continuous.continuousOn ⟨hv.1.le, hv.2.le⟩
    exact Function.invFun_eq ⟨w, hw⟩
  have hCont : ContinuousAt inverseNormalHazard y := by
    change Tendsto inverseNormalHazard (𝓝 y) (𝓝 x)
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hya : normalCumulativeHazard a < y := (hMono ha).trans_le hx.le
      filter_upwards [hNear, Ioi_mem_nhds hya] with v hv hAv
      apply hMono.lt_iff_lt.mp
      simpa only [hv] using hAv
    · intro a ha
      have hya : y < normalCumulativeHazard a := hx.ge.trans_lt (hMono ha)
      filter_upwards [hNear, Iio_mem_nhds hya] with v hv hVa
      apply hMono.lt_iff_lt.mp
      simpa only [hv] using hVa
  have hd := (hasDerivAt_normalCumulativeHazard x).of_local_left_inverse hCont
    (div_pos (gaussianPDFReal_pos 0 1 x (by norm_num)) (normalSurvival_pos x)).ne' hNear
  simpa only [x, inv_div] using hd

/-- Boundary sum for coordinatewise velocities in the cumulative hazard parameter. -/
theorem hasDerivAt_gaussianFaceExit_of_weightedHazardVelocity {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hi : LinearIndependent ℝ u) (b : ℝ → Vector m) (t : ℝ) (speed : Vector m)
    (hb : ∀ j, HasDerivAt (fun s => b s j)
      (-(speed j * (normalSurvival (b t j) / gaussianPDFReal 0 1 (b t j)))) t) :
    HasDerivAt (fun s => gaussianFaceExit u (b s))
      (∑ j, speed j * normalSurvival (b t j) *
        gaussianThresholdSectionProbability (Finset.univ.erase j) u (b t) (u j) (b t j)) t := by
  let v : Vector m := fun j => -(speed j * (normalSurvival (b t j) / gaussianPDFReal 0 1 (b t j)))
  have hPath : HasDerivAt b v t := hasDerivAt_pi.mpr hb
  have hp : PairwiseNonparallelNormals u :=
    fun j l hlj => gaussianNormalProjection_ne_zero_of_independent u hi j l hlj
  have hCdf := (hasFDerivAt_gaussianThresholdCDF_nonparallel u hu hp (b t)).comp_hasDerivAt t hPath
  have hDeriv : HasDerivAt (fun s => gaussianThresholdCDF u (b s))
      (-(∑ j, speed j * normalSurvival (b t j) *
        gaussianThresholdSectionProbability (Finset.univ.erase j) u (b t) (u j) (b t j))) t := by
    convert hCdf using 1
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, v, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [gaussianThresholdFirst_eq_section_nonparallel u (b t) j (hu j) hp]
    have hPdf := (gaussianPDFReal_pos 0 1 (b t j) (by norm_num)).ne'
    field_simp [hPdf] <;> ring
  simpa only [gaussianFaceExit_eq_one_sub_CDF, zero_sub, neg_neg] using
    (hasDerivAt_const t (1 : ℝ)).sub hDeriv

/-- The printed finite-threshold comparison for independent unit normals.
The path stays between the two prescribed threshold vectors. -/
theorem gaussianFaceExit_le_exp_mul_of_hazardBudget {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hi : LinearIndependent ℝ u) (b b' : Vector m) {z : ℝ} (hz : 0 < z)
    (hLower : ∀ j, b' j ≤ b j)
    (hBudget : ∀ j, normalCumulativeHazard (b j) - normalCumulativeHazard (b' j) ≤ z) :
    gaussianFaceExit u b' ≤ Real.exp z * gaussianFaceExit u b := by
  let speed (j : Fin m) : ℝ := (normalCumulativeHazard (b j) - normalCumulativeHazard (b' j)) / z
  let level (s : ℝ) (j : Fin m) : ℝ := normalCumulativeHazard (b j) - speed j * s
  let path (s : ℝ) (j : Fin m) : ℝ := inverseNormalHazard (level s j)
  have hSpeedNonneg (j : Fin m) : 0 ≤ speed j :=
    div_nonneg (sub_nonneg.mpr (normalCumulativeHazard_strictMono.monotone (hLower j))) hz.le
  have hSpeedLe (j : Fin m) : speed j ≤ 1 := (div_le_iff₀ hz).mpr (by simpa using hBudget j)
  have hLevelEnd (j : Fin m) : level z j = normalCumulativeHazard (b' j) := by
    dsimp only [level, speed]
    rw [div_mul_cancel₀ _ hz.ne', sub_sub_cancel]
  have hBegin : path 0 = b := by
    funext j
    simp only [path, level, mul_zero, sub_zero, inverseNormalHazard_left]
  have hEnd : path z = b' := by
    funext j
    simp only [path, hLevelEnd, inverseNormalHazard_left]
  have hRange (s : ℝ) (hs : s ∈ Icc 0 z) (j : Fin m) :
      level s j ∈ range normalCumulativeHazard := by
    have hBetween : level s j ∈ Icc (normalCumulativeHazard (b' j))
        (normalCumulativeHazard (b j)) := by
      constructor
      · rw [← hLevelEnd]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 (hSpeedNonneg j)) _
      · exact sub_le_self _ (mul_nonneg (hSpeedNonneg j) hs.1)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (hLower j)
      normalCumulativeHazard_continuous.continuousOn hBetween
    exact ⟨x, hx⟩
  have hLevelDeriv (s : ℝ) (j : Fin m) : HasDerivAt (fun t => level t j) (-speed j) s := by
    simpa only [level, id_eq, mul_one, zero_sub] using
      (hasDerivAt_const s (normalCumulativeHazard (b j))).sub
        ((hasDerivAt_id s).const_mul (speed j))
  have hPathDeriv (s : ℝ) (hs : s ∈ Icc 0 z) (j : Fin m) :
      HasDerivAt (fun t => path t j)
        (-(speed j * (normalSurvival (path s j) / gaussianPDFReal 0 1 (path s j)))) s := by
    have hd := (hasDerivAt_inverseNormalHazard (hRange s hs j)).comp s (hLevelDeriv s j)
    convert hd using 1
    simp only [path]
    ring
  have hPathContinuous : ContinuousOn path (Icc 0 z) :=
    continuousOn_pi.mpr (fun j s hs => (hPathDeriv s hs j).continuousAt.continuousWithinAt)
  have hp : PairwiseNonparallelNormals u :=
    fun j l hlj => gaussianNormalProjection_ne_zero_of_independent u hi j l hlj
  have hCdf : Continuous (gaussianThresholdCDF u) :=
    continuous_iff_continuousAt.mpr (fun a =>
      (hasFDerivAt_gaussianThresholdCDF_nonparallel u hu hp a).continuousAt)
  rw [← hEnd, ← hBegin]
  apply hazard_path_exp_bound hz.le
  · simp_rw [gaussianFaceExit_eq_one_sub_CDF]
    exact continuous_const.continuousOn.sub (hCdf.comp_continuousOn hPathContinuous)
  · intro t ht
    refine ⟨_, hasDerivAt_gaussianFaceExit_of_weightedHazardVelocity u hu hi path t speed
      (hPathDeriv t ⟨ht.1.le, ht.2.le⟩), ?_⟩
    apply le_trans _ (gaussianExitFaceSum_le_gaussianFaceExit u hu hi (path t))
    unfold gaussianExitFaceSum
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (normalSurvival_pos (path t j)).le (hSpeedLe j))
      (gaussianThresholdSectionProbability_nonneg _ _ _ _ _)

end
end ModerateDeviations
