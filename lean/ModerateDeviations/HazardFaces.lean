import ModerateDeviations.Hazard
import RectangleCLTArxivV1.SupplementalHThresholdRegularity
import RectangleCLTCompanion.SplitV4.GaussianThresholdTubes
import RectangleCLT.GaussianFourthMajorant

/-! A sum of conditional boundary probabilities bounded by the Gaussian exit probability. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface
open RectangleCLTArxivV1
open scoped BigOperators Function

noncomputable section

/-- Upper tail of the standard normal law. -/
def normalSurvival (t : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi t)

/-- Exit probability expressed in the standard Gaussian space of a factor. -/
def gaussianFaceExit {m r : ℕ} (u : Fin m → Vector r) (b : Vector m) : ℝ :=
  (standardGaussian r).real {g | ∃ j, b j < faceDot (u j) g}

theorem gaussianFaceExit_eq_one_sub_CDF {m r : ℕ} (u : Fin m → Vector r) (b : Vector m) :
    gaussianFaceExit u b = 1 - gaussianThresholdCDF u b := by
  classical
  let inside : Set (Vector r) := {g | ∀ j, faceDot (u j) g ≤ b j}
  have hInside : MeasurableSet inside := by
    simp only [inside, setOf_forall]
    exact MeasurableSet.iInter (fun j =>
      measurableSet_le (continuous_faceDot_left (u j)).measurable measurable_const)
  have hExit : {g | ∃ j, b j < faceDot (u j) g} = insideᶜ := by
    ext g
    simp only [inside, mem_setOf_eq, mem_compl_iff, not_forall, not_le]
  unfold gaussianFaceExit gaussianThresholdCDF
  rw [hExit, measureReal_compl hInside, measureReal_univ_eq_one]

/-- The face has a positive excess and wins strictly over all other faces. -/
def strictWinner {m r : ℕ} (u : Fin m → Vector r) (b : Vector m)
    (j : Fin m) : Set (Vector r) :=
  {g | b j < faceDot (u j) g ∧ ∀ l, l ≠ j →
    faceDot (u l) g - b l < faceDot (u j) g - b j}

theorem measurableSet_strictWinner {m r : ℕ}
    (u : Fin m → Vector r) (b : Vector m) (j : Fin m) :
    MeasurableSet (strictWinner u b j) := by
  unfold strictWinner
  simp only [setOf_and, setOf_forall]
  exact (measurableSet_lt measurable_const (continuous_faceDot_left (u j)).measurable).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((continuous_faceDot_left (u l)).measurable.sub measurable_const)
        ((continuous_faceDot_left (u j)).measurable.sub measurable_const))

/-- An outward normal extension of a boundary section lies in its strict winner event. -/
theorem normalSurvival_mul_section_le_winner {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hi : LinearIndependent ℝ u) (b : Vector m) (j : Fin m) :
    normalSurvival (b j) *
        gaussianThresholdSectionProbability (Finset.univ.erase j) u b (u j) (b j) ≤
      (standardGaussian (n + 1)).real (strictWinner u b j) := by
  let boundarySection : Set (Vector (n + 1)) := {g | ∀ l, l ≠ j →
    faceDot (u l) (gaussianSectionPoint (u j) (b j) g) < b l}
  let product := (gaussianReal 0 1).prod (standardGaussian (n + 1))
  let map := gaussianNormalSectionMap (u j)
  have hMap : MeasurePreserving map product (standardGaussian (n + 1)) :=
    gaussianNormalSectionMap_measurePreserving (u j) (hu j)
  have hSubset : Ioi (b j) ×ˢ boundarySection ⊆ map ⁻¹' strictWinner u b j := by
    rintro ⟨t, g⟩ h
    have ht : b j < t := h.1
    have hg : g ∈ boundarySection := h.2
    change gaussianSectionPoint (u j) t g ∈ strictWinner u b j
    have hDiag := gaussianSectionPoint_on_hyperplane (u j) t (hu j)
    refine ⟨by rwa [hDiag], ?_⟩
    intro l hlj
    have hCorr : faceDot (u l) (u j) ≤ 1 := by
      calc
        _ ≤ |faceDot (u l) (u j)| := le_abs_self _
        _ ≤ ‖projectionEuclideanVector (u l)‖ * ‖projectionEuclideanVector (u j)‖ :=
          abs_faceDot_le_euclidean_norm _ _
        _ = 1 := by rw [thresholdEuclideanNormal_unit _ (hu l),
          thresholdEuclideanNormal_unit _ (hu j), mul_one]
    have hSlope := mul_le_mul_of_nonneg_left hCorr (sub_nonneg.mpr ht.le)
    rw [mul_one, sub_mul] at hSlope
    have hAtBoundary := hg l hlj
    rw [gaussianSectionPoint_faceDot] at hAtBoundary
    rw [hDiag, gaussianSectionPoint_faceDot]
    linarith
  rw [gaussianThresholdSectionProbability_eq_strict u b j hi (b j)]
  calc
    _ = product.real (Ioi (b j) ×ˢ boundarySection) :=
      (measureReal_prod_prod (μ := gaussianReal 0 1) (ν := standardGaussian (n + 1))
        (Ioi (b j)) boundarySection).symm
    _ ≤ product.real (map ⁻¹' strictWinner u b j) :=
      measureReal_mono hSubset (measure_ne_top _ _)
    _ = _ := hMap.measureReal_preimage (measurableSet_strictWinner u b j).nullMeasurableSet

/-- The sum of the one-face upper tails weighted by their conditional section probabilities. -/
def gaussianExitFaceSum {m r : ℕ} (u : Fin m → Vector r) (b : Vector m) : ℝ :=
  ∑ j, normalSurvival (b j) *
    gaussianThresholdSectionProbability (Finset.univ.erase j) u b (u j) (b j)

/-- Each boundary section can be extended along its normal to a disjoint
strict-winning event, so the sum gives a lower bound on the exit probability. -/
theorem gaussianExitFaceSum_le_gaussianFaceExit {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hi : LinearIndependent ℝ u) (b : Vector m) :
    gaussianExitFaceSum u b ≤ gaussianFaceExit u b := by
  have hDisj : Pairwise (Disjoint on (strictWinner u b)) := by
    intro j l hjl
    apply Set.disjoint_left.mpr
    intro g hj hl
    exact lt_asymm (hj.2 l hjl.symm) (hl.2 j hjl)
  unfold gaussianExitFaceSum
  calc
    _ ≤ ∑ j, (standardGaussian (n + 1)).real (strictWinner u b j) :=
      Finset.sum_le_sum (fun j _ => normalSurvival_mul_section_le_winner u hu hi b j)
    _ = (standardGaussian (n + 1)).real (⋃ j, strictWinner u b j) :=
      (measureReal_iUnion_fintype hDisj (measurableSet_strictWinner u b)).symm
    _ ≤ gaussianFaceExit u b := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro g hg
      obtain ⟨j, hj⟩ := mem_iUnion.mp hg
      exact ⟨j, hj.1⟩

/-- Along the common hazard velocity, the derivative of the actual Gaussian
exit probability is the boundary sum. -/
theorem hasDerivAt_gaussianFaceExit_of_hazardVelocity {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hi : LinearIndependent ℝ u) (b : ℝ → Vector m) (t : ℝ)
    (hb : ∀ j, HasDerivAt (fun s => b s j)
      (-(normalSurvival (b t j) / gaussianPDFReal 0 1 (b t j))) t) :
    HasDerivAt (fun s => gaussianFaceExit u (b s)) (gaussianExitFaceSum u (b t)) t := by
  let v : Vector m := fun j => -(normalSurvival (b t j) / gaussianPDFReal 0 1 (b t j))
  have hPath : HasDerivAt b v t := hasDerivAt_pi.mpr hb
  have hp : PairwiseNonparallelNormals u :=
    fun j l hlj => gaussianNormalProjection_ne_zero_of_independent u hi j l hlj
  have hCdf := (hasFDerivAt_gaussianThresholdCDF_nonparallel u hu hp (b t)).comp_hasDerivAt t hPath
  have hDeriv : HasDerivAt (fun s => gaussianThresholdCDF u (b s)) (-gaussianExitFaceSum u (b t)) t := by
    convert hCdf using 1
    simp only [gaussianExitFaceSum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, v, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [gaussianThresholdFirst_eq_section_nonparallel u (b t) j (hu j) hp]
    have hPdf := (gaussianPDFReal_pos 0 1 (b t j) (by norm_num)).ne'
    field_simp [hPdf] <;> ring
  simpa only [gaussianFaceExit_eq_one_sub_CDF, zero_sub, neg_neg] using
    (hasDerivAt_const t (1 : ℝ)).sub hDeriv

/-- The Gaussian hazard bound along a specified path. Existence of a path
joining the prescribed threshold vectors and singular limits are separate inputs. -/
theorem gaussianFaceExit_hazard_path {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (hi : LinearIndependent ℝ u) (b : ℝ → Vector m) {z : ℝ}
    (hz : 0 ≤ z) (hb : ContinuousOn b (Icc 0 z))
    (hVelocity : ∀ t ∈ Ioo 0 z, ∀ j, HasDerivAt (fun s => b s j)
      (-(normalSurvival (b t j) / gaussianPDFReal 0 1 (b t j))) t) :
    gaussianFaceExit u (b z) ≤ Real.exp z * gaussianFaceExit u (b 0) := by
  have hp : PairwiseNonparallelNormals u :=
    fun j l hlj => gaussianNormalProjection_ne_zero_of_independent u hi j l hlj
  have hCdf : Continuous (gaussianThresholdCDF u) :=
    continuous_iff_continuousAt.mpr (fun a =>
      (hasFDerivAt_gaussianThresholdCDF_nonparallel u hu hp a).continuousAt)
  apply hazard_path_exp_bound hz
  · simp_rw [gaussianFaceExit_eq_one_sub_CDF]
    exact continuous_const.continuousOn.sub (hCdf.comp_continuousOn hb)
  · intro t ht
    exact ⟨gaussianExitFaceSum u (b t),
      hasDerivAt_gaussianFaceExit_of_hazardVelocity u hu hi b t (hVelocity t ht),
      gaussianExitFaceSum_le_gaussianFaceExit u hu hi (b t)⟩

end
end ModerateDeviations
