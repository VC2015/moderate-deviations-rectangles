import ModerateDeviations.Geometry
import ModerateDeviations.Model
import RectangleCLTCompanion.SplitV4.OrliczFaceTransfer

/-!
# The sample and Gaussian laws of standardized face projections

The original coordinates need only be centered and square-integrable.
The scales used in the rectangle model are the actual aggregate standard
deviations of the face projections.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n d m : ℕ}
  {μ : Measure Ω} {X : Fin n → Ω → Vector d} {a : Fin m → Vector d}

/-- The second moment of a face direction, averaged over the observations. -/
def faceAggregateVariance (μ : Measure Ω) (X : Fin n → Ω → Vector d)
    (a : Fin m → Vector d) (j : Fin m) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, ∫ ω, (faceDot (a j) (X i ω)) ^ 2 ∂μ

def faceScale (μ : Measure Ω) (X : Fin n → Ω → Vector d)
    (a : Fin m → Vector d) (j : Fin m) : ℝ :=
  Real.sqrt (faceAggregateVariance μ X a j)

theorem faceScale_pos (hVar : ∀ j, 0 < faceAggregateVariance μ X a j) :
    ∀ j, 0 < faceScale μ X a j :=
  fun j => Real.sqrt_pos.2 (hVar j)

/-- Each row is obtained by applying the same deterministic face map. -/
def faceObservationArray (μ : Measure Ω) (X : Fin n → Ω → Vector d)
    (a : Fin m → Vector d) : Fin n → Ω → Vector m :=
  fun i ω => standardizeFaces a (faceScale μ X a) (X i ω)

theorem standardizeFaces_eq_mulVec (a : Fin m → Vector d) (σ : Vector m) :
    standardizeFaces a σ = (standardizedFaceMap a σ).mulVec := by
  funext x j
  exact (standardizedFaceMap_apply a σ x j).symm

private theorem projectedCoordinate_memLp
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin n) (j : Fin m) :
    MemLp (fun ω => M.mulVec (X i ω) j) 2 μ := by
  have he : (fun ω => M.mulVec (X i ω) j) = ∑ l, (fun ω => M j l * X i ω l) := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [he]
  exact memLp_finset_sum' Finset.univ (fun l _ => (hL2 i l).const_mul _)

private theorem projectedCoordinate_centered [IsFiniteMeasure μ]
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin n) (j : Fin m) :
    (∫ ω, M.mulVec (X i ω) j ∂μ) = 0 := by
  unfold Matrix.mulVec dotProduct
  rw [integral_finset_sum Finset.univ (fun l _ =>
    ((hL2 i l).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, hcentered, mul_zero, Finset.sum_const_zero]

/-- The projected observations satisfy the common rectangle model, including
unit aggregate variances, even when the original variances differ by coordinate. -/
theorem observations_faceObservationArray [IsProbabilityMeasure μ] (hn : 2 ≤ n) (hm : 0 < m)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j) :
    Observations μ (faceObservationArray μ X a) := by
  let σ := faceScale μ X a
  let M := standardizedFaceMap a σ
  have hmap : standardizeFaces a σ = M.mulVec := standardizeFaces_eq_mulVec a σ
  have hcenter : ∀ i j, (∫ ω, faceObservationArray μ X a i ω j ∂μ) = 0 := by
    unfold faceObservationArray
    rw [show standardizeFaces a (faceScale μ X a) = M.mulVec from hmap]
    exact projectedCoordinate_centered hL2 hcentered M
  have hLp : ∀ i j, MemLp (fun ω => faceObservationArray μ X a i ω j) 2 μ := by
    unfold faceObservationArray
    rw [show standardizeFaces a (faceScale μ X a) = M.mulVec from hmap]
    exact projectedCoordinate_memLp hL2 M
  have hmeas := measurable_standardizeFaces a σ
  refine ⟨hn, hm, fun i => hmeas.comp (hX i),
    hi.comp (fun _ => standardizeFaces a σ) (fun _ => hmeas), hcenter, hLp, ?_⟩
  intro j
  have hσ : 0 < σ j := faceScale_pos hVar j
  have hσsq : (σ j) ^ 2 = faceAggregateVariance μ X a j := Real.sq_sqrt (hVar j).le
  have hsquare (i : Fin n) :
      (∫ ω, faceObservationArray μ X a i ω j ^ 2 ∂μ) =
        (σ j)⁻¹ ^ 2 * (∫ ω, (faceDot (a j) (X i ω)) ^ 2 ∂μ) := calc
    _ = ∫ ω, (σ j)⁻¹ ^ 2 * (faceDot (a j) (X i ω)) ^ 2 ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => by
        change (faceDot (a j) (X i ω) / σ j) ^ 2 = _
        rw [div_eq_mul_inv, mul_pow, mul_comm])
    _ = _ := integral_const_mul _ _
  simp_rw [hsquare, ← Finset.mul_sum]
  calc
    _ = (σ j)⁻¹ ^ 2 * faceAggregateVariance μ X a j := by
      unfold faceAggregateVariance
      ring
    _ = 1 := by rw [← hσsq, ← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow]

theorem ordinarySum_faceObservationArray (μ : Measure Ω) (X : Fin n → Ω → Vector d)
    (a : Fin m → Vector d) :
    ordinarySum (faceObservationArray μ X a) =
      standardizeFaces a (faceScale μ X a) ∘ ordinarySum X := by
  unfold faceObservationArray
  rw [standardizeFaces_eq_mulVec]
  exact normalizedObservationSum_mulVec (standardizedFaceMap a (faceScale μ X a)) X

variable [IsProbabilityMeasure μ]

/-- Congruence of the actual covariance under the standardized face map. -/
theorem correlation_faceObservationArray
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ) :
    correlation μ (faceObservationArray μ X a) =
      standardizedFaceMap a (faceScale μ X a) * correlation μ X *
        (standardizedFaceMap a (faceScale μ X a)).transpose := by
  rw [correlation, ordinarySum_faceObservationArray, standardizeFaces_eq_mulVec]
  exact covariance_mulVec_of_centered_memLp μ (ordinarySum X) _
    (fun j => by
      rw [show ordinarySum X = sumVector (normalizedSummands X) from
        (sumVector_normalizedSummands (X := X)).symm]
      exact memLp_sumVector_coordinate (normalizedSummands_coordinate_memLp_two hL2) j)
    (fun j => by
      rw [show ordinarySum X = sumVector (normalizedSummands X) from
        (sumVector_normalizedSummands (X := X)).symm]
      exact integral_sumVector_coordinate_zero
        (fun i l => ((normalizedSummands_coordinate_memLp_two hL2 i l).integrable
          (by norm_num))) (normalizedSummands_centered hcentered) j)

/-- The original Gaussian factor exists before standardizing the faces. -/
theorem exists_polyhedralGaussianFactor
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A * A.transpose = correlation μ X := by
  simpa only [correlation, sumVector_normalizedSummands] using
    (normalizedSummands_gaussian_factor_exists hL2 hcentered)

/-- The pushed-forward original Gaussian law equals the actual comparison
law of the projected observations, including for singular covariance. -/
theorem gaussianTarget_faceObservationArray
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hFace : Observations μ (faceObservationArray μ X a))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = correlation μ X) :
    (gaussianLaw A).map (standardizeFaces a (faceScale μ X a)) = hFace.gaussianTarget := by
  rw [standardizeFaces_eq_mulVec, Observations.gaussianTarget]
  apply gaussianLaw_map_mulVec_eq_of_gram
  rw [hFace.gaussianFactor_covariance, hA]
  exact correlation_faceObservationArray hcentered hL2

omit [MeasurableSpace Ω] in
private theorem columnSelfNormalized_eq_selfNormalizedSum
    (hn : 0 < n) (Y : Fin n → Ω → Vector m) (ω : Ω) (j : Fin m) :
    selfNormalizedSum Y ω j = columnSelfNormalized (fun i => Y i ω j) := by
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hcn : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))
  have hc : 1 / (n : ℝ) = c ^ 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment]
  change (c * ∑ i, Y i ω j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, Y i ω j ^ 2) = _
  rw [hc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hcn]
  exact mul_div_mul_left _ _ hcn.ne'

omit [IsProbabilityMeasure μ] in
/-- Self-normalizing the face contrast uses the empirical moment of that
contrast, with the same zero-denominator convention as the model. -/
theorem selfNormalizedSum_faceObservationArray (hn : 0 < n)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j) (ω : Ω) (j : Fin m) :
    selfNormalizedSum (faceObservationArray μ X a) ω j =
      columnSelfNormalized (fun i => faceDot (a j) (X i ω)) := by
  rw [columnSelfNormalized_eq_selfNormalizedSum hn]
  have hvalues : (fun i => faceObservationArray μ X a i ω j) =
      (fun i => (faceScale μ X a j)⁻¹ * faceDot (a j) (X i ω)) := by
    funext i
    simp only [faceObservationArray, standardizeFaces, div_eq_mul_inv, mul_comm]
  rw [hvalues]
  exact columnSelfNormalized_mul_pos _ (inv_pos.mpr (faceScale_pos hVar j))

/-- Extended-real endpoints of the rectangle on the standardized face scale. -/
def standardizedFaceRectangle (σ : Vector m) (hσ : ∀ j, 0 < σ j)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j) : ClosedRectangle m where
  lower := fun j => lower j / (σ j : EReal)
  upper := fun j => upper j / (σ j : EReal)
  ordered j := by
    have hpos := EReal.coe_pos.mpr (hσ j)
    have htop := EReal.coe_ne_top (σ j)
    have hbot := EReal.coe_ne_bot (σ j)
    rw [EReal.div_le_iff_le_mul hpos htop, EReal.mul_div_cancel hbot htop (ne_of_gt hpos)]
    exact horder j

theorem standardizedFaceRectangle_carrier (σ : Vector m) (hσ : ∀ j, 0 < σ j)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j) :
    (standardizedFaceRectangle σ hσ lower upper horder).carrier =
      faceRectangle (fun j => lower j / (σ j : EReal)) (fun j => upper j / (σ j : EReal)) := by
  ext z
  simp only [ClosedRectangle.mem_carrier, standardizedFaceRectangle, faceRectangle,
    Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]

omit [IsProbabilityMeasure μ] in
theorem ordinaryExitProbability_faceObservationArray
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j) :
    exitProbability μ (ordinarySum (faceObservationArray μ X a))
        (standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder) =
      μ.real (ordinarySum X ⁻¹' facePolyhedron a lower upper)ᶜ := by
  unfold exitProbability
  rw [ordinarySum_faceObservationArray, standardizedFaceRectangle_carrier, Set.preimage_comp,
    standardizeFaces_preimage_faceRectangle a _ (faceScale_pos hVar)]

theorem gaussianExitProbability_faceObservationArray
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j) :
    gaussianExitProbability hFace.gaussianTarget
        (standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder) =
      (gaussianLaw A).real (facePolyhedron a lower upper)ᶜ := by
  simp only [gaussianExitProbability, exitProbability, Set.preimage_id,
    ← gaussianTarget_faceObservationArray hcentered hL2 hFace A hA,
    standardizedFaceRectangle_carrier, Measure.real]
  exact congrArg ENNReal.toReal
    (standardized_face_exit_mass (gaussianLaw A) a _ (faceScale_pos hVar) lower upper)

end

end ModerateDeviations
