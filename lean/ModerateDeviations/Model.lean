import RectangleCLTArxivV1.NormalizedObservationsIntrinsic
import RectangleCLTArxivV1.SubexponentialIntrinsicWidth
import RectangleCLT.GaussianComparisonCovariance
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The probability model for moderate deviations

The independent observations may have different joint coordinate laws. The
Gaussian comparison uses the actual covariance of the normalized sum and
allows a singular factor.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The common assumptions before imposing an envelope or a higher-moment bound. -/
structure Observations {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) : Prop where
  sampleSize : 2 ≤ n
  dimension : 0 < d
  measurable : ∀ i, Measurable (X i)
  independent : iIndepFun X μ
  centered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0
  squareIntegrable : ∀ i j, MemLp (fun ω => X i ω j) 2 μ
  aggregateVariance :
    ∀ j, (1 / (n : ℝ)) * (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) = 1

/-- The ordinary sum W uses the manuscript's n⁻¹ᐟ² scaling. -/
abbrev ordinarySum {Ω : Type*} {n d : ℕ} (X : Fin n → Ω → Vector d) : Ω → Vector d :=
  normalizedObservationSum X

/-- The empirical second moments V before taking square roots. -/
def empiricalSecondMoment {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (ω : Ω) (j : Fin d) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, X i ω j ^ 2

/-- The self-normalized vector T. Real division assigns zero at a zero denominator. -/
def selfNormalizedSum {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (ω : Ω) (j : Fin d) : ℝ :=
  ordinarySum X ω j / Real.sqrt (empiricalSecondMoment X ω j)

theorem selfNormalizedSum_eq_zero_of_secondMoment_eq_zero
    {Ω : Type*} {n d : ℕ} {X : Fin n → Ω → Vector d} {ω : Ω} {j : Fin d}
    (h : empiricalSecondMoment X ω j = 0) : selfNormalizedSum X ω j = 0 := by
  simp [selfNormalizedSum, h]

/-- The actual covariance of W, which has unit diagonal under the common assumptions. -/
def correlation {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) : Matrix (Fin d) (Fin d) ℝ :=
  covariance μ (ordinarySum X)

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
  {μ : Measure Ω} {X : Fin n → Ω → Vector d}

theorem measurable_ordinarySum (h : Observations μ X) : Measurable (ordinarySum X) := by
  unfold ordinarySum normalizedObservationSum sumVector
  exact measurable_const.smul (Finset.measurable_sum _ (fun i _ => h.measurable i))

theorem measurable_empiricalSecondMoment (h : Observations μ X) :
    Measurable (empiricalSecondMoment X) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  exact measurable_const.mul (Finset.measurable_sum _
    (fun i _ => ((measurable_pi_apply j).comp (h.measurable i)).pow_const 2))

theorem measurable_selfNormalizedSum (h : Observations μ X) :
    Measurable (selfNormalizedSum X) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  exact ((measurable_pi_apply j).comp h.measurable_ordinarySum).div
    (Real.continuous_sqrt.measurable.comp
      ((measurable_pi_apply j).comp h.measurable_empiricalSecondMoment))

theorem boundedIndependent (h : Observations μ X) {B : ℝ} (hB : 0 ≤ B)
    (henvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    BoundedIndependentHypotheses μ X B :=
  ⟨h.measurable, h.independent, h.centered, henvelope, hB⟩

private theorem independent_normalized (h : Observations μ X) :
    iIndepFun (normalizedObservationArray X) μ :=
  h.independent.comp (fun _ (x : Vector d) => (Real.sqrt (n : ℝ))⁻¹ • x)
    (fun _ => measurable_const.smul measurable_id)

private theorem centered_normalized (h : Observations μ X) (i : Fin n) (j : Fin d) :
    (∫ ω, normalizedObservationArray X i ω j ∂μ) = 0 := by
  simp only [normalizedObservationArray, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    h.centered, mul_zero]

private theorem memLp_normalized (h : Observations μ X) (i : Fin n) (j : Fin d) :
    MemLp (fun ω => normalizedObservationArray X i ω j) 2 μ := by
  simpa only [normalizedObservationArray, Pi.smul_apply, smul_eq_mul] using
    (h.squareIntegrable i j).const_mul (Real.sqrt (n : ℝ))⁻¹

variable [IsProbabilityMeasure μ]

/-- Each entry is the average of the observation-specific cross moments. -/
theorem correlation_apply (h : Observations μ X) (j k : Fin d) :
    correlation μ X j k = (1 / (n : ℝ)) * (∑ i, ∫ ω, X i ω j * X i ω k ∂μ) := by
  have hint (i : Fin n) (l : Fin d) :=
    (h.memLp_normalized i l).integrable (by norm_num)
  have hprod (i l : Fin n) (j k : Fin d) :=
    (h.memLp_normalized i j).integrable_mul (h.memLp_normalized l k)
  change covariance μ (normalizedObservationSum X) j k = _
  rw [← sum_normalizedObservationArray,
    covariance_sum_of_centered_cross hint hprod h.centered_normalized
      (independent_centered_cross_zero h.independent_normalized hint h.centered_normalized)]
  let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hscale (i : Fin n) :
      (∫ ω, normalizedObservationArray X i ω j * normalizedObservationArray X i ω k ∂μ) =
        a ^ 2 * (∫ ω, X i ω j * X i ω k ∂μ) := by
    calc
      _ = ∫ ω, a ^ 2 * (X i ω j * X i ω k) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => by
          simp only [normalizedObservationArray, Pi.smul_apply, smul_eq_mul, a]
          ring)
      _ = _ := integral_const_mul _ _
  have ha : a ^ 2 = 1 / (n : ℝ) := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp_rw [hscale, ha, ← Finset.mul_sum]

theorem correlation_diagonal (h : Observations μ X) (j : Fin d) :
    correlation μ X j j = 1 := by
  rw [h.correlation_apply]
  simpa only [pow_two] using h.aggregateVariance j

theorem correlation_posSemidef (h : Observations μ X) : (correlation μ X).PosSemidef := by
  change (covariance μ (normalizedObservationSum X)).PosSemidef
  rw [← sum_normalizedObservationArray]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact covariance_transpose μ _
  · intro v
    have ht := sum_integral_projection_sq_of_memLp (normalizedObservationArray X)
      h.independent_normalized h.memLp_normalized h.centered_normalized v
    have hnonneg : 0 ≤ matrixQuadratic (covariance μ (sumVector (normalizedObservationArray X))) v := by
      rw [← ht]
      exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
    simpa [matrixQuadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hnonneg

theorem exists_gaussianFactor (h : Observations μ X) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A * A.transpose = correlation μ X :=
  gaussianComparison_factor_exists h.correlation_posSemidef

/-- A factor of the actual correlation matrix. Its rank is unrestricted. -/
def gaussianFactor (h : Observations μ X) : Matrix (Fin d) (Fin d) ℝ :=
  Classical.choose h.exists_gaussianFactor

theorem gaussianFactor_covariance (h : Observations μ X) :
    h.gaussianFactor * h.gaussianFactor.transpose = correlation μ X :=
  Classical.choose_spec h.exists_gaussianFactor

/-- The centered Gaussian target on the original coordinate space. -/
def gaussianTarget (h : Observations μ X) : Measure (Vector d) :=
  gaussianLaw h.gaussianFactor

instance (h : Observations μ X) : IsProbabilityMeasure h.gaussianTarget := by
  unfold gaussianTarget
  infer_instance

theorem gaussianTarget_centered (h : Observations μ X) (j : Fin d) :
    (∫ z, z j ∂h.gaussianTarget) = 0 :=
  gaussianLaw_integral_coordinate h.gaussianFactor j

theorem gaussianTarget_covariance (h : Observations μ X) :
    covariance h.gaussianTarget id = correlation μ X := by
  rw [gaussianTarget, covariance_gaussianLaw, h.gaussianFactor_covariance]

/-- Gaussian width g_R is the mean maximum absolute coordinate of the target. -/
def gaussianWidth (h : Observations μ X) : ℝ := gaussianMaximumMean h.gaussianFactor

end Observations

/-- Closed coordinate intervals with extended real endpoints. -/
structure ClosedRectangle (d : ℕ) where
  lower : Fin d → EReal
  upper : Fin d → EReal
  ordered : ∀ j, lower j ≤ upper j

/-- Forget the endpoints to apply the pinned CLT for its measurable interval class. -/
def ClosedRectangle.toRect {d : ℕ} (A : ClosedRectangle d) : Rect d where
  interval := fun j => ((↑) : ℝ → EReal) ⁻¹' Set.Icc (A.lower j) (A.upper j)
  ordConnected := fun _ => Set.ordConnected_Icc.preimage_mono EReal.coe_strictMono.monotone
  measurable := fun _ => (isClosed_Icc.preimage continuous_coe_real_ereal).measurableSet

def ClosedRectangle.carrier {d : ℕ} (A : ClosedRectangle d) : Set (Vector d) :=
  A.toRect.carrier

theorem ClosedRectangle.measurableSet_carrier {d : ℕ} (A : ClosedRectangle d) :
    MeasurableSet A.carrier :=
  A.toRect.measurableSet_carrier

@[simp]
theorem ClosedRectangle.mem_carrier {d : ℕ} (A : ClosedRectangle d) (z : Vector d) :
    z ∈ A.carrier ↔ ∀ j, A.lower j ≤ (z j : EReal) ∧ (z j : EReal) ≤ A.upper j := by
  simp [ClosedRectangle.carrier, ClosedRectangle.toRect, Rect.carrier, Set.mem_pi]

def exitProbability {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Y : Ω → Vector d) (A : ClosedRectangle d) : ℝ :=
  μ.real (Y ⁻¹' A.carrier)ᶜ

theorem exitProbability_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Vector d) (hY : Measurable Y)
    (A : ClosedRectangle d) :
    exitProbability μ Y A = 1 - μ.real (Y ⁻¹' A.carrier) := by
  unfold exitProbability
  rw [measureReal_compl (A.measurableSet_carrier.preimage hY), measureReal_univ_eq_one]

def gaussianExitProbability {d : ℕ}
    (G : Measure (Vector d)) (A : ClosedRectangle d) : ℝ :=
  exitProbability G id A

def oneSidedMaximum {d : ℕ} (hd : 0 < d) (z : Vector d) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ z

/-- The finite real product uses its maximum norm. -/
def absoluteMaximum {d : ℕ} (z : Vector d) : ℝ := ‖z‖

def oneSidedMaximumRectangle (d : ℕ) (x : ℝ) : ClosedRectangle d where
  lower := fun _ => ⊥
  upper := fun _ => (x : EReal)
  ordered := fun _ => bot_le

def absoluteMaximumRectangle (d : ℕ) (x : ℝ) : ClosedRectangle d :=
  if hx : 0 ≤ x then
    { lower := fun _ => ((-x : ℝ) : EReal)
      upper := fun _ => (x : EReal)
      ordered := fun _ => EReal.coe_le_coe_iff.mpr (by linarith) }
  else
    { lower := fun _ => ⊤
      upper := fun _ => ⊤
      ordered := fun _ => le_rfl }

theorem mem_oneSidedMaximumRectangle_iff {d : ℕ} (hd : 0 < d) (z : Vector d) (x : ℝ) :
    z ∈ (oneSidedMaximumRectangle d x).carrier ↔ oneSidedMaximum hd z ≤ x := by
  simp [oneSidedMaximumRectangle, oneSidedMaximum, Finset.sup'_le_iff, EReal.coe_le_coe_iff]

theorem mem_absoluteMaximumRectangle_iff {d : ℕ} (hd : 0 < d) (z : Vector d) (x : ℝ) :
    z ∈ (absoluteMaximumRectangle d x).carrier ↔ absoluteMaximum z ≤ x := by
  by_cases hx : 0 ≤ x
  · rw [absoluteMaximum, pi_norm_le_iff_of_nonneg hx, ClosedRectangle.mem_carrier]
    simp only [absoluteMaximumRectangle, dif_pos hx, EReal.coe_le_coe_iff, Real.norm_eq_abs, abs_le]
  · have hz : ¬ absoluteMaximum z ≤ x := fun h => hx ((norm_nonneg z).trans h)
    simp only [hz, iff_false]
    intro h
    have htop := (((absoluteMaximumRectangle d x).mem_carrier z).mp h ⟨0, hd⟩).1
    have hle : (⊤ : EReal) ≤ (z ⟨0, hd⟩ : EReal) := by
      simpa only [absoluteMaximumRectangle, dif_neg hx] using htop
    exact (not_le_of_gt (EReal.coe_lt_top _)) hle

theorem oneSidedMaximum_singleton (z : Vector 1) :
    oneSidedMaximum (by decide) z = z 0 := by
  unfold oneSidedMaximum
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [Subsingleton.elim i (0 : Fin 1)]
  · exact Finset.le_sup' z (Finset.mem_univ 0)

/-- A rank-one Gaussian factor with a perfectly opposite pair of coordinates. -/
def oppositeGaussianFactor : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; -1, 0]

theorem oppositeGaussian_covariance :
    covariance (gaussianLaw oppositeGaussianFactor) id = !![1, -1; -1, 1] := by
  rw [covariance_gaussianLaw]
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [oppositeGaussianFactor, Matrix.mul_apply, Fin.sum_univ_two]

theorem oppositeGaussian_ae :
    ∀ᵐ z ∂gaussianLaw oppositeGaussianFactor, z 1 = -z 0 := by
  filter_upwards [gaussianLaw_ae_mem_factor_range oppositeGaussianFactor] with z hz
  rcases hz with ⟨x, rfl⟩
  simp [oppositeGaussianFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end

end ModerateDeviations
