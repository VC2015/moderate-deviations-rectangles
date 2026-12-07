import ModerateDeviations.HeterogeneousReplacementStep

/-!
# Covariance cancellation of the actual row-replacement polynomial

With the retained observations fixed, every scaled incoming displacement is a
fixed multiple of a row coordinate. The outer Taylor term is consequently a
polynomial of degree two in the row. Its coefficients include the derivative
of the outer test applied to the quadratic inner update.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

/-- The derivative of a differentiable real-valued test on an affine ray. -/
theorem deriv_affine_ray {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {x : V} (hF : DifferentiableAt ℝ F x) (u : V) :
    deriv (fun t : ℝ => F (x + t • u)) 0 = fderiv ℝ F x u := by
  have hpath : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have hF' : HasFDerivAt F (fderiv ℝ F x) ((fun t : ℝ => x + t • u) 0) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF' hpath).deriv

/-- The outer polynomial in the linear and quadratic score displacements. -/
def replacementRayPolynomial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → ℝ) (x a e : V) : ℝ :=
  F x + deriv (fun t : ℝ => F (x + t • (a + e))) 0 +
    iteratedDeriv 2 (fun t : ℝ => F (x + t • a)) 0 / 2

/-- The ordinary linear coefficient in a fixed incoming row coordinate. -/
def replacementRayLinearCoefficient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (F : V → ℝ) (x : V) (α : ι → V) (j : ι) : ℝ :=
  fderiv ℝ F x (α j)

/-- The Hessian coefficient under the manuscript's convention of dividing by
`2`. The second-order inner update contributes only to diagonal entries. -/
def replacementRayHessianCoefficient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [DecidableEq ι] (F : V → ℝ) (x : V) (α δ : ι → V) (j k : ι) : ℝ :=
  fderiv ℝ (fderiv ℝ F) x (α j) (α k) + if j = k then 2 * fderiv ℝ F x (δ j) else 0

/-- The actual affine-ray Taylor polynomial has the two-moment form used
for incoming-row covariance matching. Denominator scaling is already in
its coefficient vectors `α` and `δ`. -/
theorem replacementRayPolynomial_eq_quadratic
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {F : V → ℝ} {x : V} (hF : ContDiffAt ℝ 2 F x)
    (α δ : ι → V) (y : ι → ℝ) :
    replacementRayPolynomial F x (∑ j, y j • α j) (∑ j, (y j ^ 2) • δ j) =
      replacementTaylorPolynomial (F x) 0 1 (replacementRayLinearCoefficient F x α)
        (replacementRayHessianCoefficient F x α δ) y := by
  let L := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  have hlin : L ((∑ j, y j • α j) + (∑ j, (y j ^ 2) • δ j)) =
      (∑ j, L (α j) * y j) + ∑ j, L (δ j) * y j ^ 2 := by
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hquad : H (∑ j, y j • α j) (∑ j, y j • α j) / 2 =
      ∑ j, ∑ k, (H (α j) (α k) / 2) * (y j * y k) := by
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcoeff (j k : ι) :
      replacementQuadraticCoefficient 0 1 (replacementRayLinearCoefficient F x α)
        (replacementRayHessianCoefficient F x α δ) j k =
      H (α j) (α k) / 2 + if j = k then L (δ j) else 0 := by
    by_cases hjk : j = k <;>
      simp [replacementQuadraticCoefficient, replacementRayHessianCoefficient,
        L, H, hjk, add_div]
  have hdiag (j : ι) : (∑ k, (if j = k then L (δ j) else 0) * (y j * y k)) =
      L (δ j) * y j ^ 2 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp [pow_two]
    · intro k _ hkj
      simp [Ne.symm hkj]
    · simp
  unfold replacementRayPolynomial replacementTaylorPolynomial
  rw [deriv_affine_ray (hF.differentiableAt (by decide)), iteratedDeriv_two_affine_ray hF,
    iteratedFDeriv_two_apply, hlin, hquad]
  simp only [Pi.one_apply, Real.sqrt_one, div_one, replacementRayLinearCoefficient, L, hcoeff,
    add_mul, Finset.sum_add_distrib, hdiag]
  ring

namespace ReplacementScoreFamily

variable {C ι : Type*} [Fintype ι]

/-- Set each incoming scaled displacement to a fixed multiple of its
row coordinate, allowing the sign and the retained denominator in `s`. -/
def withIncomingRow (F : ReplacementScoreFamily C ι) (s : C → ι → ℝ)
    (y : ι → ℝ) : ReplacementScoreFamily C ι :=
  { F with scaledRow := fun c j => s c j * y j }

theorem valid_withIncomingRow {F : ReplacementScoreFamily C ι} (hF : F.Valid)
    (s : C → ι → ℝ) (y : ι → ℝ) : (F.withIncomingRow s y).Valid :=
  ⟨hF.weight_nonneg, hF.weight_sum, hF.scale_ge, hF.frequency_nonneg, hF.frequency_le⟩

/-- Coefficient of `y j` in each family's linear score update. -/
def linearRowCoefficient (F : ReplacementScoreFamily C ι) (temperature : ℝ)
    (s : C → ι → ℝ) (j : ι) (c : C) : ℝ :=
  F.weight c j * deriv (F.factor temperature c j) 0 * s c j

/-- Coefficient of `(y j)^2` in each family's quadratic score update. -/
def quadraticRowCoefficient (F : ReplacementScoreFamily C ι) (temperature : ℝ)
    (s : C → ι → ℝ) (j : ι) (c : C) : ℝ :=
  F.weight c j * (iteratedDeriv 2 (F.factor temperature c j) 0 / 2) * (s c j) ^ 2

theorem linear_withIncomingRow (F : ReplacementScoreFamily C ι) (temperature : ℝ)
    (s : C → ι → ℝ) (y : ι → ℝ) :
    (F.withIncomingRow s y).linear temperature = ∑ j, y j • F.linearRowCoefficient temperature s j := by
  funext c
  simp only [linear, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change F.weight c j * (deriv (F.factor temperature c j) 0 * (s c j * y j)) =
    y j * (F.weight c j * deriv (F.factor temperature c j) 0 * s c j)
  ring

theorem quadratic_withIncomingRow (F : ReplacementScoreFamily C ι) (temperature : ℝ)
    (s : C → ι → ℝ) (y : ι → ℝ) :
    (F.withIncomingRow s y).quadratic temperature = ∑ j, (y j ^ 2) • F.quadraticRowCoefficient temperature s j := by
  funext c
  simp only [quadratic, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change F.weight c j * (iteratedDeriv 2 (F.factor temperature c j) 0 / 2 * (s c j * y j) ^ 2) =
    y j ^ 2 * (F.weight c j * (iteratedDeriv 2 (F.factor temperature c j) 0 / 2) * s c j ^ 2)
  ring

end ReplacementScoreFamily

/-- The fixed input of one replacement step. The incoming coordinate
multipliers can incorporate the sign, retained square sum, and group scale. -/
structure RetainedReplacementStep (C C' ι : Type*) where
  parameters : OuterTestParameters C C'
  first : ReplacementScoreFamily C ι
  second : ReplacementScoreFamily C' ι
  firstScale : C → ι → ℝ
  secondScale : C' → ι → ℝ
  temperature : ℝ

namespace RetainedReplacementStep

variable {C C' ι : Type*} [Fintype C] [Fintype C'] [Fintype ι]

/-- The two vectors of weighted score factors after inserting the row. -/
def updatedFactors (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) : (C → ℝ) × (C' → ℝ) :=
  ((R.first.withIncomingRow R.firstScale y).updated R.temperature,
    (R.second.withIncomingRow R.secondScale y).updated R.temperature)

/-- The actual cutoff evaluated after inserting the row. -/
def updatedTest (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) : ℝ :=
  outerTestValue R.parameters
    ((R.first.withIncomingRow R.firstScale y).updated R.temperature,
      (R.second.withIncomingRow R.secondScale y).updated R.temperature)

/-- The two-family weighted moment of the scaled incoming row. -/
def weightedMoment (R : RetainedReplacementStep C C' ι) (q : ℝ) (y : ι → ℝ) : ℝ :=
  (R.first.withIncomingRow R.firstScale y).moment q +
    (R.second.withIncomingRow R.secondScale y).moment q

/-- A row's linear Taylor contribution to the two families. -/
def linearDirection (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) : (C → ℝ) × (C' → ℝ) :=
  ((R.first.withIncomingRow R.firstScale y).linear R.temperature,
    (R.second.withIncomingRow R.secondScale y).linear R.temperature)

/-- A row's quadratic Taylor contribution to the two families. -/
def quadraticDirection (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) : (C → ℝ) × (C' → ℝ) :=
  ((R.first.withIncomingRow R.firstScale y).quadratic R.temperature,
    (R.second.withIncomingRow R.secondScale y).quadratic R.temperature)

/-- The first-order inner coefficient vector for each incoming coordinate. -/
def linearDirections (R : RetainedReplacementStep C C' ι) (j : ι) : (C → ℝ) × (C' → ℝ) :=
  (R.first.linearRowCoefficient R.temperature R.firstScale j,
    R.second.linearRowCoefficient R.temperature R.secondScale j)

/-- The diagonal second-order inner coefficient vector for each coordinate. -/
def quadraticDirections (R : RetainedReplacementStep C C' ι) (j : ι) : (C → ℝ) × (C' → ℝ) :=
  (R.first.quadraticRowCoefficient R.temperature R.firstScale j,
    R.second.quadraticRowCoefficient R.temperature R.secondScale j)

/-- Linear coefficients of the composite cutoff in the incoming coordinates. -/
def linearCoefficient (R : RetainedReplacementStep C C' ι) : ι → ℝ :=
  replacementRayLinearCoefficient (outerTestValue R.parameters) (1, 1) R.linearDirections

/-- Twice the coefficients of the quadratic terms of the composite cutoff. -/
def hessianCoefficient [DecidableEq ι] (R : RetainedReplacementStep C C' ι) : ι → ι → ℝ :=
  replacementRayHessianCoefficient (outerTestValue R.parameters) (1, 1)
    R.linearDirections R.quadraticDirections

/-- The polynomial whose expectation is matched before bounding the remainder. -/
def polynomial [DecidableEq ι] (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) : ℝ :=
  replacementTaylorPolynomial (outerTestValue R.parameters (1, 1)) 0 1
    R.linearCoefficient R.hessianCoefficient y

private theorem linearDirection_eq (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) :
    R.linearDirection y = ∑ j, y j • R.linearDirections j := by
  unfold linearDirection
  rw [ReplacementScoreFamily.linear_withIncomingRow, ReplacementScoreFamily.linear_withIncomingRow]
  apply Prod.ext
  · simp [linearDirections, Prod.fst_sum]
  · simp [linearDirections, Prod.snd_sum]

private theorem quadraticDirection_eq (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) :
    R.quadraticDirection y = ∑ j, (y j ^ 2) • R.quadraticDirections j := by
  unfold quadraticDirection
  rw [ReplacementScoreFamily.quadratic_withIncomingRow, ReplacementScoreFamily.quadratic_withIncomingRow]
  apply Prod.ext
  · simp [quadraticDirections, Prod.fst_sum]
  · simp [quadraticDirections, Prod.snd_sum]

private theorem logGroup_contDiffAt_one {E C : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype C] [Nonempty C] {x : E} (u : E → C → ℝ)
    (hU : ∀ c, ContDiffAt ℝ 2 (fun y => u y c) x) (hOne : ∀ c, u x c = 1)
    (τ : ℝ) (center gain : C → ℝ) :
    ContDiffAt ℝ 2 (fun y => groupedOuterRay τ center gain (u y) 0 0) x := by
  let W : E → ℝ := fun y => ∑ c, Real.exp ((center c + gain c * Real.log (u y c)) / τ)
  have hW : ContDiffAt ℝ 2 W x := by
    apply ContDiffAt.sum
    intro c _
    have hLog : ContDiffAt ℝ 2 (Real.log ∘ fun y => u y c) x :=
      (Real.contDiffAt_log.mpr (by rw [hOne c]; norm_num)).comp x (hU c)
    exact Real.contDiff_exp.contDiffAt.comp x
      ((contDiffAt_const.add (contDiffAt_const.mul hLog)).div_const τ)
  have hPos : 0 < W x := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hLog : ContDiffAt ℝ 2 (Real.log ∘ W) x := (Real.contDiffAt_log.mpr hPos.ne').comp x hW
  have h : ContDiffAt ℝ 2 (fun y => τ * Real.log (W y)) x := contDiffAt_const.mul hLog
  simpa [groupedOuterRay, outerLogRay, W] using h

private theorem outerTest_contDiffAt_one [Nonempty C] [Nonempty C']
    (p : OuterTestParameters C C') (hχ : ContDiff ℝ 2 p.cutoff) :
    ContDiffAt ℝ 2 (outerTestValue p) (1, 1) := by
  have hF := logGroup_contDiffAt_one (E := (C → ℝ) × (C' → ℝ)) (x := (1, 1)) Prod.fst
    (fun c => ((contDiff_apply ℝ ℝ c).comp contDiff_fst).contDiffAt) (fun _ => rfl)
    p.scale p.firstCenter p.firstGain
  have hG := logGroup_contDiffAt_one (E := (C → ℝ) × (C' → ℝ)) (x := (1, 1)) Prod.snd
    (fun c => ((contDiff_apply ℝ ℝ c).comp contDiff_snd).contDiffAt) (fun _ => rfl)
    p.scale p.secondCenter p.secondGain
  exact hχ.contDiffAt.comp (1, 1) (contDiffAt_const.add
    (((contDiffAt_const.mul hF).add (contDiffAt_const.mul hG)).div_const p.scale))

/-- The polynomial obtained from the actual ray expansion is exactly the
quadratic form in the incoming row with the explicit fixed coefficients. -/
theorem polynomial_eq_ray [DecidableEq ι] [Nonempty C] [Nonempty C']
    (R : RetainedReplacementStep C C' ι) (hχ : ContDiff ℝ 2 R.parameters.cutoff) (y : ι → ℝ) :
    R.polynomial y = replacementRayPolynomial (outerTestValue R.parameters) (1, 1)
      (R.linearDirection y) (R.quadraticDirection y) := by
  rw [R.linearDirection_eq, R.quadraticDirection_eq]
  exact (replacementRayPolynomial_eq_quadratic (outerTest_contDiffAt_one R.parameters hχ)
    R.linearDirections R.quadraticDirections y).symm

/-- Uniform coefficient in the pointwise and integrated replacement errors. -/
def remainderConstant (R : RetainedReplacementStep C C' ι) (K₁ K₂ K₃ : ℝ) : ℝ :=
  20480 * (4927 : ℝ) ^ 3 * (replacementCutoffConstant K₁ K₂ K₃ / R.parameters.scale ^ 3) *
    Real.exp (18 * R.temperature)

private theorem updatedTest_measurable (R : RetainedReplacementStep C C' ι)
    (hχ : Measurable R.parameters.cutoff) : Measurable R.updatedTest := by
  unfold updatedTest outerTestValue outerCutoffArgument groupedOuterRay outerLogRay
    ReplacementScoreFamily.updated ReplacementScoreFamily.withIncomingRow
    ReplacementScoreFamily.factor replacementExponential scaledReplacementScore replacementScore
    addObservationRatio
  dsimp only
  fun_prop

private theorem abs_updatedTest_le (R : RetainedReplacementStep C C' ι)
    (hχ : ∀ y, |R.parameters.cutoff y| ≤ 1) (y : ι → ℝ) : |R.updatedTest y| ≤ 1 := hχ _

private theorem integrable_replacementTaylorPolynomial [DecidableEq ι]
    (constant : ℝ) (linear : ι → ℝ) (hessian : ι → ι → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → ι → ℝ)
    (hY : ∀ j, Integrable (fun ω => Y ω j) μ)
    (hYY : ∀ j k, Integrable (fun ω => Y ω j * Y ω k) μ) :
    Integrable (fun ω => replacementTaylorPolynomial constant 0 1 linear hessian (Y ω)) μ := by
  unfold replacementTaylorPolynomial
  apply Integrable.add (Integrable.add (integrable_const _) ?_) ?_
  · exact integrable_finset_sum Finset.univ (fun j _ => (hY j).const_mul _)
  · exact integrable_finset_sum Finset.univ (fun j _ =>
      integrable_finset_sum Finset.univ (fun k _ => (hYY j k).const_mul _))

private theorem integrable_scaledFamily_moment {Ω D : Type*} [MeasurableSpace Ω] [Fintype D]
    (F : ReplacementScoreFamily D ι) (s : D → ι → ℝ) (q : ℝ) (μ : Measure Ω) (Y : Ω → ι → ℝ)
    (hY : ∀ j, Integrable (fun ω => |Y ω j| ^ q) μ) :
    Integrable (fun ω => (F.withIncomingRow s (Y ω)).moment q) μ := by
  unfold ReplacementScoreFamily.moment
  apply integrable_finset_sum Finset.univ
  intro c _
  apply integrable_finset_sum Finset.univ
  intro j _
  refine (((hY j).const_mul (|s c j| ^ q)).const_mul (F.weight c j)).congr ?_
  exact ae_of_all μ (fun ω => by
    change F.weight c j * (|s c j| ^ q * |Y ω j| ^ q) =
      F.weight c j * |s c j * Y ω j| ^ q
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])

private theorem integrable_weightedMoment (R : RetainedReplacementStep C C' ι)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ι → ℝ) (q : ℝ)
    (hY : ∀ j, Integrable (fun ω => |Y ω j| ^ q) μ) :
    Integrable (fun ω => R.weightedMoment q (Y ω)) μ :=
  (integrable_scaledFamily_moment R.first R.firstScale q μ Y hY).add
    (integrable_scaledFamily_moment R.second R.secondScale q μ Y hY)

/-- Every coordinate of the actual row Gaussian has all nonnegative
finite real moments, including for a singular Gaussian factor. -/
theorem rowGaussian_integrable_abs_rpow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {q : ℝ} (hq : 0 ≤ q) (j : Fin d) :
    Integrable (fun z : Vector d => |z j| ^ q) (gaussianLaw A) := by
  let p : NNReal := ⟨q, hq⟩
  have h := (standardGaussian_memLp_mulVec_coordinate A j p).integrable_norm_rpow'
  have hPull : Integrable (fun z : Vector d => |A.mulVec z j| ^ q) (standardGaussian d) := by
    simpa only [ENNReal.coe_toReal, Real.norm_eq_abs] using h
  have hMeas : Measurable (fun z : Vector d => |z j| ^ q) :=
    (((continuous_apply j).abs).rpow_const (fun _ => Or.inr hq)).measurable
  unfold gaussianLaw
  exact (integrable_map_measure hMeas.aestronglyMeasurable (measurable_mulVec A).aemeasurable).mpr hPull

private theorem abs_integral_remainder_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f P B : Ω → ℝ} {c : ℝ} (hf : Integrable f μ) (hP : Integrable P μ)
    (hB : Integrable B μ) (hbound : ∀ ω, |f ω - P ω| ≤ c * B ω) :
    |(∫ ω, f ω ∂μ) - ∫ ω, P ω ∂μ| ≤ c * (∫ ω, B ω ∂μ) := by
  rw [← integral_sub hf hP, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hP).abs (hB.const_mul c) hbound)

/-- A quadratic remainder for any outer score gives the one-row replacement
bound under the actual covariance match. -/
theorem integral_outerUpdate_sub_rowGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    (R : RetainedReplacementStep C C' (Fin d))
    (outer : (C → ℝ) × (C' → ℝ) → ℝ) {q K : ℝ} (hq : 0 ≤ q)
    (hOuter : ContDiffAt ℝ 2 outer (1, 1)) (hMeas : Measurable (outer ∘ R.updatedFactors))
    (hBound : ∀ y, |outer (R.updatedFactors y)| ≤ 1)
    (hXq : ∀ j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hPoint : ∀ y, |outer (R.updatedFactors y) - replacementRayPolynomial outer (1, 1)
      (R.linearDirection y) (R.quadraticDirection y)| ≤ K * R.weightedMoment q y) :
    |(∫ ω, outer (R.updatedFactors (X i ω)) ∂μ) -
      ∫ z, outer (R.updatedFactors z) ∂gaussianLaw A| ≤ K *
        ((∫ ω, R.weightedMoment q (X i ω) ∂μ) + ∫ z, R.weightedMoment q z ∂gaussianLaw A) := by
  let f := outer ∘ R.updatedFactors
  let ℓ := replacementRayLinearCoefficient outer (1, 1) R.linearDirections
  let B := replacementRayHessianCoefficient outer (1, 1) R.linearDirections R.quadraticDirections
  let P := replacementTaylorPolynomial (outer (1, 1)) 0 1 ℓ B
  have hPoly (y : Vector d) :
      replacementRayPolynomial outer (1, 1) (R.linearDirection y) (R.quadraticDirection y) = P y := by
    rw [R.linearDirection_eq, R.quadraticDirection_eq]
    exact replacementRayPolynomial_eq_quadratic hOuter R.linearDirections R.quadraticDirections y
  have hpoint (y : Vector d) : |f y - P y| ≤ K * R.weightedMoment q y := by
    rw [← hPoly]
    exact hPoint y
  have hXtest : Integrable (fun ω => f (X i ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (hMeas.comp (hX.measurable i)).aestronglyMeasurable
      (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hBound (X i ω)))
  have hGtest : Integrable f (gaussianLaw A) :=
    (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hXP := integrable_replacementTaylorPolynomial (outer (1, 1)) ℓ B μ (X i)
    (fun j => (hX.squareIntegrable i j).integrable (by norm_num))
    (fun j k => (hX.squareIntegrable i j).integrable_mul (hX.squareIntegrable i k))
  have hGP := integrable_replacementTaylorPolynomial (outer (1, 1)) ℓ B (gaussianLaw A) id
    (gaussianLaw_integrable_coordinate A) (gaussianLaw_integrable_coordinate_product A)
  have hXB := R.integrable_weightedMoment μ (X i) q hXq
  have hGB := R.integrable_weightedMoment (gaussianLaw A) id q
    (rowGaussian_integrable_abs_rpow A hq)
  have hMatch : (∫ ω, P (X i ω) ∂μ) = ∫ z, P z ∂gaussianLaw A :=
    hX.integral_quadraticTaylor_eq_rowGaussian i A hA (outer (1, 1)) 0 1 ℓ B
  have hXr := abs_integral_remainder_le μ hXtest hXP hXB (fun ω => hpoint (X i ω))
  have hGr := abs_integral_remainder_le (gaussianLaw A) hGtest hGP hGB hpoint
  change |(∫ ω, f (X i ω) ∂μ) - ∫ z, f z ∂gaussianLaw A| ≤ _
  calc
    _ = |((∫ ω, f (X i ω) ∂μ) - ∫ ω, P (X i ω) ∂μ) -
        ((∫ z, f z ∂gaussianLaw A) - ∫ z, P z ∂gaussianLaw A)| := by
          rw [hMatch]; congr 1; ring
    _ ≤ |(∫ ω, f (X i ω) ∂μ) - ∫ ω, P (X i ω) ∂μ| +
        |(∫ z, f z ∂gaussianLaw A) - ∫ z, P z ∂gaussianLaw A| := abs_sub _ _
    _ ≤ K * (∫ ω, R.weightedMoment q (X i ω) ∂μ) +
        K * (∫ z, R.weightedMoment q z ∂gaussianLaw A) := add_le_add hXr hGr
    _ = _ := by rw [← mul_add]

set_option maxHeartbeats 1000000 in
/-- At a fixed retained state, the actual smoothed test has a controlled
one-row expectation difference against the Gaussian with that row's own
covariance. The two integrals are taken under the original and Gaussian laws. -/
theorem integral_updatedTest_sub_rowGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    [Nonempty C] [Nonempty C'] (R : RetainedReplacementStep C C' (Fin d))
    (hF : R.first.Valid) (hG : R.second.Valid) {q K₁ K₂ K₃ : ℝ}
    (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hT : 0 ≤ R.temperature)
    (hτ : 0 < R.parameters.scale) (hτ₁ : R.parameters.scale ≤ 1)
    (ha : |R.parameters.firstCoefficient| ≤ 1) (hb : |R.parameters.secondCoefficient| ≤ 2)
    (hgain : ∀ c, 0 ≤ R.parameters.firstGain c ∧ R.parameters.firstGain c ≤ 1)
    (hgain' : ∀ c, 0 ≤ R.parameters.secondGain c ∧ R.parameters.secondGain c ≤ 1)
    (hχ : ContDiff ℝ 3 R.parameters.cutoff) (hχ₀ : ∀ y, |R.parameters.cutoff y| ≤ 1)
    (hχ₁ : ∀ y, |deriv R.parameters.cutoff y| ≤ K₁)
    (hχ₂ : ∀ y, |iteratedDeriv 2 R.parameters.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 R.parameters.cutoff y| ≤ K₃)
    (hXq : ∀ j, Integrable (fun ω => |X i ω j| ^ q) μ) :
    |(∫ ω, R.updatedTest (X i ω) ∂μ) - ∫ z, R.updatedTest z ∂gaussianLaw A| ≤
      R.remainderConstant K₁ K₂ K₃ *
        ((∫ ω, R.weightedMoment q (X i ω) ∂μ) + ∫ z, R.weightedMoment q z ∂gaussianLaw A) := by
  refine integral_outerUpdate_sub_rowGaussian_le hX i A hA R (outerTestValue R.parameters)
    (by linarith only [hq₂]) (outerTest_contDiffAt_one R.parameters (hχ.of_le (by decide)))
    (updatedTest_measurable R hχ.continuous.measurable) (R.abs_updatedTest_le hχ₀) hXq ?_
  intro y
  exact replacementScoreFamily_pointwise_remainder_le R.parameters _ _
    (ReplacementScoreFamily.valid_withIncomingRow hF R.firstScale y)
    (ReplacementScoreFamily.valid_withIncomingRow hG R.secondScale y)
    hq₂ hq₃ hT hτ hτ₁ ha hb hgain hgain' hχ hχ₀ hχ₁ hχ₂ hχ₃

end RetainedReplacementStep

end ModerateDeviations
