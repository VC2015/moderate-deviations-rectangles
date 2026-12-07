import Mathlib
import ModerateDeviations.Model
import RectangleCLTArxivV1.TransfersWidth

/-!
# Taylor cancellation for heterogeneous observations

After deleting one observation, the retained numerator and sum of squares
are held fixed. This file computes the derivatives of the scalar update
and proves cancellation of the weighted quadratic polynomial when the
incoming observation and its Gaussian replacement have matching moments.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

/-- The ratio after adding an observation whose scaled value is `u`. -/
def addObservationRatio (t u : ℝ) : ℝ :=
  (t + u) / Real.sqrt (1 + u ^ 2)

theorem addObservationRatio_eq_sum_div {S Q y : ℝ} (hQ : 0 < Q) :
    addObservationRatio (S / Real.sqrt Q) (y / Real.sqrt Q) =
      (S + y) / Real.sqrt (Q + y ^ 2) := by
  have hprod : Q * (1 + (y / Real.sqrt Q) ^ 2) = Q + y ^ 2 := by
    rw [div_pow, Real.sq_sqrt hQ.le]
    field_simp [hQ.ne']
  have hsqrt : Real.sqrt Q * Real.sqrt (1 + (y / Real.sqrt Q) ^ 2) =
      Real.sqrt (Q + y ^ 2) := by
    rw [← Real.sqrt_mul hQ.le, hprod]
  rw [addObservationRatio, ← add_div, div_div, hsqrt]

private theorem hasDerivAt_one_add_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * u) u := by
  convert ((hasDerivAt_id u).pow 2).const_add 1 using 1
  norm_num [id]

theorem hasDerivAt_addObservationRatio (t u : ℝ) :
    HasDerivAt (addObservationRatio t)
      ((1 - t * u) / Real.sqrt (1 + u ^ 2) ^ 3) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun v : ℝ => t + v) 1 u :=
    (hasDerivAt_id u).const_add t
  have hden := (hasDerivAt_one_add_sq u).sqrt hpos.ne'
  let s := Real.sqrt (1 + u ^ 2)
  have hs : s ≠ 0 := hsqrt.ne'
  have hsq : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  have hscaled : (2 * u / (2 * s)) * s = u := by
    field_simp [hs]
    ring
  have hderiv : (1 * s - (t + u) * (2 * u / (2 * s))) / s ^ 2 =
      (1 - t * u) / s ^ 3 := by
    have hnum_eq : 1 * s - (t + u) * (2 * u / (2 * s)) = (1 - t * u) / s := by
      apply (eq_div_iff hs).mpr
      rw [sub_mul, one_mul, mul_assoc, hscaled, ← pow_two, hsq]
      ring
    rw [hnum_eq, div_div, pow_succ' s 2]
  change HasDerivAt (addObservationRatio t) ((1 - t * u) / s ^ 3) u
  rw [← hderiv]
  exact hnum.div hden hsqrt.ne'

theorem hasDerivAt_addObservationRatio_zero (t : ℝ) :
    HasDerivAt (addObservationRatio t) 1 0 := by
  simpa using hasDerivAt_addObservationRatio t 0

theorem hasDerivAt_deriv_addObservationRatio_zero (t : ℝ) :
    HasDerivAt (deriv (addObservationRatio t)) (-t) 0 := by
  have hderiv : deriv (addObservationRatio t) =
      fun v => (1 - t * v) / Real.sqrt (1 + v ^ 2) ^ 3 := by
    funext v
    exact (hasDerivAt_addObservationRatio t v).deriv
  rw [hderiv]
  have hnum : HasDerivAt (fun v : ℝ => 1 - t * v) (-t) 0 := by
    simpa only [mul_one, zero_sub] using
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul t)
  have hden : HasDerivAt (fun v : ℝ => Real.sqrt (1 + v ^ 2) ^ 3) 0 0 := by
    have h := (hasDerivAt_one_add_sq 0).sqrt (by norm_num)
    simpa using h.pow 3
  simpa using hnum.div hden (by norm_num)

/-- Half the Hessian entry after the coordinate update, with the denominator
scalings absorbed into its coefficient. -/
def replacementQuadraticCoefficient {ι : Type*} [DecidableEq ι]
    (t Q gradient : ι → ℝ) (hessian : ι → ι → ℝ) (j k : ι) : ℝ :=
  (hessian j k - if j = k then t j * gradient j else 0) /
    (2 * Real.sqrt (Q j) * Real.sqrt (Q k))

/-- The conditional quadratic polynomial from Appendix C.3. The coefficients
depend on the retained observations through `t`, `Q`, and the test derivatives. -/
def replacementTaylorPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₀ : ℝ) (t Q gradient : ι → ℝ) (hessian : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  f₀ + (∑ j, (gradient j / Real.sqrt (Q j)) * y j) +
    ∑ j, ∑ k, replacementQuadraticCoefficient t Q gradient hessian j k * (y j * y k)

private theorem integral_rowPolynomial {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ι → ℝ)
    (hc : ∀ j, Integrable (fun ω => X ω j) μ)
    (hp : ∀ j k, Integrable (fun ω => X ω j * X ω k) μ)
    (c : ℝ) (a : ι → ℝ) (b : ι → ι → ℝ) :
    (∫ ω, c + (∑ j, a j * X ω j) + (∑ j, ∑ k, b j k * (X ω j * X ω k)) ∂μ) =
      c + (∑ j, a j * (∫ ω, X ω j ∂μ)) +
        ∑ j, ∑ k, b j k * (∫ ω, X ω j * X ω k ∂μ) := by
  have hlin (j : ι) := (hc j).const_mul (a j)
  have hquad (j k : ι) := (hp j k).const_mul (b j k)
  have hlinSum := integrable_finset_sum Finset.univ (fun j _ => hlin j)
  have hquadRow (j : ι) := integrable_finset_sum Finset.univ (fun k _ => hquad j k)
  have hquadSum := integrable_finset_sum Finset.univ (fun j _ => hquadRow j)
  have hconst : Integrable (fun _ : Ω => c) μ := integrable_const c
  have hfirst : Integrable (fun ω => c + (∑ j, a j * X ω j)) μ := hconst.add hlinSum
  have hquadIntegral (j : ι) :
      (∫ ω, ∑ k, b j k * (X ω j * X ω k) ∂μ) =
        ∑ k, b j k * (∫ ω, X ω j * X ω k ∂μ) := by
    rw [integral_finset_sum Finset.univ (fun k _ => hquad j k)]
    simp_rw [integral_const_mul]
  rw [integral_add hfirst hquadSum, integral_add hconst hlinSum,
    integral_finset_sum Finset.univ (fun j _ => hlin j),
    integral_finset_sum Finset.univ (fun j _ => hquadRow j)]
  simp_rw [hquadIntegral, integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]

/-- The first two row moments determine the conditional quadratic term.
The two laws can come from different probability spaces. -/
theorem integral_quadraticTaylor_eq_of_moments
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ι → ℝ) (Y : Ω' → ι → ℝ)
    (hX : ∀ j, Integrable (fun ω => X ω j) μ)
    (hY : ∀ j, Integrable (fun ω => Y ω j) ν)
    (hXX : ∀ j k, Integrable (fun ω => X ω j * X ω k) μ)
    (hYY : ∀ j k, Integrable (fun ω => Y ω j * Y ω k) ν)
    (hmean : ∀ j, (∫ ω, X ω j ∂μ) = ∫ ω, Y ω j ∂ν)
    (hsecond : ∀ j k, (∫ ω, X ω j * X ω k ∂μ) = ∫ ω, Y ω j * Y ω k ∂ν)
    (f₀ : ℝ) (t Q gradient : ι → ℝ) (hessian : ι → ι → ℝ) :
    (∫ ω, replacementTaylorPolynomial f₀ t Q gradient hessian (X ω) ∂μ) =
      ∫ ω, replacementTaylorPolynomial f₀ t Q gradient hessian (Y ω) ∂ν := by
  unfold replacementTaylorPolynomial
  rw [integral_rowPolynomial μ X hX hXX, integral_rowPolynomial ν Y hY hYY]
  simp_rw [hmean, hsecond]

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

private theorem rowCovariance_posSemidef (h : Observations μ X) (i : Fin n) :
    (covariance μ (X i)).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact covariance_transpose μ (X i)
  · intro v
    have hv := variance_nonneg (fun ω => dotProduct v (X i ω)) μ
    rw [← matrixQuadratic_covariance_eq_variance μ (X i) (h.measurable i)
      (fun j => (h.squareIntegrable i j).integrable (by norm_num))
      (fun j k => (h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k)) v] at hv
    simpa [matrixQuadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hv

/-- Every observation has its own Gaussian covariance factor. -/
theorem exists_rowGaussianFactor (h : Observations μ X) (i : Fin n) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A * A.transpose = covariance μ (X i) :=
  gaussianComparison_factor_exists (h.rowCovariance_posSemidef i)

/-- At deletion step `i`, replacing the incoming row by the centered Gaussian
with covariance `covariance μ (X i)` leaves the quadratic integral unchanged.
No common row covariance is used. -/
theorem integral_quadraticTaylor_eq_rowGaussian (h : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    (f₀ : ℝ) (t Q gradient : Vector d) (hessian : Fin d → Fin d → ℝ) :
    (∫ ω, replacementTaylorPolynomial f₀ t Q gradient hessian (X i ω) ∂μ) =
      ∫ z, replacementTaylorPolynomial f₀ t Q gradient hessian z ∂gaussianLaw A := by
  apply integral_quadraticTaylor_eq_of_moments μ (gaussianLaw A) (X i) id
  · exact fun j => (h.squareIntegrable i j).integrable (by norm_num)
  · exact gaussianLaw_integrable_coordinate A
  · exact fun j k => (h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k)
  · exact gaussianLaw_integrable_coordinate_product A
  · intro j
    simp only [id_eq, gaussianLaw_integral_coordinate, h.centered]
  · intro j k
    simp only [id_eq, gaussianLaw_integral_coordinate_product, hA,
      covariance, h.centered, mul_zero, sub_zero]

/-- Integrating over independent retained data preserves the cancellation.
The inner integral is the incoming row's expectation for a fixed retained
state, and the outer measure is the law of that state. -/
theorem integral_retained_quadraticTaylor_eq_rowGaussian (h : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    {State : Type*} [MeasurableSpace State] (ν : Measure State)
    (f₀ : State → ℝ) (t Q gradient : State → Vector d)
    (hessian : State → Fin d → Fin d → ℝ) :
    (∫ s, (∫ ω, replacementTaylorPolynomial (f₀ s) (t s) (Q s) (gradient s)
        (hessian s) (X i ω) ∂μ) ∂ν) =
      ∫ s, (∫ z, replacementTaylorPolynomial (f₀ s) (t s) (Q s) (gradient s)
        (hessian s) z ∂gaussianLaw A) ∂ν := by
  apply integral_congr_ae
  exact ae_of_all ν (fun s =>
    h.integral_quadraticTaylor_eq_rowGaussian i A hA (f₀ s) (t s) (Q s) (gradient s) (hessian s))

end Observations

end ModerateDeviations
