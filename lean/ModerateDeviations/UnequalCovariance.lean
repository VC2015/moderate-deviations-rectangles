import ModerateDeviations.Model

/-! A normalized array with different observation covariance matrices. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators NNReal

noncomputable section

/-- Put a scalar into one of the two coordinates and scale it by √2. -/
def unequalCovarianceAxis (i : Fin 2) (x : ℝ) : Vector 2 :=
  fun j => if i = j then Real.sqrt 2 * x else 0

theorem measurable_unequalCovarianceAxis (i : Fin 2) :
    Measurable (unequalCovarianceAxis i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hij : i = j
  · simp only [unequalCovarianceAxis, if_pos hij]
    exact measurable_const.mul measurable_id
  · simp only [unequalCovarianceAxis, if_neg hij]
    exact measurable_const

/-- The two observations use different independent standard Gaussian coordinates. -/
def unequalCovarianceObservations (i : Fin 2) (z : Vector 2) : Vector 2 :=
  unequalCovarianceAxis i (z i)

theorem unequalCovarianceObservations_centered (i j : Fin 2) :
    (∫ z, unequalCovarianceObservations i z j ∂standardGaussian 2) = 0 := by
  by_cases hij : i = j
  · simp only [unequalCovarianceObservations, unequalCovarianceAxis, if_pos hij,
      integral_const_mul, standardGaussian_integral_coordinate, mul_zero]
  · simp [unequalCovarianceObservations, unequalCovarianceAxis, hij]

theorem unequalCovarianceObservations_secondMoment (i j : Fin 2) :
    (∫ z, unequalCovarianceObservations i z j ^ 2 ∂standardGaussian 2) =
      if i = j then 2 else 0 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hij : i = j
  · simp only [unequalCovarianceObservations, unequalCovarianceAxis, if_pos hij, mul_pow,
      integral_const_mul, hs, standardGaussian_integral_coordinate_sq, mul_one]
  · simp [unequalCovarianceObservations, unequalCovarianceAxis, hij]

theorem unequalCovarianceObservations_data :
    Observations (standardGaussian 2) unequalCovarianceObservations := by
  refine ⟨by decide, by decide, ?_, ?_, unequalCovarianceObservations_centered, ?_, ?_⟩
  · intro i
    exact (measurable_unequalCovarianceAxis i).comp (measurable_pi_apply i)
  · exact (standardGaussian_iIndepFun 2).comp unequalCovarianceAxis measurable_unequalCovarianceAxis
  · intro i j
    by_cases hij : i = j
    · simpa only [unequalCovarianceObservations, unequalCovarianceAxis, if_pos hij] using
        (standardGaussian_memLp_coordinate 2 i (2 : ℝ≥0)).const_mul (Real.sqrt 2)
    · simp only [unequalCovarianceObservations, unequalCovarianceAxis, if_neg hij]
      exact memLp_const 0
  · intro j
    simp_rw [unequalCovarianceObservations_secondMoment]
    fin_cases j <;> norm_num [Fin.sum_univ_two]

theorem unequalCovarianceObservations_covariance_diagonal (i j : Fin 2) :
    covariance (standardGaussian 2) (unequalCovarianceObservations i) j j =
      if i = j then 2 else 0 := by
  rw [covariance, unequalCovarianceObservations_centered, zero_mul, sub_zero]
  simpa only [pow_two] using unequalCovarianceObservations_secondMoment i j

/-- The two observation covariance matrices differ, while the aggregate
coordinate variances of the normalized sum both equal one. -/
theorem unequalCovarianceObservations_sanity :
    covariance (standardGaussian 2) (unequalCovarianceObservations 0) ≠
      covariance (standardGaussian 2) (unequalCovarianceObservations 1) ∧
    ∀ j, correlation (standardGaussian 2) unequalCovarianceObservations j j = 1 := by
  refine ⟨?_, unequalCovarianceObservations_data.correlation_diagonal⟩
  intro heq
  have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
  change covariance (standardGaussian 2) (unequalCovarianceObservations 0) 0 0 =
    covariance (standardGaussian 2) (unequalCovarianceObservations 1) 0 0 at hd
  rw [unequalCovarianceObservations_covariance_diagonal,
    unequalCovarianceObservations_covariance_diagonal] at hd
  norm_num at hd

end

end ModerateDeviations
