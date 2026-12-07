import ModerateDeviations.TransitionAntipodalSampling
import RectangleCLTCompanion.SubexponentialGaussian

/-! The actual Gaussian target for the nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal

noncomputable section

/-- One common normal and one local normal for each opposite pair. -/
def antipodalGaussianFactor (m : ℕ) (p : ℝ≥0∞) (a : ℝ) :
    Matrix (Fin (m + m)) (Fin (m + 1)) ℝ :=
  fun j => Fin.cases (Real.sqrt (antipodalCommonVariance p a) / antipodalRowSigma p a)
    (fun i => if i = antipodalPairIndex j then antipodalPairSign j / antipodalRowSigma p a else 0)

theorem antipodalGaussianFactor_mulVec {m : ℕ} (p : ℝ≥0∞) (a : ℝ)
    (z : Vector (m + 1)) (j : Fin (m + m)) :
    (antipodalGaussianFactor m p a).mulVec z j =
      (antipodalRowSigma p a)⁻¹ *
        (antipodalPairSign j * z (antipodalPairIndex j).succ +
          Real.sqrt (antipodalCommonVariance p a) * z 0) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [antipodalGaussianFactor, Fin.cases_zero, Fin.cases_succ, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem antipodalGaussianFactor_gram {m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ)
    (j k : Fin (m + m)) :
    (antipodalGaussianFactor m p a * (antipodalGaussianFactor m p a).transpose) j k =
      (antipodalPairSign j * antipodalPairSign k * (if antipodalPairIndex j = antipodalPairIndex k then 1 else 0) +
        antipodalCommonVariance p a) / (1 + antipodalCommonVariance p a) := by
  let V := antipodalCommonVariance p a
  let σ := antipodalRowSigma p a
  let c := Real.sqrt V / σ
  have hV : 0 ≤ V := antipodalCommonVariance_nonneg hp a
  have hσ : σ ^ 2 = 1 + V := Real.sq_sqrt (add_nonneg zero_le_one hV)
  have hc : c ^ 2 = V / (1 + V) := by unfold c; rw [div_pow, Real.sq_sqrt hV, hσ]
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [antipodalGaussianFactor, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ]
  change c * c + (∑ i : Fin m,
    (if i = antipodalPairIndex j then antipodalPairSign j / σ else 0) *
      (if i = antipodalPairIndex k then antipodalPairSign k / σ else 0)) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← pow_two, hc]
  by_cases h : antipodalPairIndex j = antipodalPairIndex k
  · rw [if_pos h, if_pos h, mul_one, ← mul_div_mul_comm, ← pow_two σ, hσ]
    ring
  · simp only [if_neg h, mul_zero, add_zero, zero_add, V]

theorem antipodalSample_gaussianTarget_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) :
    (antipodalSample_observations hn hm p hp a).gaussianTarget =
      rectangularGaussianLaw (antipodalGaussianFactor m p a) := by
  let h := antipodalSample_observations hn hm p hp a
  change gaussianLaw h.gaussianFactor = _
  symm
  apply rectangularGaussianLaw_eq_gaussianLaw
  rw [h.gaussianFactor_covariance]
  ext j k
  rw [antipodalGaussianFactor_gram p hp a j k, antipodalSample_correlation hn hm p hp a j k]

/-- The Gaussian absolute maximum has the local absolute maximum plus the
absolute common shift, divided by the common population scale. -/
theorem antipodalGaussianFactor_absoluteMaximum {m : ℕ} (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (z : Vector (m + 1)) :
    ‖(antipodalGaussianFactor m p a).mulVec z‖ =
      (‖fun j : Fin m => z j.succ‖ + Real.sqrt (antipodalCommonVariance p a) * |z 0|) /
        antipodalRowSigma p a := by
  have hEq : (antipodalGaussianFactor m p a).mulVec z =
      (antipodalRowSigma p a)⁻¹ •
        antipodalPairVector (fun j => z j.succ) (Real.sqrt (antipodalCommonVariance p a) * z 0) := by
    funext j
    rw [antipodalGaussianFactor_mulVec, Pi.smul_apply, smul_eq_mul, antipodalPairVector]
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (antipodalRowSigma_pos hp a).le),
    antipodalPairVector_norm hm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]

/-- The base distribution used for the Gaussian conditional tail calculation. -/
def antipodalGaussianBaseTail (m : ℕ) (t : ℝ) : ℝ :=
  (standardGaussian m).real {z : Vector m | t < ‖z‖}

/-- The actual Gaussian tail is the average of the independent local maximum
tail at the shifted threshold, over the absolute common normal. -/
theorem antipodalSample_gaussian_absoluteTail_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a x : ℝ) :
    (antipodalSample_observations hn hm p hp a).gaussianTarget.real {z | x < ‖z‖} =
      ∫ g : ℝ, antipodalGaussianBaseTail m
        (x * antipodalRowSigma p a - Real.sqrt (antipodalCommonVariance p a) * |g|) ∂gaussianReal 0 1 := by
  let E : Set (ℝ × Vector m) :=
    {z | x * antipodalRowSigma p a - Real.sqrt (antipodalCommonVariance p a) * |z.1| < ‖z.2‖}
  let split := fun z : Vector (m + 1) => (z 0, fun j : Fin m => z j.succ)
  have hE : MeasurableSet E := measurableSet_lt
    (measurable_const.sub ((continuous_abs.measurable.comp measurable_fst).const_mul _))
    measurable_snd.norm
  have hSplit : MeasurePreserving split (standardGaussian (m + 1)) ((gaussianReal 0 1).prod (standardGaussian m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) (0 : Fin (m + 1))
  have hσ : 0 < antipodalRowSigma p a := antipodalRowSigma_pos hp a
  rw [antipodalSample_gaussianTarget_eq hn hm p hp a, rectangularGaussianLaw,
    map_measureReal_apply (measurable_rectangular_mulVec _)
      (measurableSet_lt measurable_const measurable_norm)]
  have hPre : (antipodalGaussianFactor m p a).mulVec ⁻¹' {z | x < ‖z‖} = split ⁻¹' E := by
    ext z
    change x < ‖(antipodalGaussianFactor m p a).mulVec z‖ ↔
      x * antipodalRowSigma p a - Real.sqrt (antipodalCommonVariance p a) * |z 0| <
        ‖fun j : Fin m => z j.succ‖
    rw [antipodalGaussianFactor_absoluteMaximum hm p hp, lt_div_iff₀ hσ, sub_lt_iff_lt_add]
  rw [hPre, ← map_measureReal_apply hSplit.measurable hE, hSplit.map_eq, Measure.real, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

end

end ModerateDeviations
