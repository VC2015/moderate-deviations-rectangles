import ModerateDeviations.HeterogeneousTaylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import RectangleCLT.GaussianComparisonLaw

/-!
# Moments of the matched heterogeneous row Gaussian

A coordinate of the matched Gaussian has the same variance as the
incoming observation. Scaling a standard Gaussian and applying Jensen's
inequality compare their absolute moments, including zero variance.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

/-- A coordinate's second moment to the power `q / 2` is bounded by its
absolute `q`th moment on a probability space. -/
theorem row_second_moment_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Ω → ℝ) {q : ℝ} (hq : 2 ≤ q)
    (h₂ : Integrable (fun ω => Y ω ^ 2) μ) (hqY : Integrable (fun ω => |Y ω| ^ q) μ) :
    (∫ ω, Y ω ^ 2 ∂μ) ^ (q / 2) ≤ ∫ ω, |Y ω| ^ q ∂μ := by
  have hqpos : 0 < q := by linarith
  have hr₀ : 0 ≤ (2 / q : ℝ) := by positivity
  have hr₁ : 2 / q ≤ 1 := (div_le_iff₀ hqpos).mpr (by simpa using hq)
  have hPower (ω : Ω) : (|Y ω| ^ q) ^ (2 / q) = Y ω ^ (2 : ℕ) := by
    rw [← Real.rpow_mul (abs_nonneg _), ← mul_div_assoc, mul_div_cancel_left₀ _ hqpos.ne',
      Real.rpow_two, sq_abs]
  have hInt : Integrable ((fun x : ℝ => x ^ (2 / q)) ∘ fun ω => |Y ω| ^ q) μ := by
    convert h₂ using 1
    exact funext hPower
  have hJ := (Real.concaveOn_rpow hr₀ hr₁).le_map_integral
    (Real.continuous_rpow_const hr₀).continuousOn isClosed_Ici
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg (Y ω)) q) hqY hInt
  simp only [hPower] at hJ
  have h₀ : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hq₀ : 0 ≤ ∫ ω, |Y ω| ^ q ∂μ := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hExp := Real.rpow_le_rpow h₀ hJ (show 0 ≤ q / 2 by positivity)
  rw [← Real.rpow_mul hq₀, show (2 / q) * (q / 2) = 1 by field_simp [hqpos.ne'],
    Real.rpow_one] at hExp
  exact hExp

/-- The matched row Gaussian has an absolute moment at most the original
row moment times the standard Gaussian moment of the same order. -/
theorem Observations.integral_rowGaussian_abs_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    {q : ℝ} (hq : 2 ≤ q) (j : Fin d) (hqY : Integrable (fun ω => |X i ω j| ^ q) μ) :
    (∫ z : Vector d, |z j| ^ q ∂gaussianLaw A) ≤
      (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * ∫ ω, |X i ω j| ^ q ∂μ := by
  let m := (A * A.transpose) j j
  have hm : m = ∫ ω, X i ω j ^ 2 ∂μ := by
    simp only [m, hA, covariance, hX.centered, mul_zero, sub_zero, pow_two]
  have hm₀ : 0 ≤ m := hm ▸ integral_nonneg (fun _ => sq_nonneg _)
  let v : NNReal := ⟨m, hm₀⟩
  let c := Real.sqrt m
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hEval := gaussianLaw_map_eval_eq_gaussianReal A j v (rfl : m = (v : ℝ))
  have hScale : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt hm₀
  have hq₀ : 0 ≤ q := by linarith
  have hMeas : Measurable (fun x : ℝ => |x| ^ q) :=
    ((Real.continuous_rpow_const hq₀).comp continuous_abs).measurable
  have hMap : (∫ z : Vector d, |z j| ^ q ∂gaussianLaw A) =
      m ^ (q / 2) * (∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) := by
    have hMap₁ := integral_map (μ := gaussianLaw A) (φ := fun z : Vector d => z j)
      (measurable_pi_apply j).aemeasurable (f := fun x : ℝ => |x| ^ q) hMeas.aestronglyMeasurable
    have hMap₂ := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => c * x)
      (measurable_const.mul measurable_id).aemeasurable
      (f := fun x : ℝ => |x| ^ q) hMeas.aestronglyMeasurable
    rw [← hMap₁, hEval, ← hScale, hMap₂]
    simp_rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _), integral_const_mul]
    rw [show c = m ^ (1 / 2 : ℝ) by exact Real.sqrt_eq_rpow m, ← Real.rpow_mul hm₀,
      one_div_mul_eq_div]
  have hY₂ : Integrable (fun ω => X i ω j ^ 2) μ := by
    simpa only [pow_two] using (hX.squareIntegrable i j).integrable_mul (hX.squareIntegrable i j)
  have hMom : m ^ (q / 2) ≤ ∫ ω, |X i ω j| ^ q ∂μ := by
    rw [hm]
    exact row_second_moment_rpow_le (fun ω => X i ω j) hq hY₂ hqY
  rw [hMap, mul_comm]
  exact mul_le_mul_of_nonneg_left hMom (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

end ModerateDeviations
