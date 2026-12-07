import ModerateDeviations.SubWeibullContrastNorm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Polarization of standardized sum and difference contrasts. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The two unit-scale rotations used to recover an empirical cross-moment. -/
def pairedContrastRotation (s x y : ℝ) : ℝ := (x + s * y) / Real.sqrt 2

theorem pairedContrastRotation_sq {s : ℝ} (hs : s ^ 2 = 1) (x y : ℝ) :
    pairedContrastRotation s x y ^ 2 = (x ^ 2 + y ^ 2 + 2 * s * (x * y)) / 2 := by
  unfold pairedContrastRotation
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  calc
    _ = x ^ 2 + s ^ 2 * y ^ 2 + 2 * s * (x * y) := by ring
    _ = _ := by rw [hs, one_mul]

/-- A rotation preserves the same sub-Weibull envelope at scale `√2 K`. -/
theorem OrliczMomentBound.rotated_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} {K γ s : ℝ} (hf : OrliczMomentBound μ f K γ)
    (hg : OrliczMomentBound μ g K γ) (hγ : 1 ≤ γ) (hs : s ^ 2 = 1) :
    OrliczMomentBound μ (fun ω => pairedContrastRotation s (f ω) (g ω)) (Real.sqrt 2 * K) γ := by
  have hK := hf.scale_pos
  have hR : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsAbs : |s| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
    rwa [sq_abs, one_pow]
  have hγ₀ : 0 ≤ γ := zero_le_one.trans hγ
  let Ef := fun ω => Real.exp (weibullEnergy K γ (f ω))
  let Eg := fun ω => Real.exp (weibullEnergy K γ (g ω))
  let E := fun ω => Real.exp (weibullEnergy (Real.sqrt 2 * K) γ (pairedContrastRotation s (f ω) (g ω)))
  have hRot : Measurable (fun ω => pairedContrastRotation s (f ω) (g ω)) :=
    (hf.measurable.add (hg.measurable.const_mul _)).div_const _
  have hE : Measurable E :=
    ((Real.continuous_rpow_const hγ₀).measurable.comp ((continuous_abs.measurable.comp hRot).div_const _)).exp
  have hPoint (ω : Ω) : E ω ≤ (Ef ω + Eg ω) / 2 := by
    let a := |f ω| / K
    let b := |g ω| / K
    have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hK.le
    have hb : 0 ≤ b := div_nonneg (abs_nonneg _) hK.le
    have hNorm : |pairedContrastRotation s (f ω) (g ω)| / (Real.sqrt 2 * K) ≤ (a + b) / 2 := by
      unfold pairedContrastRotation
      rw [abs_div, abs_of_pos hR, div_div, show Real.sqrt 2 * (Real.sqrt 2 * K) = 2 * K by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
      change |f ω + s * g ω| / (2 * K) ≤ (|f ω| / K + |g ω| / K) / 2
      rw [← add_div, div_div, mul_comm K 2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [abs_mul, hsAbs, one_mul] using abs_add_le (f ω) (s * g ω)
    have hPow : ((a + b) / 2) ^ γ ≤ (a ^ γ + b ^ γ) / 2 := by
      have h := (convexOn_rpow hγ).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, add_mul, mul_comm (2 : ℝ)⁻¹] using h
    have hExp : Real.exp ((a ^ γ + b ^ γ) / 2) ≤ (Real.exp (a ^ γ) + Real.exp (b ^ γ)) / 2 := by
      have h := convexOn_exp.2 (Set.mem_univ (a ^ γ)) (Set.mem_univ (b ^ γ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, add_mul, mul_comm (2 : ℝ)⁻¹] using h
    exact (Real.exp_le_exp.mpr ((Real.rpow_le_rpow (by positivity) hNorm hγ₀).trans hPow)).trans hExp
  have hInt := (hf.integrable_exp.add hg.integrable_exp).div_const (2 : ℝ)
  have hIE : Integrable E μ := hInt.mono' hE.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hPoint ω)
  refine ⟨hRot, mul_pos hR hK, hIE, ?_⟩
  calc
    _ ≤ ∫ ω, (Ef ω + Eg ω) / 2 ∂μ := integral_mono hIE hInt hPoint
    _ = ((∫ ω, Ef ω ∂μ) + (∫ ω, Eg ω ∂μ)) / 2 := by
      rw [integral_div, integral_add hf.integrable_exp hg.integrable_exp]
    _ ≤ 2 := by
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [hf.integral_exp_le, hg.integral_exp_le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- Data of any positively standardized signed contrast of the observation array. -/
theorem Observations.standardizedContrast_scalar_data (h : Observations (Ω := Ω) μ X)
    (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance (correlation μ X) v) :
    let Z := standardizedSampleContrast μ X v
    (∀ i, Measurable (Z i)) ∧ (∀ i, (∫ ω, Z i ω ∂μ) = 0) ∧
      (∀ i, MemLp (Z i) 2 μ) ∧ (1 / (n : ℝ)) * (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) = 1 := by
  let σ := Real.sqrt (sampleContrastVariance (correlation μ X) v)
  let Z := standardizedSampleContrast μ X v
  have hLp (i : Fin n) : MemLp (Z i) 2 μ := by
    simpa only [Z, standardizedSampleContrast, σ, div_eq_mul_inv, mul_comm] using
      (h.sampleContrast_memLp v i).const_mul σ⁻¹
  have hMeas (i : Fin n) : Measurable (Z i) := by
    unfold Z standardizedSampleContrast sampleContrast
    split_ifs
    · exact ((measurable_pi_apply _).comp (h.measurable i)).div_const _
    · exact (((measurable_pi_apply _).comp (h.measurable i)).add
        ((measurable_pi_apply _).comp (h.measurable i))).div_const _
    · exact (((measurable_pi_apply _).comp (h.measurable i)).sub
        ((measurable_pi_apply _).comp (h.measurable i))).div_const _
  refine ⟨hMeas, ?_, hLp, ?_⟩
  · intro i
    change (∫ ω, sampleContrast v (X i ω) / σ ∂μ) = 0
    rw [integral_div]
    suffices (∫ ω, sampleContrast v (X i ω) ∂μ) = 0 by rw [this, zero_div]
    have hi (j : Fin d) := (h.squareIntegrable i j).integrable (by norm_num)
    unfold sampleContrast
    split_ifs
    · exact h.centered i _
    · rw [integral_add (hi _) (hi _), h.centered, h.centered, add_zero]
    · rw [integral_sub (hi _) (hi _), h.centered, h.centered, sub_zero]
  · simp only [Z, standardizedSampleContrast, div_pow, Real.sq_sqrt hv.le, integral_div,
      ← Finset.sum_div, one_div]
    rw [mul_div_assoc', mul_comm (n : ℝ)⁻¹, ← div_eq_mul_inv, ← h.sampleContrastVariance_eq,
      div_self hv.ne']

omit [IsProbabilityMeasure μ] in
/-- The aggregate cross-moment of the two positively standardized complementary
contrasts vanishes because the original population diagonal is one. -/
theorem Observations.standardizedContrast_pair_cross_zero (h : Observations μ X)
    {j k : Fin d} (hjk : j < k) :
    (∑ i, ∫ ω, standardizedSampleContrast μ X (j, k) i ω *
      standardizedSampleContrast μ X (k, j) i ω ∂μ) = 0 := by
  let a := Real.sqrt (sampleContrastVariance (correlation μ X) (j, k))
  let b := Real.sqrt (sampleContrastVariance (correlation μ X) (k, j))
  let Q (i : Fin n) (l : Fin d) := ∫ ω, X i ω l ^ 2 ∂μ
  have hEq (i : Fin n) (ω : Ω) :
      standardizedSampleContrast μ X (j, k) i ω * standardizedSampleContrast μ X (k, j) i ω =
        (X i ω k ^ 2 - X i ω j ^ 2) / (a * b) := by
    simp only [standardizedSampleContrast, sampleContrast, Prod.fst, Prod.snd,
      if_neg hjk.ne, if_neg hjk.ne.symm, if_pos hjk, if_neg hjk.asymm, div_mul_div_comm, a, b]
    congr 1
    ring
  have hInt (i : Fin n) (l : Fin d) : Integrable (fun ω => X i ω l ^ 2) μ := by
    simpa only [pow_two] using (h.squareIntegrable i l).integrable_mul (h.squareIntegrable i l)
  have hI (i : Fin n) :
      (∫ ω, standardizedSampleContrast μ X (j, k) i ω * standardizedSampleContrast μ X (k, j) i ω ∂μ) =
        (Q i k - Q i j) / (a * b) := by
    simp_rw [hEq]
    rw [integral_div, integral_sub (hInt i k) (hInt i j)]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.sampleSize; omega)
  have hSum : (∑ i, Q i k) = ∑ i, Q i j :=
    mul_left_cancel₀ (one_div_ne_zero hn) ((h.aggregateVariance k).trans (h.aggregateVariance j).symm)
  simp_rw [hI]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hSum, sub_self, zero_div]

/-- If the aggregate squared moments are one and the aggregate cross-moment
is zero, either rotation also has aggregate squared moment one. -/
theorem pairedContrastRotation_scalar_data {F G : Fin n → Ω → ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hFm : ∀ i, Measurable (F i)) (hGm : ∀ i, Measurable (G i))
    (hFmean : ∀ i, (∫ ω, F i ω ∂μ) = 0) (hGmean : ∀ i, (∫ ω, G i ω ∂μ) = 0)
    (hFLp : ∀ i, MemLp (F i) 2 μ) (hGLp : ∀ i, MemLp (G i) 2 μ)
    (hFvar : (1 / (n : ℝ)) * (∑ i, ∫ ω, F i ω ^ 2 ∂μ) = 1)
    (hGvar : (1 / (n : ℝ)) * (∑ i, ∫ ω, G i ω ^ 2 ∂μ) = 1)
    (hCross : (∑ i, ∫ ω, F i ω * G i ω ∂μ) = 0) :
    let R (i : Fin n) (ω : Ω) := pairedContrastRotation s (F i ω) (G i ω)
    (∀ i, Measurable (R i)) ∧ (∀ i, (∫ ω, R i ω ∂μ) = 0) ∧
      (∀ i, MemLp (R i) 2 μ) ∧ (1 / (n : ℝ)) * (∑ i, ∫ ω, R i ω ^ 2 ∂μ) = 1 := by
  intro R
  have hFint (i : Fin n) := (hFLp i).integrable (by norm_num)
  have hGint (i : Fin n) := (hGLp i).integrable (by norm_num)
  have hF2 (i : Fin n) : Integrable (fun ω => F i ω ^ 2) μ := by
    simpa only [pow_two] using (hFLp i).integrable_mul (hFLp i)
  have hG2 (i : Fin n) : Integrable (fun ω => G i ω ^ 2) μ := by
    simpa only [pow_two] using (hGLp i).integrable_mul (hGLp i)
  have hFG (i : Fin n) := (hFLp i).integrable_mul (hGLp i)
  refine ⟨fun i => ((hFm i).add ((hGm i).const_mul _)).div_const _, ?_, ?_, ?_⟩
  · intro i
    change (∫ ω, (F i ω + s * G i ω) / Real.sqrt 2 ∂μ) = 0
    rw [integral_div, integral_add (hFint i) ((hGint i).const_mul _), integral_const_mul,
      hFmean, hGmean, mul_zero, add_zero, zero_div]
  · intro i
    simpa only [R, pairedContrastRotation, div_eq_mul_inv, mul_comm _ (Real.sqrt 2)⁻¹] using
      ((hFLp i).add ((hGLp i).const_mul s)).const_mul (Real.sqrt 2)⁻¹
  · have hI (i : Fin n) : (∫ ω, R i ω ^ 2 ∂μ) =
        ((∫ ω, F i ω ^ 2 ∂μ) + (∫ ω, G i ω ^ 2 ∂μ) +
          (2 * s) * (∫ ω, F i ω * G i ω ∂μ)) / 2 := by
      simp_rw [R, pairedContrastRotation_sq hs]
      have hInt : Integrable (fun ω => (2 * s) * (F i ω * G i ω)) μ := (hFG i).const_mul _
      have hAdd : Integrable (fun ω => F i ω ^ 2 + G i ω ^ 2) μ := (hF2 i).add (hG2 i)
      rw [integral_div, integral_add hAdd hInt, integral_add (hF2 i) (hG2 i), integral_const_mul]
    simp_rw [hI]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hCross, mul_zero, add_zero, ← mul_div_assoc, mul_add, hFvar, hGvar]
    norm_num

/-- The scalar second moment after the chosen centering convention. -/
def pairedScalarSampleVariance (centered : Bool) (z : Fin n → ℝ) : ℝ :=
  scalarSampleSecondMoment z - if centered then scalarSampleMean z ^ 2 else 0

private theorem pairedRotation_diff_sq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ) :
    y ^ 2 - x ^ 2 = (a * b / 2) *
      (pairedContrastRotation 1 ((x + y) / a) ((y - x) / b) ^ 2 -
        pairedContrastRotation (-1) ((x + y) / a) ((y - x) / b) ^ 2) := by
  rw [pairedContrastRotation_sq (by norm_num : (1 : ℝ) ^ 2 = 1),
    pairedContrastRotation_sq (by norm_num : (-1 : ℝ) ^ 2 = 1)]
  field_simp [ha, hb]
  ring

/-- Polarization controls the variance difference for raw and centered columns
using the variance difference of the complementary normalized rotations. -/
theorem pairedScalarSampleVariance_sub_eq_polarization (centered : Bool) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (x y : Fin n → ℝ) :
    let R (s : ℝ) (i : Fin n) := pairedContrastRotation s ((x i + y i) / a) ((y i - x i) / b)
    pairedScalarSampleVariance centered y - pairedScalarSampleVariance centered x =
      (a * b / 2) * (pairedScalarSampleVariance centered (R 1) -
        pairedScalarSampleVariance centered (R (-1))) := by
  intro R
  have hMean (s : ℝ) : scalarSampleMean (R s) = pairedContrastRotation s
      ((scalarSampleMean x + scalarSampleMean y) / a) ((scalarSampleMean y - scalarSampleMean x) / b) := by
    simp only [scalarSampleMean, R, pairedContrastRotation, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hRaw : scalarSampleSecondMoment y - scalarSampleSecondMoment x = (a * b / 2) *
      (scalarSampleSecondMoment (R 1) - scalarSampleSecondMoment (R (-1))) := by
    simp only [scalarSampleSecondMoment, ← sub_div, ← Finset.sum_sub_distrib]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => pairedRotation_diff_sq ha hb (x i) (y i)
  have hMeanSq : scalarSampleMean y ^ 2 - scalarSampleMean x ^ 2 = (a * b / 2) *
      (scalarSampleMean (R 1) ^ 2 - scalarSampleMean (R (-1)) ^ 2) := by
    rw [hMean 1, hMean (-1)]
    exact pairedRotation_diff_sq ha hb (scalarSampleMean x) (scalarSampleMean y)
  cases centered
  · simpa only [pairedScalarSampleVariance, Bool.false_eq_true, if_false, sub_zero] using hRaw
  · simp only [pairedScalarSampleVariance, if_true]
    linarith only [hRaw, hMeanSq]

end

end ModerateDeviations
