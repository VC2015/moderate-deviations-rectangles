import ModerateDeviations.StudentInference
import RectangleCLTCompanion.SubexponentialGaussian

/-! Simultaneous Student intervals with a conditional Gaussian cutoff. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators

noncomputable section

/-- The exact two-sided confidence interval excludes a candidate mean precisely
on the symmetric Student rejection event, even when its length is zero. -/
theorem columnStudent_interval_failure_iff {n : ℕ} (hn : 1 < n)
    (x : Fin n → ℝ) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    m ∉ Set.Icc
      (columnMean x - t * Real.sqrt (columnSampleVariance x) / Real.sqrt (n : ℝ))
      (columnMean x + t * Real.sqrt (columnSampleVariance x) / Real.sqrt (n : ℝ)) ↔
      (t : EReal) < columnStudent x m ∨ columnStudent x m < -(t : EReal) := by
  have hMean : columnMean (fun i => -x i) = -columnMean x := by
    simp only [columnMean, Finset.sum_neg_distrib, neg_div]
  have hVariance : columnSampleVariance (fun i => -x i) = columnSampleVariance x := by
    unfold columnSampleVariance
    simp only [hMean, neg_sub_neg, ← neg_sub (x _), neg_sq]
  have hRatio : columnRatioAbout (fun i => -x i) (-m) = -columnRatioAbout x m := by
    simp only [columnRatioAbout, neg_sub_neg, ← neg_sub (x _), neg_sq,
      Finset.sum_neg_distrib, neg_div]
  have hReflect : columnStudent (fun i => -x i) (-m) = -columnStudent x m := by
    rw [columnStudent_eq_transform hn, columnStudent_eq_transform hn, hRatio,
      studentTransform_neg (zero_lt_one.trans hn)]
  have hUpper := columnStudent_reject_iff hn (fun i => -x i) (-m) ht
  rw [hMean, hVariance, hReflect, EReal.lt_neg_comm] at hUpper
  have hUpper' : columnStudent x m < -(t : EReal) ↔
      columnMean x + t * Real.sqrt (columnSampleVariance x) / Real.sqrt (n : ℝ) < m := by
    constructor
    · intro h
      linarith only [hUpper.mp h]
    · intro h
      exact hUpper.mpr (by linarith only [h])
  simp only [Set.mem_Icc, not_and_or, not_le, columnStudent_reject_iff hn x m ht,
    hUpper', lt_sub_iff_add_lt]

/-- The conditional absolute-maximum tail under the centered, standardized
draw used to build the Student intervals. -/
def centeredAbsoluteMultiplierTail {n d : ℕ} (sample : Fin n → Vector d) (x : ℝ) : ℝ :=
  (multiplierLaw true true sample).real {z | x < absoluteMaximum z}

/-- The Gaussian union bound supplies the finite cutoff required in the printed
intervals whenever `2 * log (2 * d / α) < n`. Zero empirical norms are allowed. -/
theorem centeredAbsoluteMultiplierQuantile_sq_lt {n d : ℕ}
    (hd : 0 < d) (sample : Fin n → Vector d) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hSmall : 2 * Real.log (2 * d / α) < (n : ℝ)) :
    0 ≤ positiveConditionalQuantile (fun (_ : Unit) => centeredAbsoluteMultiplierTail sample)
          α () ∧
      (positiveConditionalQuantile (fun (_ : Unit) => centeredAbsoluteMultiplierTail sample)
          α ()) ^ 2 < (n : ℝ) := by
  let s := Real.log (2 * d / α)
  let c := Real.sqrt (2 * s)
  let S := {x | 0 < x ∧ centeredAbsoluteMultiplierTail sample x ≤ α}
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hRatio : 1 < 2 * (d : ℝ) / α := (lt_div_iff₀ hα).mpr (by nlinarith)
  have hs : 0 < s := Real.log_pos hRatio
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hRows (j : Fin d) : ∑ i, (multiplierCoefficients true true sample j i) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    let V := ∑ i, multiplierResidual true sample i j ^ 2
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hId : ∑ i, (multiplierCoefficients true true sample j i) ^ 2 = V / V := by
      simp only [multiplierCoefficients, multiplierDenominator, if_true, div_pow,
        ← Finset.sum_div, V, Real.sq_sqrt hV]
    rw [hId]
    by_cases h : V = 0
    · simp [h]
    · simp [div_self h]
  have hTail : centeredAbsoluteMultiplierTail sample c ≤ α := by
    unfold centeredAbsoluteMultiplierTail multiplierLaw absoluteMaximum
    rw [Measure.real, Measure.map_apply (measurable_multiplierDraw_fixed true true sample)
      (measurableSet_lt measurable_const continuous_norm.measurable)]
    change (standardGaussian n).real {e | c < ‖(multiplierCoefficients true true sample).mulVec e‖} ≤ α
    calc
      _ ≤ 2 * (d : ℝ) * Real.exp (-s) := by
        simpa only [one_mul, c] using
          standardGaussian_rectangular_norm_tail (multiplierCoefficients true true sample)
            zero_le_one hs.le hRows
      _ = α := by
        rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hRatio)]
        field_simp [hα.ne', (zero_lt_one.trans_le hd').ne']
  have hMem : c ∈ S := ⟨hc, hTail⟩
  have hLower : (0 : ℝ) ∈ lowerBounds S := fun _ hx => hx.1.le
  have hC₀ : 0 ≤ sInf S := le_csInf ⟨c, hMem⟩ hLower
  have hCutoff : sInf S ≤ c := csInf_le ⟨0, hLower⟩ hMem
  change 0 ≤ sInf S ∧ (sInf S) ^ 2 < (n : ℝ)
  refine ⟨hC₀, (pow_le_pow_left₀ hC₀ hCutoff 2).trans_lt ?_⟩
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]
  exact hSmall

end

end ModerateDeviations
