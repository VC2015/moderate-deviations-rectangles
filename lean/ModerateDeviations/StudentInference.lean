import ModerateDeviations.Model
import ModerateDeviations.Multipliers
import ModerateDeviations.SameSampleCalibration
import ModerateDeviations.StudentTransform

/-! Student inference with random cutoffs and true-null coordinate subsets. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

private theorem multiplierSampleMean_add {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (a : Vector d) (j : Fin d) :
    multiplierSampleMean (fun i k => sample i k + a k) j =
      multiplierSampleMean sample j + a j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [multiplierSampleMean, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hn', one_mul]

/-- A common shift of each column leaves the centered bootstrap law unchanged,
including when the centered empirical norm is zero. -/
theorem centered_multiplierLaw_add {n d : ℕ} (hn : 0 < n) (standardized : Bool)
    (sample : Fin n → Vector d) (a : Vector d) :
    multiplierLaw true standardized (fun i j => sample i j + a j) =
      multiplierLaw true standardized sample := by
  have hResidual : ∀ i j,
      multiplierResidual true (fun i j => sample i j + a j) i j =
        multiplierResidual true sample i j := by
    intro i j
    simp only [multiplierResidual, if_true, multiplierSampleMean_add hn]
    ring
  have hDraw : multiplierDraw true standardized (fun i j => sample i j + a j) =
      multiplierDraw true standardized sample := by
    funext e j
    simp only [multiplierDraw_apply, multiplierCoefficients, multiplierDenominator, hResidual]
  simp only [multiplierLaw, hDraw]

/-- Exact conditional exit tail over an arbitrary set of coordinates. -/
def multiplierSubsetTail {n d : ℕ} (J : Finset (Fin d)) (sample : Fin n → Vector d)
    (x : ℝ) : ℝ :=
  (multiplierLaw true true sample).real {z | ∃ j ∈ J, x < z j}

/-- The full conditional cutoff is at least the cutoff over any true-null subset. -/
theorem multiplierSubsetQuantile_mono {n d : ℕ}
    {J L : Finset (Fin d)} (hJL : J ⊆ L) (sample : Fin n → Vector d) (α : ℝ)
    (hFull : ∃ x > 0, multiplierSubsetTail L sample x ≤ α) :
    positiveConditionalQuantile (fun (_ : Unit) => multiplierSubsetTail J sample) α () ≤
      positiveConditionalQuantile (fun (_ : Unit) => multiplierSubsetTail L sample) α () := by
  unfold positiveConditionalQuantile
  have hBound (S : Finset (Fin d)) :
      BddBelow {x | 0 < x ∧ multiplierSubsetTail S sample x ≤ α} :=
    ⟨0, fun _ hx => hx.1.le⟩
  apply le_csInf (show {x | 0 < x ∧ multiplierSubsetTail L sample x ≤ α}.Nonempty from hFull)
  intro x hx
  have hTail : multiplierSubsetTail J sample x ≤ multiplierSubsetTail L sample x := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro z ⟨j, hj, hz⟩
    exact ⟨j, hJL hj, hz⟩
  exact csInf_le (hBound J) ⟨hx.1, hTail.trans hx.2⟩

/-- For arbitrary null coordinates, the full-test false rejection event
is contained in the boundary event using the subset cutoff. -/
theorem student_nullSubset_size_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 < n)
    (J : Finset (Fin d)) (Y : Ω → Fin n → Vector d) {truth null : Vector d}
    (hNull : ∀ j ∈ J, truth j ≤ null j)
    {full subset : Ω → ℝ} (hCutoffs : ∀ ω, subset ω ≤ full ω)
    (hSubset : ∀ ω, 0 ≤ subset ω) :
    μ.real {ω | ∃ j ∈ J,
      (full ω : EReal) < columnStudent (fun i => Y ω i j) (null j)} ≤
      μ.real {ω | ∃ j ∈ J,
        (subset ω : EReal) < columnStudent (fun i => Y ω i j) (truth j)} := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨j, hj, hReject⟩
  have hFull : 0 ≤ full ω := (hSubset ω).trans (hCutoffs ω)
  rw [columnStudent_reject_iff hn _ _ hFull] at hReject
  refine ⟨j, hj, (columnStudent_reject_iff hn _ _ (hSubset ω)).mpr ?_⟩
  apply lt_of_le_of_lt _ hReject
  apply add_le_add (hNull j hj)
  have hNorm : 0 ≤ Real.sqrt (columnSampleVariance fun i => Y ω i j) :=
    Real.sqrt_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCutoffs ω) hNorm)
    (Real.sqrt_nonneg _)

/-- The maximal Student score and the self-normalized absolute maximum
have identical rejection events at a transformed cutoff from the same data. -/
theorem student_maxScore_failure_eq {Ω : Type*} {n d : ℕ} (hn : 1 < n)
    (Y : Ω → Fin n → Vector d) (m : Vector d) (c : Ω → ℝ)
    (hc : ∀ ω, 0 ≤ c ω ∧ (c ω) ^ 2 ≤ (n : ℝ)) :
    {ω | ∃ j,
      studentTransform n (c ω) < columnStudent (fun i => Y ω i j) (m j) ∨
      columnStudent (fun i => Y ω i j) (m j) < -studentTransform n (c ω)} =
    {ω | c ω < absoluteMaximum (fun j => columnRatioAbout (fun i => Y ω i j) (m j))} := by
  ext ω
  simp only [Set.mem_setOf_eq, columnStudent_abs_cutoff_lt_iff hn _ _ _ (hc ω).2]
  rw [← not_le, absoluteMaximum, pi_norm_le_iff_of_nonneg (hc ω).1]
  simp only [not_forall, not_le, Real.norm_eq_abs]

/-- The same-sample bracket bound transfers to the actual Student score
regularization event, preserving the exceptional probability divided by α. -/
theorem student_penalty_relative_size_of_slack_brackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 < n)
    (Y : Ω → Fin n → Vector d) (m : Vector d) (tail : Ω → ℝ → ℝ) (bad : Set Ω)
    {α δ ε r β qMinus qPlus : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hSlack : δ < ε) (hε : ε < 1 / 4) (hr : 0 ≤ r)
    (hqMinus : 0 < qMinus) (hqPlus : 0 < qPlus) (hBad : μ.real bad ≤ β)
    (hMonotone : ∀ ω ∉ bad, AntitoneOn (tail ω) (Set.Ioi 0))
    (hConditional : ∀ ω ∉ bad,
      |tail ω qMinus / (α / (1 - ε)) - 1| ≤ δ ∧
      |tail ω qPlus / (α / (1 + ε)) - 1| ≤ δ)
    (hSamplingMinus : |μ.real {ω | qMinus <
        absoluteMaximum (fun j => columnRatioAbout (fun i => Y ω i j) (m j))} /
        (α / (1 - ε)) - 1| ≤ r)
    (hSamplingPlus : |μ.real {ω | qPlus <
        absoluteMaximum (fun j => columnRatioAbout (fun i => Y ω i j) (m j))} /
        (α / (1 + ε)) - 1| ≤ r)
    (hCutoff : ∀ ω, 0 ≤ positiveConditionalQuantile tail α ω ∧
      (positiveConditionalQuantile tail α ω) ^ 2 ≤ (n : ℝ)) :
    |μ.real {ω | ∃ j,
      studentTransform n (positiveConditionalQuantile tail α ω) <
        columnStudent (fun i => Y ω i j) (m j) ∨
      columnStudent (fun i => Y ω i j) (m j) <
        -studentTransform n (positiveConditionalQuantile tail α ω)} / α - 1| ≤
      (4 / 3) * (r + ε) + β / α := by
  rw [student_maxScore_failure_eq hn Y m _ hCutoff]
  exact same_sample_relative_size_of_slack_brackets μ _ tail bad hα hδ hSlack hε hr
    hqMinus hqPlus hBad hMonotone hConditional hSamplingMinus hSamplingPlus

end

end ModerateDeviations
