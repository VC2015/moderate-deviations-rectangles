import ModerateDeviations.Student

/-!
# The zero-variance event

Section 5.1 bounds the probability of a constant column by pairing
observations. This file gives the exact constant-column criterion,
a marginal moment lower bound on the nonzero probability of a
difference, and the resulting exponential bound for independent pairs.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem columnSampleVariance_eq_zero_iff {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) :
    columnSampleVariance x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro hz
    have hs : (∑ i, (x i - columnMean x) ^ 2) = 0 := by
      simpa [hz] using (column_sample_variance_identity hn x (columnMean x)).symm
    have hx (i : Fin n) : x i = columnMean x := by
      have hi : (x i - columnMean x) ^ 2 ≤ ∑ j, (x j - columnMean x) ^ 2 :=
        Finset.single_le_sum (f := fun j => (x j - columnMean x) ^ 2)
          (fun j _ => sq_nonneg (x j - columnMean x)) (Finset.mem_univ i)
      rw [hs] at hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
    exact fun i j => (hx i).trans (hx j).symm
  · intro hx
    let i₀ : Fin n := ⟨0, by omega⟩
    have hsum : (∑ i, x i) = (n : ℝ) * x i₀ := by
      calc
        _ = ∑ _ : Fin n, x i₀ := Finset.sum_congr rfl (fun i _ => hx i i₀)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnℝ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hmean : columnMean x = x i₀ := by
      rw [columnMean, hsum, mul_div_cancel_left₀ _ hnℝ]
    unfold columnSampleVariance
    rw [hmean]
    have hz (i : Fin n) : (x i - x i₀) ^ 2 = 0 := by simp [hx i i₀]
    simp only [hz, Finset.sum_const_zero, zero_div]

/-- A finite `q`th moment controls the contribution to the second moment
above a cutoff. Below the cutoff, the second moment is bounded by the
cutoff squared times the nonzero probability. -/
theorem measure_nonzero_ge_of_second_and_q_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D)
    (hD₂ : Integrable (fun ω => D ω ^ 2) μ)
    {q M v K : ℝ} (hq : 2 ≤ q) (hM : 0 < M)
    (hDq : Integrable (fun ω => |D ω| ^ q) μ)
    (hsecond : v ≤ ∫ ω, D ω ^ 2 ∂μ)
    (hmoment : (∫ ω, |D ω| ^ q ∂μ) ≤ K)
    (hcutoff : M ^ (2 - q) * K ≤ v / 2) :
    v / (2 * M ^ 2) ≤ μ.real {ω | D ω ≠ 0} := by
  let A : Set Ω := {ω | D ω ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun hD measurable_const).compl
  have hi : Integrable (A.indicator (fun _ => M ^ 2)) μ :=
    (integrable_const _).indicator hA
  have hqInt := hDq.const_mul (M ^ (2 - q))
  have hpoint (ω : Ω) :
      D ω ^ 2 ≤ A.indicator (fun _ => M ^ 2) ω + M ^ (2 - q) * |D ω| ^ q := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      by_cases hu : |D ω| ≤ M
      · have hle : D ω ^ 2 ≤ M ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
        exact hle.trans (le_add_of_nonneg_right (by positivity))
      · have hu' : M ≤ |D ω| := le_of_not_ge hu
        have hpositive : 0 < |D ω| := hM.trans_le hu'
        have hpow : |D ω| ^ (2 - q) ≤ M ^ (2 - q) :=
          Real.rpow_le_rpow_of_exponent_nonpos hM hu' (sub_nonpos.mpr hq)
        have hsplit : |D ω| ^ (2 : ℝ) = |D ω| ^ (2 - q) * |D ω| ^ q := by
          rw [← Real.rpow_add hpositive, sub_add_cancel]
        calc
          D ω ^ 2 = |D ω| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
          _ = _ := hsplit
          _ ≤ M ^ (2 - q) * |D ω| ^ q := mul_le_mul_of_nonneg_right hpow (by positivity)
          _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
    · have hz : D ω = 0 := by simpa [A] using hω
      rw [Set.indicator_of_not_mem hω, hz]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      positivity
  have hInt : (∫ ω, D ω ^ 2 ∂μ) ≤
      ∫ ω, A.indicator (fun _ => M ^ 2) ω + M ^ (2 - q) * |D ω| ^ q ∂μ :=
    integral_mono hD₂ (hi.add hqInt) hpoint
  rw [integral_add hi hqInt, integral_indicator_const _ hA,
    smul_eq_mul, integral_const_mul] at hInt
  have hmoment' := mul_le_mul_of_nonneg_left hmoment (Real.rpow_nonneg hM.le (2 - q))
  change v / (2 * M ^ 2) ≤ μ.real A
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hsecond, hInt, hmoment', hcutoff]

/-- The difference between the two entries of each selected pair. -/
def pairedDifference {Ω : Type*} {n m : ℕ}
    (X : Fin n → Ω → ℝ) (left right : Fin m → Fin n) (k : Fin m) (ω : Ω) : ℝ :=
  X (right k) ω - X (left k) ω

/-- If each of the independent pair differences is nonzero with probability
at least `δ`, the empirical variance vanishes with probability at most
`exp(-δ m)`. The pairs need only be a subset of the complete column. -/
theorem measure_sampleVariance_eq_zero_le_of_pair_differences
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 < n) (X : Fin n → Ω → ℝ) (left right : Fin m → Fin n)
    (hD : ∀ k, Measurable (pairedDifference X left right k))
    (hind : iIndepFun (pairedDifference X left right) μ)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hchance : ∀ k, δ ≤ μ.real {ω | pairedDifference X left right k ω ≠ 0}) :
    μ.real {ω | columnSampleVariance (fun i => X i ω) = 0} ≤
      Real.exp (-δ * (m : ℝ)) := by
  let Z : Fin m → Set Ω := fun k => pairedDifference X left right k ⁻¹' {0}
  have hsub : {ω | columnSampleVariance (fun i => X i ω) = 0} ⊆ ⋂ k, Z k := by
    intro ω hω
    apply Set.mem_iInter.mpr
    intro k
    have hall := (columnSampleVariance_eq_zero_iff hn (fun i => X i ω)).mp hω
    exact sub_eq_zero.mpr (hall (right k) (left k))
  have hZ (k : Fin m) : μ.real (Z k) ≤ 1 - δ := by
    have hm : MeasurableSet (Z k) := hD k (measurableSet_singleton 0)
    have hcomp := measureReal_add_measureReal_compl (μ := μ) hm
    rw [measureReal_univ_eq_one] at hcomp
    have hnonzero : δ ≤ μ.real (Z k)ᶜ := hchance k
    linarith
  have hprod : μ.real (⋂ k, Z k) = ∏ k, μ.real (Z k) := by
    have h := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => ({0} : Set ℝ)) (fun _ _ => measurableSet_singleton 0)
    simpa only [Finset.mem_univ, Set.iInter_true, Measure.real, ENNReal.toReal_prod, Z]
      using congrArg ENNReal.toReal h
  calc
    _ ≤ μ.real (⋂ k, Z k) := measureReal_mono hsub
    _ = _ := hprod
    _ ≤ ∏ _ : Fin m, (1 - δ) := by
      exact Finset.prod_le_prod (fun _ _ => measureReal_nonneg) (fun k _ => hZ k)
    _ = (1 - δ) ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Real.exp (-δ)) ^ m := pow_le_pow_left₀ (sub_nonneg.mpr hδ) (Real.one_sub_le_exp_neg δ) m
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

/-- A uniform coordinate bound gives the claimed union bound for the
probability that any empirical variance in the array vanishes. -/
theorem measure_any_sampleVariance_eq_zero_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d : ℕ} (X : Fin n → Ω → Fin d → ℝ) (r : ℝ)
    (h : ∀ j, μ.real {ω | columnSampleVariance (fun i => X i ω j) = 0} ≤ r) :
    μ.real {ω | ∃ j, columnSampleVariance (fun i => X i ω j) = 0} ≤ (d : ℝ) * r := by
  let Z : Fin d → Set Ω := fun j => {ω | columnSampleVariance (fun i => X i ω j) = 0}
  have hZ : {ω | ∃ j, columnSampleVariance (fun i => X i ω j) = 0} = ⋃ j, Z j := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Z]
  rw [hZ]
  calc
    _ ≤ ∑ j, μ.real (Z j) := measureReal_iUnion_fintype_le Z
    _ ≤ ∑ _ : Fin d, r := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A total second moment of at least `n - K` spread across at most
`n / 2` pairs forces a linear number of pairs with second moment at
least one half, provided every pair has second moment bounded by `U`. -/
theorem large_pair_second_moment_count {n m : ℕ} (v : Fin m → ℝ)
    {K U : ℝ} (hU : 0 < U) (hcap : ∀ i, v i ≤ U)
    (hm : (m : ℝ) ≤ (n : ℝ) / 2) (hn : 4 * K ≤ (n : ℝ))
    (htotal : (n : ℝ) - K ≤ ∑ i, v i) :
    (n : ℝ) / (2 * U) ≤
      ((Finset.univ.filter (fun i => 1 / 2 ≤ v i)).card : ℝ) := by
  let good : Finset (Fin m) := Finset.univ.filter (fun i => 1 / 2 ≤ v i)
  have hpoint (i : Fin m) : v i ≤ (if 1 / 2 ≤ v i then U else 0) + 1 / 2 := by
    by_cases hi : 1 / 2 ≤ v i
    · rw [if_pos hi]
      linarith [hcap i]
    · rw [if_neg hi]
      have hv : v i ≤ 1 / 2 := le_of_not_ge hi
      linarith
  have hgood : (∑ i : Fin m, if 1 / 2 ≤ v i then U else 0) =
      (good.card : ℝ) * U := by
    rw [← Finset.sum_filter]
    simp only [good, Finset.sum_const, nsmul_eq_mul]
  have hsum : (∑ i, v i) ≤ (good.card : ℝ) * U + (m : ℝ) / 2 := by
    calc
      _ ≤ ∑ i, ((if 1 / 2 ≤ v i then U else 0) + 1 / 2) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, hgood, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
  change (n : ℝ) / (2 * U) ≤ (good.card : ℝ)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [htotal, hsum, hn, hm]

/-- The sample exceptional probability remains small after dividing by a
nominal level when the log dimension and level fit inside the exponent. -/
theorem exp_failure_div_level_le
    {d n : ℕ} (hd : 0 < d) {α c : ℝ} (hα : 0 < α)
    (hlog : Real.log ((d : ℝ) / α) ≤ c * (n : ℝ) / 2) :
    (d : ℝ) * Real.exp (-c * (n : ℝ)) / α ≤ Real.exp (-c * (n : ℝ) / 2) := by
  have hdα : 0 < (d : ℝ) / α := div_pos (by exact_mod_cast hd) hα
  calc
    _ = ((d : ℝ) / α) * Real.exp (-c * (n : ℝ)) := by ring
    _ = Real.exp (Real.log ((d : ℝ) / α) - c * (n : ℝ)) := by
      simp only [sub_eq_add_neg, Real.exp_add, Real.exp_log hdα, neg_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end ModerateDeviations
