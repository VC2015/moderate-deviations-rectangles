import ModerateDeviations.BHStepUp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace ModerateDeviations

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The Benjamini–Hochberg false discovery proportion for a specified set of true nulls. -/
def bhFDP (q : ℝ) (nulls : Finset ι) (p : ι → ℝ) : ℝ := by
  classical
  exact ((nulls.filter (fun i => i ∈ bhRejected q p)).card : ℝ) /
    ((max (bhNumber q p) 1 : ℕ) : ℝ)

/-- The expected false discovery proportion. -/
def bhFDR (μ : Measure Ω) (q : ℝ) (nulls : Finset ι) (p : ι → Ω → ℝ) : ℝ :=
  ∫ ω, bhFDP q nulls (fun i => p i ω) ∂μ

omit [Fintype ι] in
/-- At a deterministic cutoff the expected number of false discoveries is the sum of
the null rejection probabilities. -/
theorem expectedFalseDiscoveries_eq_sum {μ : Measure Ω} [IsFiniteMeasure μ]
    (nulls : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i ∈ nulls, Measurable (p i)) (u : ℝ) :
    (∫ ω, ((nulls.filter (fun i => p i ω ≤ u)).card : ℝ) ∂μ) =
      ∑ i ∈ nulls, μ.real {ω | p i ω ≤ u} := by
  classical
  have hmeas (i : ι) (hi : i ∈ nulls) : MeasurableSet {ω | p i ω ≤ u} :=
    measurableSet_le (hp i hi) measurable_const
  have hcount : (fun ω => ((nulls.filter (fun i => p i ω ≤ u)).card : ℝ)) =
      fun ω => ∑ i ∈ nulls, {x | p i x ≤ u}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    simp only [Set.indicator, mem_setOf_eq, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hcount, integral_finset_sum _ (fun i hi => (integrable_const _).indicator (hmeas i hi))]
  exact Finset.sum_congr rfl (fun i hi => integral_indicator_one (hmeas i hi))

private theorem measurable_card_bhRejectedAt (q : ℝ) (r : ℕ) :
    Measurable (fun p : ι → ℝ => (bhRejectedAt q p r).card) := by
  classical
  have h : (fun p : ι → ℝ => (bhRejectedAt q p r).card) =
      fun p => ∑ i : ι, if p i ≤ bhThreshold ι q r then (1 : ℕ) else 0 := by
    funext p
    rw [bhRejectedAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h]
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const

theorem measurable_bhNumber (q : ℝ) : Measurable (bhNumber (ι := ι) q) := by
  have hge (r : ℕ) : MeasurableSet {p : ι → ℝ | r ≤ bhNumber q p} := by
    have heq : {p : ι → ℝ | r ≤ bhNumber q p} =
        ⋃ s : ℕ, {p : ι → ℝ | r ≤ s ∧ s ≤ (bhRejectedAt q p s).card} := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion]
      exact ⟨fun hp => ⟨bhNumber q p, hp, bhNumber_le_card_rejectedAt q p⟩,
        fun ⟨s, hs, hsp⟩ => hs.trans (le_bhNumber_of_le_card_rejectedAt hsp)⟩
    rw [heq]
    apply MeasurableSet.iUnion
    intro s
    by_cases hs : r ≤ s
    · simpa only [hs, true_and] using measurableSet_le
        (measurable_const (a := s)) (measurable_card_bhRejectedAt q s)
    · simp [hs]
  apply measurable_to_countable'
  intro r
  change MeasurableSet {p : ι → ℝ | bhNumber q p = r}
  have heq : {p : ι → ℝ | bhNumber q p = r} =
      {p : ι → ℝ | r ≤ bhNumber q p} \ {p : ι → ℝ | r + 1 ≤ bhNumber q p} := by
    ext p
    simp only [mem_diff, mem_setOf_eq]
    omega
  rw [heq]
  exact (hge r).diff (hge (r + 1))

private def bhPositiveRanks (ι : Type*) [Fintype ι] : Finset ℕ :=
  Finset.Icc 1 (Fintype.card ι)

private def bhRejectionEvent (q : ℝ) (p : ι → Ω → ℝ) (i : ι) (r : ℕ) : Set Ω :=
  {ω | i ∈ bhRejected q (fun j => p j ω) ∧ bhNumber q (fun j => p j ω) = r}

omit [MeasurableSpace Ω] in
private theorem bhFDP_eq_sum (q : ℝ) (hq : 0 ≤ q) (nulls : Finset ι)
    (p : ι → Ω → ℝ) (ω : Ω) :
    bhFDP q nulls (fun i => p i ω) =
      ∑ i ∈ nulls, ∑ r ∈ bhPositiveRanks ι,
        (bhRejectionEvent q p i r).indicator (fun _ => (r : ℝ)⁻¹) ω := by
  classical
  let pp : ι → ℝ := fun i => p i ω
  let R := bhNumber q pp
  change bhFDP q nulls pp = _
  have hcard : ((nulls.filter fun i => i ∈ bhRejected q pp).card : ℝ) =
      ∑ i ∈ nulls, if i ∈ bhRejected q pp then (1 : ℝ) else 0 := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [bhFDP, hcard, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ bhRejected q pp
  · have hR : 1 ≤ R := by
      change 1 ≤ bhNumber q pp
      rw [← card_bhRejected hq pp]
      exact Finset.card_pos.mpr ⟨i, hi⟩
    have hmem : R ∈ bhPositiveRanks ι := Finset.mem_Icc.mpr ⟨hR, bhNumber_le_card q pp⟩
    rw [Finset.sum_eq_single R]
    · rw [if_pos hi, max_eq_left hR, Set.indicator_of_mem (show ω ∈ bhRejectionEvent q p i R
        from ⟨hi, rfl⟩), one_div]
    · intro r _ hr
      exact Set.indicator_of_not_mem (fun h : ω ∈ bhRejectionEvent q p i r => hr h.2.symm) _
    · exact fun h => (h hmem).elim
  · rw [if_neg hi, zero_div]
    symm
    exact Finset.sum_eq_zero fun r _ =>
      Set.indicator_of_not_mem (fun h : ω ∈ bhRejectionEvent q p i r => hi h.1) _

section LeaveOneOut

variable [DecidableEq ι]

private def bhNumberWithout (q : ℝ) (i : ι) (s : {j : ι // j ≠ i} → ℝ) : ℕ :=
  bhNumber q (fun j => if hj : j ≠ i then s ⟨j, hj⟩ else 0)

private theorem measurable_bhNumberWithout (q : ℝ) (i : ι) :
    Measurable (bhNumberWithout q i) := by
  apply (measurable_bhNumber q).comp
  apply measurable_pi_lambda
  intro j
  by_cases hj : j ≠ i
  · simpa only [dif_pos hj] using (measurable_pi_apply (⟨j, hj⟩ : {j // j ≠ i}))
  · simpa only [dif_neg hj] using (measurable_const : Measurable (fun _ : {j // j ≠ i} → ℝ => (0 : ℝ)))

private theorem bhNumberWithout_eq_update_zero (q : ℝ) (p : ι → ℝ) (i : ι) :
    bhNumberWithout q i (fun j => p j) = bhNumber q (Function.update p i 0) := by
  unfold bhNumberWithout
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj, Function.update_of_ne]

private def bhPValueEvent (q : ℝ) (p : ι → Ω → ℝ) (i : ι) (r : ℕ) : Set Ω :=
  {ω | p i ω ≤ bhThreshold ι q r}

private def bhRankEvent (q : ℝ) (p : ι → Ω → ℝ) (i : ι) (r : ℕ) : Set Ω :=
  {ω | bhNumberWithout q i (fun j => p j ω) = r}

omit [MeasurableSpace Ω] in
private theorem bhRejectionEvent_eq_inter {q : ℝ} (hq : 0 ≤ q) (p : ι → Ω → ℝ)
    (i : ι) (hpi : ∀ ω, 0 ≤ p i ω) (r : ℕ) :
    bhRejectionEvent q p i r = bhPValueEvent q p i r ∩ bhRankEvent q p i r := by
  ext ω
  simp only [bhRejectionEvent, bhPValueEvent, bhRankEvent, mem_setOf_eq, mem_inter_iff]
  rw [bhNumberWithout_eq_update_zero q (fun j => p j ω) i]
  exact bhRejected_number_iff_update_zero hq (p := fun j => p j ω) (i := i) (hpi ω) r

private theorem measurableSet_bhRankEvent (q : ℝ) (p : ι → Ω → ℝ)
    (hp : ∀ i, Measurable (p i)) (i : ι) (r : ℕ) : MeasurableSet (bhRankEvent q p i r) :=
  ((measurable_bhNumberWithout q i).comp
    (measurable_pi_lambda _ fun j => hp j)) (measurableSet_singleton r)

omit [MeasurableSpace Ω] in
private theorem bhRankEvent_pairwiseDisjoint (q : ℝ) (p : ι → Ω → ℝ) (i : ι) :
    (↑(bhPositiveRanks ι) : Set ℕ).PairwiseDisjoint (bhRankEvent q p i) := by
  intro r _ s _ hrs
  exact Set.disjoint_left.mpr (fun _ hr hs => hrs (hr.symm.trans hs))

omit [MeasurableSpace Ω] in
private theorem biUnion_bhRankEvent (q : ℝ) (hq : 0 ≤ q) (p : ι → Ω → ℝ) (i : ι) :
    (⋃ r ∈ bhPositiveRanks ι, bhRankEvent q p i r) = univ := by
  apply Set.eq_univ_of_forall
  intro ω
  rw [mem_iUnion]
  refine ⟨bhNumberWithout q i (fun j => p j ω), mem_iUnion.mpr ⟨?_, rfl⟩⟩
  rw [bhNumberWithout_eq_update_zero q (fun j => p j ω) i, bhPositiveRanks, Finset.mem_Icc]
  refine ⟨le_bhNumber_of_le_card_rejectedAt ?_, bhNumber_le_card _ _⟩
  exact Finset.card_pos.mpr ⟨i, mem_bhRejectedAt.mpr (by
    rw [Function.update_self]
    exact div_nonneg (mul_nonneg hq (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩

private theorem measureReal_bhRejectionEvent {μ : Measure Ω} {q : ℝ} (hq : 0 ≤ q)
    {p : ι → Ω → ℝ} {i : ι} (hpi : ∀ ω, 0 ≤ p i ω)
    (hind : IndepFun (p i) (fun ω (j : {j : ι // j ≠ i}) => p j ω) μ) (r : ℕ) :
    μ.real (bhRejectionEvent q p i r) =
      μ.real (bhPValueEvent q p i r) * μ.real (bhRankEvent q p i r) := by
  rw [bhRejectionEvent_eq_inter hq p i hpi]
  have h := (hind.comp measurable_id (measurable_bhNumberWithout q i)).measure_inter_preimage_eq_mul
    (Iic (bhThreshold ι q r)) ({r} : Set ℕ) measurableSet_Iic (measurableSet_singleton r)
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

/-- The finite-sample BH FDR bound for independent null p-values with multiplicative
calibration `c` at the positive BH grid levels. Each null p-value is independent of the other
p-values jointly. -/
theorem bhFDR_le {μ : Measure Ω} [IsProbabilityMeasure μ] {q c : ℝ} (hq : 0 ≤ q)
    (nulls : Finset ι) (p : ι → Ω → ℝ) (hp : ∀ i, Measurable (p i))
    (hpos : ∀ i ∈ nulls, ∀ ω, 0 ≤ p i ω)
    (hind : ∀ i ∈ nulls, IndepFun (p i) (fun ω (j : {j : ι // j ≠ i}) => p j ω) μ)
    (hcal : ∀ i ∈ nulls, ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card ι →
      μ.real {ω | p i ω ≤ bhThreshold ι q r} ≤ c * bhThreshold ι q r) :
    bhFDR μ q nulls p ≤ (nulls.card : ℝ) * (c * q / (Fintype.card ι : ℝ)) := by
  classical
  have hmeas (i : ι) (hi : i ∈ nulls) (r : ℕ) : MeasurableSet (bhRejectionEvent q p i r) := by
    rw [bhRejectionEvent_eq_inter hq p i (hpos i hi)]
    exact (measurableSet_le (hp i) measurable_const).inter (measurableSet_bhRankEvent q p hp i r)
  have hint (i : ι) (hi : i ∈ nulls) (r : ℕ) :
      Integrable ((bhRejectionEvent q p i r).indicator (fun _ => (r : ℝ)⁻¹)) μ :=
    (integrable_const _).indicator (hmeas i hi r)
  rw [bhFDR, integral_congr_ae (Filter.Eventually.of_forall (bhFDP_eq_sum q hq nulls p)),
    integral_finset_sum _ (fun i hi => integrable_finset_sum _ (fun r _ => hint i hi r))]
  calc
    _ ≤ ∑ i ∈ nulls, (c * q / (Fintype.card ι : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [integral_finset_sum _ (fun r _ => hint i hi r)]
      have hsum : (∑ r ∈ bhPositiveRanks ι, μ.real (bhRankEvent q p i r)) = 1 := by
        rw [← measureReal_biUnion_finset (bhRankEvent_pairwiseDisjoint q p i)
          (fun r _ => measurableSet_bhRankEvent q p hp i r), biUnion_bhRankEvent q hq p i,
          measureReal_univ_eq_one]
      conv_rhs => rw [← mul_one (c * q / (Fintype.card ι : ℝ)), ← hsum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hr₀, hr₁⟩ := Finset.mem_Icc.mp hr
      have hrpos : 0 < (r : ℝ) := Nat.cast_pos.2 (Nat.zero_lt_of_lt hr₀)
      have hcancel : (c * bhThreshold ι q r) * (r : ℝ)⁻¹ =
          c * q / (Fintype.card ι : ℝ) := by
        calc
          _ = c * q * ((r : ℝ) * (r : ℝ)⁻¹) / (Fintype.card ι : ℝ) := by
            simp only [bhThreshold, div_eq_mul_inv]
            ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hrpos.ne', mul_one]
      rw [integral_indicator_const _ (hmeas i hi r), smul_eq_mul,
        measureReal_bhRejectionEvent hq (hpos i hi) (hind i hi) r, mul_right_comm, ← hcancel]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcal i hi r hr₀ hr₁) (inv_nonneg.mpr hrpos.le))
        measureReal_nonneg
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end LeaveOneOut

end ModerateDeviations
