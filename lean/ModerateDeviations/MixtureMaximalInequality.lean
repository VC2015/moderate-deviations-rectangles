import ModerateDeviations.MixtureSecondMoment

/-! The symmetric maximal inequality on the actual product laws. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Function

noncomputable section

/-- The sum of the first `k` coordinates of a finite array. -/
def mixtureInitialSum {n d : ℕ} (k : ℕ) (x : Fin n → Vector d) : Vector d :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), x i

theorem measurable_mixtureInitialSum {n d : ℕ} (k : ℕ) :
    Measurable (mixtureInitialSum (n := n) (d := d) k) :=
  Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

private def mixtureSuffixNegate {n d : ℕ} (k : ℕ) (x : Fin n → Vector d) : Fin n → Vector d :=
  fun i => if i.val < k then x i else -x i

private theorem mixtureInitialSum_suffixNegate {n d : ℕ} {l k : ℕ} (hl : l ≤ k)
    (x : Fin n → Vector d) :
    mixtureInitialSum l (mixtureSuffixNegate k x) = mixtureInitialSum l x := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact if_pos ((Finset.mem_filter.mp hi).2.trans_le hl)

private theorem mixtureTotal_add_suffixNegate {n d : ℕ} (k : ℕ) (x : Fin n → Vector d) :
    (∑ i, x i) + (∑ i, mixtureSuffixNegate k x i) = (2 : ℝ) • mixtureInitialSum k x := by
  unfold mixtureInitialSum
  rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i.val < k
  · simp [mixtureSuffixNegate, hi, two_smul]
  · simp [mixtureSuffixNegate, hi]

/-- Lévy's maximal inequality. The first-crossing sets are disjoint, and
flipping the remaining independent symmetric coordinates preserves each
first crossing and the product measure. -/
theorem symmetric_product_partialSum_tail_le {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] (hSym : ∀ i, (P i).map Neg.neg = P i) (t : ℝ) :
    (Measure.pi P).real {y | ∃ k : Fin (n + 1), t ≤ ‖mixtureInitialSum k.val y‖} ≤
      2 * (Measure.pi P).real {y | t ≤ ‖∑ i, y i‖} := by
  classical
  let μ := Measure.pi P
  let A : Set (Fin n → Vector d) := {y | t ≤ ‖∑ i, y i‖}
  let F (k : Fin (n + 1)) : Set (Fin n → Vector d) :=
    {y | t ≤ ‖mixtureInitialSum k.val y‖ ∧
      ∀ l : Fin (n + 1), l < k → ‖mixtureInitialSum l.val y‖ < t}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hF (k : Fin (n + 1)) : MeasurableSet (F k) := by
    have hSet : F k = {y | t ≤ ‖mixtureInitialSum k.val y‖} ∩
        ⋂ l : Fin (n + 1), {y | l < k → ‖mixtureInitialSum l.val y‖ < t} := by
      ext y
      simp [F]
    rw [hSet]
    apply (measurableSet_le measurable_const (measurable_mixtureInitialSum k.val).norm).inter
    refine MeasurableSet.iInter fun l => ?_
    by_cases hl : l < k
    · simpa only [hl, true_implies] using
        measurableSet_lt (measurable_mixtureInitialSum (n := n) (d := d) l.val).norm measurable_const
    · simp [hl]
  have hFDisj : Pairwise (Disjoint on F) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro y hk hl
    change t ≤ ‖mixtureInitialSum k.val y‖ ∧
      (∀ a : Fin (n + 1), a < k → ‖mixtureInitialSum a.val y‖ < t) at hk
    change t ≤ ‖mixtureInitialSum l.val y‖ ∧
      (∀ a : Fin (n + 1), a < l → ‖mixtureInitialSum a.val y‖ < t) at hl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact (not_lt_of_ge hk.1) (hl.2 k h)
    · exact (not_lt_of_ge hl.1) (hk.2 l h)
  have hCover : {y | ∃ k : Fin (n + 1), t ≤ ‖mixtureInitialSum k.val y‖} = ⋃ k, F k := by
    ext y
    constructor
    · rintro ⟨k, hk⟩
      let T := Finset.univ.filter (fun l : Fin (n + 1) => t ≤ ‖mixtureInitialSum l.val y‖)
      have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let l := T.min' hT
      refine Set.mem_iUnion.mpr ⟨l, ?_, ?_⟩
      · exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
      · intro r hr
        apply lt_of_not_ge
        intro h
        have hmem : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (not_le_of_gt hr) (Finset.min'_le T r hmem)
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      exact ⟨k, hk.1⟩
  have hMass (k : Fin (n + 1)) : μ.real (F k) ≤ 2 * μ.real (F k ∩ A) := by
    let φ := mixtureSuffixNegate (d := d) (n := n) k.val
    have hφ : MeasurePreserving φ μ μ := by
      apply measurePreserving_pi P P (f := fun i (z : Vector d) => if i.val < k.val then z else -z)
      intro i
      by_cases hi : i.val < k.val
      · simp only [hi, if_true]
        exact ⟨measurable_id, Measure.map_id⟩
      · simp only [hi, if_false]
        exact ⟨measurable_neg, hSym i⟩
    have hPrime (y : Fin n → Vector d) (hy : y ∈ F k) : φ y ∈ F k := by
      refine ⟨?_, fun l hl => ?_⟩
      · rw [show mixtureInitialSum k.val (φ y) = mixtureInitialSum k.val y from
          mixtureInitialSum_suffixNegate le_rfl y]
        exact hy.1
      · rw [show mixtureInitialSum l.val (φ y) = mixtureInitialSum l.val y from
          mixtureInitialSum_suffixNegate (show l.val ≤ k.val from hl.le) y]
        exact hy.2 l hl
    have hSub : F k ⊆ (F k ∩ A) ∪ φ ⁻¹' (F k ∩ A) := by
      intro y hy
      by_cases ha : y ∈ A
      · exact Or.inl ⟨hy, ha⟩
      · refine Or.inr ⟨hPrime y hy, ?_⟩
        change t ≤ ‖∑ i, φ y i‖
        apply le_of_not_gt
        intro hContra
        have hNorm := norm_add_le (∑ i, y i) (∑ i, φ y i)
        rw [show (∑ i, y i) + (∑ i, φ y i) = (2 : ℝ) • mixtureInitialSum k.val y from
          mixtureTotal_add_suffixNegate k.val y, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hNorm
        have hFst : ‖∑ i, y i‖ < t := lt_of_not_ge ha
        have hPref : t ≤ ‖mixtureInitialSum k.val y‖ := hy.1
        linarith only [hFst, hContra, hNorm, hPref]
    calc
      _ ≤ μ.real ((F k ∩ A) ∪ φ ⁻¹' (F k ∩ A)) := measureReal_mono hSub
      _ ≤ μ.real (F k ∩ A) + μ.real (φ ⁻¹' (F k ∩ A)) := measureReal_union_le _ _
      _ = _ := by rw [← map_measureReal_apply hφ.measurable ((hF k).inter hA), hφ.map_eq, two_mul]
  have hIntDisj : Pairwise (Disjoint on fun k => F k ∩ A) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    exact fun y hy hz => (Set.disjoint_left.mp (hFDisj hkl)) hy.1 hz.1
  rw [hCover, measureReal_iUnion_fintype hFDisj hF]
  calc
    _ ≤ ∑ k : Fin (n + 1), 2 * μ.real (F k ∩ A) := Finset.sum_le_sum (fun k _ => hMass k)
    _ = 2 * μ.real (⋃ k, F k ∩ A) := by
      rw [measureReal_iUnion_fintype hIntDisj (fun k => (hF k).inter hA), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono
      (Set.iUnion_subset (fun k => Set.inter_subset_right))) (by norm_num)

private theorem mixtureInitialSum_succ_apply {n d : ℕ} (x : Fin n → Vector d) (i : Fin n) :
    mixtureInitialSum (i.val + 1) x = mixtureInitialSum i.val x + x i := by
  unfold mixtureInitialSum
  have hSet : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Nat.lt_succ_iff, le_iff_eq_or_lt]
    exact or_congr (Fin.ext_iff.symm) Iff.rfl
  rw [hSet, Finset.sum_insert]
  · exact add_comm _ _
  · simp

private theorem symmetric_product_max_entry_tail_le {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] (hSym : ∀ i, (P i).map Neg.neg = P i) {t : ℝ} :
    (Measure.pi P).real {y | ∃ i, 2 * t ≤ ‖y i‖} ≤
      2 * (Measure.pi P).real {y | t ≤ ‖∑ i, y i‖} := by
  apply le_trans (measureReal_mono ?_) (symmetric_product_partialSum_tail_le P hSym t)
  rintro y ⟨i, hi⟩
  by_contra h
  let k : Fin (n + 1) := ⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩
  let l : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  have hk : ‖mixtureInitialSum k.val y‖ < t := lt_of_not_ge fun hh => h ⟨k, hh⟩
  have hl : ‖mixtureInitialSum l.val y‖ < t := lt_of_not_ge fun hh => h ⟨l, hh⟩
  have hEq : y i = mixtureInitialSum l.val y - mixtureInitialSum k.val y := by
    change y i = mixtureInitialSum (i.val + 1) y - mixtureInitialSum i.val y
    rw [mixtureInitialSum_succ_apply, add_sub_cancel_left]
  have hN := norm_sub_le (mixtureInitialSum l.val y) (mixtureInitialSum k.val y)
  rw [← hEq] at hN
  linarith only [hi, hk, hl, hN]

private theorem equalWeightMixture_const {E : Type*} [MeasurableSpace E] {n : ℕ} [NeZero n]
    (P : Measure E) : equalWeightMixture (fun _ : Fin n => P) = P := by
  ext s hs
  rw [equalWeightMixture_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (by simp), one_mul]

private theorem iid_pair_max_difference_tail {n d : ℕ} [NeZero n]
    (P : Measure (Vector d)) [IsProbabilityMeasure P] (t : ℝ) :
    (copyMeasure n (P.prod P)).real {y | ∃ i, 4 * t ≤ ‖(y i).1 - (y i).2‖} ≤
      4 * (copyMeasure n P).real {y | t ≤ ‖∑ i, y i‖} := by
  let Q := (P.prod P).map (fun z : Vector d × Vector d => z.1 - z.2)
  have hMeas : Measurable (fun z : Vector d × Vector d => z.1 - z.2) :=
    measurable_fst.sub measurable_snd
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map hMeas.aemeasurable
  have hSym : Q.map Neg.neg = Q := map_neg_symmetrizedLaw P
  have hTail := symmetric_product_max_entry_tail_le (fun _ : Fin n => Q) (fun _ => hSym) (t := 2 * t)
  change (copyMeasure n Q).real {y | ∃ i, 2 * (2 * t) ≤ ‖y i‖} ≤
    2 * (copyMeasure n Q).real {y | 2 * t ≤ ‖∑ i, y i‖} at hTail
  rw [show 2 * (2 * t) = 4 * t by ring] at hTail
  have hU : MeasurableSet {y : Fin n → Vector d | ∃ i, 4 * t ≤ ‖y i‖} := by
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (measurable_pi_apply i).norm)
  have hV : MeasurableSet {y : Fin n → Vector d | 2 * t ≤ ‖∑ i, y i‖} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hMapMeas : Measurable (fun z : Fin n → Vector d × Vector d => fun i => (z i).1 - (z i).2) :=
    measurable_pi_iff.mpr (fun i => hMeas.comp (measurable_pi_apply i))
  unfold Q at hTail
  rw [← map_copyMeasure_coordwise _ n hMeas, map_measureReal_apply hMapMeas hU,
    map_measureReal_apply hMapMeas hV] at hTail
  have hDiff := sameLabelPairedMixture_diff_tail_le (fun _ : Fin n => P) (2 * t)
  unfold sameLabelPairedMixture at hDiff
  rw [equalWeightMixture_const, equalWeightMixture_const, show 2 * t / 2 = t by ring] at hDiff
  exact hTail.trans ((mul_le_mul_of_nonneg_left hDiff (by norm_num)).trans_eq (by ring))

private theorem exists_section_real_le_prod {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {A : Set (E × E)} (hA : MeasurableSet A) :
    ∃ a : E, P.real {x | (x, a) ∈ A} ≤ (P.prod P).real A := by
  let p := (P.prod P).real A
  let f : E × E → ℝ := A.indicator (fun _ => 1)
  let g (a : E) := P.real {x | (x, a) ∈ A}
  have hF : Integrable f (P.prod P) := (integrable_const _).indicator hA
  have hInt : (∫ z, f z ∂P.prod P) = p := by
    simp [f, p, integral_indicator hA, setIntegral_const, smul_eq_mul]
  have hSec (a : E) : (∫ x, f (x, a) ∂P) = g a := by
    let S : Set E := {x | (x, a) ∈ A}
    have hS : MeasurableSet S := ((measurable_id.prodMk measurable_const) hA)
    have hEq : (fun x => f (x, a)) = S.indicator (fun _ => (1 : ℝ)) := by rfl
    rw [hEq, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hGi : Integrable g P := by
    have h := hF.integral_prod_right (μ := P)
    simpa only [hSec] using h
  have hG : (∫ x, g x ∂P) = p := by
    have h := integral_prod_symm f hF
    rw [hInt] at h
    simpa only [hSec] using h.symm
  by_contra! h
  have hPos (x : E) : 0 < g x - p := sub_pos.mpr (h x)
  have hPosInt : 0 < ∫ x, g x - p ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hPos x).le)
      (hGi.sub (integrable_const _))).mpr
    rw [show Function.support (fun x => g x - p) = Set.univ from
      Set.eq_univ_of_forall (fun x => (hPos x).ne')]
    simp
  rw [integral_sub hGi (integrable_const _), hG, integral_const, measureReal_univ_eq_one,
    one_smul, sub_self] at hPosInt
  exact (lt_irrefl _ hPosInt)

set_option maxHeartbeats 600000 in
/-- The iid maximum-entry comparison needed in MSP. Symmetrization and
Lévy's inequality control pair differences. A section of the product law
then selects a center around which every original entry is usually close. -/
theorem iidMaximumEntryInput_sixteen : IidMaximumEntryInput 16 := by
  classical
  intro n d _ P _ t ht
  let ν := copyMeasure n P
  let q := ν.real {y | t ≤ ‖∑ i, y i‖}
  let D : Set (Vector d × Vector d) := {z | 4 * t ≤ ‖z.1 - z.2‖}
  let p := (P.prod P).real D
  change ν.real {y | ∃ i, 2 * 16 * t ≤ ‖y i‖} ≤ 16 * q
  by_cases hq : 1 / 16 ≤ q
  · exact measureReal_le_one.trans (by linarith only [hq])
  have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm
  have hPair := iid_pair_max_difference_tail (n := n) P t
  change (copyMeasure n (P.prod P)).real {y | ∃ i, y i ∈ D} ≤ 4 * q at hPair
  rw [copyMeasure_real_hit _ _ hD] at hPair
  change 1 - (1 - p) ^ n ≤ 4 * q at hPair
  have hNp : (n : ℝ) * p ≤ 8 * q := by
    have h := bernoulli_expectedCount_le_twice_hit (p := p) measureReal_nonneg
      measureReal_le_one n (hPair.trans (by linarith only [lt_of_not_ge hq]))
    exact h.trans ((mul_le_mul_of_nonneg_left hPair (by norm_num)).trans_eq (by ring))
  obtain ⟨a, ha⟩ := exists_section_real_le_prod P hD
  let A : Set (Vector d) := {x | 4 * t ≤ ‖x - a‖}
  let Bad : Set (Fin n → Vector d) := {y | ∃ i, y i ∈ A}
  let Tail : Set (Fin n → Vector d) := {y | t ≤ ‖∑ i, y i‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_id.sub_const a).norm
  have hBad : ν.real Bad ≤ 8 * q := by
    have hSet : Bad = ⋃ i : Fin n, (fun y : Fin n → Vector d => y i) ⁻¹' A := by
      ext y
      simp [Bad]
    have hProb (i : Fin n) : ν.real ((fun y : Fin n → Vector d => y i) ⁻¹' A) = P.real A := by
      rw [← map_measureReal_apply (measurable_pi_apply i) hA]
      exact congrArg (fun M : Measure (Vector d) => M.real A) (map_copy_eval n P i)
    rw [hSet]
    calc
      _ ≤ ∑ i : Fin n, ν.real ((fun y : Fin n → Vector d => y i) ⁻¹' A) := measureReal_iUnion_fintype_le _
      _ = (n : ℝ) * P.real A := by simp [hProb, nsmul_eq_mul]
      _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
      _ ≤ _ := hNp
  have hGood : (Bad ∪ Tail)ᶜ.Nonempty := by
    by_contra! hNo
    have hUniv : Bad ∪ Tail = Set.univ := by
      ext y
      have hy : y ∉ (Bad ∪ Tail)ᶜ := by simp [hNo]
      exact iff_true_intro (not_not.mp hy)
    have hUpper := (measureReal_union_le (μ := ν) Bad Tail).trans (add_le_add_right hBad (ν.real Tail))
    rw [hUniv, measureReal_univ_eq_one] at hUpper
    change (1 : ℝ) ≤ 8 * q + q at hUpper
    linarith only [hUpper, lt_of_not_ge hq]
  obtain ⟨y, hy⟩ := hGood
  have hyB (i : Fin n) : ‖y i - a‖ ≤ 4 * t := (lt_of_not_ge
    (fun h => hy (Or.inl ⟨i, h⟩))).le
  have hyT : ‖∑ i, y i‖ ≤ t := (lt_of_not_ge (fun h => hy (Or.inr h))).le
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hCenter : ‖a‖ ≤ 5 * t := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = ‖(∑ _i : Fin n, a)‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
          Real.norm_of_nonneg hn.le]
      _ ≤ ‖∑ i, y i‖ + ‖∑ i, (y i - a)‖ := by
        have hh := norm_sub_le (∑ i, y i) (∑ i, (y i - a))
        rw [Finset.sum_sub_distrib, sub_sub_cancel] at hh
        simpa only [Finset.sum_sub_distrib] using hh
      _ ≤ t + ∑ _i : Fin n, 4 * t := add_le_add hyT
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hyB i)))
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hn₁ ht.le]
  have hSub : {y : Fin n → Vector d | ∃ i, 2 * 16 * t ≤ ‖y i‖} ⊆ Bad := by
    rintro x ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change 4 * t ≤ ‖x i - a‖
    apply le_of_not_gt
    intro h
    have hnorm : ‖x i‖ ≤ ‖x i - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x i - a) a
    linarith only [hi, h, hnorm, hCenter, ht]
  exact ((measureReal_mono hSub).trans hBad).trans
    (mul_le_mul_of_nonneg_right (by norm_num) measureReal_nonneg)

/-- The comparison now requires the symmetric regular-covering estimate
and the bounded iid L¹/L² moment estimate. -/
theorem montgomerySmithPrussInput_of_symmetric_and_moments {A B : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B)
    (hPruss : PrussSymmetricMixtureInput) (hL₁ : IidClippedNormMomentInput A B) :
    ∃ D : ℝ, MontgomerySmithPrussInput D :=
  montgomerySmithPrussInput_of_symmetric_iid_estimates (by norm_num) hA hB
    hPruss iidMaximumEntryInput_sixteen hL₁

end

end ModerateDeviations
