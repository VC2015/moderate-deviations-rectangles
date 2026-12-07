import ModerateDeviations.MixtureMaximalInequality
import Mathlib.Analysis.Convex.Integral

/-! Bounded symmetric sum tails and the iid norm moment estimate. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Function ENNReal

noncomputable section

private def firstCrossing {n d : ℕ} (t : ℝ) (k : Fin (n + 1)) :
    Set (Fin n → Vector d) :=
  {x | t ≤ ‖mixtureInitialSum k.val x‖ ∧
    ∀ l : Fin (n + 1), l < k → ‖mixtureInitialSum l.val x‖ < t}

private theorem measurableSet_firstCrossing {n d : ℕ} (t : ℝ) (k : Fin (n + 1)) :
    MeasurableSet (firstCrossing (d := d) t k) := by
  have hSet : firstCrossing (d := d) t k =
      {x | t ≤ ‖mixtureInitialSum k.val x‖} ∩
        ⋂ l : Fin (n + 1), {x | l < k → ‖mixtureInitialSum l.val x‖ < t} := by
    ext x
    simp [firstCrossing]
  rw [hSet]
  apply (measurableSet_le measurable_const (measurable_mixtureInitialSum k.val).norm).inter
  refine MeasurableSet.iInter fun l => ?_
  by_cases hl : l < k
  · simpa only [hl, true_implies] using
      measurableSet_lt (measurable_mixtureInitialSum (n := n) (d := d) l.val).norm measurable_const
  · simp [hl]

private theorem firstCrossing_disjoint {n d : ℕ} (t : ℝ) :
    Pairwise (Disjoint on firstCrossing (n := n) (d := d) t) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hk hl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact (not_lt_of_ge hk.1) (hl.2 k h)
  · exact (not_lt_of_ge hl.1) (hk.2 l h)

private theorem iUnion_firstCrossing {n d : ℕ} (t : ℝ) :
    (⋃ k, firstCrossing (n := n) (d := d) t k) =
      {x | ∃ k : Fin (n + 1), t ≤ ‖mixtureInitialSum k.val x‖} := by
  classical
  ext x
  constructor
  · rintro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨k, hk.1⟩
  · rintro ⟨k, hk⟩
    let T := Finset.univ.filter (fun l : Fin (n + 1) => t ≤ ‖mixtureInitialSum l.val x‖)
    have hT : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let l := T.min' hT
    refine Set.mem_iUnion.mpr ⟨l, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    · intro r hr
      apply lt_of_not_ge
      intro h
      have hmem : r ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact (not_le_of_gt hr) (Finset.min'_le T r hmem)

private def suffixSum {n d : ℕ} (k : ℕ) (x : Fin n → Vector d) : Vector d :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), x i

private theorem initialSum_add_suffixSum {n d : ℕ} (k : ℕ) (x : Fin n → Vector d) :
    mixtureInitialSum k x + suffixSum k x = ∑ i, x i := by
  classical
  have hSet : (Finset.univ.filter (fun i : Fin n => i.val < k))ᶜ =
      Finset.univ.filter (fun i : Fin n => k ≤ i.val) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [mixtureInitialSum, suffixSum, ← hSet, Finset.sum_add_sum_compl]

private theorem mixtureInitialSum_at_size {n d : ℕ} (x : Fin n → Vector d) :
    mixtureInitialSum n x = ∑ i, x i := by
  unfold mixtureInitialSum
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]

private theorem mixtureInitialSum_step {n d : ℕ} (x : Fin n → Vector d) (i : Fin n) :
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

private theorem suffix_tail_le_twice_total {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] (hSym : ∀ i, (P i).map Neg.neg = P i) (k : ℕ) (t : ℝ) :
    (Measure.pi P).real {x | t ≤ ‖suffixSum k x‖} ≤
      2 * (Measure.pi P).real {x | t ≤ ‖∑ i, x i‖} := by
  classical
  let μ := Measure.pi P
  let A : Set (Fin n → Vector d) := {x | t ≤ ‖∑ i, x i‖}
  let φ (x : Fin n → Vector d) (i : Fin n) := if i.val < k then -x i else x i
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hφ : MeasurePreserving φ μ μ := by
    apply measurePreserving_pi P P (f := fun i (z : Vector d) => if i.val < k then -z else z)
    intro i
    by_cases hi : i.val < k
    · simp only [hi, if_true]
      exact ⟨measurable_neg, hSym i⟩
    · simp only [hi, if_false]
      exact ⟨measurable_id, Measure.map_id⟩
  have hEq (x : Fin n → Vector d) :
      (∑ i, x i) + (∑ i, φ x i) = (2 : ℝ) • suffixSum k x := by
    unfold suffixSum
    rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.val < k
    · simp [φ, hi, not_le_of_gt hi]
    · simp [φ, hi, le_of_not_gt hi, two_smul]
  have hSub : {x | t ≤ ‖suffixSum k x‖} ⊆ A ∪ φ ⁻¹' A := by
    intro x hx
    by_contra hn
    have h₁ : ‖∑ i, x i‖ < t := lt_of_not_ge fun hh => hn (Or.inl hh)
    have h₂ : ‖∑ i, φ x i‖ < t := lt_of_not_ge fun hh => hn (Or.inr hh)
    have hNorm := norm_add_le (∑ i, x i) (∑ i, φ x i)
    rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hNorm
    change t ≤ ‖suffixSum k x‖ at hx
    linarith only [h₁, h₂, hNorm, hx]
  calc
    _ ≤ μ.real (A ∪ φ ⁻¹' A) := measureReal_mono hSub
    _ ≤ μ.real A + μ.real (φ ⁻¹' A) := measureReal_union_le _ _
    _ = _ := by rw [← map_measureReal_apply hφ.measurable hA, hφ.map_eq, two_mul]

private theorem firstCrossing_inter_suffix_tail {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] (k : Fin (n + 1)) (t : ℝ) :
    let μ := Measure.pi P
    let A := {x | t ≤ ‖suffixSum k.val x‖}
    μ.real (firstCrossing t k ∩ A) = μ.real (firstCrossing t k) * μ.real A := by
  classical
  let μ := Measure.pi P
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k.val)
  let l : (Fin n → Vector d) → (s → Vector d) := fun x i => x i
  let r : (Fin n → Vector d) → ((sᶜ : Finset (Fin n)) → Vector d) := fun x i => x i
  let extend (s' : Finset (Fin n)) (y : s' → Vector d) (i : Fin n) : Vector d :=
    if hi : i ∈ s' then y ⟨i, hi⟩ else 0
  have hm (s' : Finset (Fin n)) : Measurable (extend s') := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ s'
    · simp only [extend, dif_pos hi]
      exact measurable_pi_apply (⟨i, hi⟩ : ↥s')
    · simp only [extend, dif_neg hi]
      exact measurable_const
  have hPrefix {j : ℕ} (hj : j ≤ k.val) (x : Fin n → Vector d) :
      mixtureInitialSum j (extend s (l x)) = mixtureInitialSum j x := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have his : i ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hj⟩
    exact dif_pos his
  have hSuffix (x : Fin n → Vector d) :
      suffixSum k.val (extend sᶜ (r x)) = suffixSum k.val x := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have his : i ∈ sᶜ := by
      simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact (Finset.mem_filter.mp hi).2
    exact dif_pos his
  let A : Set (Fin n → Vector d) := {x | t ≤ ‖suffixSum k.val x‖}
  let B : Set (s → Vector d) := (extend s) ⁻¹' firstCrossing t k
  let C : Set ((sᶜ : Finset (Fin n)) → Vector d) := (extend sᶜ) ⁻¹' A
  have hB : MeasurableSet B := (measurableSet_firstCrossing t k).preimage (hm s)
  have hC : MeasurableSet C := (measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm).preimage (hm sᶜ)
  have hEqB : l ⁻¹' B = firstCrossing t k := by
    ext x
    change (t ≤ ‖mixtureInitialSum k.val (extend s (l x))‖ ∧
      (∀ j : Fin (n + 1), j < k → ‖mixtureInitialSum j.val (extend s (l x))‖ < t)) ↔
      (t ≤ ‖mixtureInitialSum k.val x‖ ∧
        (∀ j : Fin (n + 1), j < k → ‖mixtureInitialSum j.val x‖ < t))
    rw [hPrefix le_rfl x]
    exact and_congr_right (fun _ => forall_congr' (fun j => imp_congr_right
      (fun hj => by rw [hPrefix (show j.val ≤ k.val from hj.le) x])))
  have hEqC : r ⁻¹' C = A := by
    ext x
    change (t ≤ ‖suffixSum k.val (extend sᶜ (r x))‖) ↔ t ≤ ‖suffixSum k.val x‖
    rw [hSuffix]
  have hInd : iIndepFun (fun (i : Fin n) (x : Fin n → Vector d) => x i) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
    change μ.map id = _
    rw [Measure.map_id]
    have hEval (i : Fin n) : μ.map (fun x : Fin n → Vector d => x i) = P i := by
      apply Measure.ext
      intro B hB
      rw [Measure.map_apply (measurable_pi_apply i) hB]
      let sides : Fin n → Set (Vector d) := Function.update (fun _ => Set.univ) i B
      have hbox : (fun x : Fin n → Vector d => x i) ⁻¹' B = Set.univ.pi sides := by
        ext x
        constructor
        · intro hx
          apply Set.mem_univ_pi.mpr
          intro j
          by_cases hj : j = i
          · subst j
            simpa [sides] using hx
          · simp [sides, hj]
        · intro hx
          simpa [sides] using (Set.mem_univ_pi.mp hx i)
      rw [hbox]
      unfold μ
      rw [Measure.pi_pi]
      calc
        _ = ∏ j : Fin n, if j = i then P i B else 1 := by
          refine Finset.prod_congr rfl (fun j _ => ?_)
          by_cases hj : j = i <;> simp [sides, hj]
        _ = _ := Fintype.prod_ite_eq' i (fun _ => P i B)
    simp only [hEval]
    rfl
  have hSep : IndepFun l r μ := iIndepFun.indepFun_finset s sᶜ
    (Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj hi) hInd measurable_pi_apply
  have hProd := hSep.measure_inter_preimage_eq_mul B C hB hC
  rw [hEqB, hEqC] at hProd
  change μ.real (firstCrossing t k ∩ A) = μ.real (firstCrossing t k) * μ.real A
  simp only [measureReal_def, hProd, ENNReal.toReal_mul]

set_option maxHeartbeats 500000 in
/-- A bounded symmetric array satisfies the Hoffmann--Jørgensen tail step:
the tail at three times the level is bounded by four times the square of
the tail at that level. -/
theorem bounded_symmetric_product_triple_tail {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] (hSym : ∀ i, (P i).map Neg.neg = P i)
    {L t : ℝ} (ht : 0 < t) (hL : L ≤ t)
    (hBound : ∀ᵐ x ∂Measure.pi P, ∀ i, ‖x i‖ ≤ L) :
    (Measure.pi P).real {x | 3 * t ≤ ‖∑ i, x i‖} ≤
      4 * ((Measure.pi P).real {x | t ≤ ‖∑ i, x i‖}) ^ 2 := by
  classical
  let μ := Measure.pi P
  let T : Set (Fin n → Vector d) := {x | t ≤ ‖∑ i, x i‖}
  let U : Set (Fin n → Vector d) := {x | 3 * t ≤ ‖∑ i, x i‖}
  let p := μ.real T
  let A (k : Fin (n + 1)) : Set (Fin n → Vector d) := {x | t ≤ ‖suffixSum k.val x‖}
  have hCover : ∀ᵐ x ∂μ, x ∈ U → x ∈ ⋃ k, firstCrossing t k ∩ A k := by
    filter_upwards [hBound] with x hb hx
    have hSmall : x ∈ ⋃ k, firstCrossing t k := by
      rw [iUnion_firstCrossing]
      refine ⟨⟨n, Nat.lt_succ_self _⟩, ?_⟩
      change t ≤ ‖mixtureInitialSum n x‖
      rw [mixtureInitialSum_at_size]
      exact (show t ≤ 3 * t by linarith only [ht]).trans hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hSmall
    refine Set.mem_iUnion.mpr ⟨k, hk, ?_⟩
    have hkPos : 0 < k.val := by
      by_contra! hZero
      have hZero' : k.val = 0 := Nat.eq_zero_of_not_pos (not_lt_of_ge hZero)
      have h : t ≤ ‖mixtureInitialSum k.val x‖ := hk.1
      simp [hZero', mixtureInitialSum] at h
      exact not_le_of_gt ht h
    have hiLt : k.val - 1 < n := by omega
    let i : Fin n := ⟨k.val - 1, hiLt⟩
    let j : Fin (n + 1) := ⟨i.val, hiLt.trans (Nat.lt_succ_self n)⟩
    have hprev : ‖mixtureInitialSum i.val x‖ < t := hk.2 j (by
      change i.val < k.val
      dsimp only [i]
      omega)
    have hStep : mixtureInitialSum k.val x = mixtureInitialSum i.val x + x i := by
      rw [show k.val = i.val + 1 by dsimp only [i]; omega, mixtureInitialSum_step]
    have hPrefix : ‖mixtureInitialSum k.val x‖ < t + L := by
      rw [hStep]
      exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hprev (hb i))
    have hTotal : ‖∑ i, x i‖ ≤ ‖mixtureInitialSum k.val x‖ + ‖suffixSum k.val x‖ :=
      (initialSum_add_suffixSum k.val x) ▸ norm_add_le _ _
    change t ≤ ‖suffixSum k.val x‖
    change 3 * t ≤ ‖∑ i, x i‖ at hx
    linarith only [hTotal, hPrefix, hx, hL]
  have hU : μ.real U ≤ μ.real (⋃ k, firstCrossing t k ∩ A k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hCover)
  have hMass (k) : μ.real (firstCrossing t k ∩ A k) ≤ (2 * p) * μ.real (firstCrossing t k) := by
    rw [firstCrossing_inter_suffix_tail, mul_comm (μ.real (firstCrossing t k))]
    exact mul_le_mul_of_nonneg_right (suffix_tail_le_twice_total P hSym k.val t) measureReal_nonneg
  have hA (k : Fin (n + 1)) : MeasurableSet (A k) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hSep : Pairwise (Disjoint on fun k => firstCrossing (d := d) t k ∩ A k) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun x hx hy => (Set.disjoint_left.mp (firstCrossing_disjoint t hkl))
      hx.1 hy.1
  rw [measureReal_iUnion_fintype hSep (fun k => (measurableSet_firstCrossing _ _).inter (hA k))] at hU
  calc
    _ ≤ ∑ k : Fin (n + 1), μ.real (firstCrossing t k ∩ A k) := hU
    _ ≤ ∑ k : Fin (n + 1), (2 * p) * μ.real (firstCrossing t k) :=
      Finset.sum_le_sum fun k _ => hMass k
    _ = (2 * p) * μ.real {x | ∃ k : Fin (n + 1), t ≤ ‖mixtureInitialSum k.val x‖} := by
      rw [← Finset.mul_sum, ← measureReal_iUnion_fintype (firstCrossing_disjoint t)
        (measurableSet_firstCrossing t), iUnion_firstCrossing]
    _ ≤ (2 * p) * (2 * p) := mul_le_mul_of_nonneg_left
      (symmetric_product_partialSum_tail_le P hSym t) (by unfold p; positivity)
    _ = _ := by unfold p; ring

private theorem integral_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfI : Integrable f μ) (hgI : Integrable g μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) {b : ℝ} (hb : 0 ≤ b)
    (hTail : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ f x} ≤ b * μ.real {x | t ≤ g x}) :
    (∫ x, f x ∂μ) ≤ b * ∫ x, g x ∂μ := by
  have hLayer := lintegral_eq_lintegral_meas_le μ (ae_of_all _ hf₀) hf.aemeasurable
  have hLayer' := lintegral_eq_lintegral_meas_le μ (ae_of_all _ hg₀) hg.aemeasurable
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    rw [hLayer, hLayer', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hh := ENNReal.ofReal_le_ofReal (hTail t ht)
    simpa only [measureReal_def, ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  rw [← ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ hf₀),
    ← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg₀), ← ENNReal.ofReal_mul hb] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (integral_nonneg hg₀))).mp h

/-- The triple-tail recursion controls the L² norm in terms of the
first moment and the point from which the recursion holds. -/
theorem sqrt_integral_sq_le_of_triple_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hMeas : Measurable f) (hNonneg : ∀ x, 0 ≤ f x) (hF : MemLp f 2 μ)
    {L : ℝ} (hL : 0 ≤ L)
    (hRec : ∀ r : ℝ, 0 < r → L ≤ r →
      μ.real {x | 3 * r ≤ f x} ≤ 4 * (μ.real {x | r ≤ f x}) ^ 2) :
    Real.sqrt (∫ x, (f x) ^ 2 ∂μ) ≤ 5 * (L + 72 * ∫ x, f x ∂μ) := by
  let m := ∫ x, f x ∂μ
  let q := ∫ x, (f x) ^ 2 ∂μ
  let T := L + 72 * m
  have hm : 0 ≤ m := integral_nonneg hNonneg
  have hq : 0 ≤ q := integral_nonneg (fun _ => sq_nonneg _)
  have hFi : Integrable f μ := hF.integrable (by norm_num)
  have hFsq : Integrable (fun x => (f x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mp hF
  rcases hm.eq_or_lt with hZero | hPos
  · have hae := (integral_eq_zero_iff_of_nonneg hNonneg hFi).mp hZero.symm
    have hqZ : q = 0 := by
      unfold q
      rw [show (∫ x, f x ^ 2 ∂μ) = ∫ _ : Ω, (0 : ℝ) ∂μ from integral_congr_ae (by
        filter_upwards [hae] with x hx
        change f x = 0 at hx
        simp [hx]), integral_zero]
    change Real.sqrt q ≤ 5 * T
    rw [hqZ, Real.sqrt_zero]
    unfold T
    positivity
  have hT : 0 < T := by unfold T; positivity
  let w := fun x => max ((f x) ^ 2 / 9 - T ^ 2) 0
  have hW₀ (x : Ω) : 0 ≤ w x := le_max_right _ _
  have hWm : Measurable w := ((hMeas.pow_const 2).div_const 9 |>.sub_const _).max measurable_const
  have hWi : Integrable w μ := hFsq.mono' hWm.aestronglyMeasurable (ae_of_all μ fun x => by
    rw [Real.norm_of_nonneg (hW₀ x)]
    unfold w
    refine max_le ?_ (sq_nonneg _)
    have hh : (f x) ^ 2 / 9 ≤ (f x) ^ 2 := div_le_self (sq_nonneg _) (by norm_num)
    exact (sub_le_self _ (sq_nonneg _)).trans hh)
  have hWtail (s : ℝ) (hs : 0 < s) : μ.real {x | s ≤ w x} ≤
      (1 / 18 : ℝ) * μ.real {x | s ≤ (f x) ^ 2} := by
    let r := Real.sqrt (T ^ 2 + s)
    have hrT : T ≤ r := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hs.le)
    have hr : 0 < r := hT.trans_le hrT
    have hLr : L ≤ r := (le_add_of_nonneg_right (mul_nonneg (by norm_num) hm)).trans hrT
    let p := μ.real {x | r ≤ f x}
    have hp₀ : 0 ≤ p := measureReal_nonneg
    have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hNonneg) hFi r
    have hp : p ≤ 1 / 72 := by
      have hmp : p ≤ m / r := (le_div_iff₀ hr).mpr (by
        rw [mul_comm]
        exact hMark)
      have ht : 72 * m ≤ r := (le_add_of_nonneg_left hL).trans hrT
      exact hmp.trans ((div_le_iff₀ hr).mpr (by linarith only [ht]))
    have hSquare : 4 * p ^ 2 ≤ (1 / 18 : ℝ) * p := by
      have hh := mul_le_mul_of_nonneg_left hp hp₀
      nlinarith only [hh]
    have hSubset : {x | s ≤ w x} ⊆ {x | 3 * r ≤ f x} := by
      intro x hx
      change s ≤ max ((f x) ^ 2 / 9 - T ^ 2) 0 at hx
      have hx' := (le_max_iff.mp hx).resolve_right (not_le_of_gt hs)
      change 3 * r ≤ f x
      apply (sq_le_sq₀ (by positivity) (hNonneg x)).mp
      rw [mul_pow, show r ^ 2 = T ^ 2 + s from Real.sq_sqrt (by positivity)]
      have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 9)).mp
        (show T ^ 2 + s ≤ (f x) ^ 2 / 9 by linarith only [hx'])
      simpa only [show (3 : ℝ) ^ (2 : ℕ) = 9 by norm_num, mul_comm (T ^ 2 + s) (9 : ℝ)] using h
    have hSubset' : {x | r ≤ f x} ⊆ {x | s ≤ (f x) ^ 2} := by
      intro x hx
      have hh := pow_le_pow_left₀ hr.le hx 2
      rw [show r ^ 2 = T ^ 2 + s from Real.sq_sqrt (by positivity)] at hh
      exact (le_add_of_nonneg_left (sq_nonneg T)).trans hh
    exact ((measureReal_mono hSubset).trans (hRec r hr hLr)).trans
      (hSquare.trans (mul_le_mul_of_nonneg_left (measureReal_mono hSubset') (by norm_num)))
  have hWiBound := integral_le_of_tail_bound hWm (hMeas.pow_const 2) hWi hFsq hW₀
    (fun _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 18) hWtail
  have hEstimate : q ≤ 9 * T ^ 2 + 9 * ∫ x, w x ∂μ := by
    calc
      _ ≤ ∫ x, 9 * T ^ 2 + 9 * w x ∂μ := by
        apply integral_mono hFsq ((integrable_const _).add (hWi.const_mul _))
        intro x
        have hh : (f x) ^ 2 / 9 - T ^ 2 ≤ w x := le_max_left _ _
        change (f x) ^ 2 ≤ 9 * T ^ 2 + 9 * w x
        have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).mp
          (show (f x) ^ 2 / 9 ≤ T ^ 2 + w x by linarith only [hh])
        linarith only [h]
      _ = _ := by
        rw [integral_add (integrable_const _) (hWi.const_mul _), integral_const,
          measureReal_univ_eq_one, one_smul, integral_const_mul]
  have hEstimate' : q ≤ 18 * T ^ 2 := by
    change (∫ x, w x ∂μ) ≤ (1 / 18 : ℝ) * q at hWiBound
    linarith only [hWiBound, hEstimate]
  change Real.sqrt q ≤ 5 * T
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith only [hEstimate', sq_nonneg T]

private theorem sq_norm_integral_le_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {f : Ω → Vector d} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hh := norm_integral_le_integral_norm (μ := μ) f
  have hLp : MemLp (fun x => ‖f x‖) 2 μ := hf.norm
  have hSq : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
    (ae_of_all μ (fun x => show ‖f x‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _))
    (hLp.integrable (by norm_num)) hSq
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans hJ

set_option maxHeartbeats 700000 in
/-- The bounded iid norm moment comparison used in MSP. The iid clipped
sum is symmetrized with an independent copy to use the triple-tail recursion. -/
theorem iidClippedNormMomentInput_one_div_two_thousand : IidClippedNormMomentInput (1 / 2000) 1 := by
  classical
  intro n d _ P _ L hL
  let E := Vector d
  let clip := mixtureNormTruncation (d := d) L
  let ν := copyMeasure n P
  let μ := ν.prod ν
  let S (x : Fin n → E) := ∑ i, clip (x i)
  let m := ∫ x, ‖S x‖ ∂ν
  let q := ∫ x, ‖S x‖ ^ 2 ∂ν
  let D (z : (Fin n → E) × (Fin n → E)) := S z.1 - S z.2
  let mD := ∫ z, ‖D z‖ ∂μ
  let qD := ∫ z, ‖D z‖ ^ 2 ∂μ
  let h (z : E × E) := clip z.1 - clip z.2
  let R := (P.prod P).map h
  let ρ := copyMeasure n R
  let K := (n : ℝ) * L
  have hClip : Measurable clip := measurable_mixtureNormTruncation L
  have hClipB (x : E) : ‖clip x‖ ≤ L := by
    unfold clip mixtureNormTruncation
    split_ifs with hx
    · exact hx.le
    · simpa only [norm_zero] using hL
  have hMeas : Measurable h := (hClip.comp measurable_fst).sub (hClip.comp measurable_snd)
  letI : IsProbabilityMeasure R := isProbabilityMeasure_map hMeas.aemeasurable
  have hS (x : Fin n → E) : ‖S x‖ ≤ K := norm_sum_mixtureNormTruncation_le hL x
  have hSm : Measurable S := Finset.measurable_sum _ (fun _ _ => hClip.comp (measurable_pi_apply _))
  have hSLp : MemLp S 2 ν :=
    MemLp.of_bound hSm.aestronglyMeasurable K (ae_of_all ν hS)
  have hDm : Measurable D := (hSm.comp measurable_fst).sub (hSm.comp measurable_snd)
  have hDB (z : (Fin n → E) × (Fin n → E)) : ‖D z‖ ≤ 2 * K :=
    (norm_sub_le (S z.1) (S z.2)).trans (add_le_add (hS z.1) (hS z.2) |>.trans_eq (by ring))
  have hDLp : MemLp D 2 μ :=
    MemLp.of_bound hDm.aestronglyMeasurable (2 * K) (ae_of_all μ hDB)
  have hm : 0 ≤ m := integral_nonneg (fun _ => norm_nonneg _)
  have hq : 0 ≤ q := integral_nonneg (fun _ => sq_nonneg _)
  have hqD : 0 ≤ qD := integral_nonneg (fun _ => sq_nonneg _)
  have hSym : R.map Neg.neg = R := by
    let sub : E × E → E := fun z => z.1 - z.2
    have hMap : R = ((P.map clip).prod (P.map clip)).map sub := by
      unfold R
      rw [Measure.map_prod_map P P hClip hClip,
        Measure.map_map (measurable_fst.sub measurable_snd) (hClip.prodMap hClip)]
      rfl
    letI : IsProbabilityMeasure (P.map clip) := isProbabilityMeasure_map hClip.aemeasurable
    rw [hMap]
    exact map_neg_symmetrizedLaw (P.map clip)
  have hRbound : ∀ᵐ z ∂R, ‖z‖ ≤ 2 * L := by
    unfold R
    rw [ae_map_iff hMeas.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    exact ae_of_all _ fun z =>
      (norm_sub_le (clip z.1) (clip z.2)).trans
        ((add_le_add (hClipB z.1) (hClipB z.2)).trans_eq (by ring))
  have hρbound : ∀ᵐ z ∂ρ, ∀ i, ‖z i‖ ≤ 2 * L := by
    apply ae_all_iff.mpr
    intro i
    have hEq : ρ.map (fun z : Fin n → E => z i) = R := map_copy_eval n R i
    have hAE : ∀ᵐ z ∂ρ.map (fun z : Fin n → E => z i), ‖z‖ ≤ 2 * L := hEq.symm ▸ hRbound
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mp hAE
  let Φ (z : (Fin n → E) × (Fin n → E)) (i : Fin n) := h (z.1 i, z.2 i)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr (fun i => hMeas.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hLaw : μ.map Φ = ρ := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
    have he := (measurePreserving_arrowProdEquivProdArrow E E (Fin n)
      (fun _ => P) (fun _ => P)).map_eq
    change (copyMeasure n (P.prod P)).map e = μ at he
    rw [← he, Measure.map_map hΦ e.measurable]
    exact map_copyMeasure_coordwise (P.prod P) n hMeas
  have hSum (g : E → ℝ) (hg : Measurable g) :
      (∫ z, g (D z) ∂μ) = ∫ y, g (∑ i, y i) ∂ρ := by
    have hgm : Measurable (fun y : Fin n → E => g (∑ i, y i)) :=
      hg.comp (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
    rw [← hLaw, integral_map hΦ.aemeasurable hgm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ (fun z => ?_))
    dsimp only [D, Φ, S, h]
    rw [Finset.sum_sub_distrib]
  let f (y : Fin n → E) := ‖∑ i, y i‖
  have hfm : Measurable f := (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hfLp : MemLp f 2 ρ := MemLp.of_bound hfm.aestronglyMeasurable ((n : ℝ) * (2 * L))
    (hρbound.mono fun y hy => by
      change ‖‖∑ i, y i‖‖ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc
        _ ≤ ∑ i, ‖y i‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, 2 * L := Finset.sum_le_sum (fun i _ => hy i)
        _ = _ := by simp [nsmul_eq_mul])
  have hRec (t : ℝ) (ht : 0 < t) (hLt : 2 * L ≤ t) :
      ρ.real {y | 3 * t ≤ f y} ≤ 4 * (ρ.real {y | t ≤ f y}) ^ 2 :=
    bounded_symmetric_product_triple_tail (fun _ : Fin n => R) (fun _ => hSym) ht hLt hρbound
  have hDMoment : Real.sqrt qD ≤ 5 * (2 * L + 72 * mD) := by
    have hh := sqrt_integral_sq_le_of_triple_tail hfm (fun _ => norm_nonneg _)
      hfLp (by positivity : 0 ≤ 2 * L) hRec
    have h₁ := hSum (fun z => ‖z‖) measurable_norm
    have h₂ := hSum (fun z => ‖z‖ ^ 2) (measurable_norm.pow_const 2)
    change mD = ∫ y, f y ∂ρ at h₁
    change qD = ∫ y, (f y) ^ 2 ∂ρ at h₂
    rwa [← h₁, ← h₂] at hh
  have hDmean : mD ≤ 2 * m := by
    have hIntD : Integrable (fun z => ‖D z‖) μ := hDLp.norm.integrable (by norm_num)
    have hIntF : Integrable (fun z : (Fin n → E) × (Fin n → E) => ‖S z.1‖) μ :=
      (integrable_const K).mono' (hSm.norm.comp measurable_fst).aestronglyMeasurable
        (ae_of_all μ (fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hS z.1))
    have hIntS : Integrable (fun z : (Fin n → E) × (Fin n → E) => ‖S z.2‖) μ :=
      (integrable_const K).mono' (hSm.norm.comp measurable_snd).aestronglyMeasurable
        (ae_of_all μ (fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hS z.2))
    have hInt₁ : (∫ z : (Fin n → E) × (Fin n → E), ‖S z.1‖ ∂μ) = m := by
      change (∫ z, ‖S z.1‖ ∂ν.prod ν) = _
      rw [integral_prod _ hIntF]
      simp only [integral_const, measureReal_univ_eq_one, one_smul]
      rfl
    have hInt₂ : (∫ z : (Fin n → E) × (Fin n → E), ‖S z.2‖ ∂μ) = m := by
      change (∫ z, ‖S z.2‖ ∂ν.prod ν) = _
      rw [integral_prod_symm _ hIntS]
      simp only [integral_const, measureReal_univ_eq_one, one_smul]
      rfl
    calc
      _ ≤ ∫ z : (Fin n → E) × (Fin n → E), ‖S z.1‖ + ‖S z.2‖ ∂μ :=
        integral_mono hIntD (hIntF.add hIntS) (fun z => norm_sub_le (S z.1) (S z.2))
      _ = _ := by rw [integral_add hIntF hIntS, hInt₁, hInt₂, two_mul]
  let M := ∫ x, S x ∂ν
  have hIntS : Integrable S ν := hSLp.integrable (by norm_num)
  have hMean : ‖M‖ ≤ m := norm_integral_le_integral_norm (μ := ν) S
  have hCentered : (∫ x, ‖S x - M‖ ^ 2 ∂ν) ≤ qD := by
    have hDs : Integrable (fun z => ‖D z‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq hDm.norm.aestronglyMeasurable).mp hDLp.norm
    unfold qD μ
    rw [integral_prod _ hDs]
    refine integral_mono ?_ hDs.integral_prod_left (fun x => ?_)
    · exact (memLp_two_iff_integrable_sq ((hSm.sub_const M).norm).aestronglyMeasurable).mp
        (hSLp.sub (memLp_const M)).norm
    ·
      have hF (y : Fin n → E) : ‖S x - S y‖ ≤ 2 * K := hDB (x, y)
      have hSLp' : MemLp (fun y => S x - S y) 2 ν := MemLp.of_bound
        ((measurable_const (a := S x)).sub hSm).aestronglyMeasurable (2 * K) (ae_of_all ν hF)
      have hEq : ∫ y, S x - S y ∂ν = S x - M := by
        rw [integral_sub (integrable_const _) hIntS, integral_const, measureReal_univ_eq_one, one_smul]
      have h := sq_norm_integral_le_integral_norm_sq hSLp'
      rwa [hEq] at h
  have hQBound : q ≤ 2 * qD + 2 * m ^ 2 := by
    have hIntQ : Integrable (fun x => ‖S x‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq hSm.norm.aestronglyMeasurable).mp hSLp.norm
    have hIntC : Integrable (fun x => ‖S x - M‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq ((hSm.sub_const M).norm).aestronglyMeasurable).mp
        (hSLp.sub (memLp_const M)).norm
    calc
      _ ≤ ∫ x, 2 * ‖S x - M‖ ^ 2 + 2 * ‖M‖ ^ 2 ∂ν := by
        apply integral_mono hIntQ ((hIntC.const_mul _).add (integrable_const _))
        intro x
        have hNorm : ‖S x‖ ≤ ‖S x - M‖ + ‖M‖ := by
          simpa only [sub_add_cancel] using norm_add_le (S x - M) M
        have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
        change ‖S x‖ ^ 2 ≤ 2 * ‖S x - M‖ ^ 2 + 2 * ‖M‖ ^ 2
        nlinarith only [hSq, sq_nonneg (‖S x - M‖ - ‖M‖)]
      _ = 2 * (∫ x, ‖S x - M‖ ^ 2 ∂ν) + 2 * ‖M‖ ^ 2 := by
        rw [integral_add (hIntC.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, measureReal_univ_eq_one, one_smul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hCentered (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hMean 2) (by norm_num))
  have hQRoot : Real.sqrt q ≤ 2 * (Real.sqrt qD + m) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hs := Real.sq_sqrt hqD
    have hh := mul_nonneg (Real.sqrt_nonneg qD) hm
    nlinarith only [hQBound, hs, hh, sq_nonneg m, hqD]
  have hDiff : Real.sqrt qD ≤ 10 * L + 720 * m := by
    have hh := mul_le_mul_of_nonneg_left hDmean (by norm_num : (0 : ℝ) ≤ 72)
    linarith only [hDMoment, hh]
  have hFinal : Real.sqrt q ≤ 2000 * (m + L) := by
    linarith only [hQRoot, hDiff, hm, hL]
  change (1 / 2000 : ℝ) * Real.sqrt q - 1 * L ≤ m
  have hh : Real.sqrt q / 2000 ≤ m + L :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 2000)).mpr (by linarith only [hFinal])
  rw [one_mul, show (1 / 2000 : ℝ) * Real.sqrt q = Real.sqrt q / 2000 by ring]
  linarith only [hh]

/-- The Montgomery--Smith--Pruss comparison remains conditional only on
the symmetric regular-covering theorem of Pruss. -/
theorem montgomerySmithPrussInput_of_pruss (hPruss : PrussSymmetricMixtureInput) :
    ∃ D : ℝ, MontgomerySmithPrussInput D :=
  montgomerySmithPrussInput_of_symmetric_and_moments (by norm_num) (by norm_num)
    hPruss iidClippedNormMomentInput_one_div_two_thousand

end

end ModerateDeviations
