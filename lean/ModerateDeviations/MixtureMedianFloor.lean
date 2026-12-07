import ModerateDeviations.MixtureMedianMoment
import Mathlib.Probability.CDF

/-! Truncation at the median in the Montgomery--Smith--Pruss comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Filter Function Set
open scoped Topology
open scoped BigOperators

noncomputable section

universe u v

/-- The strict norm truncation used in the proof of the comparison theorem. -/
def mixtureNormTruncation {d : ℕ} (L : ℝ) (x : Vector d) : Vector d :=
  if ‖x‖ < L then x else 0

theorem measurable_mixtureNormTruncation {d : ℕ} (L : ℝ) :
    Measurable (mixtureNormTruncation (d := d) L) :=
  measurable_id.ite (measurableSet_lt measurable_id.norm measurable_const) measurable_const

theorem norm_sum_mixtureNormTruncation_le {n d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (x : Fin n → Vector d) : ‖∑ i, mixtureNormTruncation L (x i)‖ ≤ (n : ℝ) * L := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, L := by
      apply Finset.sum_le_sum
      intro i _
      unfold mixtureNormTruncation
      split_ifs with hi
      · exact hi.le
      · simpa only [norm_zero] using hL
    _ = _ := by simp [nsmul_eq_mul]

/-- The actual lower mixture tail at any positive median, conditional on
the cited symmetric comparison, the iid maximum estimate at that level,
and the two clipped moment estimates. The other steps of MSP (7)--(26)
follow from the marked events and the proved Paley--Zygmund inequality. -/
theorem mixture_tail_at_median_of_clipped_comparisons {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} [NeZero n]
    {X : Fin n → Ω → Vector d} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (hPruss : PrussSymmetricMixtureInput) {M ε δ C₁ C A B : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 16) (hδ : 0 < δ)
    (hC₁ : 0 < C₁) (hC : 0 < C) (hA : 0 < A)
    (hMlo : 1 / 2 ≤ μ.real {x | ‖∑ i, X i x‖ ≤ M})
    (hMhi : 1 / 2 ≤ μ.real {x | M ≤ ‖∑ i, X i x‖})
    (hδsmall : (32 + 2 * C₁) * δ ≤ 1 / 2)
    (hLsmall : (2 * B * C₁) * ε ≤ A / (4 * C))
    (hεTail : ε ≤ A / (8 * C))
    (hδTail : (1 + C₁) * δ < A ^ 2 / 16) :
    let P := equalWeightMixture (fun i => μ.map (X i))
    let ν := copyMeasure n P
    let L := 2 * C₁ * (ε * M)
    let F := fun x => ‖∑ i, mixtureNormTruncation L (X i x)‖
    let G := fun y : Fin n → Vector d => ‖∑ i, mixtureNormTruncation L (y i)‖
    ν.real {y | ∃ i, L ≤ ‖y i‖} ≤ C₁ * ν.real {y | ε * M ≤ ‖∑ i, y i‖} →
    (∫ x, (F x) ^ 2 ∂μ) ≤ C ^ 2 * (∫ y, (G y) ^ 2 ∂ν) →
    A * Real.sqrt (∫ y, (G y) ^ 2 ∂ν) - B * L ≤ ∫ y, G y ∂ν →
    δ < ν.real {y | ε * M ≤ ‖∑ i, y i‖} := by
  classical
  letI : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
    isProbabilityMeasure_map (hX i).aemeasurable
  let P := equalWeightMixture (fun i => μ.map (X i))
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  let ν := copyMeasure n P
  let L := 2 * C₁ * (ε * M)
  let F := fun x => ‖∑ i, mixtureNormTruncation L (X i x)‖
  let G := fun y : Fin n → Vector d => ‖∑ i, mixtureNormTruncation L (y i)‖
  let R : Set (Fin n → Vector d) := {y | ε * M ≤ ‖∑ i, y i‖}
  let U : Set (Fin n → Vector d) := {y | ∃ i, L ≤ ‖y i‖}
  let D : Set Ω := {x | ∃ i, L ≤ ‖X i x‖}
  let V : Set Ω := {x | 4 * (ε * M) ≤ |‖∑ i, X i x‖ - M|}
  let S (x : Ω) := ∑ i, X i x
  dsimp only
  intro hMax hTransfer hMoment
  change ν.real U ≤ C₁ * ν.real R at hMax
  change δ < ν.real R
  by_contra! hRare
  have hL : 0 ≤ L := by unfold L; positivity
  have hU : ν.real U ≤ C₁ * δ := hMax.trans (mul_le_mul_of_nonneg_left hRare hC₁.le)
  have hUhalf : ν.real U ≤ 1 / 2 := by
    have hh : 0 ≤ 32 * δ + C₁ * δ := by positivity
    nlinarith only [hU, hδsmall, hh]
  have hD : μ.real D ≤ 2 * (C₁ * δ) :=
    (measureReal_any_mem_le_twice_mixture_real_hit hX
      (A := {z | L ≤ ‖z‖}) (measurableSet_le measurable_const measurable_norm) hUhalf).trans
        (mul_le_mul_of_nonneg_left hU (by norm_num))
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => hX i)
  have hSym := symmetrized_sum_tail_le_mixture_of_pruss hX hInd hPruss (ε * M) (mul_pos hε hM)
  have hV : μ.real V ≤ 32 * δ := by
    change (μ.prod μ).real {z | 4 * (ε * M) ≤ ‖S z.1 - S z.2‖} ≤ 16 * ν.real R at hSym
    have hMed := norm_median_deviation_tail_le_symmetrization μ hSm
      (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos hε hM)) hMlo hMhi
    change μ.real V ≤ 2 * (μ.prod μ).real {z | 4 * (ε * M) ≤ ‖S z.1 - S z.2‖} at hMed
    exact hMed.trans ((mul_le_mul_of_nonneg_left (hSym.trans
      (mul_le_mul_of_nonneg_left hRare (by norm_num))) (by norm_num)).trans_eq (by ring))
  let H : Set Ω := (V ∪ D)ᶜ
  have hDmeas : MeasurableSet D := by
    simp only [D, Set.setOf_exists]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (hX i).norm)
  have hVmeas : MeasurableSet V :=
    measurableSet_le measurable_const (hSm.norm.sub_const M).abs
  have hhMeas : MeasurableSet H := (hVmeas.union hDmeas).compl
  have hMass : 1 / 2 ≤ μ.real H := by
    unfold H
    rw [measureReal_compl (hVmeas.union hDmeas), measureReal_univ_eq_one]
    have hh := (measureReal_union_le (μ := μ) V D).trans (add_le_add hV hD)
    nlinarith only [hh, hδsmall]
  have hFbound (x : Ω) : ‖F x‖ ≤ (n : ℝ) * L := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sum_mixtureNormTruncation_le hL (fun i => X i x)
  have hFm : Measurable F := (Finset.measurable_sum _ (fun i _ =>
    (measurable_mixtureNormTruncation L).comp (hX i))).norm
  have hFlp : MemLp F 2 μ := MemLp.of_bound hFm.aestronglyMeasurable _ (ae_of_all μ hFbound)
  have hFsq : Integrable (fun x => (F x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mp hFlp
  have hOn (x : Ω) (hx : x ∈ H) : 3 * M / 4 ≤ F x := by
    have hVx : x ∉ V := fun hy => hx (Or.inl hy)
    have hDx : x ∉ D := fun hy => hx (Or.inr hy)
    have hR : |‖S x‖ - M| < 4 * (ε * M) := lt_of_not_ge hVx
    have hF : F x = ‖S x‖ := by
      unfold F S
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact if_pos (lt_of_not_ge fun hi => hDx ⟨i, hi⟩)
    rw [hF]
    have he := mul_le_mul_of_nonneg_right hε₁ hM.le
    nlinarith only [he, (abs_lt.mp hR).1]
  have hSecond : M ^ 2 / 4 ≤ ∫ x, (F x) ^ 2 ∂μ := by
    have hSubset : (∫ x in H, (F x) ^ 2 ∂μ) ≤ ∫ x, (F x) ^ 2 ∂μ := by
      have hAdd := integral_add_compl hhMeas hFsq
      have hNonneg : 0 ≤ ∫ x in Hᶜ, (F x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      linarith only [hAdd, hNonneg]
    calc
      _ ≤ (1 / 2 : ℝ) * (3 * M / 4) ^ 2 := by nlinarith only [sq_nonneg M]
      _ ≤ μ.real H * (3 * M / 4) ^ 2 := mul_le_mul_of_nonneg_right hMass (sq_nonneg _)
      _ = ∫ _ in H, (3 * M / 4) ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in H, (F x) ^ 2 ∂μ := by
        apply integral_mono_ae (integrable_const _) hFsq.restrict
        filter_upwards [ae_restrict_mem hhMeas] with x hx
        exact pow_le_pow_left₀ (by positivity) (hOn x hx) 2
      _ ≤ _ := hSubset
  have hGm : Measurable G := (Finset.measurable_sum _ (fun i _ =>
    (measurable_mixtureNormTruncation L).comp (measurable_pi_apply i))).norm
  have hGlp : MemLp G 2 ν := MemLp.of_bound hGm.aestronglyMeasurable ((n : ℝ) * L)
    (ae_of_all ν (fun y => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sum_mixtureNormTruncation_le hL y))
  have hBL : B * L ≤ A * M / (4 * C) := by
    calc
      _ = ((2 * B * C₁) * ε) * M := by unfold L; ring
      _ ≤ (A / (4 * C)) * M := mul_le_mul_of_nonneg_right hLsmall hM.le
      _ = _ := by ring
  have hAtLeast := clipped_mixture_tail_lower_of_moments hGm (fun _ => norm_nonneg _)
    hGlp hM hC hA hSecond hTransfer hMoment hBL
  have hThreshold : ε * M ≤ A * M / (8 * C) :=
    (mul_le_mul_of_nonneg_right hεTail hM.le).trans_eq (by ring)
  have hSub : {y | A * M / (8 * C) ≤ G y} ⊆ R ∪ U := by
    intro y hy
    by_cases hh : y ∈ U
    · exact Or.inr hh
    · have hG : G y = ‖∑ i, y i‖ := by
        unfold G
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact if_pos (lt_of_not_ge fun hi => hh ⟨i, hi⟩)
      exact Or.inl (hThreshold.trans (show A * M / (8 * C) ≤ ‖∑ i, y i‖ from hG ▸ hy))
  have hUpper := (measureReal_mono (μ := ν) hSub).trans ((measureReal_union_le _ _).trans
    (add_le_add hRare hU))
  nlinarith only [hAtLeast.trans hUpper, hδTail]

/-- An actual median of a nonnegative real random variable. Both
half-mass statements include the median, so atoms are allowed. -/
theorem exists_nonnegative_median {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hMeas : Measurable f) (hf : ∀ x, 0 ≤ f x) :
    ∃ m : ℝ, 0 ≤ m ∧ 1 / 2 ≤ μ.real {x | f x ≤ m} ∧ 1 / 2 ≤ μ.real {x | m ≤ f x} := by
  let P := μ.map f
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map hMeas.aemeasurable
  let F := cdf P
  let A : Set ℝ := {x | 1 / 2 ≤ F x}
  let M := sInf A
  have hNonempty : A.Nonempty :=
    ((tendsto_cdf_atTop P).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)).exists
  have hLB : 0 ∈ lowerBounds A := by
    intro x hx
    by_contra! hNeg
    have hZero : F x = 0 := by
      have hSet : f ⁻¹' Set.Iic x = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false]
        exact iff_false_intro (not_le_of_gt (hNeg.trans_le (hf ω)))
      rw [show F x = cdf P x from rfl, cdf_eq_real, map_measureReal_apply hMeas measurableSet_Iic,
        hSet, measureReal_empty]
    change (1 / 2 : ℝ) ≤ F x at hx
    linarith only [hZero, hx]
  have hBdd : BddBelow A := ⟨0, hLB⟩
  have hlo : (1 / 2 : ℝ) ≤ F M := by
    apply ge_of_tendsto ((F.right_continuous M).mono Set.Ioi_subset_Ici_self)
    filter_upwards [@self_mem_nhdsWithin _ _ M (Set.Ioi M)] with x hx
    have hlt : M < x := hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hNonempty hlt
    exact (show (1 / 2 : ℝ) ≤ F y from hy).trans (F.mono hyx.le)
  have hhi : leftLim F M ≤ 1 / 2 := by
    apply le_of_tendsto (F.mono.tendsto_leftLim M)
    filter_upwards [@self_mem_nhdsWithin _ _ M (Set.Iio M)] with x hx
    exact le_of_not_ge fun hh => (not_le_of_gt hx) (csInf_le hBdd hh)
  refine ⟨M, le_csInf hNonempty hLB, ?_, ?_⟩
  · rw [show F M = cdf P M from rfl, cdf_eq_real, map_measureReal_apply hMeas measurableSet_Iic] at hlo
    exact hlo
  · have hLaw := F.measure_Ici (tendsto_cdf_atTop P) M
    change (cdf P).measure (Ici M) = _ at hLaw
    rw [measure_cdf] at hLaw
    have hMass : P.real (Ici M) = 1 - leftLim F M := by
      rw [measureReal_def, hLaw, ENNReal.toReal_ofReal (by linarith only [hhi])]
    rw [map_measureReal_apply hMeas measurableSet_Ici] at hMass
    change (1 / 2 : ℝ) ≤ μ.real (f ⁻¹' Ici M)
    linarith only [hMass, hhi]

/-- The iid maximal comparison in the form of MSP (10). It concerns only
the largest entry and the full sum under one iid law. -/
def IidMaximumEntryInput (C₁ : ℝ) : Prop :=
  ∀ {n d : ℕ} [NeZero n] (P : Measure (Vector d)) [IsProbabilityMeasure P]
    {t : ℝ}, 0 < t →
    (copyMeasure n P).real {y | ∃ i, 2 * C₁ * t ≤ ‖y i‖} ≤
      C₁ * (copyMeasure n P).real {y | t ≤ ‖∑ i, y i‖}

/-- The L² transfer of MSP Lemma 2, applied to the bounded norm truncations. -/
def MixtureClippedSecondMomentInput (C : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} [NeZero n] {X : Fin n → Ω → Vector d},
    (∀ i, Measurable (X i)) → iIndepFun X μ → ∀ {L : ℝ}, 0 ≤ L →
    let P := equalWeightMixture (fun i => μ.map (X i))
    (∫ x, ‖∑ i, mixtureNormTruncation L (X i x)‖ ^ 2 ∂μ) ≤
      C ^ 2 * ∫ y, ‖∑ i, mixtureNormTruncation L (y i)‖ ^ 2 ∂copyMeasure n P

/-- The iid L¹/L² comparison of MSP Lemma 3, applied to the actual bounded
norm truncations. -/
def IidClippedNormMomentInput (A B : ℝ) : Prop :=
  ∀ {n d : ℕ} [NeZero n] (P : Measure (Vector d)) [IsProbabilityMeasure P] {L : ℝ}, 0 ≤ L →
    let G := fun y : Fin n → Vector d => ‖∑ i, mixtureNormTruncation L (y i)‖
    A * Real.sqrt (∫ y, (G y) ^ 2 ∂copyMeasure n P) - B * L ≤ ∫ y, G y ∂copyMeasure n P

set_option maxHeartbeats 400000 in
/-- The cited probability inputs give a universal lower tail at the median. -/
theorem mixtureMedianFloorInput_of_clipped_comparisons {C₁ C A B : ℝ}
    (hC₁ : 0 < C₁) (hC : 0 < C) (hA : 0 < A) (hB : 0 ≤ B)
    (hPruss : PrussSymmetricMixtureInput) (hMax : IidMaximumEntryInput C₁)
    (hL₂ : MixtureClippedSecondMomentInput.{u} C) (hL₁ : IidClippedNormMomentInput A B) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ MixtureMedianFloorInput.{u} ε δ := by
  let ε := min (1 / 16 : ℝ) (min (A / (8 * C)) ((A / (4 * C)) / (2 * B * C₁ + 1)))
  let δ := min ((1 / 2 : ℝ) / (32 + 2 * C₁)) ((A ^ 2 / 32) / (1 + C₁))
  have hε : 0 < ε := by unfold ε; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ : 0 < δ := by unfold δ; exact lt_min (by positivity) (by positivity)
  have hε₁ : ε ≤ 1 / 16 := min_le_left _ _
  have hε₂ : ε ≤ A / (8 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : (2 * B * C₁) * ε ≤ A / (4 * C) := by
    have he : ε ≤ (A / (4 * C)) / (2 * B * C₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have he' := (le_div_iff₀ (by positivity : 0 < 2 * B * C₁ + 1)).mp he
    calc
      _ ≤ ε * (2 * B * C₁ + 1) := by nlinarith only [hε]
      _ ≤ _ := he'
  have hδ₁ : (32 + 2 * C₁) * δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 + 2 * C₁)).mp
      (show δ ≤ (1 / 2 : ℝ) / (32 + 2 * C₁) from min_le_left _ _)
    simpa only [mul_comm δ] using h
  have hδ₂ : (1 + C₁) * δ < A ^ 2 / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + C₁)).mp
      (show δ ≤ (A ^ 2 / 32) / (1 + C₁) from min_le_right _ _)
    rw [mul_comm] at h
    exact h.trans_lt (by nlinarith only [sq_pos_of_pos hA])
  have hδunit : δ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 32 + 2 * C₁ by linarith only [hC₁]) hδ.le
    rw [one_mul] at hh
    exact hh.trans (hδ₁.trans (by norm_num))
  refine ⟨ε, δ, hε, hδ, ?_⟩
  intro Ω _ μ _ n d _ X hX hInd
  letI : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
    isProbabilityMeasure_map (hX i).aemeasurable
  let P := equalWeightMixture (fun i => μ.map (X i))
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  have hNorm : Measurable (fun x => ‖∑ i, X i x‖) :=
    (Finset.measurable_sum _ (fun i _ => hX i)).norm
  obtain ⟨M, hM, hMlo, hMhi⟩ := exists_nonnegative_median (μ := μ) hNorm (fun _ => norm_nonneg _)
  refine ⟨M, hM, hMlo, hMhi, ?_⟩
  rcases hM.eq_or_lt with hZero | hPos
  · rw [← hZero, mul_zero, show {x : Fin n → Vector d | 0 ≤ ‖∑ i, x i‖} = Set.univ from
      Set.eq_univ_of_forall (fun x => norm_nonneg _), measureReal_univ_eq_one]
    exact hδunit
  · have hL : 0 ≤ 2 * C₁ * (ε * M) := by positivity
    exact (mixture_tail_at_median_of_clipped_comparisons hX hInd hPruss hPos hε hε₁ hδ
      hC₁ hC hA hMlo hMhi hδ₁ hε₃ hε₂ hδ₂
      (hMax P (mul_pos hε hPos)) (hL₂ hX hInd hL) (hL₁ P hL)).le

/-- The unrestricted mixture comparison follows from its four cited
analytic inputs, with every probability and truncation reduction explicit. -/
theorem montgomerySmithPrussInput_of_analytic_inputs {C₁ C A B : ℝ}
    (hC₁ : 0 < C₁) (hC : 0 < C) (hA : 0 < A) (hB : 0 ≤ B)
    (hPruss : PrussSymmetricMixtureInput) (hMax : IidMaximumEntryInput C₁)
    (hL₂ : MixtureClippedSecondMomentInput.{u} C) (hL₁ : IidClippedNormMomentInput A B) :
    ∃ D : ℝ, MontgomerySmithPrussInput.{u, v} D := by
  obtain ⟨ε, δ, hε, hδ, hMedian⟩ :=
    mixtureMedianFloorInput_of_clipped_comparisons hC₁ hC hA hB hPruss hMax hL₂ hL₁
  exact ⟨_, montgomerySmithPrussInput_of_pruss_and_median_floor hPruss hε hδ hMedian⟩

end

end ModerateDeviations
