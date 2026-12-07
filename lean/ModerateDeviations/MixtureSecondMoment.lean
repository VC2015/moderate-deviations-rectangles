import ModerateDeviations.MixtureMedianFloor

/-! The clipped L² comparison follows from the symmetrized tail comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal

noncomputable section

universe u v

private theorem integral_le_of_scaled_nonnegative_tails {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {f : Ω → ℝ} {g : Ω' → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hF : Integrable f μ) (hG : Integrable g ν)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hTail : ∀ t : ℝ, 0 < t → μ.real {x | a * t ≤ f x} ≤ b * ν.real {y | t ≤ g y}) :
    (∫ x, f x ∂μ) ≤ a * b * ∫ y, g y ∂ν := by
  let F := fun x => f x / a
  have hF₀ : ∀ x, 0 ≤ F x := fun x => div_nonneg (hf₀ x) ha.le
  have hFi : Integrable F μ := hF.div_const _
  have hLayer := lintegral_eq_lintegral_meas_le μ (ae_of_all _ hF₀)
    (hf.div_const a).aemeasurable
  have hLayer' := lintegral_eq_lintegral_meas_le ν (ae_of_all _ hg₀) hg.aemeasurable
  have hLe : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal b * ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
    rw [hLayer, hLayer', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have h := ENNReal.ofReal_le_ofReal (hTail t ht)
    simpa only [F, le_div_iff₀ ha, mul_comm t a, measureReal_def, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF₀),
    ← ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hg₀), ← ENNReal.ofReal_mul hb] at hLe
  have hReal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (integral_nonneg hg₀))).mp hLe
  have hEq : (∫ x, F x ∂μ) = (∫ x, f x ∂μ) / a := integral_div _ _
  rw [hEq] at hReal
  exact ((div_le_iff₀ ha).mp hReal).trans_eq (by ring)

private theorem norm_integral_sq_le_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω → E} (hF : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two (ae_of_all μ (fun x => norm_nonneg (f x)))
    (ae_of_all _ fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (f := fun x => ‖f x‖) (g := fun _ => (1 : ℝ))
    (by norm_num; exact hF.norm) (memLp_const _)
  have hBound : (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, measureReal_univ_eq_one,
      one_smul, Real.sqrt_one] using hH
  have hSq := pow_le_pow_left₀ (norm_nonneg (∫ x, f x ∂μ))
    ((norm_integral_le_integral_norm _).trans hBound) 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hSq
  exact hSq

private theorem integral_equalWeightMixture_vector {n d : ℕ} (P : Fin n → Measure (Vector d))
    {f : Vector d → Vector d} (hf : ∀ i, Integrable f (P i)) :
    (∫ x, f x ∂equalWeightMixture P) = (n : ℝ)⁻¹ • ∑ i, ∫ x, f x ∂P i := by
  rw [equalWeightMixture, integral_smul_measure, integral_finset_sum_measure (fun i _ => hf i),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

set_option maxHeartbeats 700000 in
/-- MSP Lemma 2 up to an explicit universal constant. This version
uses the symmetric tail estimate and applies to actual norm truncations. -/
theorem mixtureClippedSecondMomentInput_of_pruss (hPruss : PrussSymmetricMixtureInput) :
    MixtureClippedSecondMomentInput.{u} 23 := by
  classical
  intro Ω _ μ _ n d _ X hX hInd L hL
  let clip := mixtureNormTruncation (d := d) L
  let Y (i : Fin n) (x : Ω) := clip (X i x)
  let P := equalWeightMixture (fun i => μ.map (X i))
  let P' := equalWeightMixture (fun i => μ.map (Y i))
  let ν := copyMeasure n P
  let S (x : Ω) := ∑ i, Y i x
  let W (y : Fin n → Vector d) := ∑ i, clip (y i)
  let K := (n : ℝ) * L
  let M := ∫ x, S x ∂μ
  let K₂ := ∫ y, ‖W y‖ ^ 2 ∂ν
  have hClip : Measurable clip := measurable_mixtureNormTruncation L
  have hClipB (x : Vector d) : ‖clip x‖ ≤ L := by
    unfold clip mixtureNormTruncation
    split_ifs with h
    · exact h.le
    · simpa only [norm_zero] using hL
  letI : ∀ i, IsProbabilityMeasure (μ.map (X i)) := fun i =>
    isProbabilityMeasure_map (hX i).aemeasurable
  letI : ∀ i, IsProbabilityMeasure (μ.map (Y i)) := fun i =>
    isProbabilityMeasure_map (hClip.comp (hX i)).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  letI : IsProbabilityMeasure P' := instIsProbabilityMeasureEqualWeightMixture _
  have hY (i : Fin n) : Measurable (Y i) := hClip.comp (hX i)
  have hYi : iIndepFun Y μ := hInd.comp (fun _ => clip) (fun _ => hClip)
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => hY i)
  have hWm : Measurable W := Finset.measurable_sum _ (fun _ _ => hClip.comp (measurable_pi_apply _))
  have hS₂ : MemLp S 2 μ := MemLp.of_bound hSm.aestronglyMeasurable K
    (ae_of_all μ (fun x => norm_sum_mixtureNormTruncation_le hL (fun i => X i x)))
  have hW₂ : MemLp W 2 ν := MemLp.of_bound hWm.aestronglyMeasurable K
    (ae_of_all ν (norm_sum_mixtureNormTruncation_le hL))
  have hK₂ : 0 ≤ K₂ := integral_nonneg (fun _ => sq_nonneg _)
  have hMean : M = ∫ y, W y ∂ν := by
    have hYi' (i : Fin n) : Integrable (Y i) μ :=
      (MemLp.of_bound (p := 2) (hY i).aestronglyMeasurable L
        (ae_of_all _ fun x => hClipB (X i x))).integrable (by norm_num)
    have hRow (i : Fin n) : Integrable clip (μ.map (X i)) :=
      (Integrable.mono' (integrable_const L) hClip.aestronglyMeasurable
        (ae_of_all _ hClipB))
    have hOne (i : Fin n) : (∫ y, clip (y i) ∂ν) = ∫ x, clip x ∂P := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hClip.aestronglyMeasurable]
      unfold ν
      rw [map_copy_eval]
    have hI (i : Fin n) : Integrable (fun y : Fin n → Vector d => clip (y i)) ν :=
      (integrable_const L).mono' (hClip.comp (measurable_pi_apply i)).aestronglyMeasurable
        (ae_of_all ν fun y => hClipB (y i))
    dsimp [M, S, W]
    rw [integral_finset_sum _ (fun i _ => hYi' i), integral_finset_sum _ (fun i _ => hI i)]
    simp_rw [hOne]
    unfold P
    rw [integral_equalWeightMixture_vector _ hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]
    exact Finset.sum_congr rfl (fun i _ => (integral_map (hX i).aemeasurable hClip.aestronglyMeasurable).symm)
  have hM₂ : ‖M‖ ^ 2 ≤ K₂ := by rw [hMean]; exact norm_integral_sq_le_integral_norm_sq hW₂
  have hMap : P.map clip = P' := by
    unfold P P'
    rw [map_equalWeightMixture _ hClip]
    congr 1
    funext i
    exact Measure.map_map hClip (hX i)
  let D (z : Ω × Ω) := S z.1 - S z.2
  have hDm : Measurable D := (hSm.comp measurable_fst).sub (hSm.comp measurable_snd)
  have hDB (z : Ω × Ω) : ‖D z‖ ≤ 2 * K :=
    (norm_sub_le (S z.1) (S z.2)).trans (by
      have h₁ := norm_sum_mixtureNormTruncation_le hL (fun i => X i z.1)
      have h₂ := norm_sum_mixtureNormTruncation_le hL (fun i => X i z.2)
      change ‖S z.1‖ ≤ K at h₁
      change ‖S z.2‖ ≤ K at h₂
      linarith only [h₁, h₂])
  have hD₂ : MemLp D 2 (μ.prod μ) := MemLp.of_bound hDm.aestronglyMeasurable (2 * K)
    (ae_of_all _ hDB)
  have hDTail : ∀ t : ℝ, 0 < t →
      (μ.prod μ).real {z | 16 * t ≤ ‖D z‖ ^ 2} ≤ 16 * ν.real {y | t ≤ ‖W y‖ ^ 2} := by
    intro t ht
    have h := symmetrized_sum_tail_le_mixture_of_pruss hY hYi hPruss (Real.sqrt t) (Real.sqrt_pos.mpr ht)
    have hE₁ : {z : Ω × Ω | 16 * t ≤ ‖D z‖ ^ 2} = {z | 4 * Real.sqrt t ≤ ‖D z‖} := by
      ext z
      change 16 * t ≤ ‖D z‖ ^ 2 ↔ 4 * Real.sqrt t ≤ ‖D z‖
      rw [← sq_le_sq₀ (by positivity : 0 ≤ 4 * Real.sqrt t) (norm_nonneg _), mul_pow,
        Real.sq_sqrt ht.le]
      norm_num
    have hE₂ : {y : Fin n → Vector d | t ≤ ‖W y‖ ^ 2} = {y | Real.sqrt t ≤ ‖W y‖} := by
      ext y
      change t ≤ ‖W y‖ ^ 2 ↔ Real.sqrt t ≤ ‖W y‖
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _), Real.sq_sqrt ht.le]
    have hC : (copyMeasure n P').real {y | Real.sqrt t ≤ ‖∑ i, y i‖} =
        ν.real {y | Real.sqrt t ≤ ‖W y‖} := by
      have hF : Measurable (fun y : Fin n → Vector d => fun i => clip (y i)) :=
        measurable_pi_iff.mpr (fun i => hClip.comp (measurable_pi_apply i))
      have hS : MeasurableSet {y : Fin n → Vector d | Real.sqrt t ≤ ‖∑ i, y i‖} :=
        measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
      rw [← hMap, ← map_copyMeasure_coordwise P n hClip, map_measureReal_apply hF hS]
      rfl
    rw [hE₁, hE₂, ← hC]
    exact h
  have hDs : Integrable (fun z => ‖D z‖ ^ 2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hDm.norm.aestronglyMeasurable).mp hD₂.norm
  have hWs : Integrable (fun y => ‖W y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq hWm.norm.aestronglyMeasurable).mp hW₂.norm
  have hDiff₂ : (∫ z, ‖D z‖ ^ 2 ∂μ.prod μ) ≤ 256 * K₂ := by
    have hh := integral_le_of_scaled_nonnegative_tails (hDm.norm.pow_const 2) (hWm.norm.pow_const 2)
      hDs hWs (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by norm_num) (by norm_num) hDTail
    simpa only [show (16 : ℝ) * 16 = 256 by norm_num] using hh
  have hSsquare : (∫ x, ‖S x‖ ^ 2 ∂μ) ≤ 2 * (∫ z, ‖D z‖ ^ 2 ∂μ.prod μ) + 2 * ‖M‖ ^ 2 := by
    have hp (x : Ω) : ‖S x - M‖ ^ 2 ≤ ∫ y, ‖D (x, y)‖ ^ 2 ∂μ := by
      have hfn : MemLp (fun y => D (x, y)) 2 μ := by
        change MemLp (fun y => S x - S y) 2 μ
        exact MemLp.of_bound ((measurable_const.sub hSm).aestronglyMeasurable)
          (2 * K) (ae_of_all μ fun y => hDB (x, y))
      have hh := norm_integral_sq_le_integral_norm_sq hfn
      have hm : ∫ y, D (x, y) ∂μ = S x - M := by
        change (∫ y, S x - S y ∂μ) = S x - (∫ y, S y ∂μ)
        rw [integral_sub (integrable_const _) (hS₂.integrable (by norm_num)), integral_const,
          measureReal_univ_eq_one, one_smul]
      rwa [hm] at hh
    have hh : (∫ x, ‖S x - M‖ ^ 2 ∂μ) ≤ ∫ z, ‖D z‖ ^ 2 ∂μ.prod μ := by
      rw [integral_prod _ hDs]
      apply integral_mono _ hDs.integral_prod_left hp
      exact (memLp_two_iff_integrable_sq ((hSm.sub_const M).norm).aestronglyMeasurable).mp
        (hS₂.sub (memLp_const M)).norm
    have hIntC : Integrable (fun x => ‖S x - M‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hSm.sub_const M).norm).aestronglyMeasurable).mp
        (hS₂.sub (memLp_const M)).norm
    have hIntS : Integrable (fun x => ‖S x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq hSm.norm.aestronglyMeasurable).mp hS₂.norm
    calc
      _ ≤ ∫ x, 2 * ‖S x - M‖ ^ 2 + 2 * ‖M‖ ^ 2 ∂μ := by
        apply integral_mono hIntS ((hIntC.const_mul _).add (integrable_const _))
        intro x
        have hnorm : ‖S x‖ ≤ ‖S x - M‖ + ‖M‖ := by
          simpa only [sub_add_cancel] using norm_add_le (S x - M) M
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        change ‖S x‖ ^ 2 ≤ 2 * ‖S x - M‖ ^ 2 + 2 * ‖M‖ ^ 2
        nlinarith only [hsq, sq_nonneg (‖S x - M‖ - ‖M‖)]
      _ = 2 * (∫ x, ‖S x - M‖ ^ 2 ∂μ) + 2 * ‖M‖ ^ 2 := by
        rw [integral_add (hIntC.const_mul _) (integrable_const _), integral_const_mul, integral_const,
          measureReal_univ_eq_one, one_smul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hh (by norm_num)) _
  calc
    _ ≤ 2 * (∫ z, ‖D z‖ ^ 2 ∂μ.prod μ) + 2 * ‖M‖ ^ 2 := hSsquare
    _ ≤ 2 * (256 * K₂) + 2 * K₂ := add_le_add (mul_le_mul_of_nonneg_left hDiff₂ (by norm_num))
      (mul_le_mul_of_nonneg_left hM₂ (by norm_num))
    _ ≤ 23 ^ 2 * K₂ := by linarith only [hK₂]

/-- The unrestricted comparison follows from the three external
estimates in the cited proof. The clipped L² transfer, median construction,
truncation argument and probability conversion are proved here. -/
theorem montgomerySmithPrussInput_of_symmetric_iid_estimates {C₁ A B : ℝ}
    (hC₁ : 0 < C₁) (hA : 0 < A) (hB : 0 ≤ B)
    (hPruss : PrussSymmetricMixtureInput) (hMax : IidMaximumEntryInput C₁)
    (hL₁ : IidClippedNormMomentInput A B) :
    ∃ D : ℝ, MontgomerySmithPrussInput.{u, v} D :=
  montgomerySmithPrussInput_of_analytic_inputs hC₁ (by norm_num : (0 : ℝ) < 23) hA hB
    hPruss hMax (mixtureClippedSecondMomentInput_of_pruss hPruss) hL₁

end

end ModerateDeviations
