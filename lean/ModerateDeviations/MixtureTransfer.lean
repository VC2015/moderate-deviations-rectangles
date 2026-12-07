import ModerateDeviations.Replication
import Mathlib.MeasureTheory.Integral.Layercake

/-! The finite empirical discrepancy comparison through the equal-weight mixture in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- The equally weighted mixture of the individual observation laws. -/
def equalWeightMixture {E : Type*} [MeasurableSpace E] {n : ℕ}
    (P : Fin n → Measure E) : Measure E :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, P i

theorem equalWeightMixture_apply {E : Type*} [MeasurableSpace E] {n : ℕ}
    (P : Fin n → Measure E) (s : Set E) :
    equalWeightMixture P s = (n : ℝ≥0∞)⁻¹ * ∑ i, P i s := by
  rw [equalWeightMixture, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]

instance instIsProbabilityMeasureEqualWeightMixture {E : Type*} [MeasurableSpace E]
    {n : ℕ} [NeZero n] (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (equalWeightMixture P) := by
  refine ⟨?_⟩
  rw [equalWeightMixture_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (by simp)

/-- A measurable transformation commutes with the equal-weight mixture. -/
theorem map_equalWeightMixture {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {n : ℕ} (P : Fin n → Measure E) {f : E → F} (hf : Measurable f) :
    (equalWeightMixture P).map f = equalWeightMixture (fun i => (P i).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs, equalWeightMixture_apply, equalWeightMixture_apply]
  simp_rw [Measure.map_apply hf hs]

/-- The mixture integrates a row-integrable function to the average of its row means. -/
theorem integral_equalWeightMixture {E : Type*} [MeasurableSpace E] {n : ℕ}
    (P : Fin n → Measure E) {f : E → ℝ} (hf : ∀ i, Integrable f (P i)) :
    (∫ x, f x ∂equalWeightMixture P) = (n : ℝ)⁻¹ * ∑ i, ∫ x, f x ∂P i := by
  rw [equalWeightMixture, integral_smul_measure, integral_finset_sum_measure (fun i _ => hf i),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- The external comparison input for sums in a finite-dimensional maximum norm. -/
def MontgomerySmithPrussInput (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n m : ℕ} [NeZero n] {Z : Fin n → Ω → Fin m → ℝ} {W : Fin n → Ω' → Fin m → ℝ},
    (∀ i, Measurable (Z i)) → (∀ i, Measurable (W i)) →
    iIndepFun Z μ → iIndepFun W ν →
    (∀ i, ν.map (W i) = equalWeightMixture (fun j => μ.map (Z j))) →
    ∀ t : ℝ, 0 < t →
      μ.real {ω | C * t ≤ ‖∑ i, Z i ω‖} ≤ C * ν.real {ω | t ≤ ‖∑ i, W i ω‖}

/-- The maximum discrepancy between empirical and mixture means over a finite class. -/
def empiricalClassDiscrepancy {E : Type*} [MeasurableSpace E] {n m : ℕ}
    (P : Measure E) (F : Fin m → E → ℝ) (x : Fin n → E) : ℝ :=
  ‖fun a => (n : ℝ)⁻¹ * (∑ i, F a (x i)) - ∫ z, F a z ∂P‖

private theorem measurable_empiricalClassDiscrepancy {E : Type*} [MeasurableSpace E] {n m : ℕ}
    (P : Measure E) (F : Fin m → E → ℝ) (hF : ∀ a, Measurable (F a)) :
    Measurable (empiricalClassDiscrepancy P F : (Fin n → E) → ℝ) := by
  apply Measurable.norm
  apply measurable_pi_lambda _
  intro a
  exact (measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
    (hF a).comp (measurable_pi_apply i)))).sub_const _

private def centeredClassValues {E : Type*} [MeasurableSpace E] {m : ℕ}
    (P : Measure E) (F : Fin m → E → ℝ) (x : E) : Fin m → ℝ :=
  fun a => F a x - ∫ z, F a z ∂P

private theorem empiricalClassDiscrepancy_eq_norm_div {E : Type*} [MeasurableSpace E]
    {n m : ℕ} [NeZero n] (P : Measure E) (F : Fin m → E → ℝ) (x : Fin n → E) :
    empiricalClassDiscrepancy P F x = ‖∑ i, centeredClassValues P F (x i)‖ / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hVector : (fun a => (n : ℝ)⁻¹ * (∑ i, F a (x i)) - ∫ z, F a z ∂P) =
      (n : ℝ)⁻¹ • (∑ i, centeredClassValues P F (x i)) := by
    funext a
    simp only [Pi.smul_apply, Finset.sum_apply, centeredClassValues, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  rw [empiricalClassDiscrepancy, hVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hn.le), div_eq_mul_inv, mul_comm]

/-- Equation (E.1) for an independent sample and the actual iid product of its mixture law. -/
theorem empiricalClassDiscrepancy_mixture_transfer {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} [NeZero n] {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) (F : Fin m → E → ℝ) (hF : ∀ a, Measurable (F a))
    {C t : ℝ} (hMSP : MontgomerySmithPrussInput.{u, v} C) (ht : 0 < t) :
    let P := equalWeightMixture (fun i => μ.map (X i))
    μ.real {ω | C * t ≤ empiricalClassDiscrepancy P F (fun i => X i ω)} ≤
      C * (copyMeasure n P).real {y | t ≤ empiricalClassDiscrepancy P F y} := by
  intro P
  letI : ∀ i : Fin n, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => isProbabilityMeasure_map (hX i).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  let g := centeredClassValues P F
  have hg : Measurable g := measurable_pi_lambda _ fun a => (hF a).sub_const _
  have hLaw (i : Fin n) : (copyMeasure n P).map (fun y : Fin n → E => g (y i)) =
      equalWeightMixture (fun j => μ.map (g ∘ X j)) := by
    change (copyMeasure n P).map (g ∘ fun y => y i) = _
    rw [← Measure.map_map hg (measurable_pi_apply i), map_copy_eval, map_equalWeightMixture]
    · congr 1
      funext j
      exact Measure.map_map hg (hX j)
    · exact hg
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hTail := hMSP.2 (fun i => hg.comp (hX i)) (fun i => hg.comp (measurable_pi_apply i))
    (hIndep.comp (fun _ => g) (fun _ => hg))
    ((iIndepFun_copy_eval n P).comp (fun _ => g) (fun _ => hg)) hLaw
    ((n : ℝ) * t) (mul_pos hn ht)
  have hThreshold : C * t * (n : ℝ) = C * ((n : ℝ) * t) := by ring
  simpa only [empiricalClassDiscrepancy_eq_norm_div, le_div_iff₀ hn, hThreshold,
    mul_comm t (n : ℝ), Function.comp_apply, g] using hTail

private theorem lintegral_le_of_scaled_tail {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure E} [IsFiniteMeasure ν]
    {f : Ω → ℝ} {g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) {C : ℝ} (hC : 0 < C)
    (hTail : ∀ t : ℝ, 0 < t → μ.real {x | C * t ≤ f x} ≤ C * ν.real {x | t ≤ g x}) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  let f' (x : Ω) := f x / C
  have hLayer₁ := lintegral_eq_lintegral_meas_le μ
    (ae_of_all _ fun x => div_nonneg (hf₀ x) hC.le : 0 ≤ᵐ[μ] f')
    (hf.div_const C).aemeasurable
  have hLayer₂ := lintegral_eq_lintegral_meas_le ν (ae_of_all _ hg₀) hg.aemeasurable
  have hScaled : (∫⁻ x, ENNReal.ofReal (f' x) ∂μ) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
    rw [hLayer₁, hLayer₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have h := ENNReal.ofReal_le_ofReal (hTail t ht)
    simpa only [f', le_div_iff₀ hC, mul_comm t C, measureReal_def,
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  calc
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (f' x) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      refine ae_of_all _ fun x => ?_
      change ENNReal.ofReal (f x) = ENNReal.ofReal C * ENNReal.ofReal (f x / C)
      rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (g x) ∂ν) :=
      mul_le_mul_left' hScaled _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, pow_two]

/-- The expectation form of Equation (E.1), also valid for infinite expectations. -/
theorem empiricalClassDiscrepancy_mixture_expectation {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} [NeZero n] {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) (F : Fin m → E → ℝ) (hF : ∀ a, Measurable (F a))
    {C : ℝ} (hMSP : MontgomerySmithPrussInput.{u, v} C) :
    let P := equalWeightMixture (fun i => μ.map (X i))
    (∫⁻ ω, ENNReal.ofReal (empiricalClassDiscrepancy P F (fun i => X i ω)) ∂μ) ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ y, ENNReal.ofReal (empiricalClassDiscrepancy P F y) ∂copyMeasure n P := by
  intro P
  letI : ∀ i : Fin n, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => isProbabilityMeasure_map (hX i).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  have hMeas := measurable_empiricalClassDiscrepancy (n := n) P F hF
  exact lintegral_le_of_scaled_tail (hMeas.comp (measurable_pi_lambda _ hX)) hMeas
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (zero_lt_one.trans_le hMSP.1)
    (fun _ ht => empiricalClassDiscrepancy_mixture_transfer hX hIndep F hF hMSP ht)

private theorem integrable_empiricalClassDiscrepancy {S E : Type*}
    [MeasurableSpace S] [MeasurableSpace E] {ν : Measure S} [IsFiniteMeasure ν] {n m : ℕ}
    (P : Measure E) (F : Fin m → E → ℝ) (hF : ∀ a, Measurable (F a))
    {Y : Fin n → S → E} (hY : ∀ i, Measurable (Y i))
    (hInt : ∀ a i, Integrable (fun s => F a (Y i s)) ν) :
    Integrable (fun s => empiricalClassDiscrepancy P F (fun i => Y i s)) ν := by
  let delta (a : Fin m) (s : S) := (n : ℝ)⁻¹ * (∑ i, F a (Y i s)) - ∫ z, F a z ∂P
  have hDelta (a : Fin m) : Integrable (delta a) ν :=
    ((integrable_finset_sum _ fun i _ => hInt a i).const_mul _).sub (integrable_const _)
  have hDom : Integrable (fun s => ∑ a, ‖delta a s‖) ν :=
    integrable_finset_sum _ fun a _ => (hDelta a).norm
  refine hDom.mono' ((measurable_empiricalClassDiscrepancy P F hF).comp
    (measurable_pi_lambda _ hY)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [empiricalClassDiscrepancy, Real.norm_of_nonneg (norm_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => norm_nonneg (delta a s))).mpr
  intro a
  exact Finset.single_le_sum (fun b _ => norm_nonneg (delta b s)) (Finset.mem_univ a)

/-- Integration of Equation (E.1) gives the discrepancy expectation bound for integrable classes. -/
theorem integral_empiricalClassDiscrepancy_mixture_le {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} [NeZero n] {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) (F : Fin m → E → ℝ) (hF : ∀ a, Measurable (F a))
    (hInt : ∀ a i, Integrable (fun ω => F a (X i ω)) μ)
    {C : ℝ} (hMSP : MontgomerySmithPrussInput.{u, v} C) :
    let P := equalWeightMixture (fun i => μ.map (X i))
    (∫ ω, empiricalClassDiscrepancy P F (fun i => X i ω) ∂μ) ≤
      C ^ 2 * ∫ y, empiricalClassDiscrepancy P F y ∂copyMeasure n P := by
  intro P
  letI : ∀ i : Fin n, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => isProbabilityMeasure_map (hX i).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  have hMixInt (a : Fin m) : Integrable (F a) P := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    exact integrable_finset_sum_measure.mpr fun i _ =>
      (integrable_map_measure (hF a).aestronglyMeasurable (hX i).aemeasurable).mpr (hInt a i)
  have hCopyInt (a : Fin m) (i : Fin n) :
      Integrable (fun y : Fin n → E => F a (y i)) (copyMeasure n P) := by
    apply (integrable_map_measure (hF a).aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
    simpa only [map_copy_eval] using hMixInt a
  have hOrig := integrable_empiricalClassDiscrepancy P F hF hX hInt
  have hCopy := integrable_empiricalClassDiscrepancy P F hF measurable_pi_apply hCopyInt
  have hBound := empiricalClassDiscrepancy_mixture_expectation hX hIndep F hF hMSP
  have hNonneg : ∀ y : Fin n → E, 0 ≤ empiricalClassDiscrepancy P F y := fun _ => norm_nonneg _
  change (∫⁻ ω, ENNReal.ofReal (empiricalClassDiscrepancy P F (fun i => X i ω)) ∂μ) ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ y, ENNReal.ofReal (empiricalClassDiscrepancy P F y) ∂copyMeasure n P at hBound
  rw [← ofReal_integral_eq_lintegral_ofReal hOrig (ae_of_all _ fun _ => norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hCopy (ae_of_all _ hNonneg),
    ← ENNReal.ofReal_mul (sq_nonneg C)] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg C) (integral_nonneg hNonneg))).mp hBound

end

end ModerateDeviations
