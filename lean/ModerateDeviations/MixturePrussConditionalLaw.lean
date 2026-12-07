import ModerateDeviations.MixturePrussOccupancy

/-! Averaging products of row laws over the uniform label sequence. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The uniform iid label sequence gives the same mass to every sequence. -/
theorem copyMeasure_uniform_labels_eq_smul_count {n : ℕ} [NeZero n] :
    copyMeasure n (uniformOn (Set.univ : Set (Fin n))) =
      ((n : ℝ≥0∞)⁻¹) ^ n • Measure.count := by
  let μ : Measure (Fin n) := uniformOn Set.univ
  letI : IsProbabilityMeasure μ := uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  change copyMeasure n μ = _
  apply Measure.ext_of_singleton
  intro a
  rw [copyMeasure, ← Set.univ_pi_singleton a, Measure.pi_pi, Set.univ_pi_singleton,
    Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  have h (j : Fin n) : μ {j} = (n : ℝ≥0∞)⁻¹ := by
    simp only [μ, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  simp [h]

/-- Every bijection of label sequences preserves the uniform iid label law. -/
theorem measurePreserving_copyMeasure_uniform_labels {n : ℕ} [NeZero n]
    (e : (Fin n → Fin n) ≃ (Fin n → Fin n)) :
    MeasurePreserving e (copyMeasure n (uniformOn Set.univ)) (copyMeasure n (uniformOn Set.univ)) := by
  have he : Measurable e := Measurable.of_discrete
  refine ⟨he, Measure.ext_of_singleton (fun a => ?_)⟩
  have hpre : e ⁻¹' ({a} : Set (Fin n → Fin n)) = {e.symm a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact e.apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply he (measurableSet_singleton _), hpre, copyMeasure_uniform_labels_eq_smul_count]
  simp only [Measure.smul_apply, Measure.count_singleton]

/-- The finite average of the conditional row products is the iid mixture law. -/
theorem copyMeasure_equalWeightMixture_eq_sum_labelProducts {E : Type*} [MeasurableSpace E]
    {n : ℕ} [NeZero n] (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)] :
    copyMeasure n (equalWeightMixture P) =
      ((n : ℝ≥0∞)⁻¹) ^ n • ∑ a : Fin n → Fin n, Measure.pi (P ∘ a) := by
  classical
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have hProd (a : Fin n → Fin n) : (Measure.pi (P ∘ a)) (Set.univ.pi S) =
      ∏ i, P (a i) (S i) := by
    letI : ∀ i : Fin n, IsProbabilityMeasure ((P ∘ a) i) := fun i =>
      inferInstanceAs (IsProbabilityMeasure (P (a i)))
    exact Measure.pi_pi _ _
  simp_rw [hProd, equalWeightMixture_apply]
  rw [← Fintype.prod_sum (fun (i j : Fin n) => P j (S i)), Finset.prod_mul_distrib]
  simp

/-- Averaging conditional label products gives the iid mixture event probability. -/
theorem lintegral_labelProduct_apply {E : Type*} [MeasurableSpace E]
    {n : ℕ} [NeZero n] (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    (S : Set (Fin n → E)) :
    (∫⁻ a : Fin n → Fin n, (Measure.pi (P ∘ a)) S ∂copyMeasure n (uniformOn Set.univ)) =
      copyMeasure n (equalWeightMixture P) S := by
  rw [copyMeasure_uniform_labels_eq_smul_count, lintegral_smul_measure, lintegral_count,
    tsum_fintype, smul_eq_mul, copyMeasure_equalWeightMixture_eq_sum_labelProducts P,
    Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]

/-- The conditional mixture identity in real probabilities. -/
theorem integral_labelProduct_real_apply {E : Type*} [MeasurableSpace E]
    {n : ℕ} [NeZero n] (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    (S : Set (Fin n → E)) :
    (∫ a : Fin n → Fin n, (Measure.pi (P ∘ a)).real S ∂copyMeasure n (uniformOn Set.univ)) =
      (copyMeasure n (equalWeightMixture P)).real S := by
  let f (a : Fin n → Fin n) := (Measure.pi (P ∘ a)) S
  have hf : Measurable f := Measurable.of_discrete
  have hfin (a : Fin n → Fin n) : f a < ∞ := by
    letI : ∀ i : Fin n, IsProbabilityMeasure ((P ∘ a) i) := fun i =>
      inferInstanceAs (IsProbabilityMeasure (P (a i)))
    exact measure_lt_top (Measure.pi (P ∘ a)) _
  simp only [measureReal_def]
  change (∫ a, (f a).toReal ∂copyMeasure n (uniformOn Set.univ)) = _
  rw [integral_toReal hf.aemeasurable (ae_of_all _ hfin)]
  exact congrArg ENNReal.toReal (lintegral_labelProduct_apply P S)

end

end ModerateDeviations
