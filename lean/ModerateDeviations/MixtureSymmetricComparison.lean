import ModerateDeviations.MixtureSymmetrization
import ModerateDeviations.CopyArray

/-! The reduction from the symmetric regular-covering comparison to
Montgomery--Smith--Pruss's symmetrized tail bound. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- Precisely the symmetric regular-covering comparison cited by
Montgomery--Smith--Pruss as Pruss (1997), Proposition 1. -/
def PrussSymmetricMixtureInput : Prop :=
  ∀ {n m : ℕ} [NeZero n] (P : Fin n → Measure (Vector m)) [∀ i, IsProbabilityMeasure (P i)],
    (∀ i, (P i).map Neg.neg = P i) → ∀ t : ℝ, 0 < t →
      (Measure.pi P).real {x | 2 * t ≤ ‖∑ i, x i‖} ≤
        8 * (copyMeasure n (equalWeightMixture P)).real {x | t ≤ ‖∑ i, x i‖}

private theorem measurableSet_vectorSum_norm_tail {n m : ℕ} (t : ℝ) :
    MeasurableSet {x : Fin n → Vector m | t ≤ ‖∑ i, x i‖} :=
  measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm

/-- MSP (5). The independent-copy differences have the correct mixed
law when paired draws share their label. Their two marginal iid sums
give the final factor two. -/
theorem symmetrized_sum_tail_le_mixture_of_pruss {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} [NeZero n]
    {X : Fin n → Ω → Vector m} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    (hPruss : PrussSymmetricMixtureInput) (t : ℝ) (ht : 0 < t) :
    let P := equalWeightMixture (fun i => μ.map (X i))
    (μ.prod μ).real {z | 4 * t ≤ ‖(∑ i, X i z.1) - (∑ i, X i z.2)‖} ≤
      16 * (copyMeasure n P).real {x | t ≤ ‖∑ i, x i‖} := by
  let ν := copyMeasure 2 μ
  let P (i : Fin n) := μ.map (X i)
  let D (i : Fin n) (ω : Fin 2 → Ω) := X i (ω 0) - X i (ω 1)
  let sub : Vector m × Vector m → Vector m := fun z => z.1 - z.2
  let R (i : Fin n) := ((P i).prod (P i)).map sub
  letI (i : Fin n) : IsProbabilityMeasure (P i) := isProbabilityMeasure_map (hX i).aemeasurable
  have hsub : Measurable sub := measurable_fst.sub measurable_snd
  letI (i : Fin n) : IsProbabilityMeasure (R i) := isProbabilityMeasure_map hsub.aemeasurable
  let F : Vector (2 * m) → Vector m := fun x j =>
    x (finProdFinEquiv (0, j)) - x (finProdFinEquiv (1, j))
  have hF : Measurable F := measurable_pi_iff.mpr (fun j => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hD (i : Fin n) : D i = F ∘ copyArray (k := 2) X i := by
    funext ω j
    simp only [D, F, Function.comp_apply, copyArray_apply, Pi.sub_apply]
  have hDm (i : Fin n) : Measurable (D i) := by
    rw [hD i]
    exact hF.comp (measurable_copyArray hX i)
  have hDind : iIndepFun D ν := by
    have hA := (independent_copyArray (k := 2) hX hInd).comp (fun _ => F) (fun _ => hF)
    rw [show D = fun i => F ∘ copyArray (k := 2) X i from funext hD]
    exact hA
  have hPair := measurePreserving_finTwoArrow μ
  have hMarg (i : Fin n) : ν.map (D i) = R i := by
    let f : Ω × Ω → Vector m × Vector m := Prod.map (X i) (X i)
    have hfm : Measurable f := (hX i).prodMap (hX i)
    have hD' : D i = sub ∘ f ∘ (MeasurableEquiv.finTwoArrow : (Fin 2 → Ω) ≃ᵐ Ω × Ω) := by
      funext ω
      rfl
    rw [hD', ← Measure.map_map hsub (hfm.comp hPair.measurable), ← Measure.map_map hfm hPair.measurable]
    change (((ν.map MeasurableEquiv.finTwoArrow).map f).map sub) = _
    rw [show ν.map MeasurableEquiv.finTwoArrow = μ.prod μ from hPair.map_eq]
    unfold R P f
    rw [← Measure.map_prod_map μ μ (hX i) (hX i)]
  have hSym (i : Fin n) : (R i).map Neg.neg = R i := map_neg_symmetrizedLaw (P i)
  have hFull : ν.map (fun ω i => D i ω) = Measure.pi R := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hDm i).aemeasurable)).mp hDind
    rw [h]
    simp only [hMarg]
  have hOrig : (μ.prod μ).real {z | 4 * t ≤ ‖(∑ i, X i z.1) - (∑ i, X i z.2)‖} =
      (Measure.pi R).real {x | 4 * t ≤ ‖∑ i, x i‖} := by
    let B : Set (Ω × Ω) := {z | 4 * t ≤ ‖(∑ i, X i z.1) - (∑ i, X i z.2)‖}
    have hB : MeasurableSet B := measurableSet_le measurable_const
      ((Finset.measurable_sum _ (fun i _ => (hX i).comp measurable_fst)).sub
        (Finset.measurable_sum _ (fun i _ => (hX i).comp measurable_snd))).norm
    rw [show μ.prod μ = ν.map MeasurableEquiv.finTwoArrow from hPair.map_eq.symm,
      map_measureReal_apply hPair.measurable hB, ← hFull,
      map_measureReal_apply (measurable_pi_iff.mpr hDm) (measurableSet_vectorSum_norm_tail _)]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, B, D, Finset.sum_sub_distrib]
    rfl
  have hWeighted : (sameLabelPairedMixture P).map sub = equalWeightMixture R := by
    exact map_equalWeightMixture _ hsub
  have hMixture : (copyMeasure n (equalWeightMixture R)).real {x | 2 * t ≤ ‖∑ i, x i‖} =
      (copyMeasure n (sameLabelPairedMixture P)).real
        {z | 2 * t ≤ ‖∑ i, ((z i).1 - (z i).2)‖} := by
    letI : IsProbabilityMeasure (sameLabelPairedMixture P) := instIsProbabilityMeasureEqualWeightMixture _
    have hMapMeas : Measurable (fun z : Fin n → Vector m × Vector m => fun i => sub (z i)) :=
      measurable_pi_iff.mpr (fun i => hsub.comp (measurable_pi_apply i))
    rw [← hWeighted, ← map_copyMeasure_coordwise _ n hsub,
      map_measureReal_apply hMapMeas (measurableSet_vectorSum_norm_tail _)]
    rfl
  have hCompare := hPruss R hSym (2 * t) (by positivity)
  rw [show 2 * (2 * t) = 4 * t by ring, hMixture] at hCompare
  rw [hOrig]
  refine hCompare.trans ?_
  have hTail := sameLabelPairedMixture_diff_tail_le P (2 * t)
  rw [show 2 * t / 2 = t by ring] at hTail
  exact (mul_le_mul_of_nonneg_left hTail (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)

end

end ModerateDeviations
