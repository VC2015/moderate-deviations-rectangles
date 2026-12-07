import ModerateDeviations.MixtureTransfer

/-! Symmetrization with independent draws conditional on their shared mixture label. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

universe u v

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- A symmetric independent perturbation can hide a norm tail in at most half
of its sign choices. This is the two-summand Lévy contraction used by Pruss. -/
theorem symmetric_add_tail_contraction [NormedSpace ℝ E] (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQ : Q.map Neg.neg = Q) (t : ℝ) :
    P.real {x | t ≤ ‖x‖} ≤ 2 * (P.prod Q).real {z | t ≤ ‖z.1 + z.2‖} := by
  let A : Set E := {x | t ≤ ‖x‖}
  let B : Set (E × E) := {z | t ≤ ‖z.1 + z.2‖}
  let C : Set (E × E) := {z | t ≤ ‖z.1 - z.2‖}
  have hSub : A ×ˢ Set.univ ⊆ B ∪ C := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    by_contra h
    have hb : ‖x + y‖ < t := lt_of_not_ge fun hh => h (Or.inl hh)
    have hc : ‖x - y‖ < t := lt_of_not_ge fun hh => h (Or.inr hh)
    have hSum := norm_add_le (x + y) (x - y)
    rw [show x + y + (x - y) = x + x by abel, ← two_smul ℝ x, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hSum
    change t ≤ ‖x‖ at hx
    linarith only [hx, hb, hc, hSum]
  have hNeg : Measurable (Prod.map (id : E → E) (Neg.neg : E → E)) :=
    measurable_id.prodMap measurable_neg
  have hBm : MeasurableSet B := measurableSet_le measurable_const (measurable_fst.add measurable_snd).norm
  have hEq : (P.prod Q).real C = (P.prod Q).real B := by
    have hC : Prod.map (id : E → E) (Neg.neg : E → E) ⁻¹' B = C := by
      ext z
      simp [B, C, sub_eq_add_neg]
    rw [← hC, ← map_measureReal_apply hNeg hBm, ← Measure.map_prod_map P Q measurable_id measurable_neg,
      Measure.map_id, hQ]
  calc
    P.real A = (P.prod Q).real (A ×ˢ Set.univ) := by
      rw [measureReal_prod_prod, measureReal_univ_eq_one, mul_one]
    _ ≤ _ := measureReal_mono hSub
    _ ≤ (P.prod Q).real B + (P.prod Q).real C := measureReal_union_le _ _
    _ = _ := by rw [hEq, two_mul]

omit [SecondCountableTopology E] in
/-- Independent copies compare deviations of the norm from its median to the
symmetrized norm, with the factor two of MSP (6). -/
theorem norm_median_deviation_tail_le_symmetrization {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → E} (hS : Measurable S)
    {M t : ℝ} (ht : 0 < t)
    (hMlo : 1 / 2 ≤ μ.real {x | ‖S x‖ ≤ M})
    (hMhi : 1 / 2 ≤ μ.real {x | M ≤ ‖S x‖}) :
    μ.real {x | t ≤ |‖S x‖ - M|} ≤
      2 * (μ.prod μ).real {z | t ≤ ‖S z.1 - S z.2‖} := by
  let U : Set Ω := {x | M + t ≤ ‖S x‖}
  let L : Set Ω := {x | ‖S x‖ ≤ M - t}
  let U₀ : Set Ω := {x | M ≤ ‖S x‖}
  let L₀ : Set Ω := {x | ‖S x‖ ≤ M}
  have hDisj : Disjoint U L := Set.disjoint_left.mpr (fun x hx hy => by
    change M + t ≤ ‖S x‖ at hx
    change ‖S x‖ ≤ M - t at hy
    linarith only [ht, hx, hy])
  have hEvent : {x | t ≤ |‖S x‖ - M|} = U ∪ L := by
    ext x
    change (t ≤ |‖S x‖ - M|) ↔ M + t ≤ ‖S x‖ ∨ ‖S x‖ ≤ M - t
    rw [le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
    · rintro (h | h)
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
  have hSub : U ×ˢ L₀ ∪ L ×ˢ U₀ ⊆ {z | t ≤ ‖S z.1 - S z.2‖} := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · change M + t ≤ ‖S x‖ at hx
      change ‖S y‖ ≤ M at hy
      exact (show t ≤ ‖S x‖ - ‖S y‖ by linarith only [hx, hy]).trans
        ((le_abs_self _).trans (abs_norm_sub_norm_le _ _))
    · change ‖S x‖ ≤ M - t at hx
      change M ≤ ‖S y‖ at hy
      exact (show t ≤ -(‖S x‖ - ‖S y‖) by linarith only [hx, hy]).trans
        ((neg_le_abs _).trans (abs_norm_sub_norm_le _ _))
  have hLL : MeasurableSet L := measurableSet_le hS.norm measurable_const
  have hU₀ : MeasurableSet U₀ := measurableSet_le measurable_const hS.norm
  have hProdDisj : Disjoint (U ×ˢ L₀) (L ×ˢ U₀) :=
    Set.disjoint_left.mpr (fun z hz hw => (Set.disjoint_left.mp hDisj) hz.1 hw.1)
  have hMass := measureReal_mono (μ := μ.prod μ) hSub
  rw [measureReal_union hProdDisj (hLL.prod hU₀), measureReal_prod_prod, measureReal_prod_prod] at hMass
  have hHalfU := mul_le_mul_of_nonneg_left hMlo (measureReal_nonneg (μ := μ) (s := U))
  have hHalfL := mul_le_mul_of_nonneg_left hMhi (measureReal_nonneg (μ := μ) (s := L))
  change μ.real U * (1 / 2) ≤ μ.real U * μ.real L₀ at hHalfU
  change μ.real L * (1 / 2) ≤ μ.real L * μ.real U₀ at hHalfL
  rw [hEvent, measureReal_union hDisj hLL]
  linarith only [hMass, hHalfU, hHalfL]

/-- The paired draws are independent within a label and share that label. -/
def sameLabelPairedMixture {F : Type*} [MeasurableSpace F] {n : ℕ}
    (P : Fin n → Measure F) : Measure (F × F) :=
  equalWeightMixture (fun i => (P i).prod (P i))

theorem map_fst_sameLabelPairedMixture {F : Type*} [MeasurableSpace F] {n : ℕ}
    (P : Fin n → Measure F)
    [∀ i, IsProbabilityMeasure (P i)] :
    (sameLabelPairedMixture P).map Prod.fst = equalWeightMixture P := by
  unfold sameLabelPairedMixture
  rw [map_equalWeightMixture _ measurable_fst]
  simp only [Measure.map_fst_prod, measure_univ, one_smul]

theorem map_snd_sameLabelPairedMixture {F : Type*} [MeasurableSpace F] {n : ℕ}
    (P : Fin n → Measure F)
    [∀ i, IsProbabilityMeasure (P i)] :
    (sameLabelPairedMixture P).map Prod.snd = equalWeightMixture P := by
  unfold sameLabelPairedMixture
  rw [map_equalWeightMixture _ measurable_snd]
  simp only [Measure.map_snd_prod, measure_univ, one_smul]

/-- Exchangeability of independent copies makes their difference symmetric. -/
theorem map_neg_symmetrizedLaw (P : Measure E) [IsProbabilityMeasure P] :
    (((P.prod P).map (fun z : E × E => z.1 - z.2)).map Neg.neg) =
      (P.prod P).map (fun z : E × E => z.1 - z.2) := by
  let diff := fun z : E × E => z.1 - z.2
  have hd : Measurable diff := measurable_fst.sub measurable_snd
  calc
    _ = ((P.prod P).map Prod.swap).map diff := by
      change ((P.prod P).map diff).map Neg.neg = _
      rw [Measure.map_map measurable_neg hd, Measure.map_map hd measurable_swap]
      congr 1
      funext z
      exact neg_sub _ _
    _ = _ := by rw [Measure.prod_swap]

/-- Mapping each copy by the same function produces the actual iid pushforward law. -/
theorem map_copyMeasure_coordwise {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) {f : Ω → F} (hf : Measurable f) :
    (copyMeasure n P).map (fun x : Fin n → Ω => fun i => f (x i)) =
      copyMeasure n (P.map f) :=
  (measurePreserving_pi (fun _ : Fin n => P) (fun _ : Fin n => P.map f)
    (f := fun _ => f) (fun _ => ⟨hf, rfl⟩)).map_eq

/-- The norm tail of the same-label symmetrized mixture is bounded by twice
the original iid mixture tail at half the threshold. -/
theorem sameLabelPairedMixture_diff_tail_le {n : ℕ} [NeZero n] (P : Fin n → Measure E)
    [∀ i, IsProbabilityMeasure (P i)] (t : ℝ) :
    (copyMeasure n (sameLabelPairedMixture P)).real
      {z | t ≤ ‖∑ i, ((z i).1 - (z i).2)‖} ≤
      2 * (copyMeasure n (equalWeightMixture P)).real {x | t / 2 ≤ ‖∑ i, x i‖} := by
  let paired := sameLabelPairedMixture P
  let W := copyMeasure n paired
  let Ω := Fin n → E × E
  let A : Set (Fin n → E) := {x | t / 2 ≤ ‖∑ i, x i‖}
  let fst : Ω → Fin n → E := fun z i => (z i).1
  let snd : Ω → Fin n → E := fun z i => (z i).2
  letI : IsProbabilityMeasure paired := instIsProbabilityMeasureEqualWeightMixture _
  have hMeas : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hMeasF : Measurable fst := measurable_pi_iff.mpr (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hMeasS : Measurable snd := measurable_pi_iff.mpr (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hF : W.map fst = copyMeasure n (equalWeightMixture P) := by
    change (copyMeasure n paired).map fst = _
    rw [show fst = (fun z : Fin n → E × E => fun i => (z i).1) from rfl,
      map_copyMeasure_coordwise paired n measurable_fst, map_fst_sameLabelPairedMixture]
  have hS : W.map snd = copyMeasure n (equalWeightMixture P) := by
    change (copyMeasure n paired).map snd = _
    rw [show snd = (fun z : Fin n → E × E => fun i => (z i).2) from rfl,
      map_copyMeasure_coordwise paired n measurable_snd, map_snd_sameLabelPairedMixture]
  have hSub : {z : Ω | t ≤ ‖∑ i, ((z i).1 - (z i).2)‖} ⊆ fst ⁻¹' A ∪ snd ⁻¹' A := by
    intro z hz
    by_contra hh
    have h₁ : ‖∑ i, (z i).1‖ < t / 2 := lt_of_not_ge (fun h => hh (Or.inl h))
    have h₂ : ‖∑ i, (z i).2‖ < t / 2 := lt_of_not_ge (fun h => hh (Or.inr h))
    change t ≤ ‖∑ i, ((z i).1 - (z i).2)‖ at hz
    rw [Finset.sum_sub_distrib] at hz
    linarith only [hz, h₁, h₂, norm_sub_le (∑ i, (z i).1) (∑ i, (z i).2)]
  calc
    _ ≤ W.real (fst ⁻¹' A ∪ snd ⁻¹' A) := measureReal_mono hSub
    _ ≤ W.real (fst ⁻¹' A) + W.real (snd ⁻¹' A) := measureReal_union_le _ _
    _ = _ := by
      rw [← map_measureReal_apply hMeasF hMeas, ← map_measureReal_apply hMeasS hMeas, hF, hS, two_mul]

end

end ModerateDeviations
