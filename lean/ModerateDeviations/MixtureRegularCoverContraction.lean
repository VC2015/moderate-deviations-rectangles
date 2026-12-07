import ModerateDeviations.MixtureSymmetricComparison
import ModerateDeviations.MixturePrussConditionalLaw

/-! The symmetric probability comparison from a coupling of two uniform
label samples. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators ENNReal

noncomputable section

private theorem map_pi_eval_probability {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] (i : ι) :
    (Measure.pi P).map (fun x : ι → E => x i) = P i := by
  classical
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  change Measure.pi P (Function.eval i ⁻¹' S) = _
  rw [← Set.univ_pi_update_univ, Measure.pi_pi]
  calc
    _ = ∏ j : ι, if j = i then P i S else 1 := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases h : j = i
      · subst j
        simp
      · simp [h, Function.update_of_ne h]
    _ = _ := Fintype.prod_ite_eq' i _

private theorem map_pi_select_probability {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace E] (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)]
    (select : κ → ι) (hSelect : Function.Injective select) :
    (Measure.pi P).map (fun x : ι → E => fun j => x (select j)) = Measure.pi (P ∘ select) := by
  have hEval : iIndepFun (fun i (x : ι → E) => x i) (Measure.pi P) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
    rw [show (fun x : ι → E => fun i => x i) = id from rfl, Measure.map_id]
    simp_rw [map_pi_eval_probability]
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply (select j)).aemeasurable)).mp
    (hEval.precomp hSelect)]
  simp only [map_pi_eval_probability]
  rfl

private theorem measurableSet_regularCover_sum_tail {ι : Type*} [Fintype ι] {m : ℕ} (t : ℝ) :
    MeasurableSet {x : ι → Vector m | t ≤ ‖∑ i, x i‖} :=
  measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm

/-- A fixed surjective assignment of labels gives the symmetric contraction
from one observation per label to the sum of all independent observations. -/
theorem symmetric_labelCover_sum_tail {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (P : κ → Measure (Vector m)) [∀ j, IsProbabilityMeasure (P j)]
    (hSym : ∀ j, (P j).map Neg.neg = P j)
    (label : ι → κ) (hCover : Function.Surjective label) (t : ℝ) :
    (Measure.pi P).real {x | t ≤ ‖∑ j, x j‖} ≤
      2 * (Measure.pi (P ∘ label)).real {x | t ≤ ‖∑ i, x i‖} := by
  classical
  choose pick hPick using hCover
  have hInj : Function.Injective pick := fun i j h =>
    (hPick i).symm.trans ((congrArg label h).trans (hPick j))
  let keep : Finset ι := Finset.univ.map ⟨pick, hInj⟩
  letI (i : ι) : IsProbabilityMeasure ((P ∘ label) i) :=
    inferInstanceAs (IsProbabilityMeasure (P (label i)))
  let R := Measure.pi (P ∘ label)
  letI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (Measure.pi (P ∘ label)))
  let A : Set (ι → Vector m) := {x | t ≤ ‖∑ j, x (pick j)‖}
  let B : Set (ι → Vector m) := {x | t ≤ ‖∑ i, x i‖}
  let flip (x : ι → Vector m) (i : ι) := if i ∈ keep then x i else -x i
  have hPickLaw : R.map (fun x : ι → Vector m => fun j => x (pick j)) = Measure.pi P := by
    rw [show R = Measure.pi (P ∘ label) from rfl, map_pi_select_probability _ _ hInj]
    congr 1
    funext j
    simp only [Function.comp_apply, hPick]
  have hA : (Measure.pi P).real {x | t ≤ ‖∑ j, x j‖} = R.real A := by
    rw [← hPickLaw, map_measureReal_apply (measurable_pi_iff.mpr (fun j => measurable_pi_apply (pick j)))
      (measurableSet_regularCover_sum_tail t)]
    rfl
  have hFlip : MeasurePreserving flip R R := by
    apply measurePreserving_pi (P ∘ label) (P ∘ label)
      (f := fun i (v : Vector m) => if i ∈ keep then v else -v)
    intro i
    by_cases hi : i ∈ keep
    · simpa only [hi, if_true] using
        (MeasurePreserving.id (P (label i)))
    · simp only [hi, if_false]
      exact ⟨measurable_neg, hSym (label i)⟩
  have hSum (x : ι → Vector m) : (∑ i, x i) + (∑ i, flip x i) =
      (2 : ℝ) • ∑ j, x (pick j) := by
    have hKeep : keep.sum x = ∑ j, x (pick j) := Finset.sum_map _ _ _
    rw [← hKeep, ← Finset.sum_add_distrib, Finset.smul_sum,
      show keep = Finset.univ.filter (fun i => i ∈ keep) by ext i; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ keep
    · simp [flip, hi, two_smul]
    · simp [flip, hi]
  have hSub : A ⊆ B ∪ flip ⁻¹' B := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · refine Or.inr ?_
      change t ≤ ‖∑ i, flip x i‖
      apply le_of_not_gt
      intro hOther
      have hNorm := norm_add_le (∑ i, x i) (∑ i, flip x i)
      rw [hSum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hNorm
      have hFirst : ‖∑ i, x i‖ < t := lt_of_not_ge hb
      change t ≤ ‖∑ j, x (pick j)‖ at hx
      linarith only [hNorm, hFirst, hOther, hx]
  rw [hA]
  calc
    _ ≤ R.real (B ∪ flip ⁻¹' B) := measureReal_mono hSub
    _ ≤ R.real B + R.real (flip ⁻¹' B) := measureReal_union_le _ _
    _ = _ := by
      rw [← map_measureReal_apply hFlip.measurable (measurableSet_regularCover_sum_tail t), hFlip.map_eq, two_mul]


/-- The two independent samples selected by fixed label lists have the
stated conditional laws. A covering pair bounds the original sum tail by
twice the sum of their conditional tails. -/
theorem symmetric_twoLabelCover_sum_tail {n m : ℕ}
    (P : Fin n → Measure (Vector m)) [∀ j, IsProbabilityMeasure (P j)]
    (hSym : ∀ j, (P j).map Neg.neg = P j) (a b : Fin n → Fin n)
    (hCover : ∀ j, (∃ i, a i = j) ∨ (∃ i, b i = j)) (t : ℝ) :
    (Measure.pi P).real {x | 2 * t ≤ ‖∑ j, x j‖} ≤
      2 * ((Measure.pi (P ∘ a)).real {x | t ≤ ‖∑ i, x i‖} +
        (Measure.pi (P ∘ b)).real {x | t ≤ ‖∑ i, x i‖}) := by
  let label (i : Bool × Fin n) := if i.1 then b i.2 else a i.2
  letI (i : Bool × Fin n) : IsProbabilityMeasure ((P ∘ label) i) :=
    inferInstanceAs (IsProbabilityMeasure (P (label i)))
  let R := Measure.pi (P ∘ label)
  letI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (Measure.pi (P ∘ label)))
  let E : Set (Fin n → Vector m) := {x | t ≤ ‖∑ i, x i‖}
  let E' : Set (Bool × Fin n → Vector m) := {x | 2 * t ≤ ‖∑ i, x i‖}
  let select (c : Bool) (x : Bool × Fin n → Vector m) (i : Fin n) := x (c,i)
  have hLabel : Function.Surjective label := by
    intro j
    rcases hCover j with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨(false, i), hi⟩
    · exact ⟨(true, i), hi⟩
  have hMarginal (c : Bool) : R.map (select c) =
      Measure.pi (fun i => P (if c then b i else a i)) := by
    exact map_pi_select_probability (P ∘ label) (fun i => (c,i)) (fun _ _ h => congrArg Prod.snd h)
  have hProb (c : Bool) : R.real ((select c) ⁻¹' E) =
      (Measure.pi (fun i => P (if c then b i else a i))).real E := by
    rw [← map_measureReal_apply (measurable_pi_iff.mpr (fun i => measurable_pi_apply (c,i)))
      (measurableSet_regularCover_sum_tail t), hMarginal]
  have hSub : E' ⊆ select false ⁻¹' E ∪ select true ⁻¹' E := by
    intro x hx
    by_cases hA : x ∈ select false ⁻¹' E
    · exact Or.inl hA
    · refine Or.inr ?_
      change t ≤ ‖∑ i, x (true,i)‖
      apply le_of_not_gt
      intro hB
      have hA' : ‖∑ i, x (false,i)‖ < t := lt_of_not_ge hA
      have hNorm := norm_add_le (∑ i, x (true,i)) (∑ i, x (false,i))
      change 2 * t ≤ ‖∑ i, x i‖ at hx
      rw [Fintype.sum_prod_type, Fintype.sum_bool] at hx
      linarith only [hx, hNorm, hA', hB]
  refine (symmetric_labelCover_sum_tail P hSym label hLabel (2*t)).trans ?_
  have hU := (measureReal_mono (μ := R) hSub).trans (measureReal_union_le _ _)
  rw [hProb false, hProb true] at hU
  exact mul_le_mul_of_nonneg_left hU (by norm_num)

/-- Integrating the fixed covering-pair contraction under a coupling of two
uniform label samples gives the Pruss comparison. Each conditional sample
law averages to the actual iid mixture law. -/
theorem symmetric_mixture_sum_tail_of_coupling {n m : ℕ} [NeZero n]
    (P : Fin n → Measure (Vector m)) [∀ j, IsProbabilityMeasure (P j)]
    (hSym : ∀ j, (P j).map Neg.neg = P j) (t : ℝ)
    (ν : Measure ((Fin n → Fin n) × (Fin n → Fin n))) [IsProbabilityMeasure ν]
    (hFst : ν.map Prod.fst = copyMeasure n (uniformOn (univ : Set (Fin n))))
    (hSnd : ν.map Prod.snd = copyMeasure n (uniformOn (univ : Set (Fin n))))
    (hCover : 1 / 2 ≤ ν.real {z | ∀ j, (∃ i, z.1 i = j) ∨ (∃ i, z.2 i = j)}) :
    (Measure.pi P).real {x | 2 * t ≤ ‖∑ j, x j‖} ≤
      8 * (copyMeasure n (equalWeightMixture P)).real {x | t ≤ ‖∑ i, x i‖} := by
  let S := Fin n → Fin n
  let good : Set (S × S) := {z | ∀ j, (∃ i, z.1 i = j) ∨ (∃ i, z.2 i = j)}
  let p := (Measure.pi P).real {x | 2 * t ≤ ‖∑ j, x j‖}
  let q (a : S) := (Measure.pi (P ∘ a)).real {x | t ≤ ‖∑ i, x i‖}
  let qMix := (copyMeasure n (equalWeightMixture P)).real {x | t ≤ ‖∑ i, x i‖}
  have hGood : MeasurableSet good := MeasurableSet.of_discrete
  have hNonneg (a : S) : 0 ≤ q a := measureReal_nonneg
  have hQ (a : S) : |q a| ≤ 1 := by
    letI (i : Fin n) : IsProbabilityMeasure ((P ∘ a) i) :=
      inferInstanceAs (IsProbabilityMeasure (P (a i)))
    rw [abs_of_nonneg (hNonneg a)]
    exact measureReal_le_one
  have hMeas : Measurable q := fun _ _ => MeasurableSet.of_discrete
  have hInt (f : S × S → S) (hf : Measurable f) : Integrable (q ∘ f) ν := by
    rw [← integrableOn_univ]
    apply ν.integrableOn_of_bounded (measure_ne_top _ _) (hMeas.comp hf).aestronglyMeasurable
    exact ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hQ (f z))
  have hPoint (z : S × S) : good.indicator (fun _ => p) z ≤ 2 * (q z.1 + q z.2) := by
    by_cases hz : z ∈ good
    · rw [Set.indicator_of_mem hz]
      exact symmetric_twoLabelCover_sum_tail P hSym z.1 z.2 hz t
    · simp only [Set.indicator_apply, hz, if_false]
      exact mul_nonneg (by norm_num) (add_nonneg (hNonneg z.1) (hNonneg z.2))
  have hIntegral := integral_mono ((integrable_const p).indicator hGood)
    (((hInt Prod.fst measurable_fst).add (hInt Prod.snd measurable_snd)).const_mul 2) hPoint
  rw [integral_indicator hGood, setIntegral_const, smul_eq_mul, integral_const_mul] at hIntegral
  change ν.real good * p ≤ 2 * (∫ z, (q ∘ Prod.fst) z + (q ∘ Prod.snd) z ∂ν) at hIntegral
  rw [integral_add (hInt Prod.fst measurable_fst) (hInt Prod.snd measurable_snd)] at hIntegral
  have hAverage := integral_labelProduct_real_apply P {x | t ≤ ‖∑ i, x i‖}
  have hFirst : (∫ z, (q ∘ Prod.fst) z ∂ν) = qMix := by
    calc
      _ = (∫ a, q a ∂ν.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hMeas.aestronglyMeasurable).symm
      _ = _ := by rw [hFst]; exact hAverage
  have hSecond : (∫ z, (q ∘ Prod.snd) z ∂ν) = qMix := by
    calc
      _ = (∫ a, q a ∂ν.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hMeas.aestronglyMeasurable).symm
      _ = _ := by rw [hSnd]; exact hAverage
  rw [hFirst, hSecond] at hIntegral
  have hHalf := mul_le_mul_of_nonneg_right hCover (show 0 ≤ p from measureReal_nonneg)
  change p ≤ 8 * qMix
  linarith only [hHalf, hIntegral]

end

end ModerateDeviations
