import ModerateDeviations.MixturePrussOccupancy
import ModerateDeviations.MixtureSymmetrization
import Mathlib.Logic.Equiv.Fintype

/-! A coupling of uniform label arrays for the symmetric regular-covering comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private theorem exists_label_completion {n : ℕ} (a : Fin n → Fin n)
    (ha : n ≤ 2 * (Finset.univ.image a).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, (∃ i, a i = j) ∨ (∃ i, σ (a i) = j) := by
  classical
  let visited : Finset (Fin n) := Finset.univ.image a
  have hCard : visitedᶜ.card ≤ visited.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    dsimp only [visited] at *
    omega
  obtain ⟨selected, hSub, hSize⟩ := Finset.exists_subset_card_eq hCard
  let e : selected ≃ (visitedᶜ : Finset (Fin n)) := Finset.equivOfCardEq hSize
  refine ⟨e.extendSubtype, fun j => ?_⟩
  by_cases hj : j ∈ visited
  · left
    simpa [visited] using hj
  · right
    let missing : (visitedᶜ : Finset (Fin n)) := ⟨j, Finset.mem_compl.mpr hj⟩
    obtain ⟨i, hi⟩ : ∃ i, a i = (e.symm missing : Fin n) := by
      have hMem : (e.symm missing : Fin n) ∈ visited := hSub (e.symm missing).2
      simpa [visited] using hMem
    refine ⟨i, ?_⟩
    rw [hi, e.extendSubtype_apply_of_mem _ (e.symm missing).2, e.apply_symm_apply]

private def prussCompletion {n : ℕ} (a : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  if h : n ≤ 2 * (Finset.univ.image a).card then
    (exists_label_completion a h).choose
  else Equiv.refl _

private theorem prussCompletion_covers {n : ℕ} (a : Fin n → Fin n)
    (ha : n ≤ 2 * (Finset.univ.image a).card) :
    ∀ j, (∃ i, a i = j) ∨ (∃ i, prussCompletion a (a i) = j) := by
  rw [prussCompletion, dif_pos ha]
  exact (exists_label_completion a ha).choose_spec

private theorem map_uniformOn_univ_equiv {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (e : Equiv.Perm E) :
    (uniformOn (Set.univ : Set E)).map e = uniformOn Set.univ := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton x)]
  have h : e ⁻¹' ({x} : Set E) = {e.symm x} := by
    ext y
    exact e.apply_eq_iff_eq_symm_apply
  rw [h, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

private theorem map_pruss_label_array {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) :
    let u := uniformOn (Set.univ : Set (Fin n))
    (copyMeasure n u).map (fun a : Fin n → Fin n => p ∘ a) = copyMeasure n u := by
  intro u
  letI : IsProbabilityMeasure u := uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  change (copyMeasure n u).map (fun a : Fin n → Fin n => fun i => p (a i)) = _
  rw [map_copyMeasure_coordwise u n (measurable_of_finite (p : Fin n → Fin n))]
  exact congrArg (copyMeasure n) (map_uniformOn_univ_equiv p)

/-- Two uniform label arrays can be coupled so that they cover all the labels whenever
one uniform array visits at least half the labels. -/
theorem uniform_label_pruss_coupling {n : ℕ} [NeZero n] :
    let u := copyMeasure n (uniformOn (Set.univ : Set (Fin n)))
    ∃ ν : Measure ((Fin n → Fin n) × (Fin n → Fin n)),
      IsProbabilityMeasure ν ∧ ν.map Prod.fst = u ∧ ν.map Prod.snd = u ∧
      u.real {a | n ≤ 2 * (Finset.univ.image a).card} ≤
        ν.real {z | ∀ j, (∃ i, z.1 i = j) ∨ (∃ i, z.2 i = j)} := by
  classical
  intro u
  letI : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  letI : IsProbabilityMeasure u := by
    dsimp only [u]
    infer_instance
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  letI : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  let v := uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))
  letI : IsProbabilityMeasure v := uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  -- A uniform permutation preserves the iid labels, and right composition
  -- with the completion permutation preserves that uniform permutation law.
  let F (z : (Fin n → Fin n) × Equiv.Perm (Fin n)) := z.2 ∘ z.1
  let G (z : (Fin n → Fin n) × Equiv.Perm (Fin n)) := z.2 ∘ prussCompletion z.1 ∘ z.1
  have hF : Measurable F := measurable_of_finite _
  have hG : Measurable G := measurable_of_finite _
  let ν := (u.prod v).map (fun z => (F z, G z))
  have hMapF : (u.prod v).map F = u := by
    ext A hA
    rw [Measure.map_apply hF hA, Measure.prod_apply_symm (hF hA)]
    have h (p : Equiv.Perm (Fin n)) : u ((fun a => (a, p)) ⁻¹' (F ⁻¹' A)) = u A := by
      calc
        _ = (u.map (fun a : Fin n → Fin n => p ∘ a)) A := by
          rw [Measure.map_apply (measurable_of_finite _) hA]
          rfl
        _ = _ := congrArg (fun μ : Measure (Fin n → Fin n) => μ A) (map_pruss_label_array p)
    simp only [h, lintegral_const, measure_univ, mul_one]
  refine ⟨ν, isProbabilityMeasure_map (hF.prodMk hG).aemeasurable, ?_, ?_, ?_⟩
  · change ((u.prod v).map (fun z => (F z, G z))).map Prod.fst = u
    rw [Measure.map_map measurable_fst (hF.prodMk hG)]
    change (u.prod v).map F = u
    exact hMapF
  · change ((u.prod v).map (fun z => (F z, G z))).map Prod.snd = u
    rw [Measure.map_map measurable_snd (hF.prodMk hG)]
    change (u.prod v).map G = u
    have hEq : (u.prod v).map G = (u.prod v).map F := by
      ext A hA
      rw [Measure.map_apply hG hA, Measure.map_apply hF hA,
        Measure.prod_apply (hG hA), Measure.prod_apply (hF hA)]
      apply lintegral_congr
      intro a
      let e : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight (prussCompletion a)
      have he : v.map e = v := map_uniformOn_univ_equiv e
      let B := (fun p : Equiv.Perm (Fin n) => F (a, p)) ⁻¹' A
      have hB : MeasurableSet B := MeasurableSet.of_discrete
      change v (e ⁻¹' B) = v B
      rw [← Measure.map_apply (measurable_of_finite _) hB, he]
    exact hEq.trans hMapF
  · let H : Set (Fin n → Fin n) := {a | n ≤ 2 * (Finset.univ.image a).card}
    let C : Set ((Fin n → Fin n) × (Fin n → Fin n)) :=
      {z | ∀ j, (∃ i, z.1 i = j) ∨ (∃ i, z.2 i = j)}
    have hSub : Prod.fst ⁻¹' H ⊆ (fun z => (F z, G z)) ⁻¹' C := by
      intro z hz
      change n ≤ 2 * (Finset.univ.image z.1).card at hz
      intro j
      rcases prussCompletion_covers z.1 hz (z.2.symm j) with h | h
      · obtain ⟨i, hi⟩ := h
        exact Or.inl ⟨i, by simp only [F, Function.comp_apply, hi, Equiv.apply_symm_apply]⟩
      · obtain ⟨i, hi⟩ := h
        exact Or.inr ⟨i, by simp only [G, Function.comp_apply, hi, Equiv.apply_symm_apply]⟩
    have hH : MeasurableSet H := MeasurableSet.of_discrete
    have hC : MeasurableSet C := MeasurableSet.of_discrete
    have hProd : (u.prod v).map Prod.fst = u := by simp
    change u.real H ≤ ν.real C
    rw [← hProd, map_measureReal_apply measurable_fst hH, show ν = _ from rfl,
      map_measureReal_apply (hF.prodMk hG) hC]
    exact measureReal_mono hSub

/-- The coupled uniform label arrays cover every label with probability at least one half. -/
theorem uniform_label_pruss_coupling_half {n : ℕ} [NeZero n] :
    let u := copyMeasure n (uniformOn (Set.univ : Set (Fin n)))
    ∃ ν : Measure ((Fin n → Fin n) × (Fin n → Fin n)),
      IsProbabilityMeasure ν ∧ ν.map Prod.fst = u ∧ ν.map Prod.snd = u ∧
      1 / 2 ≤ ν.real {z | ∀ j, (∃ i, z.1 i = j) ∨ (∃ i, z.2 i = j)} := by
  intro u
  letI : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  letI : IsProbabilityMeasure u := by
    dsimp only [u]
    infer_instance
  obtain ⟨ν, hProb, hF, hG, hCover⟩ := uniform_label_pruss_coupling (n := n)
  refine ⟨ν, hProb, hF, hG, (uniform_label_occupancy_half (n := n)).trans ?_⟩
  refine (measureReal_mono (μ := u) ?_).trans hCover
  intro a ha
  change (n : ℝ) / 2 < ((Finset.univ.image a).card : ℝ) at ha
  change n ≤ 2 * (Finset.univ.image a).card
  have h : (n : ℝ) < 2 * ((Finset.univ.image a).card : ℝ) := by linarith only [ha]
  exact Nat.le_of_lt (by exact_mod_cast h)

end

end ModerateDeviations
