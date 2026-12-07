import ModerateDeviations.SharpnessActivationPatterns
import RectangleCLTCompanion.SplitV4.RademacherCalibration

/-!
# The actual inactive Rademacher sum in the sharpness construction

Conditioned on the activation vector, the shared inactive signs have the
pinned scalar Rademacher law. A positive active column can be required
independently of the inactive sum.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal

noncomputable section

theorem activationPatternLaw_eq_familySignLaw (n : ℕ) :
    activationPatternLaw n = familySignLaw n := by
  have hFair : (PMF.uniformOfFintype Bool).toMeasure = familyBernoulli familyHalf := by
    apply Measure.ext_of_singleton
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_bool]
    cases b <;>
      norm_num [familyBernoulli, familyHalf, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply, ENNReal.ofReal_div_of_pos]
  change (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure) = _
  simp only [familySignLaw, hFair]

private theorem familySignLaw_map_embedding {m n : ℕ} (select : Fin m ↪ Fin n) :
    (familySignLaw n).map (fun z : Fin n → Bool => fun i => z (select i)) =
      familySignLaw m := by
  let ν := familyBernoulli familyHalf
  have hInd := (iIndepFun_copy_eval n ν).precomp select.injective
  have hMap := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin m => (measurable_pi_apply (select i)).aemeasurable)).mp hInd
  simp_rw [map_copy_eval] at hMap
  exact hMap

/-- Given a fixed activation vector, the sum of its shared inactive signs,
normalized by the square root of the inactive count, has the pinned
scalar Rademacher upper tail. -/
theorem activationPatternLaw_inactiveUpperTail {n : ℕ} (bits : Fin n → Bool) (x : ℝ) :
    let k := (Finset.univ.filter fun i => bits i = true).card
    (activationPatternLaw n).real {z | x <
      (1 / Real.sqrt (n - k : ℕ)) *
        ∑ i ∈ Finset.univ.filter (fun i => bits i = false), activationSign (z i)} =
      familyRademacherUpperTail (n - k) x := by
  let active := Finset.univ.filter fun i => bits i = true
  let inactive := Finset.univ.filter fun i => bits i = false
  let m := n - active.card
  have hComplement : inactive = Finset.univ \ active := by
    ext i
    cases h : bits i <;> simp [active, inactive, h]
  have hm : Fintype.card ↥inactive = m := by
    rw [Fintype.card_coe, hComplement, Finset.card_sdiff (Finset.subset_univ active),
      Finset.card_univ, Fintype.card_fin]
  let e : Fin m ≃ ↥inactive := (Fintype.equivFinOfCardEq hm).symm
  let select : Fin m ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let read := fun z : Fin n → Bool => fun i : Fin m => z (select i)
  let E := {z : Fin m → Bool | x < familyRademacherScalarSum z}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hSum (z : Fin n → Bool) :
      (∑ i ∈ inactive, activationSign (z i)) = ∑ i : Fin m, familySign (read z i) := by
    rw [← Finset.sum_coe_sort inactive]
    exact (Fintype.sum_equiv e (fun i => familySign (read z i))
      (fun i => activationSign (z i)) (fun _ => rfl)).symm
  have hSet : {z : Fin n → Bool | x < (1 / Real.sqrt (m : ℝ)) *
      ∑ i ∈ inactive, activationSign (z i)} = read ⁻¹' E := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, E, familyRademacherScalarSum, hSum z]
  change (activationPatternLaw n).real {z | x < (1 / Real.sqrt (m : ℝ)) *
      ∑ i ∈ inactive, activationSign (z i)} = (familySignLaw m).real E
  rw [hSet, activationPatternLaw_eq_familySignLaw, ← map_measureReal_apply (measurable_of_finite read) hE,
    show (familySignLaw n).map read = familySignLaw m from familySignLaw_map_embedding select]

/-- Requiring a column whose active signs are all positive multiplies the
inactive Rademacher tail by the exact occupancy probability. -/
theorem activationSignSample_positive_and_inactiveUpperTail {n d : ℕ}
    (bits : Fin n → Bool) (x : ℝ) :
    let k := (Finset.univ.filter fun i => bits i = true).card
    (copyMeasure n (activationPatternLaw (d + 1))).real
      {z : Fin n → Fin (d + 1) → Bool |
        x < (1 / Real.sqrt (n - k : ℕ)) *
          (∑ i ∈ Finset.univ.filter (fun i => bits i = false), activationSign (z i 0)) ∧
        ∃ j : Fin d, ∀ i, bits i = true → z i j.succ = true} =
      familyRademacherUpperTail (n - k) x * (1 - (1 - (1 / 2 : ℝ) ^ k) ^ d) := by
  let k := (Finset.univ.filter fun i => bits i = true).card
  let A := {z : Fin n → Bool | x < (1 / Real.sqrt (n - k : ℕ)) *
    ∑ i ∈ Finset.univ.filter (fun i => bits i = false), activationSign (z i)}
  calc
    _ = (activationPatternLaw n).real A * (1 - (1 - (1 / 2 : ℝ) ^ k) ^ d) :=
      activationSignSample_common_and_positive bits A
    _ = _ := by rw [show (activationPatternLaw n).real A = _
      from activationPatternLaw_inactiveUpperTail bits x]

end

end ModerateDeviations
