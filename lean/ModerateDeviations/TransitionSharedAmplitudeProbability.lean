import ModerateDeviations.TransitionSharedAmplitude
import ModerateDeviations.SharpnessActivationSampling

/-! Exact conditional column tails and binomial mixtures for the shared-amplitude sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal

noncomputable section

/-- The one-dimensional threshold score for the two types of maxima. -/
def MaximumKind.scalarScore (kind : MaximumKind) (u : ℝ) : ℝ :=
  match kind with
  | .oneSided => u
  | .absolute => |u|

theorem MaximumKind.mem_rectangle_iff_scalarScore (kind : MaximumKind)
    {d : ℕ} (z : Vector d) (x : ℝ) :
    z ∈ (kind.rectangle d x).carrier ↔ ∀ j, kind.scalarScore (z j) ≤ x := by
  cases kind
  · simp [MaximumKind.rectangle, MaximumKind.scalarScore, oneSidedMaximumRectangle,
      ClosedRectangle.mem_carrier]
  · by_cases hx : 0 ≤ x
    · simp only [MaximumKind.rectangle, MaximumKind.scalarScore, absoluteMaximumRectangle, dif_pos hx,
        ClosedRectangle.mem_carrier, EReal.coe_le_coe_iff, abs_le]
    · simp only [MaximumKind.rectangle, MaximumKind.scalarScore, absoluteMaximumRectangle, dif_neg hx,
        ClosedRectangle.mem_carrier]
      apply forall_congr'
      intro j
      simp [not_le.mpr (lt_of_not_ge hx), show ¬ |z j| ≤ x from fun h => hx ((abs_nonneg _).trans h)]

/-- The count on the independent Bernoulli mark space. -/
def sharedAmplitudeMarkCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => b i = true).card

/-- At a fixed mark configuration, the exact self-normalized statistic
is a weighted sum of fair signs. -/
def sharedAmplitudeColumnStatistic {n : ℕ} (a : ℝ) (b z : Fin n → Bool) : ℝ :=
  let k := sharedAmplitudeMarkCount b
  (∑ i, activatedCoordinate (b i) (activationSign (z i)) a (activationSign (z i))) /
    Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2)

def sharedAmplitudeColumnExit (kind : MaximumKind) {n : ℕ} (a x : ℝ) (b : Fin n → Bool) : ℝ :=
  (activationPatternLaw n).real {z | x < kind.scalarScore (sharedAmplitudeColumnStatistic a b z)}

/-- Separate the signs on unmarked and marked rows. -/
def sharedAmplitudeSplitStatistic (n k : ℕ) (a : ℝ)
    (z : (Fin (n - k) → Bool) × (Fin k → Bool)) : ℝ :=
  ((∑ i, activationSign (z.1 i)) + a * ∑ i, activationSign (z.2 i)) /
    Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2)

def sharedAmplitudeCountExit (kind : MaximumKind) (n k : ℕ) (a x : ℝ) : ℝ :=
  ((activationPatternLaw (n - k)).prod (activationPatternLaw k)).real
    {z | x < kind.scalarScore (sharedAmplitudeSplitStatistic n k a z)}

/-- The conditional column probability depends only on the number of
marks. The signs in the two blocks are independent. -/
theorem sharedAmplitudeColumnExit_eq_countExit (kind : MaximumKind)
    {n : ℕ} (a x : ℝ) (b : Fin n → Bool) :
    sharedAmplitudeColumnExit kind a x b =
      sharedAmplitudeCountExit kind n (sharedAmplitudeMarkCount b) a x := by
  classical
  let k := sharedAmplitudeMarkCount b
  let U := {i : Fin n // b i = false}
  let V := {i : Fin n // ¬ b i = false}
  let S := Finset.univ.filter (fun i => b i = true)
  let S' := Finset.univ.filter (fun i => b i = false)
  have hComp : S' = Finset.univ \ S := by
    ext i
    cases hi : b i <;> simp [S, S', hi]
  have hCardU : Fintype.card U = n - k := by
    change Fintype.card {i : Fin n // b i = false} = _
    rw [Fintype.card_subtype, show (Finset.univ.filter fun i => b i = false) = S' from rfl,
      hComp, Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rfl
  have hCardV : Fintype.card V = k := by
    change Fintype.card {i : Fin n // ¬ b i = false} = _
    rw [Fintype.card_subtype]
    congr 1
    ext i
    cases hi : b i <;> simp [k, sharedAmplitudeMarkCount, hi]
  let eU : Fin (n - k) ≃ U := (Fintype.equivFinOfCardEq hCardU).symm
  let eV : Fin k ≃ V := (Fintype.equivFinOfCardEq hCardV).symm
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  let split : (Fin n → Bool) → (U → Bool) × (V → Bool) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Bool) (fun i => b i = false)
  let readU := MeasurableEquiv.piCongrLeft (fun _ : Fin (n - k) => Bool) eU.symm
  let readV := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Bool) eV.symm
  have hSplit : MeasurePreserving split (activationPatternLaw n)
      ((Measure.pi fun _ : U => μ).prod (Measure.pi fun _ : V => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (fun i => b i = false)
  have hReadU : MeasurePreserving readU (Measure.pi fun _ : U => μ) (activationPatternLaw (n - k)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n - k) => μ) eU.symm
  have hReadV : MeasurePreserving readV (Measure.pi fun _ : V => μ) (activationPatternLaw k) :=
    measurePreserving_piCongrLeft (fun _ : Fin k => μ) eV.symm
  let read := (Prod.map readU readV) ∘ split
  have hProd : MeasurePreserving (Prod.map readU readV)
      ((Measure.pi fun _ : U => μ).prod (Measure.pi fun _ : V => μ))
      ((activationPatternLaw (n - k)).prod (activationPatternLaw k)) := by
    refine ⟨hReadU.measurable.prodMap hReadV.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ hReadU.measurable hReadV.measurable,
      hReadU.map_eq, hReadV.map_eq]
  have hRead : MeasurePreserving read (activationPatternLaw n)
      ((activationPatternLaw (n - k)).prod (activationPatternLaw k)) := hProd.comp hSplit
  have hFn (z : Fin n → Bool) :
      sharedAmplitudeColumnStatistic a b z = sharedAmplitudeSplitStatistic n k a (read z) := by
    unfold sharedAmplitudeColumnStatistic sharedAmplitudeSplitStatistic
    dsimp only
    have hSum := activation_weighted_sum b (fun i => activationSign (z i))
      (fun i => activationSign (z i)) (fun _ => 1) a
    simp only [one_mul] at hSum
    rw [hSum]
    have hRead₁ (i : Fin (n - k)) : (read z).1 i = z (eU i) := by
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) eU.symm (split z).1 (eU i)
      rw [Equiv.symm_apply_apply] at hh
      exact hh
    have hRead₂ (i : Fin k) : (read z).2 i = z (eV i) := by
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) eV.symm (split z).2 (eV i)
      rw [Equiv.symm_apply_apply] at hh
      exact hh
    have hU : (∑ i ∈ S', activationSign (z i)) = ∑ i, activationSign ((read z).1 i) := by
      simp_rw [hRead₁]
      change (∑ i : Fin n with b i = false, activationSign (z i)) = ∑ i, activationSign (z (eU i))
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp only [Finset.subtype_univ]
      exact (Equiv.sum_comp eU (fun i => activationSign (z i))).symm
    have hV : (∑ i ∈ S, activationSign (z i)) = ∑ i, activationSign ((read z).2 i) := by
      simp_rw [hRead₂]
      rw [show S = Finset.univ.filter (fun i => ¬ b i = false) by
        ext i; cases hi : b i <;> simp [S, hi]]
      change (∑ i : Fin n with ¬ b i = false, activationSign (z i)) = ∑ i, activationSign (z (eV i))
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp only [Finset.subtype_univ]
      exact (Equiv.sum_comp eV (fun i => activationSign (z i))).symm
    rw [hU, hV]
  let E := {z | x < kind.scalarScore (sharedAmplitudeSplitStatistic n k a z)}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hPre : {z | x < kind.scalarScore (sharedAmplitudeColumnStatistic a b z)} = read ⁻¹' E := by
    ext z
    simp [E, hFn]
  unfold sharedAmplitudeColumnExit sharedAmplitudeCountExit
  rw [hPre, ← map_measureReal_apply hRead.measurable hE, hRead.map_eq]

/-- At a fixed mark configuration, the conditional maximum exit has
the exact independent-column survival power. -/
theorem sharedAmplitude_conditionalMaximum {n d : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (a x : ℝ) (hσ : 0 < activationSigma p a) (kind : MaximumKind) (b : Fin n → Bool) :
    (copyMeasure n (activationPatternLaw (d + 1))).real
      {z : Fin n → Fin (d + 1) → Bool |
        selfNormalizedSum (sharedAmplitudeSampleRows p a) (fun i => (b i, z i)) ∉
          (kind.rectangle d x).carrier} =
      1 - (1 - sharedAmplitudeCountExit kind n (sharedAmplitudeMarkCount b) a x) ^ d := by
  let η := copyMeasure n (activationPatternLaw (d + 1))
  let cols := fun z : Fin n → Fin (d + 1) → Bool => fun j : Fin d => fun i => z i j.succ
  let Good := {z : Fin n → Bool | kind.scalarScore (sharedAmplitudeColumnStatistic a b z) ≤ x}
  let Event := {z : Fin d → Fin n → Bool | ∀ j, z j ∈ Good}
  have hG : MeasurableSet Good := (Set.toFinite Good).measurableSet
  have hE : MeasurableSet Event := (Set.toFinite Event).measurableSet
  have hMap : η.map cols = copyMeasure d (activationPatternLaw n) :=
    activationSignSample_activeColumns_map (Function.Embedding.refl (Fin n))
  have hCoord (z : Fin n → Fin (d + 1) → Bool) (j : Fin d) :
      selfNormalizedSum (sharedAmplitudeSampleRows p a) (fun i => (b i, z i)) j =
        sharedAmplitudeColumnStatistic a b (cols z j) :=
    selfNormalizedSum_sharedAmplitudeSampleRows hn p a hσ (fun i => (b i, z i)) j
  have hSet : {z : Fin n → Fin (d + 1) → Bool |
      selfNormalizedSum (sharedAmplitudeSampleRows p a) (fun i => (b i, z i)) ∉
        (kind.rectangle d x).carrier} = cols ⁻¹' Eventᶜ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff,
      kind.mem_rectangle_iff_scalarScore, hCoord, Event, Good]
  change η.real _ = _
  rw [hSet, ← map_measureReal_apply (measurable_of_finite cols) hE.compl,
    hMap, measureReal_compl hE, measureReal_univ_eq_one]
  have hPower := copy_survival_probability d (activationPatternLaw n) measurable_id hG
  have hComp : Goodᶜ = {z | x < kind.scalarScore (sharedAmplitudeColumnStatistic a b z)} := by
    ext z
    simp [Good, not_le]
  rw [← sharedAmplitudeColumnExit_eq_countExit kind a x b]
  simpa only [id_eq, Set.preimage_id, hComp, sharedAmplitudeColumnExit, Event] using
    congrArg (fun r : ℝ => 1 - r) hPower

/-- Exact binomial mixture of conditional exit probabilities for either maximum. -/
theorem sharedAmplitudeSample_maximumExit_binomial {n d : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a x : ℝ) (hσ : 0 < activationSigma p a) (kind : MaximumKind) :
    maximumExit kind (activationSampleLaw n d p hp) (selfNormalizedSum (sharedAmplitudeSampleRows p a)) x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p.toReal ^ k * (1 - p.toReal) ^ (n - k) *
        (1 - (1 - sharedAmplitudeCountExit kind n k a x) ^ d) := by
  classical
  let ν := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let f := fun k => 1 - (1 - sharedAmplitudeCountExit kind n k a x) ^ d
  let E := {s : Fin n → ActivationRowState d |
    selfNormalizedSum (sharedAmplitudeSampleRows p a) s ∉ (kind.rectangle d x).carrier}
  change (activationSampleLaw n d p hp).real E = _
  rw [activationSampleLaw_real_eq_bits_integral]
  simp_rw [show ∀ b : Fin n → Bool, (copyMeasure n (activationPatternLaw (d + 1))).real
    {z | (fun i => (b i, z i)) ∈ E} = f (sharedAmplitudeMarkCount b) from
    fun b => sharedAmplitude_conditionalMaximum hn p a x hσ kind b]
  change (∫ b, f (sharedAmplitudeMarkCount b) ∂ν) = _
  have hSplit (b : Fin n → Bool) :
      f (sharedAmplitudeMarkCount b) =
        ∑ k ∈ Finset.range (n + 1),
          ({b | sharedAmplitudeMarkCount b = k} : Set (Fin n → Bool)).indicator (fun _ => f k) b := by
    have hk : sharedAmplitudeMarkCount b ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        unfold sharedAmplitudeMarkCount
        exact (Finset.card_filter_le Finset.univ _).trans_eq (by simp)))
    simp [Set.indicator_apply, hk]
  simp_rw [hSplit]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro k _
  let A := {b : Fin n → Bool | sharedAmplitudeMarkCount b = k}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hMass : ν.real A = (n.choose k : ℝ) * p.toReal ^ k * (1 - p.toReal) ^ (n - k) := by
    rw [show ν = (activationSampleLaw n d p hp).map (fun s i => (s i).1) from
      (activationSampleLaw_map_indicators n d p hp).symm,
      map_measureReal_apply (measurable_of_finite _) hA]
    exact activationSampleCount_probability p hp k
  change (∫ b, A.indicator (fun _ => f k) b ∂ν) = _
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, hMass]

end

end ModerateDeviations
