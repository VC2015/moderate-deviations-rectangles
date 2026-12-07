import ModerateDeviations.CoveringTransfer
import ModerateDeviations.HeterogeneousGroupedRelative
import ModerateDeviations.MaximumScales

/-!
# Coordinate selection for the grouped maximum comparison

The net projection identifies the Gaussian marginal by its covariance.
The same coordinate selection commutes with self-normalization and bounds
both projected maximum tails by the full tails.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

/-- Selecting coordinates commutes with the self-normalized statistic. -/
theorem selfNormalizedSum_netObservationArray {Ω : Type*} {m n d : ℕ}
    (select : Fin m → Fin d) (X : Fin n → Ω → Vector d) :
    selfNormalizedSum (netObservationArray select X) = netCoordinates select ∘ selfNormalizedSum X := by
  funext ω j
  simp only [selfNormalizedSum, ordinarySum_netObservationArray, Function.comp_apply,
    netCoordinates, empiricalSecondMoment, netObservationArray]

/-- Either kind of maximum can only decrease on a nonempty selection. -/
theorem maximum_netCoordinates_le {m d : ℕ} (kind : MaximumKind)
    (hm : 0 < m) (hd : 0 < d) (select : Fin m → Fin d) (z : Vector d) :
    kind.value hm (netCoordinates select z) ≤ kind.value hd z := by
  cases kind
  · change oneSidedMaximum hm (netCoordinates select z) ≤ oneSidedMaximum hd z
    unfold oneSidedMaximum
    apply Finset.sup'_le
    intro j _
    exact Finset.le_sup' z (Finset.mem_univ (select j))
  · exact norm_netCoordinates_le select z

theorem maximumExit_netCoordinates_le {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (kind : MaximumKind) (hm : 0 < m) (hd : 0 < d) (select : Fin m → Fin d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Vector d) (x : ℝ) :
    maximumExit kind μ (netCoordinates select ∘ Y) x ≤ maximumExit kind μ Y x := by
  rw [maximumExit_eq_tail kind hm, maximumExit_eq_tail kind hd]
  exact measureReal_mono fun ω hω =>
    lt_of_lt_of_le hω (maximum_netCoordinates_le kind hm hd select (Y ω))

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

theorem gaussianMaximumExit_netObservations_le (h : Observations μ X)
    (hm : 0 < m) (select : Fin m → Fin d) (kind : MaximumKind) (x : ℝ) :
    maximumExit kind (h.netObservations hm select).gaussianTarget id x ≤
      maximumExit kind h.gaussianTarget id x := by
  have hMap : maximumExit kind (h.netObservations hm select).gaussianTarget id x =
      maximumExit kind h.gaussianTarget (netCoordinates select) x := by
    rw [← h.gaussianTarget_netObservations hm select, maximumExit, maximumExit, exitProbability,
      exitProbability, Set.preimage_id]
    simp only [Measure.real, Measure.map_apply (measurable_netCoordinates select)
      ((kind.rectangle m x).measurableSet_carrier.compl), Set.preimage_compl]
  rw [hMap]
  exact maximumExit_netCoordinates_le kind hm h.dimension select h.gaussianTarget id x

theorem selfNormalizedMaximumExit_netObservations_le (h : Observations μ X)
    (hm : 0 < m) (select : Fin m → Fin d) (kind : MaximumKind) (x : ℝ) :
    maximumExit kind μ (selfNormalizedSum (netObservationArray select X)) x ≤
      maximumExit kind μ (selfNormalizedSum X) x := by
  rw [selfNormalizedSum_netObservationArray]
  exact maximumExit_netCoordinates_le kind hm h.dimension select μ (selfNormalizedSum X) x

/-- An injective coordinate selection preserves within-group gap bounds. -/
theorem correlation_netObservations_withinGroup_le (h : Observations μ X)
    (hm : 0 < m) (select : Fin m ↪ Fin d) {C : Type*} (group : Fin d → C) {c : ℝ}
    (hGap : ∀ j l, j ≠ l → group j = group l → correlation μ X j l ≤ 1 - c)
    (j l : Fin m) (hjl : j ≠ l) (hGroup : group (select j) = group (select l)) :
    correlation μ (netObservationArray select X) j l ≤ 1 - c := by
  rw [h.correlation_netObservations hm select]
  exact hGap _ _ (fun hj => hjl (select.injective hj)) hGroup

/-- The selected Gaussian coordinates reach the same saturation bound as
an initial block when the selected coordinates have the prescribed gap. -/
theorem maximumExit_netObservations_saturation_at_cutoff (h : Observations μ X)
    (hSlepian : SlepianEquicorrelatedInput) {b c x : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hc₁ : c ≤ 1) (hxb : x ≤ b)
    (select : Fin (maximumDimensionCutoff n b c) → Fin d)
    (hGap : ∀ j l, j ≠ l → correlation μ X (select j) (select l) ≤ 1 - c) :
    1 - 1 / (n : ℝ) ^ 2 ≤ maximumExit .oneSided
      (h.netObservations (maximumDimensionCutoff_pos n b c) select).gaussianTarget id x := by
  let m := maximumDimensionCutoff n b c
  have hm : 0 < m := maximumDimensionCutoff_pos n b c
  let hNet := h.netObservations hm select
  have hDiag (j : Fin m) : (hNet.gaussianFactor * hNet.gaussianFactor.transpose) j j = 1 := by
    rw [hNet.gaussianFactor_covariance, hNet.correlation_diagonal]
  have hNetGap (j l : Fin m) (hjl : j ≠ l) :
      (hNet.gaussianFactor * hNet.gaussianFactor.transpose) j l ≤ 1 - c := by
    rw [hNet.gaussianFactor_covariance, h.correlation_netObservations hm select]
    exact hGap j l hjl
  obtain ⟨hSep, hMiss⟩ := maximumDimensionCutoff_threshold_and_miss h.sampleSize hb hc
  exact (sub_le_sub_left hMiss 1).trans
    ((maximumExit_equicorrelated_lower hm (Real.sqrt_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (hxb.trans_lt hSep)).trans
      (hSlepian hm hc hc₁ hNet.gaussianFactor hDiag hNetGap x))

end Observations

/-- Every group with at least `m` coordinates contains an injective selection
of `m` coordinates. -/
theorem exists_embedding_fin_into_group {C : Type*} [DecidableEq C] {m d : ℕ}
    (group : Fin d → C) (g : C) (hm : m ≤ (coordinateGroup group g).card) :
    ∃ select : Fin m ↪ Fin d, ∀ j, group (select j) = g := by
  have hmCard : Fintype.card (Fin m) ≤ (coordinateGroup group g).card := by simpa using hm
  obtain ⟨select, hSelect⟩ := Function.Embedding.exists_of_card_le_finset hmCard
  exact ⟨select, fun j => (Finset.mem_filter.mp (hSelect ⟨j, rfl⟩)).2⟩

end ModerateDeviations
