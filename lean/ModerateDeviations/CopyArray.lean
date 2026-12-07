import ModerateDeviations.Model
import ModerateDeviations.Replication
import Mathlib.Logic.Equiv.Fin.Basic

/-! Independent array copies and their ordinary and self-normalized statistics. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n d k : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

private theorem independent_copy_rows (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X μ) :
    iIndepFun (fun (i : Fin n) (ω : Fin k → Ω) (r : Fin k) => X i (ω r))
      (copyMeasure k μ) := by
  let ν : Fin n → Measure (Vector d) := fun i => μ.map (X i)
  let rows : (Fin k → Ω) → Fin n → Fin k → Vector d :=
    fun ω i r => X i (ω r)
  let flatten : (Fin n → Fin k → Vector d) → (Fin n × Fin k → Vector d) :=
    fun x a => x a.1 a.2
  let unflatten : (Fin n × Fin k → Vector d) → (Fin n → Fin k → Vector d) :=
    fun x i r => x (i, r)
  let grouped : Measure (Fin n → Fin k → Vector d) :=
    Measure.pi (fun i => Measure.pi (fun _ : Fin k => ν i))
  letI (i : Fin n) : IsFiniteMeasure (ν i) := by
    dsimp [ν]
    infer_instance
  have hXMeas : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hXMap : μ.map (fun ω i => X i ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).1 hInd
  have hRow (i : Fin n) : Measurable (fun ω : Fin k → Ω => rows ω i) :=
    measurable_pi_iff.mpr (fun r => (hX i).comp (measurable_pi_apply r))
  have hRows : Measurable rows := measurable_pi_iff.mpr hRow
  have hFlatten : Measurable flatten := measurable_pi_iff.mpr
    (fun a => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1))
  have hUnflatten : Measurable unflatten := measurable_pi_iff.mpr
    (fun i => measurable_pi_iff.mpr (fun r => measurable_pi_apply (i, r)))
  have hFlat :
      (copyMeasure k μ).map (flatten ∘ rows) =
        Measure.pi (fun a : Fin n × Fin k => ν a.1) := by
    apply (Measure.pi_eq (μ := fun a : Fin n × Fin k => ν a.1) ?_).symm
    intro S hS
    have hPre :
        (flatten ∘ rows) ⁻¹' Set.univ.pi S =
          Set.univ.pi (fun r : Fin k =>
            (fun ω i => X i ω) ⁻¹' Set.univ.pi (fun i => S (i, r))) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply, flatten, rows]
      exact ⟨fun h r i => h (i, r), fun h a => h a.2 a.1⟩
    rw [Measure.map_apply (hFlatten.comp hRows) (MeasurableSet.univ_pi hS),
      hPre, copyMeasure, Measure.pi_pi]
    have hRect (r : Fin k) :
        μ ((fun ω i => X i ω) ⁻¹' Set.univ.pi (fun i => S (i, r))) =
          ∏ i : Fin n, ν i (S (i, r)) := by
      rw [← Measure.map_apply hXMeas (MeasurableSet.univ_pi (fun i => hS (i, r))),
        hXMap, Measure.pi_pi]
    simp only [hRect, Fintype.prod_prod_type_right]
  have hGroupedFlat : grouped.map flatten = Measure.pi (fun a : Fin n × Fin k => ν a.1) := by
    apply (Measure.pi_eq (μ := fun a : Fin n × Fin k => ν a.1) ?_).symm
    intro S hS
    have hPre : flatten ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun i : Fin n => Set.univ.pi (fun r : Fin k => S (i, r))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, flatten]
      exact ⟨fun h i r => h (i, r), fun h a => h a.1 a.2⟩
    rw [Measure.map_apply hFlatten (MeasurableSet.univ_pi hS), hPre]
    simp only [grouped, Measure.pi_pi, Fintype.prod_prod_type]
  have hGrouped : (copyMeasure k μ).map rows = grouped := by
    have hBoth : ((copyMeasure k μ).map rows).map flatten = grouped.map flatten := by
      rw [Measure.map_map hFlatten hRows, hFlat, hGroupedFlat]
    have hInverse : unflatten ∘ flatten = id := by
      funext x i r
      rfl
    have h := congrArg (fun m : Measure (Fin n × Fin k → Vector d) => m.map unflatten) hBoth
    simpa only [Measure.map_map hUnflatten hFlatten, hInverse, Measure.map_id] using h
  have hMarginal (i : Fin n) :
      (copyMeasure k μ).map (fun ω => rows ω i) = Measure.pi (fun _ : Fin k => ν i) :=
    (measurePreserving_pi (fun _ : Fin k => μ) (fun _ : Fin k => ν i)
      (f := fun _ => X i) (fun _ => ⟨hX i, rfl⟩)).map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (i : Fin n) (ω : Fin k → Ω) (r : Fin k) => X i (ω r))
    (fun i => (hRow i).aemeasurable)).2
  change (copyMeasure k μ).map rows =
    Measure.pi (fun i : Fin n => (copyMeasure k μ).map (fun ω => rows ω i))
  rw [hGrouped]
  simp only [hMarginal, grouped]

/-- Concatenate the coordinates at each observation index, leaving the sample size fixed. -/
def copyArray (X : Fin n → Ω → Vector d) (i : Fin n) (ω : Fin k → Ω) : Vector (k * d) :=
  fun a => copyCoordinates (X i) ω (finProdFinEquiv.symm a)

@[simp] theorem copyArray_apply (X : Fin n → Ω → Vector d) (i : Fin n)
    (ω : Fin k → Ω) (r : Fin k) (j : Fin d) :
    copyArray X i ω (finProdFinEquiv (r, j)) = X i (ω r) j := by
  simp [copyArray, copyCoordinates]

theorem measurable_copyArray (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    Measurable (copyArray (k := k) X i) :=
  measurable_pi_iff.mpr (fun a =>
    (measurable_pi_apply (finProdFinEquiv.symm a).2).comp
      ((hX i).comp (measurable_pi_apply (finProdFinEquiv.symm a).1)))

theorem independent_copyArray (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ) :
    iIndepFun (copyArray (k := k) X) (copyMeasure k μ) := by
  let flattenRow (v : Fin k → Vector d) : Vector (k * d) :=
    fun a => v (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have hm : Measurable flattenRow := measurable_pi_iff.mpr (fun a =>
    (measurable_pi_apply (finProdFinEquiv.symm a).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm a).1))
  exact (independent_copy_rows (k := k) hX hInd).comp (fun _ => flattenRow) (fun _ => hm)

theorem observations_copyArray (h : Observations μ X) (hk : 0 < k) :
    Observations (copyMeasure k μ) (copyArray (k := k) X) := by
  refine ⟨h.sampleSize, Nat.mul_pos hk h.dimension, measurable_copyArray h.measurable,
    independent_copyArray h.measurable h.independent, ?_, ?_, ?_⟩
  · intro i a
    let rj := finProdFinEquiv.symm a
    have hi : Measurable (fun ω => X i ω rj.2) :=
      (measurable_pi_apply rj.2).comp (h.measurable i)
    exact (integral_copy_eval k μ rj.1 hi).trans (h.centered i rj.2)
  · intro i a
    let rj := finProdFinEquiv.symm a
    have he : MeasurePreserving (fun ω : Fin k → Ω => ω rj.1) (copyMeasure k μ) μ :=
      ⟨measurable_pi_apply rj.1, map_copy_eval k μ rj.1⟩
    exact (h.squareIntegrable i rj.2).comp_measurePreserving he
  · intro a
    let rj := finProdFinEquiv.symm a
    have hi (i : Fin n) := (measurable_pi_apply rj.2).comp (h.measurable i)
    change (1 / (n : ℝ)) * (∑ i, ∫ ω, X i (ω rj.1) rj.2 ^ 2 ∂copyMeasure k μ) = 1
    have hMoment (i : Fin n) :
        (∫ ω, X i (ω rj.1) rj.2 ^ 2 ∂copyMeasure k μ) = ∫ ω, X i ω rj.2 ^ 2 ∂μ :=
      integral_copy_eval k μ rj.1 ((hi i).pow_const 2)
    simpa only [hMoment] using h.aggregateVariance rj.2

/-- Concatenating copies preserves the original almost-sure envelope. -/
theorem ae_norm_copyArray_le {B : ℝ} (hB : 0 ≤ B)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (i : Fin n) :
    ∀ᵐ ω ∂copyMeasure k μ, ‖copyArray (k := k) X i ω‖ ≤ B := by
  have hr (r : Fin k) : ∀ᵐ ω ∂copyMeasure k μ, ‖X i (ω r)‖ ≤ B := by
    apply ae_of_ae_map (f := fun ω : Fin k → Ω => ω r)
      (p := fun x => ‖X i x‖ ≤ B) (measurable_pi_apply r).aemeasurable
    rw [map_copy_eval]
    exact hEnvelope i
  filter_upwards [ae_all_iff.mpr hr] with ω hω
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro a
  let rj := finProdFinEquiv.symm a
  exact (pi_norm_le_iff_of_nonneg hB).mp (hω rj.1) rj.2

@[simp] theorem ordinarySum_copyArray_apply (X : Fin n → Ω → Vector d)
    (ω : Fin k → Ω) (r : Fin k) (j : Fin d) :
    ordinarySum (copyArray X) ω (finProdFinEquiv (r, j)) = ordinarySum X (ω r) j := by
  simp only [ordinarySum, normalizedObservationSum, Pi.smul_apply, sumVector,
    Finset.sum_apply, copyArray_apply]

@[simp] theorem selfNormalizedSum_copyArray_apply (X : Fin n → Ω → Vector d)
    (ω : Fin k → Ω) (r : Fin k) (j : Fin d) :
    selfNormalizedSum (copyArray X) ω (finProdFinEquiv (r, j)) =
      selfNormalizedSum X (ω r) j := by
  simp only [selfNormalizedSum, ordinarySum_copyArray_apply, empiricalSecondMoment, copyArray_apply]

/-- The actual covariance of the concatenated ordinary sum consists of independent blocks. -/
theorem correlation_copyArray (h : Observations μ X) (a b : Fin k × Fin d) :
    correlation (copyMeasure k μ) (copyArray (k := k) X) (finProdFinEquiv a) (finProdFinEquiv b) =
      blockDiagonal k (correlation μ X) a b := by
  obtain ⟨r, j⟩ := a
  obtain ⟨s, l⟩ := b
  have hMeas (j : Fin d) : Measurable (fun ω => ordinarySum X ω j) :=
    (measurable_pi_apply j).comp h.measurable_ordinarySum
  have hcov := congrFun (congrFun (covarianceMatrix_copy k μ hMeas) (r, j)) (s, l)
  simpa only [correlation, covariance, covarianceMatrix, copyCoordinates,
    ordinarySum_copyArray_apply, blockDiagonal] using hcov

/-- The repeated rectangle expressed on the concatenated coordinate space. -/
def copyRectangle (A : ClosedRectangle d) : ClosedRectangle (k * d) where
  lower := fun a => A.lower (finProdFinEquiv.symm a).2
  upper := fun a => A.upper (finProdFinEquiv.symm a).2
  ordered := fun a => A.ordered (finProdFinEquiv.symm a).2

theorem mem_copyRectangle (A : ClosedRectangle d) (z : Vector (k * d)) :
    z ∈ (copyRectangle (k := k) A).carrier ↔
      ∀ r : Fin k, (fun j => z (finProdFinEquiv (r, j))) ∈ A.carrier := by
  constructor
  · intro hz r
    apply (ClosedRectangle.mem_carrier A _).mpr
    intro j
    simpa only [copyRectangle, Equiv.symm_apply_apply] using
      (ClosedRectangle.mem_carrier (copyRectangle (k := k) A) z).mp hz (finProdFinEquiv (r, j))
  · intro hz
    apply (ClosedRectangle.mem_carrier (copyRectangle (k := k) A) z).mpr
    intro a
    obtain ⟨⟨r, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective a
    simpa only [copyRectangle, Equiv.symm_apply_apply] using
      (ClosedRectangle.mem_carrier A _).mp (hz r) j

theorem ordinarySum_copyArray_survival (h : Observations μ X) (A : ClosedRectangle d) :
    (copyMeasure k μ).real (ordinarySum (copyArray (k := k) X) ⁻¹'
      (copyRectangle (k := k) A).carrier) = (1 - exitProbability μ (ordinarySum X) A) ^ k := by
  have hSet : ordinarySum (copyArray (k := k) X) ⁻¹' (copyRectangle (k := k) A).carrier =
      {ω : Fin k → Ω | ∀ r, ordinarySum X (ω r) ∈ A.carrier} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, mem_copyRectangle, ordinarySum_copyArray_apply]
  rw [hSet]
  exact copy_survival_probability k μ h.measurable_ordinarySum A.measurableSet_carrier

theorem selfNormalizedSum_copyArray_survival (h : Observations μ X) (A : ClosedRectangle d) :
    (copyMeasure k μ).real (selfNormalizedSum (copyArray (k := k) X) ⁻¹'
      (copyRectangle (k := k) A).carrier) =
      (1 - exitProbability μ (selfNormalizedSum X) A) ^ k := by
  have hSet : selfNormalizedSum (copyArray (k := k) X) ⁻¹' (copyRectangle (k := k) A).carrier =
      {ω : Fin k → Ω | ∀ r, selfNormalizedSum X (ω r) ∈ A.carrier} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, mem_copyRectangle, selfNormalizedSum_copyArray_apply]
  rw [hSet]
  exact copy_survival_probability k μ h.measurable_selfNormalizedSum A.measurableSet_carrier

end
end ModerateDeviations
