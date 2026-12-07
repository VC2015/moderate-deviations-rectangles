import ModerateDeviations.TransitionInnerClippingBaseline
import ModerateDeviations.TransitionInnerClippingRetained

/-! Concrete Gaussian factors for the conditional and baseline covariances. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4 RectangleCLT.Companion
open scoped BigOperators Matrix
open Classical

noncomputable section

theorem transitionInnerMaskCovariance_factor_exists {n d : ℕ}
    (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    {h : ℝ} (hh : 0 ≤ h) (mask : Fin n → Bool) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A * A.transpose = transitionInnerMaskCovariance P h mask := by
  rw [← transitionInnerMaskCovariance_eq P h hh mask]
  exact gaussian_factor_exists_of_boundedIndependent (conditionalRetained_boundedIndependent P hh mask)

private theorem transitionInner_goodCovariance_posSemidef {d : ℕ}
    (P : Measure (Vector d)) [IsProbabilityMeasure P] {h : ℝ} (hh : 0 ≤ h) :
    (covariance (goodConditionalLaw P h) id).PosSemidef := by
  let M : Fin 1 → Measure (Vector d) := fun _ => P
  let mask : Fin 1 → Bool := fun _ => false
  have he : transitionInnerMaskCovariance M h mask = covariance (goodConditionalLaw P h) id := by
    ext j k
    simp [transitionInnerMaskCovariance, M, mask]
  rw [← he, ← transitionInnerMaskCovariance_eq M h hh mask]
  exact covariance_posSemidef_of_boundedIndependent (conditionalRetained_boundedIndependent M hh mask)

private theorem transitionInner_posSemidef_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {p : ℝ} (hp : 0 ≤ p) : (p • A).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    simp only [star_trivial, hA.isHermitian.eq]
  · intro x
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hp (hA.2 x)

theorem transitionInnerBaselineCovariance_posSemidef
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {h : ℝ} (hh : 0 ≤ h) : (transitionInnerBaselineCovariance μ Y h).PosSemidef := by
  let P := fun i => μ.map (Y i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (hY i).aemeasurable
  let A := fun i => ((P i).real (transitionInnerRetainedSet (P i) h)) •
    covariance (goodConditionalLaw (P i) h) id
  have hRow (i : Fin n) : (A i).PosSemidef :=
    transitionInner_posSemidef_smul (transitionInner_goodCovariance_posSemidef (P i) hh)
      measureReal_nonneg
  have he : transitionInnerBaselineCovariance μ Y h = ∑ i, A i := by
    ext j k
    simp only [transitionInnerBaselineCovariance, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hMap : (∫ y, transitionInnerQ (P i) h y j k ∂P i) =
        ∫ y, transitionInnerQ (P i) h (Y i y) j k ∂μ :=
      integral_map (hY i).aemeasurable
        (measurable_transitionInnerQ_apply (P i) h j k).aestronglyMeasurable
    rw [← hMap]
    have hQ : (fun y => transitionInnerQ (P i) h y j k) =
        (transitionInnerRetainedSet (P i) h).indicator
          (fun _ => covariance (goodConditionalLaw (P i) h) id j k) := by
      funext y
      by_cases hy : y ∈ transitionInnerRetainedSet (P i) h <;>
        simp [transitionInnerQ, hy]
    rw [hQ, integral_indicator_const _ (measurableSet_transitionInnerRetainedSet _ _)]
    rfl
  rw [he]
  have hSum (s : Finset (Fin n)) : (∑ i ∈ s, A i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero (n := Fin d) (R := ℝ))
    | insert i s hi hS =>
        rw [Finset.sum_insert hi]
        exact (hRow i).add hS
  exact hSum Finset.univ

theorem transitionInnerBaselineCovariance_factor_exists
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A * A.transpose = transitionInnerBaselineCovariance μ Y h := by
  let hQ := transitionInnerBaselineCovariance_posSemidef (μ := μ) Y hY hh
  refine ⟨hQ.sqrt, ?_⟩
  have hsymmetric : hQ.sqrt.transpose = hQ.sqrt := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hQ.posSemidef_sqrt.isHermitian
  rw [hsymmetric]
  exact hQ.sqrt_mul_self

end

end ModerateDeviations
