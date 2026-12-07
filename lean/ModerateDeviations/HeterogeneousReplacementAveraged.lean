import ModerateDeviations.HeterogeneousReplacementIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging one heterogeneous replacement over the retained state

The fixed-state expectation comparison applies on the good retained
denominator event. On its complement, boundedness of the two tests
controls their contribution. Product laws encode the independent
incoming row on each side of the comparison.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory RectangleCLT

private theorem abs_expectation_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : ∀ ω, |f ω| ≤ 1) :
    |∫ ω, f ω ∂μ| ≤ 1 := by
  calc
    _ ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) (ae_of_all _ hf)
    _ = _ := by simp

/-- Split an averaged expectation difference into a good-set integral
and its bounded contribution on the bad set. -/
theorem abs_integral_sub_le_good_bad
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    (good : Set S) (hGood : MeasurableSet good) {f g m : S → ℝ} {badCost : ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hm : IntegrableOn m good ν)
    (hOnGood : ∀ s ∈ good, |f s - g s| ≤ m s)
    (hOnBad : ∀ s ∈ goodᶜ, |f s - g s| ≤ badCost) :
    |(∫ s, f s ∂ν) - ∫ s, g s ∂ν| ≤ (∫ s in good, m s ∂ν) + badCost * ν.real goodᶜ := by
  let discrepancy := fun s => |f s - g s|
  have hDisc : Integrable discrepancy ν := (hf.sub hg).abs
  have hFirst : (∫ s in good, discrepancy s ∂ν) ≤ ∫ s in good, m s ∂ν :=
    integral_mono_ae hDisc.integrableOn hm ((ae_restrict_iff' hGood).2 (ae_of_all _ hOnGood))
  have hSecond : (∫ s in goodᶜ, discrepancy s ∂ν) ≤ badCost * ν.real goodᶜ := by
    calc
      _ ≤ ∫ _ in goodᶜ, badCost ∂ν := integral_mono_ae hDisc.integrableOn (integrable_const _)
        ((ae_restrict_iff' hGood.compl).2 (ae_of_all _ hOnBad))
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ s, discrepancy s ∂ν := abs_integral_le_integral_abs
    _ = (∫ s in good, discrepancy s ∂ν) + ∫ s in goodᶜ, discrepancy s ∂ν :=
      (integral_add_compl hGood hDisc).symm
    _ ≤ _ := add_le_add hFirst hSecond

/-- The good retained denominator event is measurable whenever each
retained column sum of squares is measurable. -/
theorem measurableSet_retained_denominators_ge
    {S J : Type*} [MeasurableSpace S] [Countable J] (Q : S → J → ℝ) (a : ℝ)
    (hQ : ∀ j, Measurable (fun s => Q s j)) :
    MeasurableSet {s | ∀ j, a ≤ Q s j} := by
  have hEq : {s | ∀ j, a ≤ Q s j} = ⋂ j, {s | a ≤ Q s j} := by
    ext s
    simp
  rw [hEq]
  exact MeasurableSet.iInter (fun j => measurableSet_le measurable_const (hQ j))

namespace RetainedReplacementStep

variable {C C' ι : Type*} [Fintype C] [Fintype C'] [Fintype ι]

/-- The differentiability and derivative bounds required at a good state.
The global bound on the cutoff is recorded separately so that it can be
used on bad states as well. -/
structure SmoothBounds (R : RetainedReplacementStep C C' ι) (K₁ K₂ K₃ : ℝ) : Prop where
  validFirst : R.first.Valid
  validSecond : R.second.Valid
  temperature_nonneg : 0 ≤ R.temperature
  scale_pos : 0 < R.parameters.scale
  scale_le_one : R.parameters.scale ≤ 1
  firstCoefficient_le : |R.parameters.firstCoefficient| ≤ 1
  secondCoefficient_le : |R.parameters.secondCoefficient| ≤ 2
  firstGain_range : ∀ c, 0 ≤ R.parameters.firstGain c ∧ R.parameters.firstGain c ≤ 1
  secondGain_range : ∀ c, 0 ≤ R.parameters.secondGain c ∧ R.parameters.secondGain c ≤ 1
  contDiff_cutoff : ContDiff ℝ 3 R.parameters.cutoff
  cutoff_deriv_bound : ∀ y, |deriv R.parameters.cutoff y| ≤ K₁
  cutoff_second_bound : ∀ y, |iteratedDeriv 2 R.parameters.cutoff y| ≤ K₂
  cutoff_third_bound : ∀ y, |iteratedDeriv 3 R.parameters.cutoff y| ≤ K₃

/-- Averaging a bounded test over retained states preserves the integrated
pointwise replacement bound and costs twice the bad-state probability. -/
theorem integral_prod_rowTests_sub_le
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (Y : Ω → Vector d) (A : Matrix (Fin d) (Fin d) ℝ) (test : S → Vector d → ℝ)
    (good : Set S) (hGood : MeasurableSet good)
    (hBound : ∀ s y, |test s y| ≤ 1)
    (hXMeas : AEStronglyMeasurable (fun v : S × Ω => test v.1 (Y v.2)) (ν.prod μ))
    (hGMeas : AEStronglyMeasurable (fun v : S × Vector d => test v.1 v.2)
      (ν.prod (gaussianLaw A)))
    (m : S → ℝ) (hm : IntegrableOn m good ν)
    (hPoint : ∀ s ∈ good, |(∫ ω, test s (Y ω) ∂μ) -
      ∫ z, test s z ∂gaussianLaw A| ≤ m s) :
    |(∫ v : S × Ω, test v.1 (Y v.2) ∂ν.prod μ) -
      ∫ v : S × Vector d, test v.1 v.2 ∂ν.prod (gaussianLaw A)| ≤
      (∫ s in good, m s ∂ν) + 2 * ν.real goodᶜ := by
  let FX := fun v : S × Ω => test v.1 (Y v.2)
  let FG := fun v : S × Vector d => test v.1 v.2
  have hXInt : Integrable FX (ν.prod μ) :=
    (integrable_const (1 : ℝ)).mono' hXMeas
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using hBound v.1 (Y v.2))
  have hGInt : Integrable FG (ν.prod (gaussianLaw A)) :=
    (integrable_const (1 : ℝ)).mono' hGMeas
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using hBound v.1 v.2)
  change |(∫ v, FX v ∂ν.prod μ) - ∫ v, FG v ∂ν.prod (gaussianLaw A)| ≤ _
  rw [integral_prod FX hXInt, integral_prod FG hGInt]
  refine abs_integral_sub_le_good_bad ν good hGood hXInt.integral_prod_left
    hGInt.integral_prod_left hm ?_ ?_
  · exact hPoint
  · intro s _
    have h₁ := abs_expectation_le_one μ (fun ω => FX (s, ω)) (fun ω => hBound s (Y ω))
    have h₂ := abs_expectation_le_one (gaussianLaw A) (fun z => FG (s, z)) (hBound s)
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by norm_num))

set_option maxHeartbeats 1000000 in
/-- The one-row expectation comparison after averaging over an independent
retained-state law. On the good set the finite-moment bound controls the
error. The bad set contributes at most twice its probability. -/
theorem integral_prod_updatedTest_sub_rowGaussian_le
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {n d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}
    (hX : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    [Nonempty C] [Nonempty C'] (ν : Measure S) [IsProbabilityMeasure ν]
    (R : S → RetainedReplacementStep C C' (Fin d))
    (good : Set S) (hGood : MeasurableSet good) {q K₁ K₂ K₃ : ℝ}
    (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hXq : ∀ j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hSmooth : ∀ s ∈ good, (R s).SmoothBounds K₁ K₂ K₃)
    (hBounded : ∀ s y, |(R s).parameters.cutoff y| ≤ 1)
    (hXMeas : AEStronglyMeasurable (fun v : S × Ω => (R v.1).updatedTest (X i v.2)) (ν.prod μ))
    (hGMeas : AEStronglyMeasurable (fun v : S × Vector d => (R v.1).updatedTest v.2)
      (ν.prod (gaussianLaw A)))
    (m : S → ℝ) (hm : IntegrableOn m good ν)
    (hMoment : ∀ s ∈ good, (R s).remainderConstant K₁ K₂ K₃ *
      ((∫ ω, (R s).weightedMoment q (X i ω) ∂μ) + ∫ z, (R s).weightedMoment q z ∂gaussianLaw A) ≤ m s) :
    |(∫ v : S × Ω, (R v.1).updatedTest (X i v.2) ∂ν.prod μ) -
      ∫ v : S × Vector d, (R v.1).updatedTest v.2 ∂ν.prod (gaussianLaw A)| ≤
      (∫ s in good, m s ∂ν) + 2 * ν.real goodᶜ := by
  refine integral_prod_rowTests_sub_le μ ν (X i) A (fun s => (R s).updatedTest)
    good hGood (fun s y => hBounded s _) hXMeas hGMeas m hm ?_
  intro s hs
  have h := hSmooth s hs
  exact ((R s).integral_updatedTest_sub_rowGaussian_le hX i A hA
    h.validFirst h.validSecond hq₂ hq₃ h.temperature_nonneg h.scale_pos h.scale_le_one
    h.firstCoefficient_le h.secondCoefficient_le h.firstGain_range h.secondGain_range
    h.contDiff_cutoff (hBounded s) h.cutoff_deriv_bound h.cutoff_second_bound h.cutoff_third_bound
    hXq).trans (hMoment s hs)

end RetainedReplacementStep

end ModerateDeviations
