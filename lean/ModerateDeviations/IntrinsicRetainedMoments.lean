import ModerateDeviations.IntrinsicRetainedComparison
import ModerateDeviations.MixtureTransfer

/-! Empirical signed-contrast errors from the retained mean and square estimates. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open scoped BigOperators

universe u

noncomputable section

/-- The scalar standardized contrast on a vector, with zero for a vanishing
population contrast variance. -/
def contrastMomentCoordinate {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d × Fin d) (x : Vector d) : ℝ :=
  sampleContrast v x / Real.sqrt (sampleContrastVariance R v)

private theorem measurable_contrastMomentCoordinate {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d × Fin d) : Measurable (contrastMomentCoordinate R v) := by
  apply Measurable.div_const
  unfold sampleContrast
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).add (measurable_pi_apply _)
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

private def contrastMomentFeatureIndex (d : ℕ) := Fintype.equivFin (Bool × (Fin d × Fin d))

/-- The features are all standardized signed contrasts and their squares. -/
def contrastMomentFeature {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin (Fintype.card (Bool × (Fin d × Fin d)))) (x : Vector d) : ℝ :=
  let p := (contrastMomentFeatureIndex d).symm i
  let z := contrastMomentCoordinate R p.2 x
  if p.1 then z ^ 2 else z

theorem measurable_contrastMomentFeature {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin (Fintype.card (Bool × (Fin d × Fin d)))) : Measurable (contrastMomentFeature R i) := by
  change Measurable (fun x => contrastMomentFeature R i x)
  by_cases hi : ((contrastMomentFeatureIndex d).symm i).1 = true
  · simpa only [contrastMomentFeature, hi, if_true] using
      (measurable_contrastMomentCoordinate R ((contrastMomentFeatureIndex d).symm i).2).pow_const 2
  · simpa only [contrastMomentFeature, hi, if_false] using
      measurable_contrastMomentCoordinate R ((contrastMomentFeatureIndex d).symm i).2

section Observations

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The actual equal-weight mixture used to center the finite feature class. -/
def Observations.contrastMomentMixture (_h : Observations μ X) : Measure (Vector d) :=
  equalWeightMixture (fun i => μ.map (X i))

/-- Discrepancy of the signed means and second moments on one fixed sample. -/
def Observations.empiricalContrastMomentDiscrepancy (h : Observations μ X)
    (sample : Fin n → Vector d) : ℝ :=
  empiricalClassDiscrepancy h.contrastMomentMixture (contrastMomentFeature (correlation μ X)) sample

private theorem mean_sampleContrast_zero (h : Observations μ X) (v : Fin d × Fin d) (i : Fin n) :
    (∫ ω, sampleContrast v (X i ω) ∂μ) = 0 := by
  have hi (j : Fin d) := (h.squareIntegrable i j).integrable (by norm_num)
  unfold sampleContrast
  split_ifs
  · exact h.centered i _
  · rw [integral_add (hi _) (hi _), h.centered, h.centered, add_zero]
  · rw [integral_sub (hi _) (hi _), h.centered, h.centered, sub_zero]

private theorem integral_contrastMomentFeature_mixture (h : Observations μ X)
    (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance (correlation μ X) v) (sq : Bool) :
    (∫ x, contrastMomentFeature (correlation μ X) (contrastMomentFeatureIndex d (sq,v)) x
      ∂h.contrastMomentMixture) = if sq then 1 else 0 := by
  let R := correlation μ X
  let σ := Real.sqrt (sampleContrastVariance R v)
  let Z (i : Fin n) (ω : Ω) := sampleContrast v (X i ω) / σ
  let i := contrastMomentFeatureIndex d (sq,v)
  have hMem (j : Fin n) : MemLp (Z j) 2 μ := by
    simpa only [Z, div_eq_mul_inv, mul_comm] using (h.sampleContrast_memLp v j).const_mul σ⁻¹
  have hMeas := measurable_contrastMomentFeature R i
  have hI (j : Fin n) : Integrable (contrastMomentFeature R i) (μ.map (X j)) := by
    rw [integrable_map_measure hMeas.aestronglyMeasurable (h.measurable j).aemeasurable]
    change Integrable (fun ω => contrastMomentFeature R i (X j ω)) μ
    cases sq
    · simpa only [Function.comp_apply, i, contrastMomentFeature, Equiv.symm_apply_apply,
        Bool.false_eq_true, if_false, contrastMomentCoordinate, Z] using (hMem j).integrable (by norm_num)
    · simpa only [Function.comp_apply, i, contrastMomentFeature, Equiv.symm_apply_apply,
        if_true, contrastMomentCoordinate, Z] using
        (memLp_two_iff_integrable_sq (hMem j).aestronglyMeasurable).mp (hMem j)
  change (∫ x, contrastMomentFeature R i x ∂equalWeightMixture (fun j => μ.map (X j))) = _
  rw [integral_equalWeightMixture _ hI]
  simp_rw [integral_map (h.measurable _).aemeasurable hMeas.aestronglyMeasurable]
  cases sq
  · simp only [i, contrastMomentFeature, Equiv.symm_apply_apply, Bool.false_eq_true, if_false,
      contrastMomentCoordinate, integral_div, mean_sampleContrast_zero h, zero_div,
      Finset.sum_const_zero, mul_zero]
  · simp only [i, contrastMomentFeature, Equiv.symm_apply_apply, if_true, contrastMomentCoordinate, div_pow,
      integral_div, ← Finset.sum_div, ← mul_div_assoc]
    change ((n : ℝ)⁻¹ * (∑ j, ∫ ω, sampleContrast v (X j ω) ^ 2 ∂μ)) / σ ^ 2 = 1
    rw [show σ ^ 2 = sampleContrastVariance R v from Real.sq_sqrt hv.le, ← div_eq_inv_mul,
      ← h.sampleContrastVariance_eq v, div_self hv.ne']

private theorem standardized_moments_le_empiricalContrastMomentDiscrepancy (h : Observations μ X)
    (ω : Ω) (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance (correlation μ X) v) :
    |scalarSampleMean (fun i => standardizedSampleContrast μ X v i ω)| ≤
      h.empiricalContrastMomentDiscrepancy (fun i => X i ω) ∧
    |scalarSampleSecondMoment (fun i => standardizedSampleContrast μ X v i ω) - 1| ≤
      h.empiricalContrastMomentDiscrepancy (fun i => X i ω) := by
  have hAt (sq : Bool) := norm_le_pi_norm
    (fun a => (n : ℝ)⁻¹ * (∑ i, contrastMomentFeature (correlation μ X) a (X i ω)) -
      ∫ z, contrastMomentFeature (correlation μ X) a z ∂h.contrastMomentMixture)
      (contrastMomentFeatureIndex d (sq,v))
  constructor
  · have hM := hAt false
    rw [integral_contrastMomentFeature_mixture h v hv false] at hM
    simpa only [Real.norm_eq_abs, Observations.empiricalContrastMomentDiscrepancy, empiricalClassDiscrepancy,
      Bool.false_eq_true, if_false, sub_zero, contrastMomentFeature, Equiv.symm_apply_apply,
      contrastMomentCoordinate, scalarSampleMean, standardizedSampleContrast, div_eq_mul_inv,
      mul_comm] using hM
  · have hQ := hAt true
    rw [integral_contrastMomentFeature_mixture h v hv true] at hQ
    simpa only [Real.norm_eq_abs, Observations.empiricalContrastMomentDiscrepancy, empiricalClassDiscrepancy,
      if_true, contrastMomentFeature, Equiv.symm_apply_apply, contrastMomentCoordinate,
      scalarSampleSecondMoment, standardizedSampleContrast, div_eq_mul_inv, mul_comm] using hQ

private theorem scalarSampleMoments_div_scale (hn : n ≠ 0) (x : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    scalarSampleSecondMoment x = σ ^ 2 * scalarSampleSecondMoment (fun i => x i / σ) ∧
      scalarSampleMean x = σ * scalarSampleMean (fun i => x i / σ) := by
  constructor
  · simp only [scalarSampleSecondMoment, div_pow, ← Finset.sum_div]
    field_simp [hσ, Nat.cast_ne_zero.mpr hn]
    ring
  · simp only [scalarSampleMean, ← Finset.sum_div]
    field_simp [hσ, Nat.cast_ne_zero.mpr hn]
    ring

/-- One common empirical class discrepancy controls both unstandardized
multiplier covariance matrices, including every zero-variance contrast. -/
theorem Observations.ae_signedContrastError_of_empiricalContrastMomentDiscrepancy
    (h : Observations μ X) {t : ℝ} :
    ∀ᵐ ω ∂μ, h.empiricalContrastMomentDiscrepancy (fun i => X i ω) ≤ t → ∀ centered,
      SignedContrastError (covariance (multiplierLaw centered false (fun i => X i ω)) id)
        (correlation μ X) (t + t ^ 2) := by
  filter_upwards [h.ae_sampleContrast_eq_zero] with ω hZero
  intro hD centered
  apply (signedContrastError_iff_sampleContrastVariance _ _ _).mpr
  intro v
  have hn : n ≠ 0 := by have := h.sampleSize; omega
  rw [multiplierLaw_sampleContrastVariance hn]
  rcases (h.sampleContrastVariance_nonneg v).eq_or_lt with hv | hv
  · simp [hZero v hv.symm, hv.symm, scalarSampleSecondMoment, scalarSampleMean]
  · let R := sampleContrastVariance (correlation μ X) v
    let Z (i : Fin n) := standardizedSampleContrast μ X v i ω
    let x (i : Fin n) := sampleContrast v (X i ω)
    let σ := Real.sqrt R
    have hσ : 0 < σ := Real.sqrt_pos.mpr hv
    have hMoment := standardized_moments_le_empiricalContrastMomentDiscrepancy h ω v hv
    have hMean : scalarSampleMean Z ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (scalarSampleMean Z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMoment.1.trans hD) 2
    have hSquare : |scalarSampleSecondMoment Z - 1| ≤ t := hMoment.2.trans hD
    obtain ⟨hQ, hM⟩ := scalarSampleMoments_div_scale hn x hσ.ne'
    change scalarSampleSecondMoment x = σ ^ 2 * scalarSampleSecondMoment Z at hQ
    change scalarSampleMean x = σ * scalarSampleMean Z at hM
    change |scalarSampleSecondMoment x - (if centered then scalarSampleMean x ^ 2 else 0) - R| ≤ _
    rw [hQ, hM, mul_pow, show σ ^ 2 = R from Real.sq_sqrt hv.le]
    have hAlgebra : R * scalarSampleSecondMoment Z -
        (if centered then R * scalarSampleMean Z ^ 2 else 0) - R =
        (scalarSampleSecondMoment Z - 1 - if centered then scalarSampleMean Z ^ 2 else 0) * R := by
      cases centered <;> simp <;> ring
    rw [hAlgebra, abs_mul, abs_of_pos hv]
    apply mul_le_mul_of_nonneg_right _ hv.le
    refine (abs_sub _ _).trans (add_le_add hSquare ?_)
    cases centered
    · simpa using sq_nonneg t
    · simpa only [if_true, abs_of_nonneg (sq_nonneg (scalarSampleMean Z))] using hMean

/-- The actual selected observations have a Gram representation matching
both retained Gaussian factors. -/
theorem Observations.ae_retainedSignedContrastError_of_empiricalContrastMomentDiscrepancy
    (h : Observations μ X) {m : ℕ} (hm : 0 < m) (select : Fin m → Fin d)
    {t : ℝ} :
    ∀ᵐ ω ∂μ, (h.netObservations hm select).empiricalContrastMomentDiscrepancy
      (fun i => netCoordinates select (X i ω)) ≤ t → ∀ centered,
      let F := retainedGaussianFactor select (multiplierCoefficients centered false (fun i => X i ω))
      let P := retainedGaussianFactor select h.gaussianFactor
      SignedContrastError (F * F.transpose) (P * P.transpose) (t + t ^ 2) := by
  let hNet := h.netObservations hm select
  have hGram : retainedGaussianFactor select h.gaussianFactor *
      (retainedGaussianFactor select h.gaussianFactor).transpose = correlation μ (netObservationArray select X) := by
    ext j l
    rw [retainedGaussianFactor_gram_apply, h.gaussianFactor_covariance, h.correlation_netObservations hm select]
  filter_upwards [hNet.ae_signedContrastError_of_empiricalContrastMomentDiscrepancy (t := t)] with ω hError
  intro hD centered
  simp only [retainedGaussianFactor_multiplierCoefficients, hGram]
  simpa only [netObservationArray, multiplierLaw_covariance] using hError hD centered

/-- The retained contrast failure probability is controlled by the actual iid
product of the retained equal-weight mixture through Equation (E.1). -/
theorem Observations.retainedSignedContrastError_tail_of_mixture (h : Observations μ X)
    {m : ℕ} (hm : 0 < m) (select : Fin m → Fin d) {C t : ℝ}
    (hMSP : MontgomerySmithPrussInput.{u, 0} C) (ht : 0 < t) :
    let hNet := h.netObservations hm select
    let P := retainedGaussianFactor select h.gaussianFactor
    μ.real {ω | ¬ ∀ centered,
      let F := retainedGaussianFactor select (multiplierCoefficients centered false (fun i => X i ω))
      SignedContrastError (F * F.transpose) (P * P.transpose) (C * t + (C * t)^2)} ≤
      C * (copyMeasure n hNet.contrastMomentMixture).real
        {y | t ≤ hNet.empiricalContrastMomentDiscrepancy y} := by
  let hNet := h.netObservations hm select
  letI : NeZero n := ⟨by have := h.sampleSize; omega⟩
  have hTail := empiricalClassDiscrepancy_mixture_transfer hNet.measurable hNet.independent
    (contrastMomentFeature (correlation μ (netObservationArray select X)))
    (measurable_contrastMomentFeature _) hMSP ht
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans hTail
  filter_upwards [h.ae_retainedSignedContrastError_of_empiricalContrastMomentDiscrepancy hm select (t := C * t)] with ω hω
  intro hBad
  exact le_of_not_ge (fun hw => hBad (hω hw))

end Observations

/-- The width-sensitive rate in Theorem 3.1 for retained empirical means and squares. -/
def intrinsicRetainedEmpiricalRate (n : ℕ) (a s u : ℝ) : ℝ :=
  let ℓ := dimensionLog n
  ℓ ^ a * (s + Real.sqrt u) / Real.sqrt (n : ℝ) +
    ℓ ^ (2 * a) * (s ^ 2 * ℓ + u) / (n : ℝ)

private theorem intrinsicRetainedEmpiricalRate_pos {n : ℕ} (hn : 0 < n) (a : ℝ) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 < u) : 0 < intrinsicRetainedEmpiricalRate n a s u := by
  have hℓ := (zero_lt_one : (0 : ℝ) < 1).trans_le (log_exp_mul_nat_ge_one hn)
  unfold intrinsicRetainedEmpiricalRate
  positivity

/-- The iid concentration still needed at the printed rate. The row law is
the equal-weight mixture of the actual retained observations, and the feature
class consists of their standardized signed contrasts and squares. -/
def IntrinsicRetainedMixtureConcentrationInput (B K a C : ℝ) : Prop :=
  1 ≤ K → 0 ≤ a →
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
    (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
    (∀ v : Fin d × Fin d, v.1 ≠ v.2 → 0 < sampleContrastVariance (correlation μ X) v →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast v (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) v))) →
    ∀ (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) (1 / (n : ℝ) ^ 2))
      (s : ℝ), 1 ≤ s →
      let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension)
        (signedRetainedSelect reps)
      let t := C * intrinsicRetainedEmpiricalRate n a (standardizedSignedContrastWidth h.gaussianFactor) s
      (copyMeasure n hNet.contrastMomentMixture).real
        {y | t ≤ hNet.empiricalContrastMomentDiscrepancy y} ≤ 2 * Real.exp (-s)

/-- The concentration event after the Montgomery–Smith and Pruss transfer
uses a confidence shift by the logarithm of its comparison constant. -/
def intrinsicRetainedContrastRadius (n : ℕ) (a s u mixtureConstant comparisonConstant : ℝ) : ℝ :=
  let t := comparisonConstant * mixtureConstant *
    intrinsicRetainedEmpiricalRate n a s (u + Real.log comparisonConstant)
  t + t ^ 2

/-- The iid width-sensitive concentration input and the named mixture
comparison yield one contrast event for both unstandardized multipliers. -/
theorem Observations.retainedSignedContrastError_tail_of_intrinsicMixtureConcentration
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B K a C M v : ℝ}
    (hC : 0 < C) (hK : 1 ≤ K) (ha : 0 ≤ a) (hMSP : MontgomerySmithPrussInput.{u, 0} M)
    (hIID : IntrinsicRetainedMixtureConcentrationInput.{u} B K a C)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hContrastEnvelope : ∀ w : Fin d × Fin d, w.1 ≠ w.2 →
      0 < sampleContrastVariance (correlation μ X) w →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w)))
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) (1 / (n : ℝ)^2)) (hv : 1 ≤ v) :
    let m := Fintype.card {j // j ∈ reps.retained}
    let P : Matrix (Fin m) (Fin d) ℝ := retainedGaussianFactor (signedRetainedSelect reps) h.gaussianFactor
    let r := intrinsicRetainedContrastRadius n a (standardizedSignedContrastWidth h.gaussianFactor) v C M
    μ.real {ω | ¬ ∀ centered,
      let F : Matrix (Fin m) (Fin n) ℝ := retainedGaussianFactor (signedRetainedSelect reps)
        (multiplierCoefficients centered false (fun i => X i ω))
      SignedContrastError (F * F.transpose : Matrix (Fin m) (Fin m) ℝ) (P * P.transpose) r} ≤ 2 * Real.exp (-v) := by
  let s := v + Real.log M
  let t := C * intrinsicRetainedEmpiricalRate n a (standardizedSignedContrastWidth h.gaussianFactor) s
  have hs : 1 ≤ s := hv.trans (le_add_of_nonneg_right (Real.log_nonneg hMSP.1))
  have ht : 0 < t := mul_pos hC (intrinsicRetainedEmpiricalRate_pos
    ((by decide : 0 < 2).trans_le h.sampleSize) a (GenericChaining.gaussianWidth_nonneg _)
      (zero_lt_one.trans_le hs))
  have hTail := h.retainedSignedContrastError_tail_of_mixture (signedRetainedSelect_dimension_pos reps h.dimension)
    (signedRetainedSelect reps) hMSP ht
  simp only [intrinsicRetainedContrastRadius]
  rw [mul_assoc M C]
  refine hTail.trans ((mul_le_mul_of_nonneg_left (hIID hK ha h hEnvelope hContrastEnvelope reps s hs)
    (zero_le_one.trans hMSP.1)).trans_eq ?_)
  dsimp [s]
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log M), Real.exp_log (zero_lt_one.trans_le hMSP.1)]
  field_simp [ne_of_gt (zero_lt_one.trans_le hMSP.1)]

/-- The probability cost of the two Gaussian restorations is charged at the
confidence level `log k + 2 log(e n)`. -/
def intrinsicRestorationConfidence (n k : ℕ) : ℝ := Real.log (k : ℝ) + 2 * dimensionLog n

/-- The row displacement valid simultaneously for the raw and centered
empirical factors at the resolution `n⁻²`. -/
def intrinsicRepresentativeRowRadius (n : ℕ) (K a : ℝ) : ℝ :=
  2 * (K * contrastLogScaleConstant a * contrastLogScale a (1 / (n : ℝ)^2))

/-- Conditional on the named Gaussian, mixture and iid comparison inputs,
one sample event gives relative accuracy for all four multipliers over every
eligible rectangle and every tail level meeting the indicated radius bounds. -/
theorem Observations.intrinsicMultiplier_relative_tail_of_retainedInputs
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B K a C M G v : ℝ}
    (hC : 0 < C) (hK : 1 ≤ K) (ha : 0 ≤ a) (hG : 0 ≤ G)
    (hGaussian : SignedContrastGaussianInput G)
    (hMSP : MontgomerySmithPrussInput.{u, 0} M)
    (hIID : IntrinsicRetainedMixtureConcentrationInput.{u} B K a C)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hContrastEnvelope : ∀ w : Fin d × Fin d, w.1 ≠ w.2 →
      0 < sampleContrastVariance (correlation μ X) w →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w)))
    (hv : 1 ≤ v) :
    let τ := 1 / (n : ℝ)^2
    let τS := intrinsicRepresentativeRowRadius n K a
    let δ := intrinsicRetainedContrastRadius n a (standardizedSignedContrastWidth h.gaussianFactor) v C M
    μ.real {ω | ¬ ∀ (α : ℝ) (A : ClosedRectangle d), 0 < α →
      α ≤ gaussianExitProbability h.gaussianTarget A →
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      let w := tailAdjustedWidth h.gaussianWidth α
      let r := intrinsicMultiplierRestorationError (n := n) h.gaussianFactor k τS τ
        (intrinsicRestorationConfidence n k) (G * w^2 * δ) δ w
      τS + δ ≤ 1 / 2 → r ≤ 1 / 8 →
      ∀ centered standardized,
        |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
          gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * r} ≤ 2 * Real.exp (-v) := by
  let τ := 1 / (n : ℝ)^2
  let D := K * contrastLogScaleConstant a * contrastLogScale a τ
  let τS := intrinsicRepresentativeRowRadius n K a
  let δ := intrinsicRetainedContrastRadius n a (standardizedSignedContrastWidth h.gaussianFactor) v C M
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hLog : 0 ≤ Real.log (Real.exp 1 + 1 / τ) := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (le_add_of_nonneg_right (by positivity)))
  have hD : 0 ≤ D := by
    have hK₀ := zero_le_one.trans hK
    unfold D contrastLogScale contrastLogScaleConstant
    positivity
  have hτS : 0 ≤ τS := mul_nonneg (by norm_num) hD
  have hδ : 0 ≤ δ := by
    have hM := zero_le_one.trans hMSP.1
    have hRate := intrinsicRetainedEmpiricalRate_pos hn a (GenericChaining.gaussianWidth_nonneg
      (signedVectors (normalizedSignedContrastRows h.gaussianFactor)))
      (show 0 < v + Real.log M from by linarith only [hv, Real.log_nonneg hMSP.1])
    dsimp only [δ, intrinsicRetainedContrastRadius]
    positivity
  obtain ⟨reps, hMoved⟩ := h.exists_signedRepresentatives_ae_multiplier_row_displacement
    (zero_le_one.trans hK) ha hτ hContrastEnvelope
  have hTail := h.retainedSignedContrastError_tail_of_intrinsicMixtureConcentration
    hC hK ha hMSP hIID hEnvelope hContrastEnvelope reps hv
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans hTail
  filter_upwards [hMoved] with ω hOld
  intro hBad
  apply Classical.byContradiction
  intro hGood
  apply hBad
  intro α A hα hEligible k w r hVarSmall hSmall
  have hp₁ : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos (hα.trans_le hEligible) hp₁
  have hConf : 1 ≤ intrinsicRestorationConfidence n k := by
    unfold intrinsicRestorationConfidence
    have hLogK : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hℓ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
    linarith only [hLogK, hℓ]
  have hRows (centered : Bool) (j : Fin d) :
      ‖clusterGaussianRow (multiplierCoefficients centered false (fun i => X i ω)) j -
        representativeValue (reps.negative j)
          (clusterGaussianRow (multiplierCoefficients centered false (fun i => X i ω))
            (reps.representative j).val)‖ ≤ τS := by
    have hOld' := hOld centered j
    change _ ≤ if centered then 2 * D else D at hOld'
    change _ ≤ 2 * D
    cases centered
    · simp only [Bool.false_eq_true, if_false] at hOld'
      exact hOld'.trans (by linarith only [hD])
    · exact hOld'
  exact h.multiplier_relative_all_of_retained_signedContrastInput hG hGaussian (fun i => X i ω)
    reps hτS hτ.le hConf hδ hα hVarSmall hRows (Classical.not_not.mp hGood) A hEligible hSmall

end

end ModerateDeviations
