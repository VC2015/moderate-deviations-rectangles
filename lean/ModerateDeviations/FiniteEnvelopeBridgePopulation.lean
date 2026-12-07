import ModerateDeviations.FiniteEnvelopeBridgeSign
import ModerateDeviations.FiniteEnvelopeClipping
import ModerateDeviations.BoundedBridgeVariants
import RectangleCLTCompanion.SubexponentialGaussian
import RectangleCLT.GaussianDeterminant

/-! Population second moments for the whole-row clipping in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ}
  {X : Fin n → Ω → Vector d}

/-- The discarded part of a whole-row clipped observation. -/
def envelopeDiscardedObservation {d : ℕ} (τ : ℝ) (x : Vector d) : Vector d :=
  x - envelopeClippedObservation τ x

theorem measurable_envelopeDiscardedObservation {d : ℕ} (τ : ℝ) :
    Measurable (envelopeDiscardedObservation (d := d) τ) :=
  measurable_id.sub (measurable_envelopeClippedObservation τ)

private theorem envelopeClipped_coord_memLp [IsProbabilityMeasure μ] (h : Observations μ X)
    (τ : ℝ) (i : Fin n) (j : Fin d) :
    MemLp (fun ω => envelopeClippedObservation τ (X i ω) j) 2 μ := by
  apply (h.squareIntegrable i j).norm.mono'
    (((measurable_pi_apply j).comp ((measurable_envelopeClippedObservation τ).comp
      (h.measurable i))).aestronglyMeasurable)
  exact ae_of_all μ fun ω => by
    by_cases hr : ‖X i ω‖ ≤ τ <;> simp [envelopeClippedObservation, hr]

private theorem envelopeDiscarded_coord_memLp [IsProbabilityMeasure μ] (h : Observations μ X)
    (τ : ℝ) (i : Fin n) (j : Fin d) :
    MemLp (fun ω => envelopeDiscardedObservation τ (X i ω) j) 2 μ :=
  (h.squareIntegrable i j).sub (envelopeClipped_coord_memLp h τ i j)

private def envelopeBridgeJointRow (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d)
    (i : Fin n) : Matrix (JointIndex d) (JointIndex d) ℝ :=
  jointSecondMoment μ (envelopeClippedObservation τ ∘ X i)
    (envelopeDiscardedObservation τ ∘ X i)

/-- The joint population moment of the retained and discarded whole rows. -/
def envelopeBridgeJointMoment (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d) :
    Matrix (JointIndex d) (JointIndex d) ℝ :=
  (1 / (n : ℝ)) • ∑ i, envelopeBridgeJointRow μ τ X i

theorem envelopeBridgeJointMoment_posSemidef [IsProbabilityMeasure μ] (h : Observations μ X)
    (τ : ℝ) : (envelopeBridgeJointMoment μ τ X).PosSemidef := by
  classical
  unfold envelopeBridgeJointMoment
  apply posSemidef_smul_nonneg _ (by positivity)
  generalize Finset.univ (α := Fin n) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine (jointSecondMoment_posSemidef fun b => ?_).add ih
    cases b with
    | inl j => exact envelopeClipped_coord_memLp h τ i j
    | inr j => exact envelopeDiscarded_coord_memLp h τ i j

theorem envelopeBridgeJointMoment_block11 (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d) :
    covarianceBlock11 (envelopeBridgeJointMoment μ τ X) =
      bridgeSecondMoment μ (fun i => envelopeClippedObservation τ ∘ X i) := by
  ext j k
  simp only [covarianceBlock11, Matrix.submatrix_apply, envelopeBridgeJointMoment,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, envelopeBridgeJointRow,
    jointSecondMoment, jointValue, Sum.elim_inl, bridgeSecondMoment]

theorem envelopeBridgeJointMoment_block22 (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d) :
    covarianceBlock22 (envelopeBridgeJointMoment μ τ X) =
      bridgeSecondMoment μ (fun i => envelopeDiscardedObservation τ ∘ X i) := by
  ext j k
  simp only [covarianceBlock22, Matrix.submatrix_apply, envelopeBridgeJointMoment,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, envelopeBridgeJointRow,
    jointSecondMoment, jointValue, Sum.elim_inr, bridgeSecondMoment]

/-- The retained and discarded rows have zero cross moment because they have
disjoint supports. The two diagonal blocks add to the original covariance. -/
theorem envelopeBridgeJointMoment_restored [IsProbabilityMeasure μ] (h : Observations μ X)
    (τ : ℝ) :
    restoredCovariance (envelopeBridgeJointMoment μ τ X) = correlation μ X ∧
    covarianceBlock11 (envelopeBridgeJointMoment μ τ X) +
      covarianceBlock22 (envelopeBridgeJointMoment μ τ X) = correlation μ X := by
  let Q := envelopeBridgeJointMoment μ τ X
  have h12 (j k : Fin d) : Q (Sum.inl j) (Sum.inr k) = 0 := by
    simp only [Q, envelopeBridgeJointMoment, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      envelopeBridgeJointRow, jointSecondMoment, jointValue, Sum.elim_inl, Sum.elim_inr]
    have hz (i : Fin n) (ω : Ω) :
        envelopeClippedObservation τ (X i ω) j * envelopeDiscardedObservation τ (X i ω) k = 0 := by
      by_cases hr : ‖X i ω‖ ≤ τ <;> simp [envelopeDiscardedObservation, envelopeClippedObservation, hr]
    simp [Function.comp_apply, hz]
  have h21 (j k : Fin d) : Q (Sum.inr j) (Sum.inl k) = 0 := by
    simp only [Q, envelopeBridgeJointMoment, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      envelopeBridgeJointRow, jointSecondMoment, jointValue, Sum.elim_inl, Sum.elim_inr]
    have hz (i : Fin n) (ω : Ω) :
        envelopeDiscardedObservation τ (X i ω) j * envelopeClippedObservation τ (X i ω) k = 0 := by
      by_cases hr : ‖X i ω‖ ≤ τ <;> simp [envelopeDiscardedObservation, envelopeClippedObservation, hr]
    simp [Function.comp_apply, hz]
  have hSum : covarianceBlock11 Q + covarianceBlock22 Q = correlation μ X := by
    ext j k
    rw [Matrix.add_apply, envelopeBridgeJointMoment_block11, envelopeBridgeJointMoment_block22,
      h.correlation_apply, bridgeSecondMoment, bridgeSecondMoment, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    letI : ENNReal.HolderTriple (2 : ENNReal) 2 1 :=
      ⟨by simpa only [inv_one] using ENNReal.inv_two_add_inv_two⟩
    have hClip : Integrable (fun ω => envelopeClippedObservation τ (X i ω) j *
        envelopeClippedObservation τ (X i ω) k) μ :=
      (envelopeClipped_coord_memLp h τ i j).integrable_mul (envelopeClipped_coord_memLp h τ i k)
    have hDiscard : Integrable (fun ω => envelopeDiscardedObservation τ (X i ω) j *
        envelopeDiscardedObservation τ (X i ω) k) μ :=
      (envelopeDiscarded_coord_memLp h τ i j).integrable_mul (envelopeDiscarded_coord_memLp h τ i k)
    simp only [Function.comp_apply]
    rw [← integral_add hClip hDiscard]
    apply integral_congr_ae
    exact ae_of_all μ fun ω => by
      by_cases hr : ‖X i ω‖ ≤ τ <;> simp [envelopeDiscardedObservation, envelopeClippedObservation, hr]
  refine ⟨?_, hSum⟩
  rw [← hSum]
  ext j k
  simp [restoredCovariance_apply, Q, covarianceBlock11, covarianceBlock22, h12, h21]

/-- Each discarded coordinate variance is bounded by the average
discarded squared envelope. -/
theorem envelopeBridgeJointMoment_residual_diagonal [IsProbabilityMeasure μ] (h : Observations μ X)
    {τ q : ℝ} (hτ : 0 < τ) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) (j : Fin d) :
    0 ≤ covarianceBlock22 (envelopeBridgeJointMoment μ τ X) j j ∧
      covarianceBlock22 (envelopeBridgeJointMoment μ τ X) j j ≤ envelopeTailMoment μ X τ 2 := by
  rw [envelopeBridgeJointMoment_block22]
  simp only [bridgeSecondMoment, ← pow_two, Function.comp_apply, one_div]
  refine ⟨mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => integral_nonneg (fun _ => sq_nonneg _)), ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  letI : ENNReal.HolderTriple (2 : ENNReal) 2 1 :=
    ⟨by simpa only [inv_one] using ENNReal.inv_two_add_inv_two⟩
  have hL := (envelopeDiscarded_coord_memLp h τ i j).integrable_mul
    (envelopeDiscarded_coord_memLp h τ i j)
  apply integral_mono (by simpa only [pow_two] using hL)
    (integrable_envelopeTailPower h.measurable hτ hq hMom i)
  intro ω
  by_cases hr : ‖X i ω‖ ≤ τ
  · simp [envelopeTailPower, envelopeDiscardedObservation, envelopeClippedObservation, hr, not_lt.mpr hr]
  · simp only [envelopeTailPower, if_pos (lt_of_not_ge hr), envelopeDiscardedObservation,
      envelopeClippedObservation, if_neg hr, sub_zero, Real.rpow_two]
    have hj := norm_le_pi_norm (X i ω) j
    rw [Real.norm_eq_abs] at hj
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2

/-- An actual common Gaussian draw realizes the full and clipped covariance.
The difference has exactly the discarded coordinate variances. -/
theorem finiteEnvelopeBridge_population_gaussianCoupling [IsProbabilityMeasure μ]
    (h : Observations μ X) (τ : ℝ) :
    ∃ (F : Matrix (Fin d) (Fin d) ℝ) (L D : Matrix (Fin d) (Fin (d + d)) ℝ),
      F * F.transpose = bridgeSecondMoment μ (fun i => envelopeClippedObservation τ ∘ X i) ∧
      (standardGaussian (d + d)).map L.mulVec = gaussianLaw F ∧
      (standardGaussian (d + d)).map (L + D).mulVec = h.gaussianTarget ∧
      ∀ j, (∑ k, D j k ^ 2) = covarianceBlock22 (envelopeBridgeJointMoment μ τ X) j j := by
  let Q := envelopeBridgeJointMoment μ τ X
  have hPSD := envelopeBridgeJointMoment_posSemidef h τ
  obtain ⟨F, hF⟩ := gaussianComparison_factor_exists (hPSD.submatrix Sum.inl)
  obtain ⟨L, D, _, _, _, hDD, hL, hFull⟩ := jointRestoration_gaussianCoupling_exists Q hPSD
    F h.gaussianFactor hF (h.gaussianFactor_covariance.trans
      (envelopeBridgeJointMoment_restored h τ).1.symm)
  refine ⟨F, L, D, hF.trans (envelopeBridgeJointMoment_block11 μ τ X), hL, hFull, fun j => ?_⟩
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
    congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) hDD

/-- The population signed comparison on the actual whole-row clipped array. -/
theorem finiteEnvelopeBridge_population_signed_le [IsProbabilityMeasure μ]
    (h : Observations μ X) {m : ℕ} (hm : 0 < m) {τ q : ℝ} (hτ : 0 < τ) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : envelopeTailMoment μ X τ 2 ≤ 1 / 2)
    (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F * F.transpose = bridgeSecondMoment μ (fun i => envelopeClippedObservation τ ∘ X i))
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ (fun i => envelopeClippedObservation τ ∘ X i)
        A.carrier - (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
      boundedBridgeConditionalRate n d m τ := by
  let Y := fun i => envelopeClippedObservation τ ∘ X i
  let σ : Vector d := fun j => Real.sqrt (bridgeSecondMoment μ Y j j)
  have hLower (j : Fin d) : (1 / 2 : ℝ) ≤ bridgeSecondMoment μ Y j j := by
    have hSum := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j)
      (envelopeBridgeJointMoment_restored h τ).2
    simp only [Matrix.add_apply, envelopeBridgeJointMoment_block11, h.correlation_diagonal] at hSum
    have hBound := (envelopeBridgeJointMoment_residual_diagonal h hτ hq hMom j).2.trans hSmall
    have hY : bridgeSecondMoment μ Y j j +
        covarianceBlock22 (envelopeBridgeJointMoment μ τ X) j j = 1 := hSum
    linarith only [hY, hBound]
  exact populationSignPower_additive_of_variance_floor h.sampleSize h.dimension hm
    (fun i => (measurable_envelopeClippedObservation τ).comp (h.measurable i))
    (h.independent.comp (fun _ => envelopeClippedObservation τ)
      (fun _ => measurable_envelopeClippedObservation τ))
    hτ.le (fun i => ae_of_all _ fun ω => norm_envelopeClippedObservation_le hτ.le (X i ω))
    σ (fun j => Real.le_sqrt_of_sq_le (by linarith only [hLower j]))
    (fun j => Real.sq_sqrt (by linarith only [hLower j])) F hF A

/-- The actual clipped shared-data signed draws compare with the original
population Gaussian. The second term is the copied Gaussian shell, and the
third is the exceptional common-draw displacement probability. -/
theorem finiteEnvelopeBridge_population_signPower_le [IsProbabilityMeasure μ]
    (h : Observations μ X) {m : ℕ} (hm : 0 < m) {τ q t : ℝ}
    (hτ : 0 < τ) (hq : 2 ≤ q) (ht : 0 ≤ t)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : envelopeTailMoment μ X τ 2 ≤ 1 / 2) (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ (fun i => envelopeClippedObservation τ ∘ X i)
      A.carrier - (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      boundedBridgeConditionalRate n d m τ +
        (2 * (Real.sqrt (envelopeTailMoment μ X τ 2) * Real.sqrt (2 * t)) *
          (observations_copyArray (k := m) h hm).gaussianWidth +
        2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)) := by
  let a := envelopeTailMoment μ X τ 2
  let σ := Real.sqrt a
  let η := σ * Real.sqrt (2 * t)
  have ha : 0 ≤ a := envelopeTailMoment_nonneg μ X τ 2
  have hη : 0 ≤ η := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨F, L, D, hF, hL, hFull, hRows⟩ := finiteEnvelopeBridge_population_gaussianCoupling h τ
  obtain ⟨Qminus, hMinus⟩ := A.exists_carrier_eq_shiftedRect h.dimension (-η)
  obtain ⟨Qplus, hPlus⟩ := A.exists_carrier_eq_shiftedRect h.dimension η
  have hRowBound (j : Fin d) : (∑ k, (L j k - (L + D) j k) ^ 2) ≤ σ ^ 2 := by
    simp only [Matrix.add_apply, sub_add_cancel_left, neg_sq, σ, Real.sq_sqrt ha, hRows]
    exact (envelopeBridgeJointMoment_residual_diagonal h hτ hq hMom j).2
  have hCoupled := gaussianFactor_power_sandwich m L (L + D) A Qminus Qplus
    (Real.sqrt_nonneg a) ht hMinus hPlus hRowBound
  dsimp only at hCoupled
  rw [hL, hFull] at hCoupled
  have hShell := boundedBridge_population_shifted_power_sandwich h hm A Qminus Qplus hη hMinus hPlus
  dsimp only at hShell
  have hRestore : |(1 - gaussianExitProbability (gaussianLaw F) A) ^ m -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      2 * η * (observations_copyArray (k := m) h hm).gaussianWidth +
        2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) := by
    have hLower := hCoupled.1
    have hUpper := hCoupled.2
    change (1 - gaussianExitProbability h.gaussianTarget Qminus) ^ m -
      2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) ≤
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m at hLower
    change (1 - gaussianExitProbability (gaussianLaw F) A) ^ m ≤
      (1 - gaussianExitProbability h.gaussianTarget Qplus) ^ m +
      2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) at hUpper
    exact abs_le.mpr ⟨by linarith only [hLower, hShell.2], by linarith only [hUpper, hShell.1]⟩
  exact (abs_sub_le _ ((1 - gaussianExitProbability (gaussianLaw F) A) ^ m) _).trans
    (add_le_add (finiteEnvelopeBridge_population_signed_le h hm hτ hq hMom hSmall F hF A) hRestore)

end

end ModerateDeviations
