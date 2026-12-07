import ModerateDeviations.OrliczMultiplierCoupling
import RectangleCLTCompanion.SubexponentialGaussian
import RectangleCLT.GaussianDeterminant

/-! The joint uncentered second moments for the hard truncation in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ} {K γ a : ℝ}

private def hardMultiplierJointRow (τ : ℝ) (X : Fin n → Ω → Vector d)
    (i : Fin n) : Matrix (JointIndex d) (JointIndex d) ℝ :=
  jointSecondMoment μ (fun ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i)
    (fun ω j => multiplierHardResidual τ (X i ω j))

/-- The joint population moment of the retained and discarded observations. -/
def hardMultiplierJointMoment (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d) :
    Matrix (JointIndex d) (JointIndex d) ℝ :=
  (1 / (n : ℝ)) • ∑ i, hardMultiplierJointRow (μ := μ) τ X i

/-- The population second moment of the sample used in the truncated multiplier. -/
def hardMultiplierClippedMoment (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d) :
    Matrix (Fin d) (Fin d) ℝ :=
  covarianceBlock11 (hardMultiplierJointMoment μ τ X)

/-- The coordinatewise population second moments of the discarded observations. -/
def hardMultiplierResidualMoment (μ : Measure Ω) (τ : ℝ) (X : Fin n → Ω → Vector d)
    (j : Fin d) : ℝ :=
  covarianceBlock22 (hardMultiplierJointMoment μ τ X) j j

theorem hardMultiplierClippedMoment_apply (τ : ℝ) (X : Fin n → Ω → Vector d) (j k : Fin d) :
    hardMultiplierClippedMoment μ τ X j k = (1 / (n : ℝ)) *
      ∑ i, ∫ ω, multiplierHardTruncate τ (X i ω j) * multiplierHardTruncate τ (X i ω k) ∂μ := by
  simp only [hardMultiplierClippedMoment, covarianceBlock11, Matrix.submatrix_apply,
    hardMultiplierJointMoment, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    hardMultiplierJointRow, jointSecondMoment, jointValue, Sum.elim_inl, hardTruncatedMultiplierSample]

theorem hardMultiplierResidualMoment_eq (τ : ℝ) (X : Fin n → Ω → Vector d) (j : Fin d) :
    hardMultiplierResidualMoment μ τ X j = (1 / (n : ℝ)) *
      ∑ i, ∫ ω, multiplierHardResidual τ (X i ω j) ^ 2 ∂μ := by
  simp only [hardMultiplierResidualMoment, covarianceBlock22, Matrix.submatrix_apply,
    hardMultiplierJointMoment, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    hardMultiplierJointRow, jointSecondMoment, jointValue, Sum.elim_inr, pow_two]

theorem hardMultiplierResidualMoment_nonneg (τ : ℝ) (X : Fin n → Ω → Vector d) (j : Fin d) :
    0 ≤ hardMultiplierResidualMoment μ τ X j := by
  rw [hardMultiplierResidualMoment_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)

private theorem hardMultiplierJointRow_posSemidef [IsFiniteMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (i : Fin n) :
    (hardMultiplierJointRow (μ := μ) (orliczClipThreshold K γ a) X i).PosSemidef := by
  let τ := orliczClipThreshold K γ a
  have hτ := orliczClipThreshold_nonneg (γ := γ) hK ha
  apply jointSecondMoment_posSemidef
  intro b
  cases b with
  | inl j =>
    change MemLp (fun ω => multiplierHardTruncate τ (X i ω j)) 2 μ
    exact (memLp_const τ).mono'
      (((measurable_multiplierHardTruncate τ).comp (hX i j).measurable).aestronglyMeasurable)
      (ae_of_all μ (fun ω => by
        simpa only [Real.norm_eq_abs] using abs_multiplierHardTruncate_le hτ (X i ω j)))
  | inr j =>
    change MemLp (fun ω => multiplierHardResidual τ (X i ω j)) 2 μ
    apply (memLp_two_iff_integrable_sq (((measurable_multiplierHardResidual τ).comp
      (hX i j).measurable).aestronglyMeasurable)).mpr
    exact (hX i j).integrable_multiplierHardResidual_sq hγ ha

theorem hardMultiplierJointMoment_posSemidef [IsFiniteMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    (hardMultiplierJointMoment μ (orliczClipThreshold K γ a) X).PosSemidef := by
  classical
  unfold hardMultiplierJointMoment
  apply posSemidef_smul_nonneg _ (by positivity)
  generalize Finset.univ (α := Fin n) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hardMultiplierJointRow_posSemidef hX hK hγ ha i).add ih

theorem hardMultiplierClippedMoment_posSemidef [IsFiniteMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    (hardMultiplierClippedMoment μ (orliczClipThreshold K γ a) X).PosSemidef :=
  (hardMultiplierJointMoment_posSemidef hX hK hγ ha).submatrix Sum.inl

private theorem hardMultiplierJointRestoredRow_apply [IsFiniteMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (i : Fin n) (j k : Fin d) :
    restoredCovariance (hardMultiplierJointRow (μ := μ) (orliczClipThreshold K γ a) X i) j k =
      ∫ ω, X i ω j * X i ω k ∂μ := by
  let τ := orliczClipThreshold K γ a
  let Y := fun ω j => hardTruncatedMultiplierSample τ (fun l => X l ω) i j
  let D := fun ω j => multiplierHardResidual τ (X i ω j)
  have hτ := orliczClipThreshold_nonneg (γ := γ) hK ha
  have hY (l : Fin d) : MemLp (fun ω => Y ω l) 2 μ :=
    (memLp_const τ).mono'
      (((measurable_multiplierHardTruncate τ).comp (hX i l).measurable).aestronglyMeasurable)
      (ae_of_all μ (fun ω => by
        simpa only [Real.norm_eq_abs] using abs_multiplierHardTruncate_le hτ (X i ω l)))
  have hD (l : Fin d) : MemLp (fun ω => D ω l) 2 μ :=
    (memLp_two_iff_integrable_sq (((measurable_multiplierHardResidual τ).comp
      (hX i l).measurable).aestronglyMeasurable)).mpr
      ((hX i l).integrable_multiplierHardResidual_sq hγ ha)
  letI : ENNReal.HolderTriple (2 : ENNReal) 2 1 :=
    ⟨by simpa only [inv_one] using ENNReal.inv_two_add_inv_two⟩
  have hYY : Integrable (fun ω => Y ω j * Y ω k) μ := (hY j).integrable_mul (hY k)
  have hYD : Integrable (fun ω => Y ω j * D ω k) μ := (hY j).integrable_mul (hD k)
  have hDY : Integrable (fun ω => D ω j * Y ω k) μ := (hD j).integrable_mul (hY k)
  have hDD : Integrable (fun ω => D ω j * D ω k) μ := (hD j).integrable_mul (hD k)
  change (∫ ω, Y ω j * Y ω k ∂μ) + (∫ ω, Y ω j * D ω k ∂μ) +
    (∫ ω, D ω j * Y ω k ∂μ) + (∫ ω, D ω j * D ω k ∂μ) = _
  rw [← integral_add' hYY hYD, ← integral_add' (hYY.add hYD) hDY,
    ← integral_add' ((hYY.add hYD).add hDY) hDD]
  refine integral_congr_ae (ae_of_all μ fun ω => ?_)
  dsimp [Y, D, hardTruncatedMultiplierSample, multiplierHardResidual]
  ring

theorem hardMultiplierJointMoment_restored [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    restoredCovariance (hardMultiplierJointMoment μ (orliczClipThreshold K γ a) X) =
      correlation μ X := by
  ext j k
  rw [h.correlation_apply]
  calc
    _ = (1 / (n : ℝ)) * ∑ i, restoredCovariance
        (hardMultiplierJointRow (μ := μ) (orliczClipThreshold K γ a) X i) j k := by
      simp only [restoredCovariance_apply, hardMultiplierJointMoment, Matrix.smul_apply,
        smul_eq_mul, Matrix.sum_apply, Finset.sum_add_distrib]
      ring
    _ = _ := by simp_rw [hardMultiplierJointRestoredRow_apply hX hK hγ ha]

theorem hardMultiplierClippedMoment_diag_add_residual [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (j : Fin d) :
    hardMultiplierClippedMoment μ (orliczClipThreshold K γ a) X j j +
      hardMultiplierResidualMoment μ (orliczClipThreshold K γ a) X j = 1 := by
  rw [hardMultiplierClippedMoment_apply, hardMultiplierResidualMoment_eq, ← mul_add,
    ← Finset.sum_add_distrib]
  simp_rw [← pow_two, fun i => (hX i j).integral_multiplierHardTruncate_sq_add_residual_sq hγ ha]
  exact h.aggregateVariance j

private theorem hardMultiplierResidualMoment_le_of_rows (τ C : ℝ)
    {X : Fin n → Ω → Vector d} (hn : 0 < n) (j : Fin d)
    (hRow : ∀ i, (∫ ω, multiplierHardResidual τ (X i ω j) ^ 2 ∂μ) ≤ C) :
    hardMultiplierResidualMoment μ τ X j ≤ C := by
  rw [hardMultiplierResidualMoment_eq]
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ _ : Fin n, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hRow i)) (by positivity)
    _ = C := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [hn']

theorem hardMultiplierResidualMoment_le [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hn : 0 < n)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (j : Fin d) :
    hardMultiplierResidualMoment μ (orliczClipThreshold K γ a) X j ≤
      16 * Real.exp (1 / 2) * K ^ 2 * Real.exp (-(a / 2)) :=
  hardMultiplierResidualMoment_le_of_rows _ _ hn j
    (fun i => (hX i j).integral_multiplierHardResidual_sq_le hγ ha)

theorem hardMultiplierResidualMoment_le_at_log_cutoff [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hn : 1 ≤ n)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (j : Fin d) :
    hardMultiplierResidualMoment μ (orliczClipThreshold K γ (16 * dimensionLog n)) X j ≤
      16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹ :=
  hardMultiplierResidualMoment_le_of_rows _ _ hn j
    (fun i => ((hX i j).multiplierHardResidual_moments_at_log_cutoff hγ hn).2)

/-- The two population Gaussian targets use the same Gaussian coordinates. -/
theorem orliczHardClipped_gaussianCoupling [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    ∃ (AT : Matrix (Fin d) (Fin d) ℝ) (L R : Matrix (Fin d) (Fin (d + d)) ℝ),
      AT * AT.transpose = hardMultiplierClippedMoment μ (orliczClipThreshold K γ a) X ∧
      (standardGaussian (d + d)).map L.mulVec = gaussianLaw AT ∧
      (standardGaussian (d + d)).map (L + R).mulVec = h.gaussianTarget ∧
      ∀ j, (∑ k, R j k ^ 2) = hardMultiplierResidualMoment μ (orliczClipThreshold K γ a) X j := by
  let Q := hardMultiplierJointMoment μ (orliczClipThreshold K γ a) X
  obtain ⟨AT, hAT⟩ := gaussianComparison_factor_exists
    (hardMultiplierClippedMoment_posSemidef hX hK hγ ha)
  obtain ⟨L, R, _, _, _, hRR, hLlaw, hFullLaw⟩ := jointRestoration_gaussianCoupling_exists Q
    (hardMultiplierJointMoment_posSemidef hX hK hγ ha) AT h.gaussianFactor hAT
    (h.gaussianFactor_covariance.trans (hardMultiplierJointMoment_restored h hX hK hγ ha).symm)
  refine ⟨AT, L, R, hAT, hLlaw, hFullLaw, fun j => ?_⟩
  calc
    _ = (R * R.transpose) j j := by simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    _ = _ := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) hRR

theorem hardMultiplierClippedMoment_diag_at_log_cutoff [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (j : Fin d) :
    let τ := orliczClipThreshold K γ (16 * dimensionLog n)
    let r := 16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹
    1 - r ≤ hardMultiplierClippedMoment μ τ X j j ∧
      hardMultiplierClippedMoment μ τ X j j ≤ 1 := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have ha : 0 ≤ 16 * dimensionLog n :=
    mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hDiag := hardMultiplierClippedMoment_diag_add_residual h hX hγ ha j
  have hBound := hardMultiplierResidualMoment_le_at_log_cutoff hn hX hγ j
  have hNonneg := hardMultiplierResidualMoment_nonneg (μ := μ)
    (orliczClipThreshold K γ (16 * dimensionLog n)) X j
  exact ⟨by linarith only [hDiag, hBound], by linarith only [hDiag, hNonneg]⟩

private theorem shiftedGaussianExit_sandwich_of_common_factors {d q : ℕ}
    (A : ClosedRectangle d) (F C : Matrix (Fin d) (Fin q) ℝ) (full clipped : Measure (Vector d))
    (hF : (standardGaussian q).map F.mulVec = full)
    (hC : (standardGaussian q).map C.mulVec = clipped) {r E : ℝ}
    (hTail : (standardGaussian q).real {z | r < ‖F.mulVec z - C.mulVec z‖} ≤ E) :
    clipped.real (A.shiftedRect r).carrierᶜ - E ≤ full.real A.carrierᶜ ∧
      full.real A.carrierᶜ ≤ clipped.real (A.shiftedRect (-r)).carrierᶜ + E := by
  let ν := standardGaussian q
  let bad := {z : Vector q | r < ‖F.mulVec z - C.mulVec z‖}
  have hMove (z : Vector q) (hz : z ∉ bad) (j : Fin d) :
      |F.mulVec z j - C.mulVec z j| ≤ r := by
    have hcoord := norm_le_pi_norm (F.mulVec z - C.mulVec z) j
    exact (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hcoord :
      |F.mulVec z j - C.mulVec z j| ≤ ‖F.mulVec z - C.mulVec z‖).trans (le_of_not_gt hz)
  have hCouple := coupledExit_shiftedRect_sandwich ν A F.mulVec C.mulVec bad hMove
  have hFull : ν.real (F.mulVec ⁻¹' A.carrierᶜ) = full.real A.carrierᶜ := by
    rw [← map_measureReal_apply (measurable_rectangular_mulVec F) A.measurableSet_carrier.compl, hF]
  have hClip (t : ℝ) : ν.real (C.mulVec ⁻¹' (A.shiftedRect t).carrierᶜ) =
      clipped.real (A.shiftedRect t).carrierᶜ := by
    rw [← map_measureReal_apply (measurable_rectangular_mulVec C)
      (A.shiftedRect t).measurableSet_carrier.compl, hC]
  change ν.real (C.mulVec ⁻¹' (A.shiftedRect r).carrierᶜ) -
      ν.real (C.mulVec ⁻¹' (A.shiftedRect r).carrierᶜ ∩ bad) ≤
        ν.real (F.mulVec ⁻¹' A.carrierᶜ) ∧
      ν.real (F.mulVec ⁻¹' A.carrierᶜ) ≤
        ν.real (C.mulVec ⁻¹' (A.shiftedRect (-r)).carrierᶜ) +
          ν.real (F.mulVec ⁻¹' A.carrierᶜ ∩ bad) at hCouple
  rw [hFull, hClip r, hClip (-r)] at hCouple
  exact ⟨(sub_le_sub_left ((measureReal_mono Set.inter_subset_right).trans hTail) _).trans hCouple.1,
    hCouple.2.trans (add_le_add_left ((measureReal_mono Set.inter_subset_right).trans hTail) _)⟩

/-- The population Gaussian exits are sandwiched in either direction,
using the discarded second moment as the variance budget. -/
theorem orliczHardClipped_gaussianExit_sandwich [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) {σ : ℝ} (hσ : 0 ≤ σ)
    (hBudget : ∀ j, hardMultiplierResidualMoment μ (orliczClipThreshold K γ a) X j ≤ σ ^ 2) :
    ∃ AT : Matrix (Fin d) (Fin d) ℝ,
      AT * AT.transpose = hardMultiplierClippedMoment μ (orliczClipThreshold K γ a) X ∧
      ∀ (A : ClosedRectangle d) (s : ℝ), 0 ≤ s →
        let r := σ * Real.sqrt (2 * s)
        let E := 2 * (d : ℝ) * Real.exp (-s)
        ((gaussianLaw AT).real (A.shiftedRect r).carrierᶜ - E ≤ h.gaussianTarget.real A.carrierᶜ ∧
          h.gaussianTarget.real A.carrierᶜ ≤ (gaussianLaw AT).real (A.shiftedRect (-r)).carrierᶜ + E) ∧
        (h.gaussianTarget.real (A.shiftedRect r).carrierᶜ - E ≤ (gaussianLaw AT).real A.carrierᶜ ∧
          (gaussianLaw AT).real A.carrierᶜ ≤ h.gaussianTarget.real (A.shiftedRect (-r)).carrierᶜ + E) := by
  obtain ⟨AT, L, R, hAT, hL, hG, hRows⟩ := orliczHardClipped_gaussianCoupling h hX hK hγ ha
  refine ⟨AT, hAT, fun A s hs => ?_⟩
  let r := σ * Real.sqrt (2 * s)
  let E := 2 * (d : ℝ) * Real.exp (-s)
  let ν := standardGaussian (d + d)
  have hTail : ν.real {z | r < ‖R.mulVec z‖} ≤ E :=
    standardGaussian_rectangular_norm_tail R hσ hs (fun j => (hRows j).le.trans (hBudget j))
  have hDiff (z : Vector (d + d)) :
      (L + R).mulVec z - L.mulVec z = R.mulVec z := by
    rw [Matrix.add_mulVec, add_sub_cancel_left]
  have hFullTail : ν.real {z | r < ‖(L + R).mulVec z - L.mulVec z‖} ≤ E := by
    simpa only [hDiff] using hTail
  have hClipTail : ν.real {z | r < ‖L.mulVec z - (L + R).mulVec z‖} ≤ E := by
    simp_rw [norm_sub_rev (L.mulVec _), hDiff]
    exact hTail
  exact ⟨shiftedGaussianExit_sandwich_of_common_factors A (L + R) L _ _ hG hL hFullTail,
    shiftedGaussianExit_sandwich_of_common_factors A L (L + R) _ _ hL hG hClipTail⟩

end

end ModerateDeviations
