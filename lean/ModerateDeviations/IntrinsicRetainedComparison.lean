import ModerateDeviations.CoveringTransfer
import ModerateDeviations.IntrinsicStandardizedMultiplier
import ModerateDeviations.SignedContrastRelative

/-! The signed-contrast Gaussian input on the actual retained coordinates. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1 Set

noncomputable section

/-- Keep the selected rows of a Gaussian factor, without changing its noise. -/
def retainedGaussianFactor {m n d : ℕ} (select : Fin m → Fin d)
    (F : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun j i => F (select j) i

/-- The covariance on the retained coordinates is the corresponding submatrix. -/
theorem retainedGaussianFactor_gram_apply {m n d : ℕ} (select : Fin m → Fin d)
    (F : Matrix (Fin d) (Fin n) ℝ) (j l : Fin m) :
    (retainedGaussianFactor select F * (retainedGaussianFactor select F).transpose) j l =
      (F * F.transpose) (select j) (select l) := rfl

/-- Restricting observations before forming the multiplier coefficients gives
the same retained factor, including under centering and standardization. -/
theorem retainedGaussianFactor_multiplierCoefficients {m n d : ℕ} (select : Fin m → Fin d)
    (centered standardized : Bool) (sample : Fin n → Vector d) :
    retainedGaussianFactor select (multiplierCoefficients centered standardized sample) =
      multiplierCoefficients centered standardized (fun i => netCoordinates select (sample i)) := rfl

private theorem retainedGaussianFactor_psd {m n d : ℕ} (select : Fin m → Fin d)
    (F : Matrix (Fin d) (Fin n) ℝ) :
    (retainedGaussianFactor select F * (retainedGaussianFactor select F).transpose).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (retainedGaussianFactor select F)

private theorem gaussianLaw_retained_map {m d : ℕ} (select : Fin m → Fin d)
    (P : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hGram : A * A.transpose = retainedGaussianFactor select P *
      (retainedGaussianFactor select P).transpose) :
    (gaussianLaw P).map (netCoordinates select) = gaussianLaw A := by
  unfold gaussianLaw
  rw [Measure.map_map (measurable_netCoordinates select) (measurable_mulVec P)]
  exact rectangularGaussianLaw_eq_gaussianLaw (retainedGaussianFactor select P) A hGram.symm

/-- The Gaussian width of the selected law does not exceed the full width,
even when the selected or original covariance is singular. -/
theorem gaussianMaximumMean_retained_le {m d : ℕ} (select : Fin m → Fin d)
    (P : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hGram : A * A.transpose = retainedGaussianFactor select P *
      (retainedGaussianFactor select P).transpose) :
    gaussianMaximumMean A ≤ gaussianMaximumMean P := by
  have hP := gaussianLaw_integrable_norm P
  have hNet : Integrable (fun z : Vector d => ‖netCoordinates select z‖) (gaussianLaw P) :=
    hP.mono' (measurable_netCoordinates select).norm.aestronglyMeasurable (ae_of_all _ (fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg (netCoordinates select z))]
      exact norm_netCoordinates_le select z))
  unfold gaussianMaximumMean
  rw [← gaussianLaw_retained_map select P A hGram,
    integral_map (measurable_netCoordinates select).aemeasurable measurable_norm.aestronglyMeasurable]
  exact integral_mono hNet hP (norm_netCoordinates_le select)

private def retainedCopyRect {m : ℕ} (k : ℕ) (A : Rect m) : Rect (k * m) where
  interval := fun j => A.interval (blockIndex.symm j).2
  ordConnected := fun j => A.ordConnected (blockIndex.symm j).2
  measurable := fun j => A.measurable (blockIndex.symm j).2

private theorem mem_retainedCopyRect {m k : ℕ} (A : Rect m) (x : Vector (k * m)) :
    x ∈ (retainedCopyRect k A).carrier ↔ ∀ r : Fin k, splitGaussianSample x r ∈ A.carrier := by
  simp only [Rect.carrier, mem_univ_pi, retainedCopyRect, splitGaussianSample]
  constructor
  · intro h r j
    simpa only [Equiv.symm_apply_apply] using h (blockIndex (r,j))
  · intro h a
    obtain ⟨⟨r,j⟩, rfl⟩ := (blockIndex (k := k) (d := m)).surjective a
    simpa only [Equiv.symm_apply_apply] using h r j

private theorem retainedReplica_acceptance_eq {m n d : ℕ} (k : ℕ) (select : Fin m → Fin d)
    (F : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hGram : A * A.transpose = retainedGaussianFactor select F *
      (retainedGaussianFactor select F).transpose) (Q : Rect m) :
    (copyMeasure k (standardGaussian n)).real
      {e | ∀ r, retainedGaussianCoordinates select F (e r) ∈ Q.carrier} =
      (gaussianLaw (gaussianBlockFactor k A)).real (retainedCopyRect k Q).carrier := by
  let B := retainedGaussianFactor select F
  let T (z : Fin k → Vector n) (r : Fin k) := B.mulVec (z r)
  let E : Set (Fin k → Vector m) := {x | ∀ r, x r ∈ Q.carrier}
  have hMeas : MeasurableSet E := by
    simp only [E, setOf_forall]
    exact MeasurableSet.iInter fun r => Q.measurableSet_carrier.preimage (measurable_pi_apply r)
  have hBase : MeasurePreserving B.mulVec (standardGaussian n) (gaussianLaw A) :=
    ⟨measurable_rectangular_mulVec B, rectangularGaussianLaw_eq_gaussianLaw B A hGram.symm⟩
  have hCopy : MeasurePreserving T (copyMeasure k (standardGaussian n)) (copyMeasure k (gaussianLaw A)) :=
    measurePreserving_pi (fun _ : Fin k => standardGaussian n) (fun _ => gaussianLaw A)
      (fun _ => hBase)
  have hSplit : @splitGaussianSample k m ⁻¹' E = (retainedCopyRect k Q).carrier := by
    ext x
    exact (mem_retainedCopyRect Q x).symm
  change (copyMeasure k (standardGaussian n)).real (T ⁻¹' E) = _
  rw [hCopy.measureReal_preimage hMeas.nullMeasurableSet,
      ← map_splitGaussianLaw_blockFactor,
      map_measureReal_apply measurable_splitGaussianSample hMeas, hSplit]

/-- The intrinsic Gaussian comparison supplies the comparison on all
replicated retained rectangles of the actual two factor draws. -/
theorem retainedReplicaComparison_of_signedContrastGaussianInput {C : ℝ} (hC : 0 ≤ C)
    (hInput : SignedContrastGaussianInput C) {m n d k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (select : Fin m → Fin d) (F : Matrix (Fin d) (Fin n) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (P * P.transpose) j j = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hContrast : SignedContrastError
      (retainedGaussianFactor select F * (retainedGaussianFactor select F).transpose)
      (retainedGaussianFactor select P * (retainedGaussianFactor select P).transpose) δ) :
    RetainedReplicaComparison k select F P
      (C * (gaussianMaximumMean P + Real.sqrt (2 * Real.log (k : ℝ))) ^ 2 * δ) := by
  obtain ⟨A, hA⟩ := gaussianComparison_factor_exists (retainedGaussianFactor_psd select P)
  obtain ⟨B, hB⟩ := gaussianComparison_factor_exists (retainedGaussianFactor_psd select F)
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hAUnit (j : Fin m) : (A * A.transpose) j j = 1 := by
    rw [hA, retainedGaussianFactor_gram_apply, hUnit]
  have hUnitCopies (j : Fin (k*m)) :
      (gaussianBlockFactor k A * (gaussianBlockFactor k A).transpose) j j = 1 := by
    obtain ⟨⟨r, l⟩, rfl⟩ := (blockIndex (k := k) (d := m)).surjective j
    rw [gaussianBlockFactor_gram_apply]
    simpa only [blockDiagonal, if_pos rfl] using hAUnit l
  have hContrastCopies := (signedContrastError_gaussianBlockFactor_iff hk B A δ).mpr
    (by rw [hB, hA]; exact hContrast)
  have hApprox := hInput (Nat.mul_pos hk hm) (gaussianBlockFactor k A) (gaussianBlockFactor k B)
    δ hδ hUnitCopies hContrastCopies
  have hWidth := (gaussianMaximumMean_blockFactor_le (k := k) A hAUnit).trans
    (add_le_add_right (gaussianMaximumMean_retained_le select P A hA) _)
  intro Q
  rw [retainedReplica_acceptance_eq k select F B hB Q, retainedReplica_acceptance_eq k select P A hA Q]
  have hRect := rectangleError_le_rectangleDistance (gaussianLaw (gaussianBlockFactor k B)) id
    (gaussianBlockFactor k A) (retainedCopyRect k Q)
  refine (hRect.trans hApprox).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gaussianMaximumMean_nonneg _) hWidth 2) hC) hδ

/-- A signed representative family on a nonempty coordinate space has at
least one retained coordinate. -/
theorem signedRetainedSelect_dimension_pos {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Fin d → E} {τ : ℝ} (reps : SignedRepresentatives g τ) (hd : 0 < d) :
    0 < Fintype.card {j // j ∈ reps.retained} :=
  Fintype.card_pos_iff.mpr ⟨reps.representative ⟨0,hd⟩⟩

private theorem clusterGaussianRow_norm_sq_eq_gram {m n : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    ‖clusterGaussianRow F j‖ ^ 2 = (F * F.transpose) j j := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ)]
  simp only [clusterGaussianRow, WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- A fixed-sample retained signed-contrast bound supplies both the retained
Gaussian comparison and its individual variance estimates in the four-law
width-sensitive restoration theorem. -/
theorem Observations.multiplier_relative_all_of_retained_signedContrastInput {C : ℝ}
    (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (sample : Fin n → Vector d) {τS τG s δ α : ℝ}
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τG)
    (hτS : 0 ≤ τS) (hτG : 0 ≤ τG) (hs : 1 ≤ s) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hVarianceSmall : τS + δ ≤ 1 / 2)
    (hRows : ∀ centered j, ‖clusterGaussianRow (multiplierCoefficients centered false sample) j -
      representativeValue (reps.negative j)
        (clusterGaussianRow (multiplierCoefficients centered false sample) (reps.representative j).val)‖ ≤ τS)
    (hContrast : ∀ centered,
      let F := retainedGaussianFactor (signedRetainedSelect reps) (multiplierCoefficients centered false sample)
      let P := retainedGaussianFactor (signedRetainedSelect reps) h.gaussianFactor
      SignedContrastError (F * F.transpose) (P * P.transpose) δ)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : intrinsicMultiplierRestorationError (n := n) h.gaussianFactor
      (replicationCount (gaussianExitProbability h.gaussianTarget A)) τS τG s
        (C * (tailAdjustedWidth h.gaussianWidth α) ^ 2 * δ) δ
          (tailAdjustedWidth h.gaussianWidth α) ≤ 1 / 8) :
    ∀ centered standardized,
      |gaussianExitProbability (multiplierLaw centered standardized sample) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤
        16 * intrinsicMultiplierRestorationError (n := n) h.gaussianFactor
          (replicationCount (gaussianExitProbability h.gaussianTarget A)) τS τG s
            (C * (tailAdjustedWidth h.gaussianWidth α) ^ 2 * δ) δ
              (tailAdjustedWidth h.gaussianWidth α) := by
  let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
  have hp₁ : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos (hα.trans_le hEligible) hp₁
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hVar (centered : Bool) (l : Fin (Fintype.card {j // j ∈ reps.retained})) :
      |‖clusterGaussianRow (multiplierCoefficients centered false sample)
        (signedRetainedSelect reps l)‖ ^ 2 - 1| ≤ δ := by
    have hMarg := (hContrast centered).coordinate l
    rw [retainedGaussianFactor_gram_apply, retainedGaussianFactor_gram_apply, hUnit, mul_one] at hMarg
    rw [clusterGaussianRow_norm_sq_eq_gram]
    exact hMarg
  have hRate : C * (gaussianMaximumMean h.gaussianFactor + Real.sqrt (2 * Real.log (k : ℝ))) ^ 2 * δ ≤
      C * (tailAdjustedWidth h.gaussianWidth α) ^ 2 * δ := by
    have hLog := Real.log_le_log (Nat.cast_pos.mpr hk) (replicationCount_le_inv hα hEligible hp₁)
    have hWidth : gaussianMaximumMean h.gaussianFactor + Real.sqrt (2 * Real.log (k : ℝ)) ≤
        tailAdjustedWidth h.gaussianWidth α := by
      exact add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog (by norm_num))) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (gaussianMaximumMean_nonneg _) (Real.sqrt_nonneg _)) hWidth 2) hC) hδ
  have hComparison (centered : Bool) : RetainedReplicaComparison k (signedRetainedSelect reps)
      (multiplierCoefficients centered false sample) h.gaussianFactor
        (C * (tailAdjustedWidth h.gaussianWidth α)^2 * δ) := by
    intro Q
    exact (retainedReplicaComparison_of_signedContrastGaussianInput hC hInput
      (signedRetainedSelect_dimension_pos reps h.dimension) hk (signedRetainedSelect reps)
      (multiplierCoefficients centered false sample) h.gaussianFactor hUnit hδ (hContrast centered) Q).trans hRate
  exact h.multiplier_relative_all_of_signedRepresentatives_width sample reps hτS hτG hs hα hδ
    hVarianceSmall hRows hVar A hEligible hComparison hSmall

end

end ModerateDeviations
