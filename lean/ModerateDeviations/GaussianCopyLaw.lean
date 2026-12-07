import ModerateDeviations.CopyArray
import ModerateDeviations.GaussianCopies
import Mathlib.Data.Matrix.Block

/-! The actual Gaussian target of a concatenated observation array. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

variable {k d : ℕ}

/-- Mathlib's block matrices put the within-copy coordinate first. -/
private def blockFactorIndex (k d : ℕ) : Fin d × Fin k ≃ Fin (k * d) :=
  (Equiv.prodComm (Fin d) (Fin k)).trans blockIndex

private theorem blockFactorIndex_apply (a : Fin d × Fin k) :
    blockFactorIndex k d a = blockIndex (a.2, a.1) := rfl

private theorem blockFactorIndex_symm_apply (r : Fin k) (j : Fin d) :
    (blockFactorIndex k d).symm (blockIndex (r, j)) = (j, r) := by
  change (blockFactorIndex k d).symm (blockFactorIndex k d (j, r)) = (j, r)
  exact Equiv.symm_apply_apply _ _

/-- One copy of the Gaussian factor on each block of the flattened space. -/
def gaussianBlockFactor (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (k * d)) (Fin (k * d)) ℝ :=
  (Matrix.blockDiagonal (fun _ : Fin k => A)).submatrix
    (blockFactorIndex k d).symm (blockFactorIndex k d).symm

theorem gaussianBlockFactor_gram (A : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBlockFactor k A * (gaussianBlockFactor k A).transpose =
      gaussianBlockFactor k (A * A.transpose) := by
  unfold gaussianBlockFactor
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]

theorem gaussianBlockFactor_gram_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin k × Fin d) :
    (gaussianBlockFactor k A * (gaussianBlockFactor k A).transpose) (blockIndex a) (blockIndex b) =
      blockDiagonal k (A * A.transpose) a b := by
  obtain ⟨r, j⟩ := a
  obtain ⟨s, l⟩ := b
  rw [gaussianBlockFactor_gram]
  simp only [gaussianBlockFactor, Matrix.submatrix_apply, blockFactorIndex_symm_apply,
    Matrix.blockDiagonal_apply, Prod.fst, Prod.snd, blockDiagonal]

theorem gaussianBlockFactor_mulVec (A : Matrix (Fin d) (Fin d) ℝ)
    (z : Vector (k * d)) (r : Fin k) (j : Fin d) :
    (gaussianBlockFactor k A).mulVec z (blockIndex (r, j)) =
      A.mulVec (splitGaussianSample z r) j := by
  unfold gaussianBlockFactor
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, blockFactorIndex_symm_apply, Equiv.symm_symm]
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.blockDiagonal_apply, Prod.fst, Prod.snd, Function.comp_apply,
    blockFactorIndex_apply, splitGaussianSample]
  calc
    _ = ∑ s : Fin k,
        if r = s then (∑ l : Fin d, A j l * z (blockIndex (r, l))) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : r = s <;> simp [h]
    _ = _ := Fintype.sum_ite_eq r
      (fun _ : Fin k => ∑ l : Fin d, A j l * z (blockIndex (r, l)))

/-- Splitting the flattened Gaussian law gives independent copies with the original factor. -/
theorem map_splitGaussianLaw_blockFactor (A : Matrix (Fin d) (Fin d) ℝ) :
    (gaussianLaw (gaussianBlockFactor k A)).map (@splitGaussianSample k d) =
      copyMeasure k (gaussianLaw A) := by
  let multiplyRows : (Fin k → Vector d) → (Fin k → Vector d) :=
    fun z r => A.mulVec (z r)
  have hProduct : MeasurePreserving multiplyRows
      (copyMeasure k (GenericChaining.standardGaussian d)) (copyMeasure k (gaussianLaw A)) := by
    exact measurePreserving_pi (fun _ : Fin k => GenericChaining.standardGaussian d)
      (fun _ : Fin k => gaussianLaw A) (f := fun _ => A.mulVec)
      (fun _ => ⟨measurable_mulVec A, rfl⟩)
  have hFactor : @splitGaussianSample k d ∘ (gaussianBlockFactor k A).mulVec =
      multiplyRows ∘ @splitGaussianSample k d := by
    funext z r j
    exact gaussianBlockFactor_mulVec A z r j
  change ((GenericChaining.standardGaussian (k * d)).map (gaussianBlockFactor k A).mulVec).map
    (@splitGaussianSample k d) = _
  rw [Measure.map_map measurable_splitGaussianSample (measurable_mulVec _), hFactor,
    ← Measure.map_map hProduct.measurable measurable_splitGaussianSample,
    map_splitGaussianSample]
  exact hProduct.map_eq

theorem gaussianBlockFactor_survival (A : Matrix (Fin d) (Fin d) ℝ)
    (Q : ClosedRectangle d) :
    (gaussianLaw (gaussianBlockFactor k A)).real (copyRectangle (k := k) Q).carrier =
      (1 - gaussianExitProbability (gaussianLaw A) Q) ^ k := by
  let event : Set (Fin k → Vector d) := {g | ∀ r, g r ∈ Q.carrier}
  have hEvent : event = Set.univ.pi (fun _ : Fin k => Q.carrier) := by
    ext g
    simp [event, Set.mem_univ_pi]
  have hMeas : MeasurableSet event := by
    rw [hEvent]
    exact MeasurableSet.univ_pi (fun _ => Q.measurableSet_carrier)
  have hPre : (@splitGaussianSample k d) ⁻¹' event = (copyRectangle (k := k) Q).carrier := by
    ext z
    change (∀ r : Fin k, splitGaussianSample z r ∈ Q.carrier) ↔
      z ∈ (copyRectangle (k := k) Q).carrier
    exact (mem_copyRectangle (k := k) Q z).symm
  calc
    _ = (copyMeasure k (gaussianLaw A)).real event := by
      rw [← map_splitGaussianLaw_blockFactor]
      simp only [Measure.real, Measure.map_apply measurable_splitGaussianSample hMeas, hPre]
    _ = _ := copy_survival_probability k (gaussianLaw A) measurable_id Q.measurableSet_carrier

private theorem iSup_norm_splitGaussianSample [NeZero k] (z : Vector (k * d)) :
    (⨆ r : Fin k, ‖splitGaussianSample z r‖) = ‖z‖ := by
  apply le_antisymm
  · apply ciSup_le
    intro r
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
      (fun j => norm_le_pi_norm z (blockIndex (r, j)))
  · have hTerm (r : Fin k) : ‖splitGaussianSample z r‖ ≤ ⨆ s : Fin k, ‖splitGaussianSample z s‖ :=
      le_ciSup (Finite.bddAbove_range (fun s : Fin k => ‖splitGaussianSample z s‖)) r
    let r : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hTerm r))).mpr
    intro a
    obtain ⟨⟨s, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective a
    exact (norm_le_pi_norm (splitGaussianSample z s) j).trans (hTerm s)

theorem gaussianMaximumMean_blockFactor_le [NeZero k] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) :
    gaussianMaximumMean (gaussianBlockFactor k A) ≤
      gaussianMaximumMean A + Real.sqrt (2 * Real.log (k : ℝ)) := by
  have hm : Measurable (fun z : Fin k → Vector d => ⨆ r : Fin k, ‖z r‖) :=
    Measurable.iSup (fun r => measurable_norm.comp (measurable_pi_apply r))
  have h := replicated_gaussianMaximumMean_le (k := k) A hA
  rw [← map_splitGaussianLaw_blockFactor, integral_map measurable_splitGaussianSample.aemeasurable
    hm.aestronglyMeasurable] at h
  simpa only [gaussianMaximumMean, iSup_norm_splitGaussianSample] using h

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}


/-- The one-sided gap is preserved after reindexing the independent covariance blocks. -/
theorem oneSidedGap_copyArray (h : Observations μ X) (hk : 0 < k) :
    oneSidedGap (correlation (copyMeasure k μ) (copyArray (k := k) X)) =
      oneSidedGap (correlation μ X) := by
  let e : Fin k × Fin d ≃ Fin (k * d) := blockIndex
  let R := correlation (copyMeasure k μ) (copyArray (k := k) X)
  let S := blockDiagonal k (correlation μ X)
  have hEntries (a b : Fin k × Fin d) : R (e a) (e b) = S a b :=
    correlation_copyArray h a b
  have hValues : offDiagonalValues R = offDiagonalValues S := by
    ext x
    change (x = 0 ∨ ∃ a b, a ≠ b ∧ R a b = x) ↔
      (x = 0 ∨ ∃ a b, a ≠ b ∧ S a b = x)
    constructor
    · rintro (hx | ⟨a, b, hab, hx⟩)
      · exact Or.inl hx
      · refine Or.inr ⟨e.symm a, e.symm b, fun hEq => hab (e.symm.injective hEq), ?_⟩
        calc
          S (e.symm a) (e.symm b) = R (e (e.symm a)) (e (e.symm b)) :=
            (hEntries _ _).symm
          _ = x := by simpa only [Equiv.apply_symm_apply] using hx
    · rintro (hx | ⟨a, b, hab, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨e a, e b, fun hEq => hab (e.injective hEq), (hEntries a b).trans hx⟩
  change oneSidedGap R = _
  unfold oneSidedGap
  rw [hValues, show S = blockDiagonal k (correlation μ X) from rfl,
    offDiagonalValues_blockDiagonal hk]

/-- The block factor represents the Gaussian target of the concatenated observation array. -/
theorem gaussianTarget_copyArray (h : Observations μ X) (hk : 0 < k) :
    (observations_copyArray h hk).gaussianTarget = gaussianLaw (gaussianBlockFactor k h.gaussianFactor) := by
  change gaussianLaw (observations_copyArray h hk).gaussianFactor = _
  apply gaussianLaw_eq_of_factor_covariance
  rw [(observations_copyArray h hk).gaussianFactor_covariance]
  ext a b
  obtain ⟨a, rfl⟩ := (blockIndex (k := k) (d := d)).surjective a
  obtain ⟨b, rfl⟩ := (blockIndex (k := k) (d := d)).surjective b
  rw [gaussianBlockFactor_gram_apply, h.gaussianFactor_covariance]
  exact correlation_copyArray h a b

theorem gaussianTarget_copyArray_survival (h : Observations μ X) (hk : 0 < k)
    (Q : ClosedRectangle d) :
    (observations_copyArray h hk).gaussianTarget.real (copyRectangle (k := k) Q).carrier =
      (1 - gaussianExitProbability h.gaussianTarget Q) ^ k := by
  rw [gaussianTarget_copyArray h hk]
  exact gaussianBlockFactor_survival h.gaussianFactor Q

theorem gaussianWidth_copyArray_le (h : Observations μ X) (hk : 0 < k) :
    (observations_copyArray h hk).gaussianWidth ≤
      h.gaussianWidth + Real.sqrt (2 * Real.log (k : ℝ)) := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  change gaussianMaximumMean (observations_copyArray h hk).gaussianFactor ≤
    gaussianMaximumMean h.gaussianFactor + _
  unfold gaussianMaximumMean
  rw [show gaussianLaw (observations_copyArray h hk).gaussianFactor =
    gaussianLaw (gaussianBlockFactor k h.gaussianFactor) from gaussianTarget_copyArray h hk]
  exact gaussianMaximumMean_blockFactor_le h.gaussianFactor
    (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j])

end
end ModerateDeviations
