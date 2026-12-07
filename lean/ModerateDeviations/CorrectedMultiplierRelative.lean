import ModerateDeviations.Boundary
import ModerateDeviations.OppositeGaussianCoupling
import ModerateDeviations.Quantiles
import ModerateDeviations.SignedContrastRelative

/-! Conditional rectangle transfer from the corrected factors of Appendix B. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private theorem rectangularGaussian_exit_eq {n d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ)
    (A : ClosedRectangle d) :
    gaussianExitProbability (rectangularGaussianLaw B) A =
      (standardGaussian n).real (B.mulVec ⁻¹' A.carrier)ᶜ := by
  have hMeas : Measurable B.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  rw [gaussianExitProbability, exitProbability, rectangularGaussianLaw, Set.preimage_id, Measure.real,
    Measure.map_apply hMeas A.measurableSet_carrier.compl, Set.preimage_compl]
  rfl

private theorem copyRectangle_eq_shift {d k : ℕ} (A Q : ClosedRectangle d) (t : ℝ)
    (hQ : Q.carrier = (A.shiftedRect t).carrier) :
    (copyRectangle (k := k) Q).carrier = ((copyRectangle (k := k) A).shiftedRect t).carrier := by
  ext z
  rw [mem_copyRectangle, (copyRectangle (k := k) A).mem_shiftedRect]
  simp_rw [hQ, A.mem_shiftedRect]
  constructor
  · intro h i
    obtain ⟨⟨r, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective i
    simpa only [copyRectangle, Equiv.symm_apply_apply] using h r j
  · intro h r j
    simpa only [copyRectangle, Equiv.symm_apply_apply] using h (finProdFinEquiv (r, j))

private theorem corrected_copy_shift_probability {n d k : ℕ} (hd : 0 < d)
    (B : Matrix (Fin d) (Fin n) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (A : ClosedRectangle d)
    (hLaw : rectangularGaussianLaw B = gaussianLaw D) (t : ℝ) :
    (copyMeasure k (standardGaussian n)).real {e | ∀ r, B.mulVec (e r) ∈ (A.shiftedRect t).carrier} =
      (gaussianLaw (gaussianBlockFactor k D)).real ((copyRectangle (k := k) A).shiftedRect t).carrier := by
  obtain ⟨Q, hQ⟩ := A.exists_carrier_eq_shiftedRect hd t
  have hMeas : Measurable B.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  rw [← hQ, ← copyRectangle_eq_shift A Q t hQ, gaussianBlockFactor_survival,
    copy_survival_probability k (standardGaussian n) hMeas Q.measurableSet_carrier,
    ← rectangularGaussian_exit_eq B Q, hLaw]

/-- The corrected-factor event needs the Gaussian comparison only on the
actual copied population and corrected factors. -/
theorem Observations.multiplier_relative_of_corrected_factors_of_blockComparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {C : ℝ} (hC : 0 ≤ C)
    (sample : Fin n → Vector d) (corrected : Bool → Matrix (Fin d) (Fin n) ℝ)
    {τ δ α : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hRows : ∀ (centered standardized : Bool) j,
      (∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2) ≤
        τ ^ 2)
    (hContrast : ∀ centered,
      SignedContrastError (corrected centered * (corrected centered).transpose) (correlation μ X) δ)
    (hInput : ∀ (k : ℕ), 0 < k → ∀ (centered : Bool) (D : Matrix (Fin d) (Fin d) ℝ),
      D * D.transpose = corrected centered * (corrected centered).transpose →
      (∀ i, (gaussianBlockFactor k h.gaussianFactor * (gaussianBlockFactor k h.gaussianFactor).transpose) i i = 1) →
      SignedContrastError (gaussianBlockFactor k D * (gaussianBlockFactor k D).transpose)
        (gaussianBlockFactor k h.gaussianFactor * (gaussianBlockFactor k h.gaussianFactor).transpose) δ →
      rectangleDistance (gaussianLaw (gaussianBlockFactor k D)) id (gaussianBlockFactor k h.gaussianFactor) ≤
        C * (gaussianMaximumMean (gaussianBlockFactor k h.gaussianFactor)) ^ 2 * δ)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
      let g := tailAdjustedWidth h.gaussianWidth α
      C * g ^ 2 * δ + 2 * t * g + 1 / (n : ℝ) ^ 2 ≤ 1 / 8)
    (centered standardized : Bool) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
    let g := tailAdjustedWidth h.gaussianWidth α
    |gaussianExitProbability (multiplierLaw centered standardized sample) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * g ^ 2 * δ + 2 * t * g + 1 / (n : ℝ) ^ 2) := by
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
  let g := tailAdjustedWidth h.gaussianWidth α
  let a := C * g ^ 2 * δ
  let η := a + 2 * t * g + 1 / (n : ℝ) ^ 2
  let B := corrected centered
  let F := multiplierCoefficients centered standardized sample
  let ν := copyMeasure k (standardGaussian n)
  have hp : 0 < p := hα.trans_le hEligible
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkInv : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hEligible hp₁
  have ht : 0 ≤ t := mul_nonneg hτ (Real.sqrt_nonneg _)
  let P := h.gaussianFactor
  have hP (i : Fin d) : (P * P.transpose) i i = 1 := by
    change (h.gaussianFactor * h.gaussianFactor.transpose) i i = 1
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hBpsd : (B * B.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨D, hD⟩ := gaussianComparison_factor_exists hBpsd
  have hLaw : rectangularGaussianLaw B = gaussianLaw D :=
    rectangularGaussianLaw_eq_gaussianLaw B D hD.symm
  have hRel : SignedContrastError (D * D.transpose) (P * P.transpose) δ := by
    rw [hD, show P * P.transpose = correlation μ X from h.gaussianFactor_covariance]
    exact hContrast centered
  have hBlockUnit (i : Fin (k * d)) :
      (gaussianBlockFactor k P * (gaussianBlockFactor k P).transpose) i i = 1 := by
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    rw [gaussianBlockFactor_gram_apply]
    simpa only [blockDiagonal, if_pos rfl] using hP j
  have hBlockRel := (signedContrastError_gaussianBlockFactor_iff hk D P δ).mpr hRel
  have hAdd := hInput k hk centered D hD hBlockUnit hBlockRel
  have hLogSqrt : Real.sqrt (2 * Real.log (k : ℝ)) ≤ Real.sqrt (2 * Real.log (1 / α)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log hkR hkInv) (by norm_num))
  have hWidthBlock : gaussianMaximumMean (gaussianBlockFactor k P) ≤ g :=
    (gaussianMaximumMean_blockFactor_le P hP).trans (add_le_add_left hLogSqrt _)
  have hBoundAdd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gaussianMaximumMean_nonneg _) hWidthBlock 2) hC) hδ
  let Q := copyRectangle (k := k) A
  let hRep := observations_copyArray (k := k) h hk
  have hRepTarget : hRep.gaussianTarget = gaussianLaw (gaussianBlockFactor k P) := gaussianTarget_copyArray h hk
  have hRepWidth : hRep.gaussianWidth ≤ g :=
    (gaussianWidth_copyArray_le h hk).trans (add_le_add_left hLogSqrt _)
  have hShell := gaussianRectangleShift_probability_sub_le hRep Q ht
  have hShellG : hRep.gaussianTarget.real (Q.shiftedRect t).carrier -
      hRep.gaussianTarget.real (Q.shiftedRect (-t)).carrier ≤ 2 * t * g :=
    hShell.trans (mul_le_mul_of_nonneg_left hRepWidth (by positivity))
  let acc : Set (Fin k → Vector n) := {e | ∀ r, F.mulVec (e r) ∈ A.carrier}
  let corr (s : ℝ) : Set (Fin k → Vector n) := {e | ∀ r, B.mulVec (e r) ∈ (A.shiftedRect s).carrier}
  let bad : Set (Fin k → Vector n) := {e | ∃ r, t < ‖F.mulVec (e r) - B.mulVec (e r)‖}
  have hBad : ν.real bad ≤ 1 / (n : ℝ) ^ 2 := by
    have hAll := replicated_multiplier_corrected_coupling_nsq
      ((by decide : 1 ≤ 2).trans h.sampleSize) h.dimension hk sample corrected hτ hRows
    refine (measureReal_mono (μ := ν) ?_).trans hAll
    intro e he
    obtain ⟨r, hr⟩ := he
    exact ⟨centered, standardized, r, hr⟩
  have hMove (e : Fin k → Vector n) (he : e ∉ bad) (r : Fin k) (j : Fin d) :
      |F.mulVec (e r) j - B.mulVec (e r) j| ≤ t := by
    have hNorm : ‖F.mulVec (e r) - B.mulVec (e r)‖ ≤ t :=
      le_of_not_gt (fun hr => he ⟨r, hr⟩)
    exact (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      norm_le_pi_norm (F.mulVec (e r) - B.mulVec (e r)) j :
        |F.mulVec (e r) j - B.mulVec (e r) j| ≤ _).trans hNorm
  have hLower : corr (-t) \ bad ⊆ acc := fun e he r =>
    A.mem_of_mem_contracted (hMove e he.2 r) (he.1 r)
  have hUpper : acc ⊆ corr t ∪ bad := by
    intro e he
    by_cases hb : e ∈ bad
    · exact Or.inr hb
    · exact Or.inl (fun r => A.mem_expanded_of_mem (hMove e hb r) (he r))
  have hSandwich := same_sample_event_probability_bounds ν hLower hUpper
  have hShift (s : ℝ) : |ν.real (corr s) - hRep.gaussianTarget.real (Q.shiftedRect s).carrier| ≤ a := by
    have hAt := (rectangleError_le_rectangleDistance (gaussianLaw (gaussianBlockFactor k D)) id
      (gaussianBlockFactor k P) (Q.shiftedRect s)).trans (hAdd.trans hBoundAdd)
    change |(gaussianLaw (gaussianBlockFactor k D)).real (Q.shiftedRect s).carrier -
      (gaussianLaw (gaussianBlockFactor k P)).real (Q.shiftedRect s).carrier| ≤ a at hAt
    rw [← corrected_copy_shift_probability h.dimension B D A hLaw s, ← hRepTarget] at hAt
    exact hAt
  have hGLower : hRep.gaussianTarget.real (Q.shiftedRect (-t)).carrier ≤ hRep.gaussianTarget.real Q.carrier :=
    measureReal_mono (fun z hz => Q.mem_of_mem_contracted (fun j => by simpa using ht) hz)
  have hGUpper : hRep.gaussianTarget.real Q.carrier ≤ hRep.gaussianTarget.real (Q.shiftedRect t).carrier :=
    measureReal_mono (fun z hz => Q.mem_expanded_of_mem (fun j => by simpa using ht) hz)
  have hProduct : |ν.real acc - hRep.gaussianTarget.real Q.carrier| ≤ η := by
    unfold η
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hSandwich.1, (abs_le.mp (hShift (-t))).1, hGUpper, hShellG, hBad]
    · linarith only [hSandwich.2, (abs_le.mp (hShift t)).2, hGLower, hShellG, hBad]
  have hSurv : ν.real acc = (1 - gaussianExitProbability (multiplierLaw centered standardized sample) A) ^ k := by
    have hMeas : Measurable F.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
    change (copyMeasure k (standardGaussian n)).real {e | ∀ r, F.mulVec (e r) ∈ A.carrier} = _
    rw [copy_survival_probability k (standardGaussian n) hMeas A.measurableSet_carrier,
      ← rectangularGaussian_exit_eq F A]
    rfl
  rw [hSurv, gaussianTarget_copyArray_survival h hk A] at hProduct
  exact root hp hp₁ measureReal_nonneg measureReal_le_one hSmall hProduct

/-- The original corrected-factor transfer from an unrestricted signed
contrast comparison. -/
theorem Observations.multiplier_relative_of_corrected_factors
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {C : ℝ} (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C)
    (sample : Fin n → Vector d) (corrected : Bool → Matrix (Fin d) (Fin n) ℝ)
    {τ δ α : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hRows : ∀ (centered standardized : Bool) j,
      (∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2) ≤
        τ ^ 2)
    (hContrast : ∀ centered,
      SignedContrastError (corrected centered * (corrected centered).transpose) (correlation μ X) δ)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
      let g := tailAdjustedWidth h.gaussianWidth α
      C * g ^ 2 * δ + 2 * t * g + 1 / (n : ℝ) ^ 2 ≤ 1 / 8)
    (centered standardized : Bool) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
    let g := tailAdjustedWidth h.gaussianWidth α
    |gaussianExitProbability (multiplierLaw centered standardized sample) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * g ^ 2 * δ + 2 * t * g + 1 / (n : ℝ) ^ 2) := by
  refine h.multiplier_relative_of_corrected_factors_of_blockComparison hC sample corrected
    hτ hδ hα hRows hContrast ?_ A hEligible hSmall centered standardized
  intro k hk _ D _ hUnit hRel
  exact hInput (Nat.mul_pos hk h.dimension) (gaussianBlockFactor k h.gaussianFactor)
    (gaussianBlockFactor k D) δ hδ hUnit hRel

/-- The comparison sufficient for the corrected Gaussian law has unit
marginals at both endpoints and a one-sided gap for the population. -/
def FixedGapSignedContrastGaussianInput (c C : ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ j, (A * A.transpose) j j = 1) → (∀ j, (B * B.transpose) j j = 1) →
    (∀ j l, j ≠ l → (A * A.transpose) j l ≤ 1 - c) →
    SignedContrastError (B * B.transpose) (A * A.transpose) δ →
    rectangleDistance (gaussianLaw B) id A ≤ C * (gaussianMaximumMean A)^2 * δ

/-- An unrestricted comparison supplies the restricted one. -/
theorem SignedContrastGaussianInput.fixedGap {C : ℝ} (h : SignedContrastGaussianInput C) (c : ℝ) :
    FixedGapSignedContrastGaussianInput c C := by
  intro d hd A B δ hδ hA _ _ hRel
  exact h hd A B δ hδ hA hRel

private theorem gaussianBlockFactor_oneSidedGap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d k : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (hk : 0 < k) {c : ℝ} (hc : c ≤ oneSidedGap (correlation μ X)) :
    ∀ i j, i ≠ j →
      (gaussianBlockFactor k h.gaussianFactor * (gaussianBlockFactor k h.gaussianFactor).transpose) i j ≤ 1 - c := by
  let R := correlation (copyMeasure k μ) (copyArray (k := k) X)
  have hR : c ≤ oneSidedGap R := by rwa [show oneSidedGap R = _ from oneSidedGap_copyArray h hk]
  have hPair := ((le_oneSidedGap_iff R c).mp hR).2
  have hCov : gaussianBlockFactor k h.gaussianFactor * (gaussianBlockFactor k h.gaussianFactor).transpose = R := by
    ext i j
    obtain ⟨i, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    obtain ⟨j, rfl⟩ := (blockIndex (k := k) (d := d)).surjective j
    rw [gaussianBlockFactor_gram_apply, h.gaussianFactor_covariance]
    exact (correlation_copyArray h i j).symm
  rw [hCov]
  exact hPair

/-- Transfer for corrected factors with unit diagonals and a one-sided
population gap, using only the comparison on this restricted class. -/
theorem Observations.multiplier_relative_of_corrected_factors_fixedGap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {c C : ℝ} (hC : 0 ≤ C) (hInput : FixedGapSignedContrastGaussianInput c C)
    (hGap : c ≤ oneSidedGap (correlation μ X))
    (sample : Fin n → Vector d) (corrected : Bool → Matrix (Fin d) (Fin n) ℝ)
    {τ δ α : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hRows : ∀ (centered standardized : Bool) j,
      (∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2) ≤
        τ ^ 2)
    (hUnit : ∀ centered j, (corrected centered * (corrected centered).transpose) j j = 1)
    (hContrast : ∀ centered,
      SignedContrastError (corrected centered * (corrected centered).transpose) (correlation μ X) δ)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
      let g := tailAdjustedWidth h.gaussianWidth α
      C * g ^ 2 * δ + 2 * t * g + 1 / (n : ℝ) ^ 2 ≤ 1 / 8)
    (centered standardized : Bool) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let t := τ * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
    let g := tailAdjustedWidth h.gaussianWidth α
    |gaussianExitProbability (multiplierLaw centered standardized sample) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * g ^ 2 * δ + 2 * t * g + 1 / (n : ℝ) ^ 2) := by
  refine h.multiplier_relative_of_corrected_factors_of_blockComparison hC sample corrected
    hτ hδ hα hRows hContrast ?_ A hEligible hSmall centered standardized
  intro k hk b D hD hRefUnit hRel
  have hBlockUnit (i : Fin (k * d)) : (gaussianBlockFactor k D * (gaussianBlockFactor k D).transpose) i i = 1 := by
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    rw [gaussianBlockFactor_gram_apply, hD]
    simpa only [blockDiagonal, if_pos rfl] using hUnit b j
  exact hInput (Nat.mul_pos hk h.dimension) (gaussianBlockFactor k h.gaussianFactor)
    (gaussianBlockFactor k D) δ hδ hRefUnit hBlockUnit (gaussianBlockFactor_oneSidedGap h hk hGap) hRel

end

end ModerateDeviations
