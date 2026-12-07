import ModerateDeviations.EnvelopeCentering
import ModerateDeviations.GaussianCopyLaw
import ModerateDeviations.RelativeExit
import RectangleCLTArxivV1.GaussianMaximumCap

/-! Replication of the conditional retained law in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

variable {n d k : ℕ}

private def collectCopies {Ω : Type*} (f : Ω → Vector d)
    (ω : Fin k → Ω) : Vector (k * d) :=
  fun a => f (ω (blockIndex.symm a).1) (blockIndex.symm a).2

private theorem collectCopies_apply {Ω : Type*} (f : Ω → Vector d) (ω : Fin k → Ω)
    (r : Fin k) (j : Fin d) : collectCopies f ω (blockIndex (r, j)) = f (ω r) j := by
  simp only [collectCopies, Equiv.symm_apply_apply]

private theorem measurable_collectCopies {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Vector d} (hf : Measurable f) : Measurable (@collectCopies d k Ω f) := by
  apply measurable_pi_lambda
  intro a
  exact (measurable_pi_apply (blockIndex.symm a).2).comp
    (hf.comp (measurable_pi_apply (blockIndex.symm a).1))

private theorem map_collectCopies_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → Vector d} (hf : Measurable f)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : μ.map f = gaussianLaw A) :
    (copyMeasure k μ).map (collectCopies f) = gaussianLaw (gaussianBlockFactor k A) := by
  have hRows : MeasurePreserving (fun ω : Fin k → Ω => fun r => f (ω r))
      (copyMeasure k μ) (copyMeasure k (gaussianLaw A)) :=
    measurePreserving_pi (fun _ : Fin k => μ) (fun _ => gaussianLaw A)
      (f := fun _ => f) (fun _ => ⟨hf, hA⟩)
  have hSplit : @splitGaussianSample k d ∘ collectCopies f = (fun ω r => f (ω r)) := by
    funext ω r j
    exact collectCopies_apply f ω r j
  have hPush :
      ((copyMeasure k μ).map (collectCopies f)).map (@splitGaussianSample k d) =
      (gaussianLaw (gaussianBlockFactor k A)).map (@splitGaussianSample k d) := by
    rw [Measure.map_map measurable_splitGaussianSample (measurable_collectCopies hf),
      hSplit, map_splitGaussianLaw_blockFactor]
    exact hRows.map_eq
  have hInverse : collectCopies id ∘ @splitGaussianSample k d = id := by
    funext z a
    change z (blockIndex (blockIndex.symm a)) = z a
    rw [Equiv.apply_symm_apply]
  have hBack := congrArg (fun ν : Measure (Fin k → Vector d) => ν.map (collectCopies id)) hPush
  simpa only [Measure.map_map (measurable_collectCopies measurable_id) measurable_splitGaussianSample,
    hInverse, Measure.map_id] using hBack

private theorem measureReal_collectCopies_sub_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → Vector d}
    (hf : Measurable f) (hg : Measurable g) {r ε : ℝ} (hr : 0 ≤ r)
    (hTail : μ.real {z | r < ‖f z - g z‖} ≤ ε) :
    (copyMeasure k μ).real {z | r < ‖collectCopies f z - collectCopies g z‖} ≤ (k : ℝ) * ε := by
  let S : Set Ω := {z | r < ‖f z - g z‖}
  let E (j : Fin k) := (fun z : Fin k → Ω => z j) ⁻¹' S
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hf.sub hg).norm
  have hSub : {z | r < ‖collectCopies f z - collectCopies g z‖} ⊆ ⋃ j, E j := by
    intro z hz
    by_contra hz'
    have hEach (j : Fin k) : ‖f (z j) - g (z j)‖ ≤ r := by
      apply le_of_not_gt
      intro h
      exact hz' (Set.mem_iUnion.mpr ⟨j, h⟩)
    have hNorm : ‖collectCopies f z - collectCopies g z‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg hr).2
      intro a
      obtain ⟨⟨j, l⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective a
      rw [Pi.sub_apply, collectCopies_apply, collectCopies_apply]
      exact (norm_le_pi_norm (f (z j) - g (z j)) l).trans (hEach j)
    exact (not_lt_of_ge hNorm) hz
  have hEach (j : Fin k) : (copyMeasure k μ).real (E j) ≤ ε := by
    have hMap : ((copyMeasure k μ).map (fun z : Fin k → Ω => z j)).real S = μ.real S :=
      congrArg (fun ν : Measure Ω => ν.real S) (map_copy_eval k μ j)
    rw [Measure.real, Measure.map_apply (measurable_pi_apply j) hS] at hMap
    exact hMap.trans_le hTail
  calc
    _ ≤ (copyMeasure k μ).real (⋃ j, E j) := measureReal_mono hSub
    _ ≤ ∑ j, (copyMeasure k μ).real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum (fun j _ => hEach j)
    _ = _ := by simp

private theorem empiricalSecondMoment_copyArray_apply {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin n → Ω → Vector d) (ω : Fin k → Ω) (r : Fin k) (j : Fin d) :
    empiricalSecondMoment (copyArray Y) ω (blockIndex (r, j)) =
      empiricalSecondMoment Y (ω r) j := by
  unfold empiricalSecondMoment blockIndex
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [copyArray_apply]

/-- Replication keeps a single retained mask and uses a simultaneous Bernstein
event over all its copied coordinates. The denominator exception stays (4/n^2). -/
theorem retainedEnvelope_replicated_displacement_tail
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)] {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (mask : Fin n → Bool) (hk : 0 < k)
    (R : Matrix (Fin d) (Fin d) ℝ) (hDiag : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2)
    (hRet : Observations (conditionalGoodProductLaw laws T) (standardizedRetainedEnvelope laws T mask))
    (hr : empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2) :
    let u := 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)
    let r₁ := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) +
      2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
    (copyMeasure k (conditionalGoodProductLaw laws T)).real {ω | r₁ <
      ‖selfNormalizedSum (copyArray (k := k) (rawRetainedEnvelope (d := d) mask)) ω -
        ordinarySum (copyArray (k := k) (standardizedRetainedEnvelope laws T mask)) ω‖} ≤ 4 / (n : ℝ) ^ 2 := by
  let ν := conditionalGoodProductLaw laws T
  let Y := standardizedRetainedEnvelope laws T mask
  let U := rawRetainedEnvelope (d := d) mask
  let X := copyArray (k := k) Y
  let W := selfNormalizedSum (copyArray (k := k) U)
  let u := 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)
  let a := ordinarySumRadius (4 * T) n u
  let b := empiricalSecondMomentRadius (4 * T) n u
  let c := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q)
  let E : Set (Fin k → Fin n → Vector d) := {ω | (∃ j, a < |ordinarySum X ω j|) ∨
    (∃ j, b < |empiricalSecondMoment X ω j - 1|)}
  have hX := observations_copyArray hRet hk
  have hBound := standardizedRetainedEnvelope_boundedIndependent laws mask hT R hDiag hGood
  have hBoundCopy := ae_norm_copyArray_le (k := k) hBound.delta_nonneg hBound.bounded
  have hTail : (copyMeasure k ν).real E ≤ 4 / (n : ℝ) ^ 2 :=
    hX.ordinarySum_empiricalSecondMoment_log_tail hBound.delta_nonneg hBoundCopy
  have hSub : {ω | c + 2 * a * b < ‖W ω - ordinarySum X ω‖} ⊆ E := by
    intro ω hω
    by_contra hNot
    have hOrd (j : Fin (k * d)) : |ordinarySum X ω j| ≤ a :=
      le_of_not_gt (fun hj => hNot (Or.inl ⟨j, hj⟩))
    have hVar (j : Fin (k * d)) : |empiricalSecondMoment X ω j - 1| ≤ b :=
      le_of_not_gt (fun hj => hNot (Or.inr ⟨j, hj⟩))
    have hDen (r : Fin k) (j : Fin d) : (1 / 2 : ℝ) ≤ empiricalSecondMoment Y (ω r) j := by
      have hj := hVar (blockIndex (r, j))
      change |empiricalSecondMoment (copyArray Y) ω (blockIndex (r, j)) - 1| ≤ b at hj
      rw [empiricalSecondMoment_copyArray_apply] at hj
      linarith only [(abs_le.mp hj).1, hr]
    let j₀ : Fin (k * d) := ⟨0, hX.dimension⟩
    have hNonneg : 0 ≤ c + 2 * a * b := by
      apply add_nonneg (by unfold c; positivity)
      exact mul_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hOrd j₀)))
        ((abs_nonneg _).trans (hVar j₀))
    have hDist : ‖W ω - ordinarySum X ω‖ ≤ c + 2 * a * b := by
      apply (pi_norm_le_iff_of_nonneg hNonneg).2
      intro i
      obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
      have hCenter := retainedEnvelope_centering_displacement laws hMom
        ((by decide : 0 < 2).trans_le hRet.sampleSize) hB hT mask R hDiag hGood (ω r) (hDen r)
      have hCenterJ : |selfNormalizedSum U (ω r) j - selfNormalizedSum Y (ω r) j| ≤ c := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (selfNormalizedSum U (ω r) - selfNormalizedSum Y (ω r)) j).trans hCenter
      have hDenShift := selfNormalizedSum_sub_le X ω (blockIndex (r, j))
        (hOrd _) (hVar _) hr
      change |selfNormalizedSum (copyArray Y) ω (blockIndex (r, j)) - ordinarySum X ω (blockIndex (r, j))| ≤ _ at hDenShift
      rw [blockIndex, selfNormalizedSum_copyArray_apply] at hDenShift
      simp only [Real.norm_eq_abs, Pi.sub_apply, W, blockIndex, selfNormalizedSum_copyArray_apply]
      calc
        _ = |(selfNormalizedSum U (ω r) j - selfNormalizedSum Y (ω r) j) +
            (selfNormalizedSum Y (ω r) j - ordinarySum X ω (finProdFinEquiv (r, j)))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hCenterJ hDenShift)
    exact (not_lt_of_ge hDist) hω
  exact (measureReal_mono hSub).trans hTail

/-- The transport error for a fixed mask after `k` independent retained-law copies,
added to a bound for the ordinary sum of the standardized retained observations. -/
def retainedEnvelopeReplicatedErrorWith (n d k : ℕ) (B T q L ordinaryError : ℝ) : ℝ :=
  let D := k * d
  let u := 2 * Real.log (n : ℝ) + Real.log (D : ℝ)
  let Λ := dimensionLog D
  let r₁ := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) +
    2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
  let r₂ := Real.sqrt (2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))) * Real.sqrt (2 * u)
  ordinaryError + 12 * Real.exp (3 / 2 : ℝ) * (r₁ + r₂) * Real.sqrt Λ + 6 / (n : ℝ) ^ 2

/-- The explicit unrestricted additive error after copying a fixed retained mask. -/
def retainedEnvelopeReplicatedError (n d k : ℕ) (B T q L : ℝ) : ℝ :=
  let Λ := dimensionLog (k * d)
  let E := intrinsicUniversalConstant * ((4 * T * (2 * Real.sqrt Λ) * Λ / Real.sqrt (n : ℝ)) *
    Real.sqrt (dimensionLog n))
  retainedEnvelopeReplicatedErrorWith n d k B T q L E

private theorem replicated_log_gaussian_exception {N D : ℝ} (hN : 0 < N) (hD : 0 < D) :
    2 * D * Real.exp (-(2 * Real.log N + Real.log D)) = 2 / N ^ 2 := by
  rw [show -(2 * Real.log N + Real.log D) = -((Real.log N + Real.log N) + Real.log D) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log hN, Real.exp_log hD]
  field_simp [hN.ne', hD.ne']
  ring

/-- Transfer any ordinary-sum additive bound on the copied retained array to
the uncentered self-normalized statistic and the original Gaussian covariance. -/
theorem retainedEnvelope_replicated_additive_of_ordinaryError
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L E : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2) (hk : 0 < k)
    (hRadius : empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2)
    (hOrdinary :
      let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
      let ν := conditionalGoodProductLaw laws T
      let Y := standardizedRetainedEnvelope laws T mask
      ∀ hRet : Observations ν Y,
        (∀ i, ∀ᵐ z ∂copyMeasure k ν, ‖copyArray (k := k) Y i z‖ ≤ 4 * T) →
          rectangleDistance (copyMeasure k ν) (ordinarySum (copyArray (k := k) Y))
            (observations_copyArray hRet hk).gaussianFactor ≤ E)
    (A : Rect (k * d)) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    rectangleError (copyMeasure k (conditionalGoodProductLaw laws T))
      (selfNormalizedSum (copyArray (k := k) (rawRetainedEnvelope mask)))
      (gaussianBlockFactor k h.gaussianFactor) A ≤ retainedEnvelopeReplicatedErrorWith n d k B T q L E := by
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let ν := conditionalGoodProductLaw laws T
  let Ξ := standardGaussian (d + d)
  let Y := standardizedRetainedEnvelope laws T mask
  let U := rawRetainedEnvelope (d := d) mask
  let W := selfNormalizedSum (copyArray (k := k) U)
  let D := k * d
  let u := 2 * Real.log (n : ℝ) + Real.log (D : ℝ)
  let r₁ := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) +
    2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
  let r₂ := Real.sqrt (2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))) * Real.sqrt (2 * u)
  let AO := gaussianBlockFactor k h.gaussianFactor
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hT₀ : 0 < T := by linarith
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD : 0 < D := Nat.mul_pos hk h.dimension
  have hu : 0 ≤ u := by
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ D from hD)))
  have hContract (i : Fin n) : ConditionalTruncationMomentHypotheses (laws i) B T q :=
    conditionalTruncationMomentHypotheses_marginal μ X h.measurable hB hT hq hMom hBudget h.centered i
  have hCov : originalAverageCovariance laws = correlation μ X := originalAverageCovariance_marginals h
  have hDiag (j : Fin d) : originalAverageCovariance laws j j = 1 := by
    rw [hCov, h.correlation_diagonal]
  have hGood := (conditionalEnvelope_covarianceBound laws mask hContract hn hT₀ hCount).trans hSmall
  obtain ⟨hRet, F, G, hF, hG, _, hTail⟩ := envelopeGaussian_coupling_actual h
    hB hT hq hL hMom hBudget mask hCount hSmall
  let F' := collectCopies (k := k) F.mulVec
  let G' := collectCopies (k := k) G.mulVec
  have hFMeas := measurable_rectangular_mulVec F
  have hGMeas := measurable_rectangular_mulVec G
  have hF' : (copyMeasure k Ξ).map F' = gaussianLaw AO :=
    map_collectCopies_gaussianLaw hFMeas h.gaussianFactor hF
  have hRep := observations_copyArray hRet hk
  have hG' : (copyMeasure k Ξ).map G' = hRep.gaussianTarget :=
    (map_collectCopies_gaussianLaw hGMeas hRet.gaussianFactor hG).trans (gaussianTarget_copyArray hRet hk).symm
  have hBadW : (copyMeasure k ν).real {ω | r₁ < ‖W ω - ordinarySum (copyArray Y) ω‖} ≤ 4 / (n : ℝ) ^ 2 :=
    retainedEnvelope_replicated_displacement_tail laws hContract hB₀.le hT₀.le mask hk
      (originalAverageCovariance laws) hDiag hGood hRet hRadius
  have hBadZ : (copyMeasure k Ξ).real {z | r₂ < ‖G' z - F' z‖} ≤ 2 / (n : ℝ) ^ 2 := by
    have h := measureReal_collectCopies_sub_tail (k := k) hFMeas hGMeas (by positivity) (hTail u hu)
    refine (by simpa only [norm_sub_rev] using h :
      (copyMeasure k Ξ).real {z | r₂ < ‖G' z - F' z‖} ≤ (k : ℝ) * (2 * (d : ℝ) * Real.exp (-u))).trans_eq ?_
    rw [show (k : ℝ) * (2 * (d : ℝ) * Real.exp (-u)) = 2 * (D : ℝ) * Real.exp (-u) by
      unfold D; push_cast; ring]
    exact replicated_log_gaussian_exception hN (Nat.cast_pos.mpr hD)
  have hWm : Measurable W := by
    have he : W = collectCopies (k := k) (selfNormalizedSum U) := by
      funext ω j
      obtain ⟨⟨r, l⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective j
      rw [collectCopies_apply]
      exact selfNormalizedSum_copyArray_apply U ω r l
    rw [he]
    exact measurable_collectCopies (measurable_selfNormalizedSum_rawRetainedEnvelope mask)
  have hOriginalDiag (j : Fin D) : (AO * AO.transpose) j j = 1 := by
    obtain ⟨a, rfl⟩ := (blockIndex (k := k) (d := d)).surjective j
    unfold AO
    rw [gaussianBlockFactor_gram_apply, h.gaussianFactor_covariance]
    simp [blockDiagonal, h.correlation_diagonal]
  have hr : 0 < r₁ + r₂ := by
    have hCenter : 0 < 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q) := by positivity
    have hDenShift : 0 ≤ 2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u := by
      unfold ordinarySumRadius empiricalSecondMomentRadius
      positivity
    unfold r₁ r₂
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hCenter hDenShift) (by positivity)
  have hBound := standardizedRetainedEnvelope_boundedIndependent laws mask hT₀.le
    (originalAverageCovariance laws) hDiag hGood
  have hEnv := ae_norm_copyArray_le (k := k) hBound.delta_nonneg hBound.bounded
  have hCompare (Q : Rect D) : |(copyMeasure k ν).real (ordinarySum (copyArray Y) ⁻¹' Q.carrier) -
      (copyMeasure k Ξ).real (G' ⁻¹' Q.carrier)| ≤ E := by
    rw [probability_eq_gaussian_of_map_eq (copyMeasure k Ξ) G' (measurable_collectCopies hGMeas)
      hRep.gaussianFactor hG' Q]
    exact (rectangleError_le_rectangleDistance (copyMeasure k ν) _ hRep.gaussianFactor Q).trans
      (hOrdinary hRet hEnv)
  have hOut := rectangleError_le_of_two_couplings hD (copyMeasure k ν) (copyMeasure k Ξ)
    W (ordinarySum (copyArray Y)) F' G' hWm (measurable_collectCopies hFMeas)
    AO hF' hOriginalDiag hr hCompare hBadW hBadZ A
  refine hOut.trans_eq ?_
  unfold retainedEnvelopeReplicatedErrorWith
  dsimp only [D, r₁, r₂, u]
  ring

/-- The bounded CLT is applied only after the retained law is copied. The
envelope moment budget is used on the original observations, for the single mask. -/
theorem retainedEnvelope_replicated_additive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2) (hk : 0 < k)
    (hRadius : empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2)
    (A : Rect (k * d)) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    rectangleError (copyMeasure k (conditionalGoodProductLaw laws T))
      (selfNormalizedSum (copyArray (k := k) (rawRetainedEnvelope mask)))
      (gaussianBlockFactor k h.gaussianFactor) A ≤ retainedEnvelopeReplicatedError n d k B T q L := by
  apply retainedEnvelope_replicated_additive_of_ordinaryError h hB hT hq hL hMom hBudget
    mask hCount hSmall hk hRadius ?_ A
  dsimp only
  intro hRet hEnv
  letI (i : Fin n) : IsProbabilityMeasure (μ.map (X i)) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let hRep := observations_copyArray hRet hk
  let Λ := dimensionLog (k * d)
  have hT₀ : 0 ≤ 4 * T := by linarith only [hB, hT]
  have hw : hRep.gaussianWidth ≤ 2 * Real.sqrt Λ := by
    simpa only [Observations.gaussianWidth, one_mul] using
      gaussianMaximumMean_le_of_diagonal_le hRep.dimension hRep.gaussianFactor zero_le_one
        (fun j => by rw [hRep.gaussianFactor_covariance, hRep.correlation_diagonal j])
  have hΛ : 0 ≤ Λ := zero_le_one.trans (log_exp_mul_nat_ge_one hRep.dimension)
  have hConstant : 0 ≤ intrinsicUniversalConstant := intrinsicUniversalConstant_pos.le
  exact (boundedOrdinary_rectangleDistance hRep hEnv).trans (by gcongr)

/-- Convert a copied conditional additive comparison for the fixed mask to
a relative comparison for the original retained statistic. -/
theorem retainedEnvelope_relative_from_copy_error
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {T α ε : ℝ}
    (mask : Fin n → Bool) (A : ClosedRectangle d) (hα : 0 < α)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) (hε : ε ≤ 1 / 8)
    (hAdditive :
      let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
      ∀ k : ℕ, 0 < k → (k : ℝ) ≤ 1 / α →
        rectangleError (copyMeasure k (conditionalGoodProductLaw laws T))
          (selfNormalizedSum (copyArray (k := k) (rawRetainedEnvelope mask)))
          (gaussianBlockFactor k h.gaussianFactor) (copyRectangle (k := k) A).toRect ≤ ε) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
  let ν := conditionalGoodProductLaw laws T
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let U := rawRetainedEnvelope (d := d) mask
  let W := selfNormalizedSum U
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hK : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hW : Measurable W := measurable_selfNormalizedSum_rawRetainedEnvelope mask
  change |exitProbability ν W A / p - 1| ≤ _
  apply relative_exit_of_copy_comparison ν h.gaussianTarget hW measurable_id A.measurableSet_carrier hp hε
  change |(copyMeasure k ν).real {ω | ∀ r, W (ω r) ∈ A.carrier} -
    (copyMeasure k h.gaussianTarget).real {z | ∀ r, id (z r) ∈ A.carrier}| ≤ ε
  have hSet : selfNormalizedSum (copyArray (k := k) U) ⁻¹' (copyRectangle (k := k) A).carrier =
      {ω : Fin k → Fin n → Vector d | ∀ r, W (ω r) ∈ A.carrier} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, mem_copyRectangle, selfNormalizedSum_copyArray_apply, W]
  rw [copy_survival_probability k h.gaussianTarget measurable_id A.measurableSet_carrier]
  change |(copyMeasure k ν).real {ω | ∀ r, W (ω r) ∈ A.carrier} -
    (1 - gaussianExitProbability (gaussianLaw h.gaussianFactor) A) ^ k| ≤ ε
  rw [← gaussianBlockFactor_survival (k := k) h.gaussianFactor A, ← hSet]
  exact hAdditive k hk hK

/-- The copy comparison for the actual uncentered retained statistic reduces
the relative error to a bound on the displayed rates. The mask stays fixed. -/
theorem retainedEnvelope_relative_from_replicatedError
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B T q L α ε : ℝ}
    (hB : 1 ≤ B) (hT : 2 * B ≤ T) (hq : 2 < q) (hL : 0 ≤ L)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hSmall : (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ 1 / 2)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hε : ε ≤ 1 / 8)
    (hRates : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ 1 / α →
      empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
        retainedEnvelopeReplicatedError n d k B T q L ≤ ε) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
  apply retainedEnvelope_relative_from_copy_error h mask A hα hTail hε
  dsimp only
  intro k hk hK
  have hR := hRates k hk hK
  exact (retainedEnvelope_replicated_additive h hB hT hq hL hMom hBudget mask hCount hSmall
    hk hR.1 (copyRectangle (k := k) A).toRect).trans hR.2

end

end ModerateDeviations
