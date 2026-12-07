import ModerateDeviations.TransitionClippedModel
import ModerateDeviations.TransitionOuterClipping
import ModerateDeviations.TransitionRestorationScale

/-! Applying the clipped estimate to a fixed mask of the actual observations. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1

noncomputable section

theorem selfNormalizedSum_normalizedObservationArray {Ω : Type*} {n d : ℕ}
    (hn : 0 < n) (X : Fin n → Ω → Vector d) :
    selfNormalizedSum (normalizedObservationArray X) = selfNormalizedSum X := by
  funext ω j
  let v := (Real.sqrt (n : ℝ))⁻¹
  have hv : 0 < v := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment, normalizedObservationArray]
  change (v * ∑ i, v * X i ω j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, (v * X i ω j) ^ 2) = _
  simp only [← Finset.mul_sum, mul_pow]
  rw [mul_left_comm (1 / (n : ℝ)), Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le,
    mul_div_mul_left _ _ hv.ne']

theorem Observations.transitionNormalizedRow_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (i : Fin n) :
    Measurable (normalizedObservationArray X i) := measurable_const.smul (h.measurable i)

theorem Observations.transitionNormalizedRow_independent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) :
    iIndepFun (normalizedObservationArray X) μ :=
  h.independent.comp (fun _ (y : Vector d) => (Real.sqrt (n : ℝ))⁻¹ • y)
    (fun _ => measurable_const.smul measurable_id)

theorem Observations.transitionNormalizedRow_moment_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n d : ℕ} {X : Fin n → Ω → Vector d} (_h : Observations μ X)
    {q : ℝ} (hM : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) (i : Fin n) :
    Integrable (fun ω => ‖normalizedObservationArray X i ω‖ ^ q) μ := by
  let t := (Real.sqrt (n : ℝ))⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simpa only [normalizedObservationArray, t, norm_smul, Real.norm_of_nonneg ht,
    Real.mul_rpow ht (norm_nonneg _)] using (hM i).const_mul (t ^ q)

/-- Conditional on any mask of moderate size, the actual retained sample
admits the clipped comparison, with the standardized raw moment as reference. -/
theorem Observations.transitionRetained_relative_of_clippedInput
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {a c q κ m C θ₀ x : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hx : 1 ≤ x) (hDim : a * dimensionLog d ≤ x ^ 2)
    (hm : (9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|) + 1 ≤ m)
    (hGap : transitionTwoSidedGap (correlation μ X) c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hClipped : TransitionClippedComparisonInput.{0} a (c / 2) (2 * κ) m C θ₀)
    (mask : Fin n → Bool) (hCount : exceptionalCount mask ≤ (c / 2048) * x ^ 2)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hI : I.Nonempty)
    (hBand : ∀ f ∈ I, |b f - x| ≤ (c / 512) * x) :
    let H := transitionLogScale n d x
    let z := 1 + x
    let η := transitionRectangleRate n d q (transitionAverageEnvelopeMoment μ X q) x
    let v := κ * z / H
    let P := transitionNormalizedRowLaw μ X
    letI (i : Fin n) : IsProbabilityMeasure (P i) :=
      isProbabilityMeasure_map (h.transitionNormalizedRow_measurable i).aemeasurable
    let M := transitionConditionalRawSecondMoment P v mask
    κ ^ (-q) * η ≤ 1 / 2 →
    16 * (2 * κ ^ (2 - q) * η + η ^ (2 / q)) ≤ c / 8 →
    16 * κ ^ (3 - q) * η ≤ θ₀ →
    ∃ F : Matrix (Fin d) (Fin d) ℝ,
      F * F.transpose = transitionStandardizedRawSecondMoment M ∧
      (∀ j, (F * F.transpose) j j = 1) ∧ transitionTwoSidedGap (F * F.transpose) (c / 2) ∧
      z ^ 2 * matrixMaxEntryNorm (F * F.transpose - correlation μ X) ≤
        64 * (2 * κ ^ (2 - q) * η + exceptionalCount mask * η ^ (2 / q)) ∧
      let Q := transitionRectangle I b
      let p := gaussianExitProbability (gaussianLaw F) Q
      0 < p ∧
      |exitProbability (conditionalGoodProductLaw P v) (selfNormalizedSum (rawRetainedEnvelope mask)) Q / p - 1| ≤
        C * (16 * κ ^ (3 - q) + 1) * η := by
  intro H z η v P M hMeanSmall hCovSmall hCubeSmall
  letI (i : Fin n) : IsProbabilityMeasure (P i) :=
    isProbabilityMeasure_map (h.transitionNormalizedRow_measurable i).aemeasurable
  let Rq := transitionNormalizedMomentSum μ X q
  let r := exceptionalCount mask
  let β := 16 * Rq * v ^ (3 - q)
  let δ := 2 * Rq * v ^ (2 - q) + r * Rq ^ (2 / q)
  have hn : 0 < n := by have := h.sampleSize; omega
  have hq₀ : 0 < q := by linarith
  have hHlog := transitionLogScale_lower_bounds hn h.dimension hx
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hH₁ : 1 ≤ H := hz.trans hHlog.2.1
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hv : 0 < v := div_pos (mul_pos hκ hz₀) hH
  have hr : 0 ≤ r := by unfold r exceptionalCount; exact Finset.sum_nonneg fun i _ => by cases mask i <;> simp
  have hr₂ : r ≤ z ^ 2 := by
    have hStep := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg x)
    have hSq : x ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hx) (by dsimp [z]; linarith) 2
    nlinarith only [hCount, hStep, hSq, sq_nonneg x]
  have hRq : 0 ≤ Rq := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hη : η = Rq * (H / z) ^ q := transitionRectangleRate_eq_normalizedMomentSum μ X hn h.dimension hq₀ hx
  obtain ⟨hCountScale, _, _, hCubeScale⟩ := transitionRestoration_cutoff_scales hRq hH hz₀ hκ hq₀.ne'
  have hDiscard : Rq * v ^ (-q) ≤ 1 / 2 := by
    change Rq * v ^ (-q) = κ ^ (-q) * (Rq * (H / z) ^ q) at hCountScale
    rwa [hCountScale, ← hη]
  have hβ : β * (H / z) ^ 3 = 16 * κ ^ (3 - q) * η := by
    change Rq * v ^ (3 - q) * (H / z) ^ 3 = κ ^ (3 - q) * (Rq * (H / z) ^ q) at hCubeScale
    rw [← hη] at hCubeScale
    dsimp only [β]
    rw [mul_assoc (16 : ℝ), mul_assoc (16 : ℝ), hCubeScale, mul_assoc]
  obtain ⟨_, _, hCovZ, hCov⟩ := transitionRestoration_rawMoment_budget hRq hH hz hκ hq₀.ne'
    hHlog.2.2 hr hr₂
  change z ^ 2 * δ ≤ 16 * (2 * κ ^ (2 - q) * (Rq * (H / z) ^ q) + r * (Rq * (H / z) ^ q) ^ (2 / q)) at hCovZ
  change δ ≤ 16 * (2 * κ ^ (2 - q) * (Rq * (H / z) ^ q) + (Rq * (H / z) ^ q) ^ (2 / q)) at hCov
  rw [← hη] at hCovZ hCov
  have hδ : δ ≤ c / 8 := hCov.trans hCovSmall
  have hδ₁ : δ ≤ 1 / 2 := by linarith
  have hRdiag := h.correlation_diagonal
  have hRentry (j k : Fin d) : |correlation μ X j k| ≤ 1 := by
    by_cases e : j = k
    · subst k; rw [hRdiag]; norm_num
    · exact (hGap j k e).trans (by linarith)
  obtain ⟨hM, hMean, hCube⟩ := h.transitionOuterClipping_moment_bounds hv hq hq₃ hMom mask hDiscard
  obtain ⟨hStd, hUdiag, hUDiff⟩ := transitionStandardizedRawSecondMoment_bounds M (correlation μ X)
    hδ₁ hRdiag hRentry hM
  have hUGap := transitionStandardizedRawSecondMoment_twoSidedGap M (correlation μ X)
    hc hδ₁ hδ hRdiag hGap hM
  let ν := conditionalGoodProductLaw P v
  let Y := transitionStandardizedRetained P v mask
  obtain ⟨hY, hInd, hBound, hRaw, hYMean, hYCube⟩ := transitionStandardizedRetained_properties P hv.le mask hStd
  have hRawEq : transitionRawSecondMoment ν Y = transitionStandardizedRawSecondMoment M := by
    ext j k
    exact hRaw j k
  have hIntegrable (i : Fin n) (j k : Fin d) : Integrable (fun ω => Y i ω j * Y i ω k) ν := by
    apply (integrable_const ((2 * v) ^ 2)).mono'
      (((measurable_pi_apply j).comp (hY i)).mul ((measurable_pi_apply k).comp (hY i))).aestronglyMeasurable
    filter_upwards [hBound i] with ω hω
    rw [norm_mul, pow_two]
    exact mul_le_mul ((norm_le_pi_norm (Y i ω) j).trans hω) ((norm_le_pi_norm (Y i ω) k).trans hω)
      (norm_nonneg _) (by positivity)
  obtain ⟨F, hF⟩ := gaussianComparison_factor_exists (transitionRawSecondMoment_posSemidef ν Y hIntegrable)
  have hFU : F * F.transpose = transitionStandardizedRawSecondMoment M := hF.trans hRawEq
  have hDiag (j : Fin d) : (F * F.transpose) j j = 1 := by rw [hFU, hUdiag]
  have hFGap : transitionTwoSidedGap (F * F.transpose) (c / 2) := hFU ▸ hUGap
  have hBCube : (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂ν) ≤ β := by
    exact hYCube.trans ((mul_le_mul_of_nonneg_left hCube (by norm_num)).trans_eq (by dsimp only [β]; ring))
  have hBMean : (∑ i, ‖fun j => ∫ ω, Y i ω j ∂ν‖) ≤ β / (2 * v) ^ 2 := by
    refine hYMean.trans ((mul_le_mul_of_nonneg_left hMean (by norm_num)).trans_eq ?_)
    have hh : v ^ (3 - q) = v ^ 2 * v ^ (1 - q) := by
      rw [show 3 - q = 2 + (1 - q) by ring, Real.rpow_add hv, Real.rpow_two]
    change 2 * (2 * Rq * v ^ (1 - q)) = 16 * Rq * v ^ (3 - q) / (2 * v) ^ 2
    rw [hh]
    field_simp [hv.ne']
    ring
  have hBand' : ∀ f ∈ I, |b f - x| ≤ (c / 2 / 192) * x := by
    intro f hf
    have hcx := mul_nonneg hc.le (zero_le_one.trans hx)
    exact (hBand f hf).trans (by nlinarith only [hcx])
  have hCap : (2 * κ) * (1 + x) / H = 2 * v := by dsimp [z, v]; ring
  have hEstimate := hClipped hn h.dimension hY hInd hx hDim hH₁ (le_refl H)
    (fun i => by simpa only [hCap] using hBound i) hBCube
    (by simpa only [hCap] using hBMean) (hβ.trans_le hCubeSmall)
    F hF hDiag hFGap I b hI hBand'
  let Q := transitionRectangle I b
  let p := gaussianExitProbability (gaussianLaw F) Q
  let L := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
  have hB (f : TransitionFace d) (hf : f ∈ I) : b f ≤ 2 * x := by
    have hcx := mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx)
    nlinarith only [(abs_le.mp (hBand f hf)).2, hcx, hx]
  have hpFloor : Real.exp (-(L * x ^ 2)) ≤ p := transitionRectangle_gaussianExit_exp_floor F hDiag hI hx hB
  have hp : 0 < p := (Real.exp_pos _).trans_le hpFloor
  have hxH : x ^ 2 ≤ H := by
    change x ^ 2 ≤ transitionLogScale n d x
    rw [transitionLogScale_eq hn h.dimension]
    have hnL : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
    have hdL : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one h.dimension
    linarith only [hnL, hdL]
  have hLFloor : Real.exp (-(L * H)) ≤ p :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxH (by positivity : 0 ≤ L)))).trans hpFloor
  have hRemainder := transitionRestoration_exp_remainder_le hn hHlog.1 hLFloor hm
    (h.transitionRectangleRate_ge_inv_sample hq.le hq₃ hx hMom)
  have hSame : selfNormalizedSum Y = selfNormalizedSum (rawRetainedEnvelope mask) := by
    have hPositive (j : Fin d) : 0 < M j j :=
      Real.sqrt_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hStd j))
    exact funext (selfNormalizedSum_transitionStandardizedRetained P v mask hPositive)
  refine ⟨F, hFU, hDiag, hFGap, ?_, hp, ?_⟩
  · rw [hFU]
    calc
      _ ≤ z ^ 2 * (4 * δ) := mul_le_mul_of_nonneg_left hUDiff (sq_nonneg _)
      _ = 4 * (z ^ 2 * δ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hCovZ (by norm_num)).trans_eq (by ring)
  · change |exitProbability ν (selfNormalizedSum (rawRetainedEnvelope mask)) Q / p - 1| ≤ _
    change |exitProbability ν (selfNormalizedSum Y) Q / p - 1| ≤
      C * (β * (H / z) ^ 3 + Real.exp (-(m * H)) / p) at hEstimate
    rw [← hSame]
    exact hEstimate.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hβ) hRemainder) hC).trans_eq (by ring))

end

end ModerateDeviations
