import ModerateDeviations.BoundedBridge
import ModerateDeviations.BoundedBridgeScaling
import ModerateDeviations.Denominator

/-! Averaging the bounded conditional sign comparison over the actual sample. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The comparison cost for the conditional signed draws on the variance event. -/
def boundedBridgeConditionalRate (n d m : ℕ) (B : ℝ) : ℝ :=
  intrinsicUniversalConstant *
    (((B / (1 / 2)) *
        (2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ))) *
        dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n))

/-- The actual averaged comparison of the conditional signed and raw
Gaussian draws pays only the probability of a small empirical variance. -/
theorem sharedSample_raw_signedPower_integral_le_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {n d m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hn : 2 ≤ n) (hd : 0 < d)
    (hX : ∀ i, Measurable (X i)) (hm : 0 < m) {B β : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hBad : μ.real {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2} ≤ β)
    (A : ClosedRectangle d) :
    (∫ ω, |(1 - multiplierConditionalExit false false X A.carrier ω) ^ m -
      ((copyMeasure n rademacherLaw).real
        (multiplierDraw false false (fun i => X i ω) ⁻¹' A.carrier)) ^ m| ∂μ) ≤
        boundedBridgeConditionalRate n d m B + β := by
  let bad : Set Ω := {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2}
  let rate := boundedBridgeConditionalRate n d m B
  let g : Ω → ℝ := fun ω => (1 - multiplierConditionalExit false false X A.carrier ω) ^ m
  let s : Ω → ℝ := fun ω => ((copyMeasure n rademacherLaw).real
    (multiplierDraw false false (fun i => X i ω) ⁻¹' A.carrier)) ^ m
  let f : Ω → ℝ := fun ω => |g ω - s ω|
  have hr : 0 ≤ rate := by
    have hD : 0 ≤ dimensionLog (m * d) :=
      zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm hd))
    unfold rate boundedBridgeConditionalRate
    exact mul_nonneg intrinsicUniversalConstant_pos.le (by positivity)
  have hMeasBad : MeasurableSet bad := by
    simp only [bad, Set.setOf_exists]
    refine MeasurableSet.iUnion fun j => measurableSet_lt ?_ measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply j).comp (hX i)).pow_const 2)
  have hG : Measurable g := (measurable_const.sub
    (measurable_multiplierConditionalExit false false X hX A.measurableSet_carrier)).pow_const _
  have hSign : Measurable s := by
    let E : Set (Ω × Vector n) := {z | multiplierDraw false false (fun i => X i z.1) z.2 ∈ A.carrier}
    have hE : MeasurableSet E :=
      measurable_multiplierDraw false false X hX A.measurableSet_carrier
    exact (measurable_measure_prodMk_left (ν := copyMeasure n rademacherLaw) hE).ennreal_toReal.pow_const _
  have hF : Measurable f := (hG.sub hSign).abs
  have hLessOne (ω) : f ω ≤ 1 := by
    have hg : 0 ≤ g ω ∧ g ω ≤ 1 := by
      have hP₀ : 0 ≤ multiplierConditionalExit false false X A.carrier ω := measureReal_nonneg
      have hP₁ : multiplierConditionalExit false false X A.carrier ω ≤ 1 := measureReal_le_one
      exact ⟨pow_nonneg (sub_nonneg.mpr hP₁) _,
        pow_le_one₀ (sub_nonneg.mpr hP₁) (sub_le_self _ hP₀)⟩
    have hs : 0 ≤ s ω ∧ s ω ≤ 1 :=
      ⟨pow_nonneg measureReal_nonneg _, pow_le_one₀ measureReal_nonneg measureReal_le_one⟩
    dsimp only [f]
    exact abs_le.mpr ⟨by linarith only [hg.1, hs.2], by linarith only [hg.2, hs.1]⟩
  have hFI : Integrable f μ := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hLessOne ω)
  have hUpper : ∀ᵐ ω ∂μ, f ω ≤ rate + bad.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [ae_all_iff.mpr hBound] with ω hBω
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      exact (hLessOne ω).trans (by linarith only [hr])
    · rw [Set.indicator_of_not_mem hω, add_zero]
      let σ : Vector d := fun j => Real.sqrt (empiricalSecondMoment X ω j)
      have hVar (j : Fin d) : (1 / 2 : ℝ) ≤ empiricalSecondMoment X ω j :=
        le_of_not_gt (fun hj => hω ⟨j, hj⟩)
      have hFloor (j : Fin d) : (1 / 2 : ℝ) ≤ σ j :=
        Real.le_sqrt_of_sq_le (by linarith only [hVar j])
      have hScale (j : Fin d) : σ j ^ 2 =
          (1 / (n : ℝ)) * (∑ i, X i ω j ^ 2) := Real.sq_sqrt (by linarith only [hVar j])
      have hComp := conditionalSignPower_additive_of_empirical_floor hn hd hm
        (fun i => X i ω) σ (by norm_num : (0 : ℝ) < 1 / 2) hFloor hScale hBω A
      simpa only [f, g, s, abs_sub_comm, multiplierConditionalExit, rate,
        boundedBridgeConditionalRate, gaussianExitProbability, exitProbability, Set.preimage_id] using hComp
  have hI := integral_mono_ae hFI ((integrable_const rate).add
    ((integrable_const (1 : ℝ)).indicator hMeasBad)) hUpper
  change (∫ ω, f ω ∂μ) ≤ ∫ ω, rate + bad.indicator (fun _ => (1 : ℝ)) ω ∂μ at hI
  rw [integral_add (integrable_const rate) ((integrable_const (1 : ℝ)).indicator hMeasBad),
    integral_const, measureReal_univ_eq_one, one_smul, integral_indicator hMeasBad,
    setIntegral_const, smul_eq_mul, mul_one] at hI
  exact hI.trans (add_le_add_left hBad _)

/-- The averaged sign comparison for centered, variance-normalized observations. -/
theorem sharedSample_raw_signedPower_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {n d m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hm : 0 < m) {B β : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hBad : μ.real {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2} ≤ β)
    (A : ClosedRectangle d) :
    (∫ ω, |(1 - multiplierConditionalExit false false X A.carrier ω) ^ m -
      ((copyMeasure n rademacherLaw).real
        (multiplierDraw false false (fun i => X i ω) ⁻¹' A.carrier)) ^ m| ∂μ) ≤
        boundedBridgeConditionalRate n d m B + β :=
  sharedSample_raw_signedPower_integral_le_of_measurable h.sampleSize h.dimension h.measurable hm
    (zero_le_one.trans (boundedEnvelope_one_le h hBound)) hBound hBad A

/-- A prescribed rectangle comparison for the raw Gaussian multiplier of
bounded observations. Both bridge moments now come from actual bounded
rectangle CLTs, with only the explicit denominator smallness condition. -/
theorem bounded_rawMultiplier_bridge
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B ε : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hRadius : empiricalSecondMomentRadius B n (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2)
    (A : ClosedRectangle d) (hp : 0 < gaussianExitProbability h.gaussianTarget A)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let δSwap := max (boundedBridgeConditionalRate n d k B)
      (boundedBridgeConditionalRate n d (2 * k) B) + 4 / (n : ℝ) ^ 2
    let δPop := max (boundedBridgePopulationRate n d k B h.gaussianWidth)
      (boundedBridgePopulationRate n d (2 * k) B h.gaussianWidth)
    μ.real {ω | ε < |multiplierConditionalExit false false X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      768 * (δSwap + δPop) / ε ^ 2 := by
  let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hBound)
  have hBad : μ.real {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2} ≤ 4 / (n : ℝ) ^ 2 := by
    have hSubset : {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2} ⊆
        {ω | (∃ j, ordinarySumRadius B n u < |ordinarySum X ω j|) ∨
          (∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|)} := by
      rintro ω ⟨j, hj⟩
      right
      refine ⟨j, hRadius.trans_lt ?_⟩
      rw [abs_of_neg (by linarith only [hj])]
      linarith only [hj]
    exact (measureReal_mono hSubset (measure_ne_top _ _)).trans
      (h.ordinarySum_empiricalSecondMoment_log_tail hB hBound)
  have hk : 0 < k := replicationCount_pos hp measureReal_le_one
  apply multiplierBridge_relative_of_bounded_signed_replacement h hBound false false A hε hε₁ hp
  intro m hm
  have hMeq : m = k ∨ m = 2 * k := hm
  have hmPos : 0 < m := by
    rcases hMeq with h1 | h2
    · rwa [h1]
    · rw [h2]
      exact Nat.mul_pos (by decide) hk
  refine (sharedSample_raw_signedPower_integral_le h hmPos hBound hBad A).trans ?_
  apply add_le_add_right
  rcases hMeq with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

end

end ModerateDeviations
