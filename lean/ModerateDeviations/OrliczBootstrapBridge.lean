import ModerateDeviations.FiniteEnvelopeBridgeSign
import ModerateDeviations.OrliczBootstrapPopulation
import ModerateDeviations.Radius

/-! The sign bridge for the raw multiplier of the hard-truncated sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d m : ℕ} {Y : Fin n → Ω → Vector d}

/-- The power-moment bridge for measurable independent bounded rows with
positive population and empirical second moments. -/
theorem rawMultiplier_power_moment_of_moment_floor
    (hn : 2 ≤ n) (hd : 0 < d) (hm : 0 < m)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    {B β : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B)
    (hBad : μ.real {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ≤ β)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = bridgeSecondMoment μ Y)
    (hFloor : ∀ j, (1 / 2 : ℝ) ≤ (F * F.transpose) j j) (A : ClosedRectangle d) :
    |(∫ ω, (1 - multiplierConditionalExit false false Y A.carrier ω) ^ m ∂μ) -
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
      boundedBridgeConditionalRate n d m B + β + boundedBridgeConditionalRate n d m B := by
  have hAvg := sharedSampleNoExitProbability_sub_le_integral
    m μ (standardGaussian n) (copyMeasure n rademacherLaw) _ _
    (measurable_multiplierDraw false false Y hY)
    (measurable_multiplierDraw false false Y hY) A.measurableSet_carrier
  change |sharedMultiplierNoExitProbability m μ false false Y A.carrier -
      sharedRademacherNoExitProbability m μ Y A.carrier| ≤ _ at hAvg
  have hExit (ω : Ω) : (standardGaussian n).real
      (multiplierDraw false false (fun i => Y i ω) ⁻¹' A.carrier) =
      1 - multiplierConditionalExit false false Y A.carrier ω := by
    have hMeas := A.measurableSet_carrier.preimage (measurable_multiplierDraw_fixed false false
      (fun i => Y i ω))
    unfold multiplierConditionalExit multiplierLaw
    rw [map_measureReal_apply (measurable_multiplierDraw_fixed false false (fun i => Y i ω))
      A.measurableSet_carrier.compl, Set.preimage_compl, measureReal_compl hMeas,
      measureReal_univ_eq_one, sub_sub_cancel]
  simp_rw [hExit] at hAvg
  have hCond := hAvg.trans (sharedSample_raw_signedPower_integral_le_of_measurable hn hd hY hm hB hBound hBad A)
  rw [sharedMultiplierNoExitProbability_eq_power_moment _ μ false false Y hY A.measurableSet_carrier]
    at hCond
  let σ : Vector d := fun j => Real.sqrt ((F * F.transpose) j j)
  have hσ (j : Fin d) : (1 / 2 : ℝ) ≤ σ j :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans (hFloor j))
  have hσsq (j : Fin d) : σ j ^ 2 = bridgeSecondMoment μ Y j j := by
    change (Real.sqrt ((F * F.transpose) j j)) ^ 2 = _
    rw [Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hFloor j)), hF]
  have hPop := populationSignPower_additive_of_variance_floor hn hd hm hY hInd hB hBound σ hσ hσsq F hF A
  exact (abs_sub_le _ (sharedRademacherNoExitProbability m μ Y A.carrier) _).trans (add_le_add hCond hPop)

/-- The power-moment comparison for the actual hard-truncated sample. -/
theorem hardClipped_rawMultiplier_power_moment
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (hm : 0 < m)
    {τ β : ℝ} (hτ : 0 ≤ τ) (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F * F.transpose = hardMultiplierClippedMoment μ τ X)
    (hFloor : ∀ j, (1 / 2 : ℝ) ≤ hardMultiplierClippedMoment μ τ X j j)
    (A : ClosedRectangle d) :
    let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
    μ.real {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ≤ β →
    |(∫ ω, (1 - multiplierConditionalExit false false Y A.carrier ω) ^ m ∂μ) -
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
      boundedBridgeConditionalRate n d m τ + β + boundedBridgeConditionalRate n d m τ := by
  let f : Vector d → Vector d := fun x j => multiplierHardTruncate τ (x j)
  have hf : Measurable f := measurable_pi_iff.mpr (fun j =>
    (measurable_multiplierHardTruncate τ).comp (measurable_pi_apply j))
  let Y : Fin n → Ω → Vector d := fun i ω => f (X i ω)
  have hBound (i : Fin n) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ τ := ae_of_all μ (fun ω => by
    apply (pi_norm_le_iff_of_nonneg hτ).mpr
    intro j
    exact abs_multiplierHardTruncate_le hτ (X i ω j))
  have hMoment : bridgeSecondMoment μ Y = hardMultiplierClippedMoment μ τ X := by
    ext j k
    exact (hardMultiplierClippedMoment_apply τ X j k).symm
  dsimp only
  intro hBad
  exact rawMultiplier_power_moment_of_moment_floor h.sampleSize h.dimension hm
    (fun i => hf.comp (h.measurable i)) (h.independent.comp (fun _ => f) (fun _ => hf)) hτ
    hBound hBad F (hF.trans hMoment.symm) (fun j => by rw [hF]; exact hFloor j) A

private theorem truncatedConditionalRate_le {B α : ℝ}
    (hn : 2 ≤ n) (hd : 0 < d) (hm : 0 < m) (hB : 0 ≤ B) (hα : 0 < α)
    (hCopies : (m : ℝ) ≤ 2 / α) :
    let H := rectangleLogScale n d α
    boundedBridgeConditionalRate n d m B ≤
      8 * intrinsicUniversalConstant * B *
        (H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) := by
  let H := rectangleLogScale n d α
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hN₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hD₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLog : dimensionLog (m * d) ≤ H := by
    unfold dimensionLog H rectangleLogScale
    rw [Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ Real.exp 1 * (((n : ℝ) / α) * d) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hCopies.trans (div_le_div_of_nonneg_right hN₂ hα.le)) hD.le) (Real.exp_nonneg _)
      _ = _ := by ring
  have hMd : 0 ≤ dimensionLog (m * d) :=
    zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm hd))
  have hdH : dimensionLog d ≤ H := by
    apply le_trans _ hLog
    unfold dimensionLog
    rw [Nat.cast_mul]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m by exact_mod_cast hm) hD.le) (Real.exp_nonneg _))
  have hmH : Real.log (m : ℝ) ≤ H := by
    apply le_trans _ hLog
    unfold dimensionLog
    rw [Nat.cast_mul]
    apply Real.log_le_log hM
    have hmD : (m : ℝ) ≤ (m : ℝ) * d := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hD₁ hM.le
    have he : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
    exact hmD.trans (le_mul_of_one_le_left (by positivity) he)
  have hH : 0 ≤ H := hMd.trans hLog
  have hWidth : 2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ)) ≤
      4 * Real.sqrt H := by
    have hs : Real.sqrt (2 * Real.log (m : ℝ)) ≤ 2 * Real.sqrt H := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt hH]
      linarith only [hH, hmH]
    linarith only [hs, Real.sqrt_le_sqrt hdH]
  unfold boundedBridgeConditionalRate
  calc
    _ ≤ intrinsicUniversalConstant * (((B / (1 / 2)) *
        (4 * Real.sqrt H) * H / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hWidth (by positivity)) hLog hMd (by positivity))
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) intrinsicUniversalConstant_pos.le
    _ = _ := by ring

/-- Conditional relative accuracy against the actual clipped population
Gaussian. The empirical variance exception is paid once in each bridge moment. -/
theorem hardClipped_rawMultiplier_relative
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {τ β : ℝ} (hτ : 0 ≤ τ) (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F * F.transpose = hardMultiplierClippedMoment μ τ X)
    (hFloor : ∀ j, (1 / 2 : ℝ) ≤ hardMultiplierClippedMoment μ τ X j j)
    (A : ClosedRectangle d) {α ε : ℝ} (hα : 0 < α)
    (hTail : α ≤ gaussianExitProbability (gaussianLaw F) A) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
    let H := rectangleLogScale n d α
    μ.real {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ≤ β →
    μ.real {ω | ε < |multiplierConditionalExit false false Y A.carrier ω /
      gaussianExitProbability (gaussianLaw F) A - 1|} ≤
      768 * (16 * intrinsicUniversalConstant * τ *
        (H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) + β) / ε ^ 2 := by
  dsimp only
  intro hBad
  let p := gaussianExitProbability (gaussianLaw F) A
  let k := replicationCount p
  let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
  let H := rectangleLogScale n d α
  let L := H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hCopies : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hY (i : Fin n) : Measurable (Y i) := measurable_pi_iff.mpr (fun j =>
    (measurable_multiplierHardTruncate τ).comp ((measurable_pi_apply j).comp (h.measurable i)))
  have hErr (l : ℕ) (hl : 0 < l) (hL : (l : ℝ) ≤ 2 / α) :
      |(∫ ω, (1 - multiplierConditionalExit false false Y A.carrier ω) ^ l ∂μ) - (1 - p) ^ l| ≤
        16 * intrinsicUniversalConstant * τ * L + β := by
    have hComp := hardClipped_rawMultiplier_power_moment h hl hτ F hF hFloor A hBad
    have hRate := truncatedConditionalRate_le h.sampleSize h.dimension hl hτ hα hL
    exact hComp.trans (by dsimp only [L, H]; linarith only [hRate])
  have hCopies₁ : (k : ℝ) ≤ 2 / α :=
    hCopies.trans (div_le_div_of_nonneg_right (by norm_num) hα.le)
  have hCopies₂ : ((2 * k : ℕ) : ℝ) ≤ 2 / α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hCopies (by norm_num)
  exact bridge_relative_of_power_moments μ
    (measurable_multiplierConditionalExit false false Y hY A.measurableSet_carrier)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hp hp₁ hε hε₁
    (hErr k hk hCopies₁) (hErr (2 * k) (Nat.mul_pos (by decide) hk) hCopies₂)

end

end ModerateDeviations
