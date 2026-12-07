import ModerateDeviations.MaximumScales
import ModerateDeviations.MaximumSlepian
import ModerateDeviations.FixedGapRelative
import ModerateDeviations.RangeRates

/-! The bounded maximum rate at the actual dimension cutoff. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

noncomputable section

def maximumLogConstant (c : ℝ) : ℝ :=
  maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4

def maximaRate (n : ℕ) (b : ℝ) : ℝ :=
  maximaLogScale n b * Real.sqrt (maximaLogScale n b) / Real.sqrt (n : ℝ)

def maximumRateCoefficient (B c : ℝ) : ℝ :=
  4 * B * maximumLogConstant c * Real.sqrt (maximumLogConstant c)

private theorem maximumLogConstant_pos {c : ℝ} (hc : 0 < c) :
    0 < maximumLogConstant c := by
  have hC : 0 ≤ maximumCutoffConstant c :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hc.le).trans (le_max_left _ _)
  unfold maximumLogConstant
  positivity

private theorem exception_le_maximaRate {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    1 / (n : ℝ) ^ 2 ≤ maximaRate n b := by
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnReal
  have hnPow : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hn₀.le (sub_nonneg.mpr hnReal)]
  have hroot : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 :=
    ((Real.sqrt_le_left hn₀.le).mpr hnPow).trans hnPow
  have hJ : 1 ≤ maximaLogScale n b :=
    (log_exp_mul_nat_ge_one hn₁).trans (le_add_of_nonneg_right (sq_nonneg b))
  calc
    _ ≤ 1 / Real.sqrt (n : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn₀) hroot
    _ ≤ _ := div_le_div_of_nonneg_right
      (by simpa only [one_mul] using
        mul_le_mul hJ (Real.one_le_sqrt.mpr hJ) zero_le_one (zero_le_one.trans hJ))
      (Real.sqrt_nonneg _)

/-- The width cap is uniform over every projected dimension at most the
cutoff, and it uses the actual Gaussian width of that projection. -/
theorem boundedRelativeRate_le_at_maximumCutoff {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    {B g b c α : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hm : q ≤ maximumDimensionCutoff n b c)
    (hWidth : g ≤ 2 * Real.sqrt (dimensionLog q))
    (hTailCost : Real.log (1 / α) ≤
      (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b) :
    boundedRelativeRate n q B g α ≤ maximumRateCoefficient B c * maximaRate n b := by
  let J := maximaLogScale n b
  let L := maximumLogConstant c
  let H := rectangleLogScale n q α
  have hJ : 0 ≤ J := zero_le_one.trans
    ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b)))
  have hL : 0 ≤ L := (maximumLogConstant_pos hc).le
  have hH : H ≤ L * J := rectangleLogScale_le_at_maximumCutoff hn hq hc hα hm hTailCost
  calc
    _ ≤ 4 * B * H * Real.sqrt H / Real.sqrt (n : ℝ) :=
      boundedRelativeRate_le_width_cap hn hq hα hα₁ hB hWidth
    _ ≤ 4 * B * (L * J) * Real.sqrt (L * J) / Real.sqrt (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity))
        (Real.sqrt_le_sqrt hH) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      change _ = (4 * B * L * Real.sqrt L) * (J * Real.sqrt J / Real.sqrt (n : ℝ))
      rw [Real.sqrt_mul hL]
      ring

/-- The finite Corollary 2.4 comparison for both maxima and both statistics,
with an explicit universal smallness condition for each fixed B and c.
Its independent analytic premise is stochastic Slepian. -/
theorem boundedMaximum_relative_of_slepian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (kind : MaximumKind) (statistic : MaximumStatistic)
    (hSlepian : SlepianEquicorrelatedInput)
    {B b c x : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (hxb : x ≤ b)
    (hSmall :
      let ρ := maximumRateCoefficient B c * maximaRate n b
      ρ ≤ 1 / 32 ∧ (oneSidedAdditiveConstant c + 65) * ρ ≤ 1 / 8) :
    |maximumExit kind μ (statistic.vector X) x /
      maximumExit kind h.gaussianTarget id x - 1| ≤
      2 * (1 + 16 * (oneSidedAdditiveConstant c + 65) * (maximumRateCoefficient B c + 1)) *
        maximaRate n b := by
  let m := maximumDimensionCutoff n b c
  let δ := 1 / (n : ℝ) ^ 2
  let ρ := maximumRateCoefficient B c * maximaRate n b
  let C := oneSidedAdditiveConstant c + 65
  let ε := 16 * C * (ρ + δ)
  let α := if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hm : 0 < m := maximumDimensionCutoff_pos n b c
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  obtain ⟨hc₁, hPair⟩ := (le_oneSidedGap_iff (correlation μ X) c).mp hGap
  have hJ : 0 ≤ maximaLogScale n b := zero_le_one.trans
    ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b)))
  have hL : 0 ≤ maximumLogConstant c := (maximumLogConstant_pos hc).le
  have hR : 0 ≤ ρ := by unfold ρ maximumRateCoefficient maximaRate; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn₂ 2]
  have hC₀ : 0 ≤ C := add_nonneg (oneSidedAdditiveConstant_pos c).le (by norm_num)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hα : 0 < α := by
    unfold α
    split_ifs
    · exact standardUpperTail_pos hb
    · norm_num
  have hα₁ : α ≤ 1 := by
    unfold α
    split_ifs
    · exact measureReal_le_one
    · norm_num
  have hTailCost : Real.log (1 / α) ≤
      (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b := by
    unfold α
    split_ifs
    · exact (maximaLogScale_tail_cost hn hb).1
    · exact (maximaLogScale_tail_cost hn hb).2
  have hClose : |maximumExit kind μ (statistic.vector X) x /
      maximumExit kind h.gaussianTarget id x - 1| ≤ 2 * (δ + ε) := by
    apply maximumExit_dimension_reduction h hm kind statistic hxb hε hδ hδhalf
    · intro q hq hqd hqm
      let hqObs := h.firstObservations hq hqd
      change ∀ R : ClosedRectangle q, α ≤ gaussianExitProbability hqObs.gaussianTarget R →
        |exitProbability μ (statistic.vector (firstObservationArray hqd X)) R /
          gaussianExitProbability hqObs.gaussianTarget R - 1| ≤ ε
      intro R hTail
      let r := boundedRelativeRate n q B hqObs.gaussianWidth α
      have hr : r ≤ ρ := boundedRelativeRate_le_at_maximumCutoff hn hq hB hc hα hα₁ hqm
        hqObs.gaussianWidth_le_dimension_cap hTailCost
      have hqGap : c ≤ oneSidedGap (correlation μ (firstObservationArray hqd X)) := by
        apply (le_oneSidedGap_iff (correlation μ (firstObservationArray hqd X)) c).mpr
        refine ⟨hc₁, fun j l hjl => ?_⟩
        rw [h.correlation_firstObservations hq hqd]
        exact hPair _ _ (fun he => hjl (Fin.castLE_injective hqd he))
      have hqEnvelope := Observations.firstObservations_bounded hqd hEnvelope
      have hqSmall : C * r ≤ 1 / 8 :=
        (mul_le_mul_of_nonneg_left hr hC₀).trans hSmall.2
      cases statistic
      · have hqOrd : oneSidedAdditiveConstant c * r ≤ C * ρ := by
          have hOrdConstant : oneSidedAdditiveConstant c ≤ C :=
            le_add_of_nonneg_right (by norm_num)
          exact (mul_le_mul_of_nonneg_left hr (oneSidedAdditiveConstant_pos c).le).trans
            (mul_le_mul_of_nonneg_right hOrdConstant hR)
        have hOrd := boundedOrdinary_relative_of_oneSidedGap hqObs hc hqGap hqEnvelope hα
          (hqOrd.trans hSmall.2) R hTail
        refine hOrd.trans ?_
        unfold ε
        calc
          _ ≤ 16 * (C * ρ) := mul_le_mul_of_nonneg_left hqOrd (by norm_num)
          _ = (16 * C) * ρ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) (by positivity)
      · have hSelf := boundedSelfNormalized_relative_of_oneSidedGap hqObs hc hqGap hqEnvelope hα
          ⟨hr.trans hSmall.1, hqSmall⟩ R hTail
        refine hSelf.trans ?_
        have hδeq : ((n : ℝ) ^ 2)⁻¹ = δ := (one_div _).symm
        exact mul_le_mul_of_nonneg_left (add_le_add hr hδeq.le) (by positivity)
    · intro hmd _
      exact h.maximumExit_saturation_at_cutoff hSlepian hb hc hc₁ hxb hPair hmd
  have hδRate : δ ≤ maximaRate n b := exception_le_maximaRate h.sampleSize b
  calc
    _ ≤ 2 * (δ + ε) := hClose
    _ ≤ 2 * (maximaRate n b + 16 * C * (ρ + maximaRate n b)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hδRate (mul_le_mul_of_nonneg_left
          (add_le_add_left hδRate ρ) (by positivity))) (by norm_num)
    _ = _ := by dsimp [ρ, C]; ring

/-- Corollary 2.4 at its finite smallness threshold, uniformly over the
dimension, for either printed maximum of the ordinary or self-normalized sum. -/
theorem boundedMaximum_relative
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (kind : MaximumKind) (statistic : MaximumStatistic)
    {B b c x : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (hxb : x ≤ b)
    (hSmall :
      let ρ := maximumRateCoefficient B c * maximaRate n b
      ρ ≤ 1 / 32 ∧ (oneSidedAdditiveConstant c + 65) * ρ ≤ 1 / 8) :
    |maximumExit kind μ (statistic.vector X) x /
      maximumExit kind h.gaussianTarget id x - 1| ≤
      2 * (1 + 16 * (oneSidedAdditiveConstant c + 65) * (maximumRateCoefficient B c + 1)) *
        maximaRate n b :=
  boundedMaximum_relative_of_slepian h kind statistic slepianEquicorrelatedInput_proved
    hb hc hGap hEnvelope hxb hSmall

end

end ModerateDeviations
