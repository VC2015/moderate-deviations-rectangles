import ModerateDeviations.OrliczRelative
import ModerateDeviations.MaximumCorollary

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

noncomputable section

def orliczMaximumComparisonConstant (K c : ℝ) : ℝ :=
  orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
    max 1 (maximumLogConstant c * Real.sqrt (maximumLogConstant c))

private theorem orliczOrdinaryRate_le_at_maximumCutoff {n : ℕ} (hn : 1 ≤ n)
    {γ H J L : ℝ} (hJ0 : 0 ≤ J) (hL0 : 0 ≤ L) (hH : H ≤ L * J) :
    orliczOrdinaryRate n γ H 1 ≤ max 1 (L * Real.sqrt L) * orliczOrdinaryRate n γ J 1 := by
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hPower := Real.rpow_nonneg hℓ (1 / γ)
  have hSqrt := mul_le_mul hH (Real.sqrt_le_sqrt hH) (Real.sqrt_nonneg _) (mul_nonneg hL0 hJ0)
  have hLJ : (L * J) * Real.sqrt (L * J) = (L * Real.sqrt L) * (J * Real.sqrt J) := by
    rw [Real.sqrt_mul hL0]
    ring
  rw [hLJ] at hSqrt
  have hSqrt' := hSqrt.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (L * Real.sqrt L))
    (mul_nonneg hJ0 (Real.sqrt_nonneg _)))
  simp only [orliczOrdinaryRate, mul_one, mul_add]
  apply add_le_add
  · have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSqrt' hPower) (Real.sqrt_nonneg (n : ℝ))
    exact hb.trans_eq (by ring)
  · exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)

/-- Corollary 2.6 for both ordinary-sum maxima, uniformly in dimension. -/
theorem orliczOrdinaryMaximum_relative
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (kind : MaximumKind)
    {K γ c b x : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hNorm : ∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hGap : ∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c)
    (hb : 0 ≤ b) (hxb : x ≤ b)
    (hSmall : orliczMaximumComparisonConstant K c * orliczOrdinaryRate n γ (maximaLogScale n b) 1 ≤ 1 / 8) :
    |maximumExit kind μ (ordinarySum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      (2 * (1 + 16 * orliczMaximumComparisonConstant K c)) * orliczOrdinaryRate n γ (maximaLogScale n b) 1 := by
  let J := maximaLogScale n b
  let m := maximumDimensionCutoff n b c
  let α := if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2
  let r := orliczOrdinaryRate n γ J 1
  let C := orliczMaximumComparisonConstant K c
  let C₀ := orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c
  let L := maximumLogConstant c
  let ε := 16 * (C * r)
  let δ := ((n : ℝ) ^ 2)⁻¹
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hm : 0 < m := maximumDimensionCutoff_pos n b c
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hJ : 0 ≤ J := by dsimp [J, maximaLogScale]; positivity
  have hL : 0 ≤ L := by
    have hCap : 0 ≤ maximumCutoffConstant c :=
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hc.le).trans (le_max_left _ _)
    unfold L maximumLogConstant
    positivity
  have hC₀ : 0 ≤ C₀ := orliczComparisonConstant_pos (by positivity)
    (oneSidedAdditiveConstant_pos (c / 2)).le hc |>.le
  have hC : 0 ≤ C := by unfold C orliczMaximumComparisonConstant; exact mul_nonneg hC₀ (zero_le_one.trans (le_max_left _ _))
  have hr : 0 ≤ r := by dsimp [r, orliczOrdinaryRate]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [show δ = 1 / (n : ℝ) ^ 2 by simp only [δ, one_div]]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn₂ 2]
  have hδr : δ ≤ r := by
    dsimp [r, δ, orliczOrdinaryRate]
    exact le_add_of_nonneg_left (by positivity)
  have hα : 0 < α := by
    unfold α
    split_ifs
    · exact standardUpperTail_pos hb
    · norm_num
  have hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * J := by
    unfold α
    split_ifs
    · exact (maximaLogScale_tail_cost hn hb).1
    · exact (maximaLogScale_tail_cost hn hb).2
  have hClose : |maximumExit kind μ (ordinarySum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      2 * (δ + ε) := by
    apply maximumExit_dimension_reduction h hm kind .ordinary hxb hε hδ hδhalf
    · intro q hq hqd hqm
      let hqObs := h.firstObservations hq hqd
      change ∀ R : ClosedRectangle q, α ≤ gaussianExitProbability hqObs.gaussianTarget R →
        |exitProbability μ (ordinarySum (firstObservationArray hqd X)) R /
          gaussianExitProbability hqObs.gaussianTarget R - 1| ≤ ε
      intro R hTail
      have hqNorm (i : Fin n) (j : Fin q) :
          orliczNorm μ (fun ω => firstObservationArray hqd X i ω j) γ ≤ ENNReal.ofReal K :=
        hNorm i (Fin.castLE hqd j)
      have hqGap (j k : Fin q) (hjk : j ≠ k) :
          correlation μ (firstObservationArray hqd X) j k ≤ 1 - c := by
        rw [h.correlation_firstObservations hq hqd]
        exact hGap _ _ (fun he => hjk (Fin.castLE_injective hqd he))
      let H := rectangleLogScale n q α
      have hH : H ≤ L * J := rectangleLogScale_le_at_maximumCutoff hn hq hc hα hqm hTailCost
      have hR := orliczOrdinaryRate_le_at_maximumCutoff (γ := γ) hn hJ hL hH
      have hScaled : C₀ * orliczOrdinaryRate n γ H 1 ≤ C * r :=
        (mul_le_mul_of_nonneg_left hR hC₀).trans_eq (by dsimp only [C, orliczMaximumComparisonConstant, C₀, r, L]; ring)
      have hOrd := orliczOrdinary_relative_oneSidedGap hqObs hK hγ hqNorm hc hc₁ hqGap R hα hTail
        (hScaled.trans hSmall)
      exact hOrd.trans (mul_le_mul_of_nonneg_left hScaled (by norm_num))
    · intro hmd _
      simpa only [δ, one_div] using
        h.maximumExit_saturation_at_cutoff slepianEquicorrelatedInput_proved hb hc hc₁ hxb hGap hmd
  exact hClose.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hδr ε) (by norm_num)).trans_eq (by
    dsimp only [ε, C, r]
    ring))

end

end ModerateDeviations
