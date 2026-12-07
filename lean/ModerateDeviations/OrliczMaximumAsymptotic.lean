import ModerateDeviations.OrliczMaximum
import ModerateDeviations.OrliczSelfNormalizedMaximum
import ModerateDeviations.UnboundedRangeRates

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT
open scoped Topology

noncomputable section

theorem orliczSelfNormalizedMaximumRate_tendsto_zero {b : ℕ → ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ) / dimensionLog n ^ (1 / (3 * γ))) :
    Tendsto (fun n => orliczSelfNormalizedRate n γ (maximaLogScale n (b n)) 1) atTop (𝓝 0) := by
  refine (weibullMaximumRates_tendsto_zero hγ hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hJ : 0 < maximaLogScale n (b n) :=
    zero_lt_one.trans_le ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg _)))
  dsimp only
  rw [orliczSelfNormalizedRate, orliczOrdinaryRate_one_eq_rpow n hJ, maximaLogScale, one_div]
  ring

def orliczMaximumUniformConstant (K c γ : ℝ) : ℝ :=
  max (2 * (1 + 16 * orliczMaximumComparisonConstant K c))
    (2 * (1 + 16 * orliczSelfNormalizedMaximumConstant K c γ))

/-- Corollary 2.6's sample-size threshold is uniform over the dimension,
both maxima and both statistics, throughout the printed cutoff range. -/
theorem eventually_orliczMaximum_relative {b : ℕ → ℝ} {K γ c : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hb₀ : ∀ n, 0 ≤ b n)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ) / dimensionLog n ^ (1 / (3 * γ))) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        (∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c) →
        (∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K) →
        ∀ (kind : MaximumKind) (statistic : MaximumStatistic) (x : ℝ),
          0 ≤ x → x ≤ b n →
          |maximumExit kind μ (statistic.vector X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
            orliczMaximumUniformConstant K c γ * orliczSelfNormalizedRate n γ (maximaLogScale n (b n)) 1 := by
  let CW := orliczMaximumComparisonConstant K c
  let CT := orliczSelfNormalizedMaximumConstant K c γ
  let rT := fun n => orliczSelfNormalizedRate n γ (maximaLogScale n (b n)) 1
  have hC : 0 ≤ CW := by
    unfold CW orliczMaximumComparisonConstant
    exact mul_nonneg ((orliczComparisonConstant_pos (by positivity : 0 ≤ K + 1)
      (oneSidedAdditiveConstant_pos (c / 2)).le hc).le) (zero_le_one.trans (le_max_left _ _))
  have hRate : Tendsto rT atTop (𝓝 0) := orliczSelfNormalizedMaximumRate_tendsto_zero hγ hb
  have hW : Tendsto (fun n => CW * rT n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul CW
  have hT : Tendsto (fun n => CT * rT n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul CT
  filter_upwards [hW.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hT.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8), eventually_gt_atTop (0 : ℕ)] with n hw ht hn
  intro d Ω _ μ _ X h hGap hNorm kind statistic x _ hxb
  let J := maximaLogScale n (b n)
  have hℓ : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
  have hJ : 0 ≤ J := add_nonneg hℓ (sq_nonneg _)
  have hOrd : orliczOrdinaryRate n γ J 1 ≤ rT n := le_add_of_nonneg_right (by positivity)
  have hRate₀ : 0 ≤ rT n := by dsimp [rT, orliczSelfNormalizedRate, orliczOrdinaryRate]; positivity
  cases statistic
  · have hSmall : CW * orliczOrdinaryRate n γ J 1 ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hOrd hC).trans hw
    have hBound := orliczOrdinaryMaximum_relative h kind hK hγ hNorm hc hc₁ hGap (hb₀ n) hxb hSmall
    exact hBound.trans ((mul_le_mul_of_nonneg_left hOrd (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hRate₀))
  · have hBound := orliczSelfNormalizedMaximum_relative h kind hK hγ hNorm hc hc₁ hGap (hb₀ n) hxb ht
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRate₀)

/-- The asymptotic maximum comparisons hold at every prescribed positive
accuracy, on a single sample-size range independent of dimension. -/
theorem eventually_orliczMaximum_relative_le {b : ℕ → ℝ} {K γ c ε : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hb₀ : ∀ n, 0 ≤ b n)
    (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ) / dimensionLog n ^ (1 / (3 * γ))) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        (∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c) →
        (∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K) →
        ∀ (kind : MaximumKind) (statistic : MaximumStatistic) (x : ℝ),
          0 ≤ x → x ≤ b n →
          |maximumExit kind μ (statistic.vector X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  have hRate := orliczSelfNormalizedMaximumRate_tendsto_zero hγ hb
  have hError : Tendsto (fun n => orliczMaximumUniformConstant K c γ *
      orliczSelfNormalizedRate n γ (maximaLogScale n (b n)) 1) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRate.const_mul (orliczMaximumUniformConstant K c γ)
  filter_upwards [eventually_orliczMaximum_relative hK hγ hc hc₁ hb₀ hb,
    hError.eventually_le_const hε] with n hMax hn
  intro d Ω _ μ _ X h hGap hNorm kind statistic x hx hxb
  exact (hMax d Ω μ X h hGap hNorm kind statistic x hx hxb).trans hn

end

end ModerateDeviations
