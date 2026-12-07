import ModerateDeviations.OrliczSelfNormalized
import ModerateDeviations.UnboundedRangeRates

/-! The two marginal sub-Weibull rectangle ranges in Table 1A. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

universe u

noncomputable section

private theorem eventually_rectangleLogScale_ge_one {d : ℕ → ℕ} {α : ℕ → ℝ}
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1) :
    ∀ᶠ n in atTop, 1 ≤ rectangleLogScale n (d n) (α n) := by
  filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ)] with n h hn
  have hInv : (1 : ℝ) ≤ 1 / α n := (le_div_iff₀ h.2.1).mpr (by simpa using h.2.2)
  have hCopy := copied_sampleDimensionLog_le (k := 1) hn h.1 Nat.one_pos
    (by simpa only [Nat.cast_one] using hInv)
  exact (log_exp_mul_nat_ge_one (Nat.mul_pos hn h.1)).trans
    (by simpa only [Nat.one_mul] using hCopy)

private theorem orliczRectangleRates_tendsto_zero {H extra : ℕ → ℝ} {γ b : ℝ}
    (hγ : 1 ≤ γ) (hb : 0 ≤ b) (hH : ∀ᶠ n in atTop, 1 ≤ H n)
    (hRate : ∀ᶠ n in atTop, orliczOrdinaryRate n γ (H n) (extra n) =
      H n ^ (3 / 2 : ℝ) * (dimensionLog n) ^ b / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹)
    (hScale : H =o[atTop] fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ (2 * b / 3)) :
    Tendsto (fun n => orliczOrdinaryRate n γ (H n) (extra n)) atTop (𝓝 0) ∧
      Tendsto (fun n => orliczSelfNormalizedRate n γ (H n) (extra n)) atTop (𝓝 0) := by
  have hEll : ∀ᶠ n in atTop, 1 ≤ dimensionLog n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun _ hn => log_exp_mul_nat_ge_one hn
  have hSelf : Tendsto (fun n => orliczSelfNormalizedRate n γ (H n) (extra n)) atTop (𝓝 0) := by
    refine (weibullRectangleRates_tendsto_zero hγ hb hH hEll hScale).congr' ?_
    filter_upwards [hRate] with n hn
    rw [orliczSelfNormalizedRate, hn, one_div, add_right_comm]
  refine ⟨squeeze_zero' ?_ ?_ hSelf, hSelf⟩
  · filter_upwards [hH, hEll, hRate] with n hHn hElln hn
    rw [hn]
    have hH₀ : 0 ≤ H n := zero_le_one.trans hHn
    have hEll₀ : 0 ≤ dimensionLog n := zero_le_one.trans hElln
    positivity
  · filter_upwards [hH] with n hHn
    unfold orliczSelfNormalizedRate
    have hH₀ : 0 ≤ H n := zero_le_one.trans hHn
    exact le_add_of_nonneg_right (by positivity)

/-- Both relative sampling errors tend to zero uniformly over the laws and
eligible rectangles in the unrestricted marginal sub-Weibull row of Table 1A. -/
theorem eventually_orliczRectangle_relative {d : ℕ → ℕ} {α : ℕ → ℝ} {K γ ε : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hε : 0 < ε)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ ((2 + γ) / (3 * γ))) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K) →
        ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
          |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε ∧
          |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  let H n := rectangleLogScale n (d n) (α n)
  let b : ℝ := 1 / 2 + 1 / γ
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hb : 0 ≤ b := add_nonneg (by norm_num) (one_div_nonneg.mpr hγ₀.le)
  have hExp : (2 + γ) / (3 * γ) = 2 * b / 3 := by
    dsimp only [b]
    field_simp [hγ₀.ne']
    ring
  have hH := eventually_rectangleLogScale_ge_one hInputs
  have hEq : ∀ᶠ n in atTop, orliczOrdinaryRate n γ (H n) (Real.sqrt (dimensionLog n)) =
      H n ^ (3 / 2 : ℝ) * (dimensionLog n) ^ b / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hH, eventually_ge_atTop (1 : ℕ)] with n hHn hn
    exact orliczOrdinaryRate_eq_rpow hn (zero_lt_one.trans_le hHn)
  obtain ⟨hOrd, hSelf⟩ := orliczRectangleRates_tendsto_zero hγ hb hH hEq (hExp ▸ hScale)
  have hOrd := hOrd.const_mul (orliczComparisonConstant (K + 1) intrinsicUniversalConstant 1)
  have hSelf := hSelf.const_mul (orliczSelfNormalizedConstant (K + 1) intrinsicUniversalConstant 1)
  simp only [mul_zero] at hOrd hSelf
  have hOrdErr := hOrd.const_mul 16
  have hSelfErr := hSelf.const_mul 16
  simp only [mul_zero] at hOrdErr hSelfErr
  filter_upwards [hInputs, hOrd.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hSelf.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hOrdErr.eventually_le_const hε, hSelfErr.eventually_le_const hε]
    with n hn hOrdSmall hSelfSmall hOrdBound hSelfBound
  intro Ω _ μ _ X h hNorm A hTail
  exact ⟨(orliczOrdinary_relative h hK hγ hNorm A hn.2.1 hTail hOrdSmall).trans hOrdBound,
    (orliczSelfNormalized_relative h hK hγ hNorm A hn.2.1 hTail hSelfSmall).trans hSelfBound⟩

/-- Both relative sampling errors tend to zero uniformly over the laws and
eligible rectangles in the fixed one-sided gap row of Table 1A. -/
theorem eventually_orliczRectangle_relative_oneSidedGap {d : ℕ → ℕ} {α : ℕ → ℝ}
    {K γ c ε : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ (2 / (3 * γ))) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K) →
        (∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c) →
        ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
          |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε ∧
          |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  let H n := rectangleLogScale n (d n) (α n)
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hExp : 2 / (3 * γ) = 2 * (1 / γ) / 3 := by
    field_simp [hγ₀.ne']
    ring
  have hH := eventually_rectangleLogScale_ge_one hInputs
  have hEq : ∀ᶠ n in atTop, orliczOrdinaryRate n γ (H n) 1 =
      H n ^ (3 / 2 : ℝ) * (dimensionLog n) ^ (1 / γ) / Real.sqrt (n : ℝ) + ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hH] with n hHn
    exact orliczOrdinaryRate_one_eq_rpow n (zero_lt_one.trans_le hHn)
  obtain ⟨hOrd, hSelf⟩ := orliczRectangleRates_tendsto_zero hγ (one_div_nonneg.mpr hγ₀.le)
    hH hEq (hExp ▸ hScale)
  have hOrd := hOrd.const_mul (orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c)
  have hSelf := hSelf.const_mul (orliczSelfNormalizedConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c)
  simp only [mul_zero] at hOrd hSelf
  have hOrdErr := hOrd.const_mul 16
  have hSelfErr := hSelf.const_mul 16
  simp only [mul_zero] at hOrdErr hSelfErr
  filter_upwards [hInputs, hOrd.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hSelf.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8),
    hOrdErr.eventually_le_const hε, hSelfErr.eventually_le_const hε]
    with n hn hOrdSmall hSelfSmall hOrdBound hSelfBound
  intro Ω _ μ _ X h hNorm hGap A hTail
  exact ⟨(orliczOrdinary_relative_oneSidedGap h hK hγ hNorm hc hc₁ hGap A hn.2.1 hTail hOrdSmall).trans hOrdBound,
    (orliczSelfNormalized_relative_oneSidedGap h hK hγ hNorm hc hc₁ hGap A hn.2.1 hTail hSelfSmall).trans hSelfBound⟩

end

end ModerateDeviations
