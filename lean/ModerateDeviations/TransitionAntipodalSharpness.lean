import ModerateDeviations.TransitionAntipodalSampleExpansion
import ModerateDeviations.TransitionAntipodalGaussianExpansion

/-! The exact relative-error lower limit on the actual nearly opposite pairs,
at the vanishing and fixed printed calibrations. -/

namespace ModerateDeviations

open Asymptotics MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped Topology

noncomputable section

private theorem antipodalCalibration_scale_floor {q : ℝ} (hq : 0 < q) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (hRare : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) * normalSurvival (x n)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-2 : ℝ) ≤
      antipodalGaussianBaseTailFormula n (x n) * (antipodalShiftScale n q * x n) := by
  filter_upwards [hRare, hx.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hn hxₙ hn₁
  have hN : 0 < n := zero_lt_one.trans_le hn₁
  have hN₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hN
  have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hN₀
  have hx₀ : 0 ≤ x n := zero_le_one.trans hxₙ
  have hP₁ : 2 * normalSurvival (x n) ≤ 1 := by
    rw [show 2 * normalSurvival (x n) = (gaussianReal 0 1).real {z | x n < MaximumKind.absolute.scalarScore z} from
      (transitionScalarGaussianTail_eq .absolute hx₀).symm]
    exact measureReal_le_one
  have hP₀ : 0 ≤ 2 * normalSurvival (x n) := (mul_pos two_pos (normalSurvival_pos _)).le
  have hP : 2 * normalSurvival (x n) ≤ antipodalGaussianBaseTailFormula n (x n) := by
    have hh := pow_le_pow_of_le_one (sub_nonneg.mpr hP₁) (sub_le_self _ hP₀) hn₁
    rw [pow_one] at hh
    unfold antipodalGaussianBaseTailFormula
    linarith
  have hLower : (1 / Real.sqrt (n : ℝ)) / (n : ℝ) ≤ antipodalGaussianBaseTailFormula n (x n) := by
    apply le_trans _ hP
    apply (div_le_iff₀ hN₀).2
    linarith only [hn]
  have hShift : 1 / Real.sqrt (n : ℝ) ≤ antipodalShiftScale n q * x n := by
    rw [antipodalShiftScale_eq hN q]
    calc
      _ ≤ antipodalAmplitude n q / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (antipodalAmplitude_ge_one hN hq) hS.le
      _ ≤ _ := le_mul_of_one_le_right (div_nonneg (zero_le_one.trans (antipodalAmplitude_ge_one hN hq)) hS.le) hxₙ
  calc
    (n : ℝ) ^ (-2 : ℝ) = ((1 / Real.sqrt (n : ℝ)) / (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hN₀.le,
        show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by norm_cast]
      field_simp [hN₀.ne', hS.ne']
      nlinarith [Real.sq_sqrt hN₀.le]
    _ ≤ _ := mul_le_mul hLower hShift (one_div_nonneg.mpr hS.le) (hP₀.trans hP)

/-- The exact first-order discrepancy for any threshold with the two
printed scale properties and a polynomial floor on its scalar level. -/
theorem antipodalPrinted_relative_error_limit {q ν s : ℝ} (hq : 2 < q)
    (hν : 0 < ν) (hν₀ : ν < 1 / 16) (hs : 0 ≤ s) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hSq : Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1))
    (hRare : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) * normalSurvival (x n)) :
    Tendsto (fun n =>
      |antipodalPrintedSampleTail n q ν (by linarith) (x n) / antipodalPrintedGaussianTail n q ν (x n) - 1| /
        (antipodalShiftScale n q * x n)) atTop
      (𝓝 (antipodalDerivativeLimit s * (Real.sqrt (2 * ν / Real.pi) - 2 * ν * Real.exp (-ν)))) := by
  have hν₁ : ν ≤ 1 := by linarith
  have hFloor := antipodalCalibration_scale_floor (show 0 < q by linarith) hx hRare
  have hScale := (antipodalPrinted_sample_rate_limits hq hx hSq).1
  exact antipodalPrinted_relative_error_limit_of_sampling_expansion hν hν₀ hν₁ hs hx hLevel hScale
    (antipodalPrintedSample_expansion hq hν hν₁ hs hx hLevel hSq hFloor)

/-- At the exact vanishing calibration, the self-normalized relative error
has the positive coefficient stated for the one-sided-gap example. -/
theorem antipodalPrinted_vanishing_relative_error_limit {q ν : ℝ} (hq : 2 < q)
    (hν : 0 < ν) (hν₀ : ν < 1 / 16) :
    ∃ x : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * normalSurvival (x n) = 1 / Real.log (n : ℝ)) ∧
      Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n =>
        |antipodalPrintedSampleTail n q ν (by linarith) (x n) / antipodalPrintedGaussianTail n q ν (x n) - 1| /
          (antipodalShiftScale n q * x n)) atTop
        (𝓝 (Real.sqrt (2 * ν / Real.pi) - 2 * ν * Real.exp (-ν))) := by
  obtain ⟨x, hx, hEq, hSq⟩ := antipodalCalibration_vanishing
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hLogRatio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto hNat).tendsto_div_nhds_zero
  have hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 0) :=
    (hL.const_div_atTop (1 : ℝ)).congr' (hEq.mono fun _ hn => hn.symm)
  have hRare : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) * normalSurvival (x n) := by
    filter_upwards [hEq, hLogRatio.eventually_le_const zero_lt_one, hL.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℕ)] with n hn hR hLn hN
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
    rw [hn]
    exact one_div_le_one_div_of_le hLn ((div_le_one hs).1 hR)
  refine ⟨x, hEq, hSq, ?_⟩
  simpa [antipodalDerivativeLimit] using
    antipodalPrinted_relative_error_limit hq hν hν₀ (le_refl 0) hx hLevel hSq hRare

/-- The same exact coefficient, multiplied by `s / (exp s - 1)`, holds at
any fixed positive scalar calibration. -/
theorem antipodalPrinted_fixed_relative_error_limit {q ν s : ℝ} (hq : 2 < q)
    (hν : 0 < ν) (hν₀ : ν < 1 / 16) (hs : 0 < s) :
    ∃ x : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * normalSurvival (x n) = s) ∧
      Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n =>
        |antipodalPrintedSampleTail n q ν (by linarith) (x n) / antipodalPrintedGaussianTail n q ν (x n) - 1| /
          (antipodalShiftScale n q * x n)) atTop
        (𝓝 (s / (Real.exp s - 1) * (Real.sqrt (2 * ν / Real.pi) - 2 * ν * Real.exp (-ν)))) := by
  obtain ⟨x, hx, hEq, hSq⟩ := antipodalCalibration_fixed hs
  have hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s) :=
    tendsto_const_nhds.congr' (hEq.mono fun _ hn => hn.symm)
  have hInv : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    rw [show (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) = fun n : ℕ => 1 / (n : ℝ) ^ (1 / 2 : ℝ) from
      funext fun n => by rw [Real.sqrt_eq_rpow]]
    exact ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hNat).const_div_atTop 1
  have hRare : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) * normalSurvival (x n) := by
    filter_upwards [hEq, hInv.eventually_le_const hs] with n hn hBn
    simpa only [hn] using hBn
  refine ⟨x, hEq, hSq, ?_⟩
  simpa only [antipodalDerivativeLimit, if_neg hs.ne'] using
    antipodalPrinted_relative_error_limit hq hν hν₀ hs.le hx hLevel hSq hRare

end

end ModerateDeviations
