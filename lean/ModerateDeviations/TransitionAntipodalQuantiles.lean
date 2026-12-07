import ModerateDeviations.TransitionAntipodalAsymptotic
import RectangleCLTCompanion.NormalTailLog

/-! The exact two Gaussian calibrations in the nearly opposite pair example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter Set
open scoped Topology

noncomputable section

private theorem antipodal_normalSurvival_exists_eq {w : ℝ} (hw : 0 < w) (hw₁ : w < 1 / 2) :
    ∃ x : ℝ, 0 ≤ x ∧ normalSurvival x = w := by
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (normalUpperTail_tendsto_zero.eventually_lt_const hw)
  let b := max 0 b₀
  have hCont : Continuous normalSurvival := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_normalSurvival t).continuousAt
  have hBetween : w ∈ Icc (normalSurvival b) (normalSurvival 0) :=
    ⟨(hb₀ b (le_max_right ..)).le, normalSurvival_zero ▸ hw₁.le⟩
  obtain ⟨x, hx, hEq⟩ := intermediate_value_Icc' (le_max_left 0 b₀) hCont.continuousOn hBetween
  exact ⟨x, hx.1, hEq⟩

private theorem antipodal_normalSurvival_calibration {z : ℕ → ℝ}
    (hz₀ : ∀ᶠ n in atTop, 0 < z n) (hz : Tendsto z atTop (𝓝 0)) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧ ∀ᶠ n in atTop, normalSurvival (x n) = z n := by
  classical
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  let x (n : ℕ) := if hn : 0 < z n ∧ z n < 1 / 2 then (antipodal_normalSurvival_exists_eq hn.1 hn.2).choose else 0
  have hEq : ∀ᶠ n in atTop, normalSurvival (x n) = z n := by
    filter_upwards [hz₀, hz.eventually_lt_const hHalf] with n h₀ h₁
    have h : 0 < z n ∧ z n < 1 / 2 := ⟨h₀, h₁⟩
    simpa only [x, dif_pos h] using (antipodal_normalSurvival_exists_eq h₀ h₁).choose_spec.2
  have hAnti : StrictAnti normalSurvival := strictAnti_of_hasDerivAt_neg hasDerivAt_normalSurvival
    (fun x => neg_neg_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero))
  refine ⟨x, tendsto_atTop.2 fun b => ?_, hEq⟩
  filter_upwards [hEq, hz.eventually_lt_const (normalSurvival_pos b)] with n hn hB
  have hlt : normalSurvival (x n) < normalSurvival b := hn ▸ hB
  exact (hAnti.lt_iff_lt.mp hlt).le

/-- Calibrating the scalar Gaussian level at `rₙ/(2n)` yields the square-log
scale whenever `log rₙ = o(log n)`. -/
theorem antipodalCalibration_exists {r : ℕ → ℝ} {s : ℝ}
    (hr₀ : ∀ᶠ n in atTop, 0 < r n) (hr : Tendsto r atTop (𝓝 s))
    (hLog : Tendsto (fun n : ℕ => Real.log (r n) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * normalSurvival (x n) = r n) ∧
      Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1) := by
  let L (n : ℕ) := Real.log (n : ℝ)
  let z (n : ℕ) := r n / (2 * (n : ℝ))
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hz : Tendsto z atTop (𝓝 0) := hr.div_atTop (hNat.const_mul_atTop two_pos)
  have hz₀ : ∀ᶠ n in atTop, 0 < z n := by
    filter_upwards [hr₀, eventually_gt_atTop (0 : ℕ)] with n hhn hn
    exact div_pos hhn (mul_pos two_pos (Nat.cast_pos.mpr hn))
  obtain ⟨x, hx, hEq⟩ := antipodal_normalSurvival_calibration hz₀ hz
  refine ⟨x, hx, ?_, ?_⟩
  · filter_upwards [hEq, eventually_gt_atTop (0 : ℕ)] with n hn hp
    rw [hn]
    unfold z
    field_simp [Nat.cast_ne_zero.mpr hp.ne']
  · have hLogZ : Tendsto (fun n => Real.log (normalSurvival (x n)) / L n) atTop (𝓝 (-1)) := by
      have ht : Tendsto (fun n => Real.log 2 / L n) atTop (𝓝 0) := hL.const_div_atTop _
      have hh := (hLog.sub ht).sub_const 1
      simp only [sub_zero, zero_sub] at hh
      refine hh.congr' ?_
      filter_upwards [hEq, hr₀, eventually_gt_atTop (0 : ℕ), hL.eventually_gt_atTop 0] with n hEqn hrn hnn hLn
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hnn
      rw [hEqn]
      unfold z
      rw [Real.log_div hrn.ne' (mul_pos two_pos hn).ne', Real.log_mul two_ne_zero hn.ne']
      change Real.log (r n) / L n - Real.log 2 / L n - 1 = _
      field_simp [hLn.ne']
      unfold L
      ring
    have hMills : Tendsto (fun n => Real.log (normalSurvival (x n)) / x n ^ 2) atTop (𝓝 (-1 / 2)) :=
      tendsto_log_standardNormalUpperTail_div_sq.comp hx
    have hh := (hLogZ.div hMills (by norm_num : (-1 / 2 : ℝ) ≠ 0)).div_const 2
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
      hMills.eventually_lt_const (by norm_num : (-1 / 2 : ℝ) < 0)] with n hxn hLn hm
    have hlog : Real.log (normalSurvival (x n)) ≠ 0 := by
      intro h
      rw [h, zero_div] at hm
      exact lt_irrefl _ hm
    field_simp [hxn.ne', hLn.ne', hlog]
    ring

/-- The printed vanishing calibration is attainable with `xₙ² ∼ 2 log n`. -/
theorem antipodalCalibration_vanishing :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * normalSurvival (x n) = 1 / Real.log (n : ℝ)) ∧
      Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1) := by
  let L (n : ℕ) := Real.log (n : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply antipodalCalibration_exists (s := 0)
  · exact (hL.eventually_gt_atTop 0).mono fun _ hn => one_div_pos.mpr hn
  · exact hL.const_div_atTop 1
  · have ht := (Real.isLittleO_log_id_atTop.comp_tendsto hL).tendsto_div_nhds_zero.neg
    rw [neg_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, id_eq, L, one_div, Real.log_inv, neg_div]

/-- Any fixed positive scalar calibration is attainable at the same log scale. -/
theorem antipodalCalibration_fixed {s : ℝ} (hs : 0 < s) :
    ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) * normalSurvival (x n) = s) ∧
      Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1) := by
  exact antipodalCalibration_exists (Eventually.of_forall fun _ => hs) tendsto_const_nhds
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _)

end

end ModerateDeviations
