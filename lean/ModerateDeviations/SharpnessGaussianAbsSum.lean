import ModerateDeviations.Multipliers
import ModerateDeviations.SharpnessGaussianTail
import RectangleCLTCompanion.NormalTailLog
import RectangleCLTArxivV1.GaussianCalibration
import RectangleCLTCompanion.SubexponentialGaussian
import Mathlib.Probability.Variance

/-! Concentration of the absolute Gaussian sum in the sharpness multiplier law. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion
open scoped BigOperators Topology

noncomputable section

def gaussianAbsSum {k : ℕ} (e : Vector k) : ℝ := ∑ i, |e i|

theorem measurable_gaussianAbsSum (k : ℕ) : Measurable (gaussianAbsSum (k := k)) :=
  Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).abs)

private theorem gaussianAbs_indep (k : ℕ) :
    iIndepFun (fun i (e : Vector k) => |e i|) (standardGaussian k) :=
  (GenericChaining.standardGaussian_coordinates_indep k).comp (fun _ x => |x|)
    (fun _ => measurable_abs)

private theorem gaussianAbs_memLp {k : ℕ} (i : Fin k) :
    MemLp (fun e : Vector k => |e i|) 2 (standardGaussian k) := by
  apply (memLp_two_iff_integrable_sq (measurable_pi_apply i).abs.aestronglyMeasurable).mpr
  simp_rw [sq_abs, pow_two]
  exact standardGaussian_integrable_coordinate_product k i i

private theorem gaussianAbs_coordinate_mean {k : ℕ} (i : Fin k) :
    (∫ e : Vector k, |e i| ∂standardGaussian k) = Real.sqrt (2 / Real.pi) := by
  rw [← standardNormal_integral_abs, ← GenericChaining.standardGaussian_coordinate_map i]
  exact (integral_map (φ := fun e : Vector k => e i) (f := fun x : ℝ => |x|)
    (measurable_pi_apply i).aemeasurable measurable_abs.aestronglyMeasurable).symm

theorem gaussianAbsSum_mean (k : ℕ) :
    (∫ e : Vector k, gaussianAbsSum e ∂standardGaussian k) =
      (k : ℝ) * Real.sqrt (2 / Real.pi) := by
  unfold gaussianAbsSum
  rw [integral_finset_sum _ (fun i _ => (standardGaussian_integrable_coordinate k i).abs)]
  simp [gaussianAbs_coordinate_mean, nsmul_eq_mul]

theorem gaussianAbsSum_variance (k : ℕ) :
    variance (gaussianAbsSum (k := k)) (standardGaussian k) =
      (k : ℝ) * (1 - (Real.sqrt (2 / Real.pi)) ^ 2) := by
  let X (i : Fin k) (e : Vector k) := |e i|
  change variance (fun e : Vector k => ∑ i, X i e) (standardGaussian k) = _
  have hVar (i : Fin k) :
      variance (X i) (standardGaussian k) = 1 - (Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [variance_def' (gaussianAbs_memLp i)]
    have hSq : (∫ e : Vector k, X i e ^ 2 ∂standardGaussian k) = 1 := by
      simp_rw [X, sq_abs, pow_two]
      simpa using standardGaussian_integral_coordinate_product k i i
    have hMean : (∫ e : Vector k, X i e ∂standardGaussian k) = Real.sqrt (2 / Real.pi) :=
      gaussianAbs_coordinate_mean i
    rw [show (X i) ^ 2 = (fun e => X i e ^ 2) from rfl, hSq, hMean]
  rw [show (fun e : Vector k => ∑ i, X i e) = ∑ i, X i from by
    funext e; exact (Finset.sum_apply e _ _).symm]
  rw [IndepFun.variance_sum (fun i _ => gaussianAbs_memLp i)
    (fun i _ j _ hij => (gaussianAbs_indep k).indepFun hij)]
  change (∑ i : Fin k, variance (X i) (standardGaussian k)) = _
  simp only [hVar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem gaussianAbsSum_relative_deviation_le {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (standardGaussian k).real
      {e | ε ≤ |gaussianAbsSum e / (k : ℝ) - Real.sqrt (2 / Real.pi)|} ≤
      1 / ((k : ℝ) * ε ^ 2) := by
  let ν := standardGaussian k
  let X := gaussianAbsSum (k := k)
  have hX : MemLp X 2 ν :=
    memLp_finset_sum Finset.univ (fun i _ => gaussianAbs_memLp (k := k) i)
  have hkℝ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := meas_ge_le_variance_div_sq hX (mul_pos hε hkℝ)
  change ν {e | ε * (k : ℝ) ≤ |X e - (∫ z, X z ∂ν)|} ≤
    ENNReal.ofReal (variance X ν / (ε * (k : ℝ)) ^ 2) at h
  rw [gaussianAbsSum_mean, gaussianAbsSum_variance] at h
  have heq : {e | ε ≤ |X e / (k : ℝ) - Real.sqrt (2 / Real.pi)|} =
      {e | ε * (k : ℝ) ≤ |X e - (k : ℝ) * Real.sqrt (2 / Real.pi)|} := by
    ext e
    simp only [Set.mem_setOf_eq, show X e / (k : ℝ) - Real.sqrt (2 / Real.pi) =
      (X e - (k : ℝ) * Real.sqrt (2 / Real.pi)) / (k : ℝ) by
        rw [sub_div, mul_div_cancel_left₀ _ hkℝ.ne'],
      abs_div, abs_of_pos hkℝ, le_div_iff₀ hkℝ]
  change ν.real {e | ε ≤ |X e / (k : ℝ) - Real.sqrt (2 / Real.pi)|} ≤ _
  rw [heq]
  have hb : (k : ℝ) * (1 - (Real.sqrt (2 / Real.pi)) ^ 2) / (ε * (k : ℝ)) ^ 2 ≤
      1 / ((k : ℝ) * ε ^ 2) := by
    calc
      _ ≤ (k : ℝ) / (ε * (k : ℝ)) ^ 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hkℝ.le (sub_le_self _ (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by
        field_simp [hkℝ.ne', hε.ne']
        ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (h.trans (ENNReal.ofReal_le_ofReal hb))

/-- Maximizing signed Gaussian sums represents the absolute sum. The union
bound over all sign vectors gives exponential decay at the fixed cutoff. -/
theorem gaussianAbsSum_tail_le (k : ℕ) :
    (standardGaussian k).real {e | 4 * (k : ℝ) < gaussianAbsSum e} ≤
      2 * (2 : ℝ) ^ k * Real.exp (-(8 * (k : ℝ))) := by
  classical
  let b : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])).symm
  let A : Matrix (Fin (2 ^ k)) (Fin k) ℝ := fun j i => if b j i then 1 else -1
  have hRow (j : Fin (2 ^ k)) : (∑ i, A j i ^ 2) ≤ (Real.sqrt (k : ℝ)) ^ 2 := by
    have h (i : Fin k) : A j i ^ 2 = 1 := by
      dsimp [A]
      split <;> norm_num
    simp [h, Real.sq_sqrt (Nat.cast_nonneg k), nsmul_eq_mul]
  have hThreshold : Real.sqrt (k : ℝ) * Real.sqrt (2 * (8 * (k : ℝ))) = 4 * (k : ℝ) := by
    rw [show 2 * (8 * (k : ℝ)) = 4 ^ 2 * (k : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg (4 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      _ = 4 * (Real.sqrt (k : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hTail := standardGaussian_rectangular_norm_tail A (Real.sqrt_nonneg _)
    (show (0 : ℝ) ≤ 8 * (k : ℝ) by positivity) hRow
  rw [hThreshold, Nat.cast_pow, Nat.cast_ofNat] at hTail
  refine (measureReal_mono ?_).trans hTail
  intro e he
  let j := b.symm (fun i => decide (0 ≤ e i))
  have hA : A.mulVec e j = gaussianAbsSum e := by
    change (∑ i, (if b j i then 1 else -1) * e i) = ∑ i, |e i|
    apply Finset.sum_congr rfl
    intro i _
    change (if b (b.symm _) i then 1 else -1) * e i = _
    rw [b.apply_symm_apply]
    by_cases hi : 0 ≤ e i
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  have h := norm_le_pi_norm (A.mulVec e) j
  rw [hA, Real.norm_eq_abs] at h
  exact (he.trans_le (le_abs_self _)).trans_le h

/-- The mean of the absolute Gaussian sample concentrates even when the
number of multipliers varies along an arbitrary divergent sequence. -/
theorem gaussianAbsSum_relative_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (standardGaussian (k n)).real
      {e | ε < |gaussianAbsSum e / ((k n : ℝ) * Real.sqrt (2 / Real.pi)) - 1|})
      atTop (𝓝 0) := by
  let m := Real.sqrt (2 / Real.pi)
  have hm : 0 < m := by dsimp [m]; positivity
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hB : Tendsto (fun n => 1 / ((k n : ℝ) * (ε * m) ^ 2)) atTop (𝓝 0) := by
    simpa only [one_div, mul_inv, zero_mul] using
      (hkR.inv_tendsto_atTop).mul_const (((ε * m) ^ 2)⁻¹)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) _ hB
  filter_upwards [hk.eventually_gt_atTop 0] with n hkn
  refine (measureReal_mono ?_).trans
    (gaussianAbsSum_relative_deviation_le hkn (mul_pos hε hm))
  intro e he
  have he' : ε < |gaussianAbsSum e / ((k n : ℝ) * m) - 1| := he
  have hEq : gaussianAbsSum e / ((k n : ℝ) * m) - 1 =
      (gaussianAbsSum e / (k n : ℝ) - m) / m := by
    rw [sub_div, div_self hm.ne', div_div]
  rw [hEq, abs_div, abs_of_pos hm, lt_div_iff₀ hm] at he'
  exact he'.le

/-- A cutoff at four times the number of active multipliers is negligible
relative to the scalar Gaussian survival when `x² ≤ 2k` eventually. -/
theorem gaussianAbsSum_extreme_relative_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (hxk : ∀ᶠ n in atTop, x n ^ 2 ≤ 2 * (k n : ℝ)) :
    Tendsto (fun n => (standardGaussian (k n)).real {e | 4 * (k n : ℝ) < gaussianAbsSum e} /
      normalSurvival (x n)) atTop (𝓝 0) := by
  have hLog := tendsto_log_standardNormalUpperTail_div_sq.comp hx
  have hLow : ∀ᶠ n in atTop, Real.exp (-(x n ^ 2)) ≤ normalSurvival (x n) := by
    filter_upwards [hLog.eventually (eventually_gt_nhds
      (show (-1 : ℝ) < -1 / 2 by norm_num)), hx.eventually_gt_atTop 0] with n hn hxn
    change -1 < Real.log (normalSurvival (x n)) / x n ^ 2 at hn
    apply (Real.le_log_iff_exp_le (normalSurvival_pos (x n))).mp
    have h := (lt_div_iff₀ (sq_pos_of_pos hxn)).mp hn
    linarith
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hB : Tendsto (fun n => Real.exp (-(k n : ℝ) / 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h := tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).2 hkR)
    exact h.congr (fun n => by change -(2⁻¹ * (k n : ℝ)) = -(k n : ℝ) / 2; ring)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ =>
    div_nonneg measureReal_nonneg (normalSurvival_pos _).le)) _ hB
  filter_upwards [hLow, hxk, hk.eventually_ge_atTop 1] with n hl hkx hkn
  have hTail := gaussianAbsSum_tail_le (k n)
  have hLog2 : Real.log 2 ≤ 1 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow : (2 : ℝ) ^ k n ≤ Real.exp (k n : ℝ) := by
    calc
      _ = Real.exp ((k n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hLog2)
  calc
    _ ≤ (2 * (2 : ℝ) ^ k n * Real.exp (-(8 * (k n : ℝ)))) /
          Real.exp (-(x n ^ 2)) :=
      div_le_div₀ (by positivity) hTail (Real.exp_pos _) hl
    _ ≤ (2 * Real.exp (k n : ℝ) * Real.exp (-(8 * (k n : ℝ)))) /
          Real.exp (-(x n ^ 2)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num))
          (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ ≤ _ := by
      have h₂ : (2 : ℝ) ≤ Real.exp ((k n : ℝ) + 1) :=
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (k n)]))
      have hknR : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hkn
      calc
        _ ≤ (Real.exp ((k n : ℝ) + 1) * Real.exp (k n : ℝ) *
            Real.exp (-(8 * (k n : ℝ)))) / Real.exp (-(x n ^ 2)) := by gcongr
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
          exact Real.exp_le_exp.mpr (by linarith)

/-- The scalar-tail averaging step for the multiplier maximum, with its exact
`√(2/π)` coefficient coming from the actual absolute Gaussian sum. -/
theorem tendsto_gaussianAbsSum_survival_ratio {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {x c b : ℕ → ℝ} {κ : ℝ}
    (hx : Tendsto x atTop atTop) (hxk : ∀ᶠ n in atTop, x n ^ 2 ≤ 2 * (k n : ℝ))
    (hc : ∀ n, 0 < c n) (hb : ∀ n, 0 ≤ b n)
    (hScale : Tendsto (fun n => x n ^ 2 * (1 - c n)) atTop (𝓝 0))
    (hShift : Tendsto (fun n => x n * b n * (k n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n => ∫ e : Vector (k n), normalSurvival ((x n - b n * gaussianAbsSum e) / c n) /
      normalSurvival (x n) ∂standardGaussian (k n)) atTop (𝓝 (Real.exp (κ * Real.sqrt (2 / Real.pi)))) := by
  let m := Real.sqrt (2 / Real.pi)
  have hm : 0 < m := by dsimp [m]; positivity
  refine tendsto_normalSurvival_integral_ratio (fun n => standardGaussian (k n))
    (fun _ => gaussianAbsSum) (fun n => measurable_gaussianAbsSum (k n))
    (v := fun n => (k n : ℝ) * m) (w := 4 / m) hx hc hb ?_ hScale ?_ ?_ ?_
  · filter_upwards [hk.eventually_gt_atTop 0] with n hn
    exact mul_pos (Nat.cast_pos.mpr hn) hm
  · simpa only [mul_assoc] using hShift.mul_const m
  · exact gaussianAbsSum_relative_tendsto hk
  · refine (gaussianAbsSum_extreme_relative_tendsto hk hx hxk).congr (fun n => ?_)
    have h : (4 / m) * ((k n : ℝ) * m) = 4 * (k n : ℝ) := by
      field_simp [hm.ne']
      ring
    rw [h]

end

end ModerateDeviations
