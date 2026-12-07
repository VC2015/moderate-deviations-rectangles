import ModerateDeviations.TransitionSharedAmplitudeGap
import ModerateDeviations.SharpnessGaussianTail
import Mathlib.MeasureTheory.Integral.Pi

/-! The Gaussian tail ratios conditional on each fixed number of marks. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology

noncomputable section

private theorem sharedAmplitude_nat_fraction_tendsto_one (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n - k : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hh := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).comp (tendsto_sub_atTop_nat k)
  have h := hh.const_add (1 : ℝ)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have hm : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  change 1 + (k : ℝ) / ((n - k : ℕ) : ℝ) = (n : ℝ) / ((n - k : ℕ) : ℝ)
  rw [Nat.cast_sub hn.le] at hm ⊢
  field_simp [hm.ne']

private theorem sharedAmplitude_retainedThreshold_eq_scaled {n k : ℕ} (hk : k < n)
    (x t L : ℝ) :
    sharedAmplitudeRetainedThreshold n k (t * Real.sqrt n / x) x L =
      x * Real.sqrt (1 + (k : ℝ) * t ^ 2 * ((n : ℝ) / ((n - k : ℕ) : ℝ)) / x ^ 2) -
      (t * L / x) * Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by
  let m : ℝ := ((n - k : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  rw [sharedAmplitudeRetainedThreshold, sub_div, mul_div_assoc, ← Nat.cast_sub hk.le]
  change x * (Real.sqrt (m + (k : ℝ) * (t * Real.sqrt n / x) ^ 2) / Real.sqrt m) -
      t * Real.sqrt n / x * L / Real.sqrt m = _
  rw [← Real.sqrt_div (by positivity), add_div, div_self hm.ne', div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_div (Nat.cast_nonneg n)]
  have hFirst : (k : ℝ) * (t ^ 2 * (n : ℝ) / x ^ 2) / m =
      (k : ℝ) * t ^ 2 * ((n : ℝ) / m) / x ^ 2 := by ring
  rw [hFirst]
  ring

/-- The exact scalar displacement is the printed quadratic amplitude cost
minus the marked sign advantage. -/
theorem sharedAmplitude_retainedThreshold_scaled_displacement {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) (k : ℕ) (t L : ℝ) :
    Tendsto (fun n => x n * (x n -
      sharedAmplitudeRetainedThreshold n k (t * Real.sqrt n / x n) (x n) L))
      atTop (𝓝 (t * L - (k : ℝ) * t ^ 2 / 2)) := by
  let r := fun n : ℕ => (n : ℝ) / ((n - k : ℕ) : ℝ)
  let u := fun n => (k : ℝ) * t ^ 2 * r n / (x n) ^ 2
  have hr := sharedAmplitude_nat_fraction_tendsto_one k
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u, r, Pi.inv_apply, div_eq_mul_inv, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      using ((hr.const_mul ((k : ℝ) * t ^ 2)).mul (hx.inv_tendsto_atTop.pow 2))
  have hRoot := ((hu.const_add 1).sqrt).add_const 1
  have hA := (hr.sqrt.const_mul (t * L)).sub
    ((hr.const_mul ((k : ℝ) * t ^ 2)).div hRoot (by norm_num))
  norm_num only [add_zero, Real.sqrt_one, mul_one, one_add_one_eq_two] at hA
  refine hA.congr' ?_
  filter_upwards [eventually_gt_atTop k, hx.eventually_gt_atTop 0] with n hn hxn
  rw [sharedAmplitude_retainedThreshold_eq_scaled hn (x n) t L]
  change t * L * Real.sqrt (r n) - (k : ℝ) * t ^ 2 * r n / (Real.sqrt (1 + u n) + 1) =
    x n * (x n - (x n * Real.sqrt (1 + u n) - t * L / x n * Real.sqrt (r n)))
  have hu₀ : 0 ≤ u n := by dsimp [u, r]; positivity
  have hp : 0 < Real.sqrt (1 + u n) + 1 := by positivity
  have hId : (Real.sqrt (1 + u n) - 1) * (Real.sqrt (1 + u n) + 1) = u n := by
    nlinarith only [Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1).trans (le_add_of_nonneg_right hu₀))]
  have hId' : ((k : ℝ) * t ^ 2 * r n) / (Real.sqrt (1 + u n) + 1) =
      (x n) ^ 2 * (Real.sqrt (1 + u n) - 1) := by
    apply (div_eq_iff hp.ne').2
    rw [mul_assoc ((x n) ^ 2), hId]
    dsimp only [u]
    field_simp [hxn.ne']
  rw [hId']
  field_simp [hxn.ne']
  ring

private theorem sharedAmplitude_threshold_ratio {x y : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop atTop) (hd : Tendsto (fun n => x n * (x n - y n)) atTop (𝓝 c)) :
    Tendsto (fun n => y n / x n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hd.mul (hx.inv_tendsto_atTop.pow 2))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with n hn
  change 1 - x n * (x n - y n) * ((x n)⁻¹) ^ 2 = y n / x n
  field_simp [hn.ne']
  ring

private theorem sharedAmplitude_familyTailRatio {x y : ℕ → ℝ} {C : ℝ}
    (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hShift : Tendsto (fun n => x n * (x n - y n)) atTop (𝓝 C)) (k : ℕ) :
    Tendsto (fun n => familyRademacherUpperTail (n - k) (y n) / normalSurvival (x n))
      atTop (𝓝 (Real.exp C)) := by
  have hRatio := sharedAmplitude_threshold_ratio hx hShift
  have hr := sharedAmplitude_nat_fraction_tendsto_one k
  let m := fun n : ℕ => (n - k : ℕ)
  have hm : Tendsto m atTop atTop := tendsto_sub_atTop_nat k
  have hm₁ := hm.eventually_ge_atTop 1
  have hy : Tendsto y atTop atTop := by
    refine (hx.atTop_mul_pos zero_lt_one hRatio).congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    rw [← mul_div_assoc, mul_div_cancel_left₀ (y n) hn.ne']
  have hY4 : Tendsto (fun n => y n ^ 4 / (m n : ℝ)) atTop (𝓝 0) := by
    have h := ((hRatio.pow 4).mul hQuartic).mul hr
    simp only [one_pow, mul_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0, eventually_gt_atTop k] with n hn hnk
    have hN : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hM : (0 : ℝ) < m n := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnk)
    change (y n / x n) ^ 4 * (x n ^ 4 / (n : ℝ)) * ((n : ℝ) / (m n : ℝ)) =
      y n ^ 4 / (m n : ℝ)
    field_simp [hn.ne', hN.ne', hM.ne']
  have hY2 : Tendsto (fun n => y n ^ 2 / (m n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hY4
    filter_upwards [hy.eventually_ge_atTop 1] with n h
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ = y n ^ 2 * 1 := (mul_one _).symm
      _ ≤ y n ^ 2 * y n ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h) (sq_nonneg _)
      _ = _ := by ring
  have hYSqrt : Tendsto (fun n => y n / Real.sqrt (m n : ℝ)) atTop (𝓝 0) := by
    have hS : Tendsto (fun n => Real.sqrt (y n ^ 2 / (m n : ℝ))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hY2.sqrt
    refine hS.congr' ?_
    filter_upwards [hy.eventually_ge_atTop 0] with n hy₀
    simp only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hy₀]
  have hSqrt : Tendsto (fun n => Real.sqrt (m n : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hm)
  have h1 : Tendsto (fun n => (Real.sqrt (m n : ℝ))⁻¹) atTop (𝓝 0) := hSqrt.inv_tendsto_atTop
  have hLin : Tendsto (fun n => (1 + y n) / Real.sqrt (m n : ℝ)) atTop (𝓝 0) := by
    simpa only [← one_div, ← add_div, zero_add] using h1.add hYSqrt
  have hRad := tendsto_familyRademacherUpperTail_ratio hm₁ (hy.eventually_ge_atTop 0) hLin hY4
  have hGauss := tendsto_normalSurvival_ratio_of_scaled_displacement hx hShift
  have hAll := hRad.mul hGauss
  rw [one_mul] at hAll
  apply hAll.congr
  intro n
  change (familyRademacherUpperTail (m n) (y n) / normalSurvival (y n)) *
    (normalSurvival (y n) / normalSurvival (x n)) = _
  field_simp [(normalSurvival_pos (y n)).ne', (normalSurvival_pos (x n)).ne']
  rfl

/-- The one-column tail on an arbitrary fixed marked sign pattern. -/
theorem sharedAmplitude_retainedTail_ratio {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (k : ℕ) (t L : ℝ) :
    Tendsto (fun n => familyRademacherUpperTail (n - k)
      (sharedAmplitudeRetainedThreshold n k (t * Real.sqrt n / x n) (x n) L) /
        normalSurvival (x n)) atTop (𝓝 (Real.exp (t * L - (k : ℝ) * t ^ 2 / 2))) :=
  sharedAmplitude_familyTailRatio hx hQuartic
    (sharedAmplitude_retainedThreshold_scaled_displacement hx k t L) k

private theorem sharedAmplitude_markedSign_exponential (k : ℕ) (t : ℝ) :
    (∫ z, Real.exp (t * (∑ i, activationSign (z i)) - (k : ℝ) * t ^ 2 / 2)
      ∂activationPatternLaw k) = sharedAmplitudeLimitingRatio t ^ k := by
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  letI : MeasureSpace Bool := {
    toMeasurableSpace := inferInstance
    volume := μ }
  letI : IsProbabilityMeasure (volume : Measure Bool) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hBit : (∫ z : Bool, Real.exp (t * activationSign z) ∂μ) = Real.cosh t := by
    unfold μ
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [activationSign, Bool.false_eq_true, if_false, if_true, mul_one, mul_neg,
      PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul, Real.cosh_eq]
    rw [ENNReal.toReal_natCast]
    ring
  have hExp (z : Fin k → Bool) :
      Real.exp (t * (∑ i, activationSign (z i)) - (k : ℝ) * t ^ 2 / 2) =
        Real.exp (-((k : ℝ) * (t ^ 2 / 2))) * ∏ i, Real.exp (t * activationSign (z i)) := by
    rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]
    congr 1
    ring
  simp_rw [hExp]
  rw [integral_const_mul]
  have hProd : (∫ z : Fin k → Bool, ∏ i, Real.exp (t * activationSign (z i))
      ∂activationPatternLaw k) = (Real.cosh t) ^ k := by
    change (∫ z : Fin k → Bool, ∏ i, Real.exp (t * activationSign (z i))) = _
    have h := integral_fintype_prod_eq_pow (Fin k) (fun z : Bool => Real.exp (t * activationSign z))
    rw [Fintype.card_fin] at h
    exact h.trans (congrArg (fun r : ℝ => r ^ k) hBit)
  rw [hProd, sharedAmplitudeLimitingRatio, mul_pow, ← Real.exp_nat_mul] <;> ring_nf

/-- The exact scalar conditional tail deficit tends to the k-th power of
the one-mark deficit. -/
theorem sharedAmplitudeCountExit_oneSided_ratio_tendsto {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0)) (k : ℕ) (t : ℝ) :
    Tendsto (fun n => sharedAmplitudeCountExit .oneSided n k (t * Real.sqrt n / x n) (x n) /
      normalSurvival (x n)) atTop (𝓝 (sharedAmplitudeLimitingRatio t ^ k)) := by
  let μ := activationPatternLaw k
  let R := fun (n : ℕ) (z : Fin k → Bool) =>
    familyRademacherUpperTail (n - k)
      (sharedAmplitudeRetainedThreshold n k (t * Real.sqrt n / x n) (x n)
        (∑ i, activationSign (z i))) / normalSurvival (x n)
  let g := fun z : Fin k → Bool =>
    Real.exp (t * (∑ i, activationSign (z i)) - (k : ℝ) * t ^ 2 / 2)
  have hTail (z : Fin k → Bool) : Tendsto (fun n => R n z) atTop (𝓝 (g z)) :=
    sharedAmplitude_retainedTail_ratio hx hQuartic k t _
  have hConv : Tendsto (fun n => ∫ z, R n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
    simpa only [integral_fintype _ Integrable.of_finite] using
      (tendsto_finset_sum Finset.univ fun z _ => (hTail z).const_smul (μ.real {z}))
  rw [show (∫ z, g z ∂μ) = sharedAmplitudeLimitingRatio t ^ k from
    sharedAmplitude_markedSign_exponential k t] at hConv
  refine hConv.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [sharedAmplitudeCountExit_oneSided_eq_tail_integral hn]
  exact integral_div _ _

/-- Symmetry gives the identical relative deficit for the absolute column tail. -/
theorem sharedAmplitudeCountExit_absolute_ratio_tendsto {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0)) (k : ℕ) (t : ℝ) :
    Tendsto (fun n => sharedAmplitudeCountExit .absolute n k (t * Real.sqrt n / x n) (x n) /
      (2 * normalSurvival (x n))) atTop (𝓝 (sharedAmplitudeLimitingRatio t ^ k)) := by
  refine (sharedAmplitudeCountExit_oneSided_ratio_tendsto hx hQuartic k t).congr' ?_
  filter_upwards [hx.eventually_ge_atTop 0] with n hn
  rw [sharedAmplitudeCountExit_absolute _ hn, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end

end ModerateDeviations
