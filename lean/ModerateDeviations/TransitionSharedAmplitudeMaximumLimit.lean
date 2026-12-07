import ModerateDeviations.TransitionSharedAmplitudeScalarLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Passing fixed-count scalar ratios to independent-column maxima. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators NNReal Topology

noncomputable section

/-- Lift a scalar tail probability to the maximum of independent coordinates. -/
def transitionIndependentExit (d : ℕ) (p : ℝ) : ℝ := 1 - (1 - p) ^ d

/-- The Gaussian scalar tail for the selected maximum. -/
def transitionScalarGaussianTail (kind : MaximumKind) (x : ℝ) : ℝ :=
  match kind with
  | .oneSided => normalSurvival x
  | .absolute => 2 * normalSurvival x

theorem transitionScalarGaussianTail_eq (kind : MaximumKind) {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {u | x < kind.scalarScore u} = transitionScalarGaussianTail kind x := by
  cases kind with
  | oneSided => rfl
  | absolute =>
    let A := {u : ℝ | x < u}
    let B := {u : ℝ | u < -x}
    have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_id
    have hB : MeasurableSet B := measurableSet_lt measurable_id measurable_const
    have hSet : {u : ℝ | x < |u|} = A ∪ B := by
      ext u
      simp [A, B, lt_abs, lt_neg]
    have hDisj : Disjoint A B := Set.disjoint_left.mpr (fun u hu hv => by
      change x < u at hu
      change u < -x at hv
      linarith only [hx, hu, hv])
    have hNeg : (gaussianReal 0 1).map (fun u => -u) = gaussianReal 0 1 := by
      have hv : (⟨(-1 : ℝ)^2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 := by ext; norm_num
      simpa only [neg_one_mul, mul_zero, hv] using
        (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
    have hPre : (fun u : ℝ => -u) ⁻¹' A = B := by
      ext u
      simp [A, B, lt_neg]
    have hEqual : (gaussianReal 0 1).real B = (gaussianReal 0 1).real A := by
      rw [← hPre, ← map_measureReal_apply measurable_neg hA, hNeg]
    change (gaussianReal 0 1).real {u | x < |u|} = 2 * normalSurvival x
    rw [hSet, measureReal_union hDisj hB, hEqual, two_mul]
    rfl

/-- The denominator in the shared-amplitude maximum ratio is the exact
independent Gaussian maximum tail. -/
theorem transitionIndependentExit_gaussian (kind : MaximumKind) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    maximumExit kind (standardGaussian d) id x =
      transitionIndependentExit d (transitionScalarGaussianTail kind x) := by
  let Good := {y : ℝ | kind.scalarScore y ≤ x}
  have hY : Measurable (kind.scalarScore) := by
    cases kind
    · exact measurable_id
    · exact continuous_abs.measurable
  have hGood : MeasurableSet Good := measurableSet_le hY measurable_const
  have hA : (kind.rectangle d x).carrier = {z | ∀ j, z j ∈ Good} := by
    ext z
    exact kind.mem_rectangle_iff_scalarScore z x
  have hA' : (kind.rectangle d x).carrierᶜ = {z | ∀ j, z j ∈ Good}ᶜ :=
    congrArg Set.compl hA
  unfold maximumExit exitProbability transitionIndependentExit
  rw [Set.preimage_id, hA', measureReal_compl (hA ▸ (kind.rectangle d x).measurableSet_carrier),
    measureReal_univ_eq_one]
  change 1 - (copyMeasure d (gaussianReal 0 1)).real {z | ∀ j, z j ∈ Good} = _
  have hPower := copy_survival_probability d (gaussianReal 0 1) measurable_id hGood
  have hTail : (gaussianReal 0 1).real Goodᶜ = transitionScalarGaussianTail kind x := by
    have hG : Goodᶜ = {u | x < kind.scalarScore u} := by ext u; simp [Good, not_le]
    rw [hG, transitionScalarGaussianTail_eq kind hx]
  simpa only [id_eq, Set.preimage_id, hTail] using congrArg (fun q : ℝ => 1 - q) hPower

/-- The conditional limiting maximum ratio, including the rare-tail case. -/
def transitionIndependentExitLimit (lam r : ℝ) : ℝ :=
  if lam = 0 then r else (1 - Real.exp (-lam * r)) / (1 - Real.exp (-lam))

theorem transitionIndependentExitLimit_lt_one {lam r : ℝ} (hLam : 0 ≤ lam) (hr : r < 1) :
    transitionIndependentExitLimit lam r < 1 := by
  unfold transitionIndependentExitLimit
  split_ifs with h
  · exact hr
  · have hLam' : 0 < lam := lt_of_le_of_ne hLam (Ne.symm h)
    have hD : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hLam'))
    apply (div_lt_iff₀ hD).2
    rw [one_mul]
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by nlinarith only [mul_lt_mul_of_pos_left hr hLam'])) _

private theorem transition_negLog_composition_tendsto {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hpPos : ∀ᶠ n in atTop, 0 < p n) :
    Tendsto (fun n => -Real.log (1 - p n) / p n) atTop (𝓝 1) := by
  have hDeriv : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) 1 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).log
      (by simp : (1 : ℝ) - id 0 ≠ 0)
    simpa only [id_eq, sub_zero, zero_sub, div_one, neg_neg] using h.neg
  have hp' : Tendsto p atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp, hpPos.mono (fun n hn => hn.ne')⟩
  simpa only [zero_add, sub_zero, Real.log_one, neg_zero, smul_eq_mul, ← div_eq_inv_mul] using
    hDeriv.tendsto_slope_zero.comp hp'

private theorem transition_ExpSlope_zero {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (huPos : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n => (1 - Real.exp (-u n)) / u n) atTop (𝓝 1) := by
  have hDeriv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).neg.exp)
    simpa only [id_eq, neg_zero, Real.exp_zero, one_mul, zero_sub, neg_neg] using h
  have hu' : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, huPos.mono (fun n hn => hn.ne')⟩
  simpa only [zero_add, sub_zero, neg_zero, Real.exp_zero, sub_self, smul_eq_mul, ← div_eq_inv_mul] using
    hDeriv.tendsto_slope_zero.comp hu'

private theorem transitionIndependentExit_normalized_limit {d : ℕ → ℕ} {p : ℕ → ℝ} {lam : ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hpPos : ∀ᶠ n in atTop, 0 < p n)
    (hRare : Tendsto (fun n => (d n : ℝ) * p n) atTop (𝓝 lam)) :
    Tendsto (fun n => transitionIndependentExit (d n) (p n) / ((d n : ℝ) * p n))
      atTop (𝓝 (if lam = 0 then 1 else (1 - Real.exp (-lam)) / lam)) := by
  let u := fun n => -(d n : ℝ) * Real.log (1 - p n)
  have hLog := transition_negLog_composition_tendsto hp hpPos
  have hu : Tendsto u atTop (𝓝 lam) := by
    have h := hRare.mul hLog
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hpPos] with n hn
    dsimp only [u]
    field_simp [hn.ne']
    ring
  have hpLt : ∀ᶠ n in atTop, p n < 1 := hp.eventually_lt_const zero_lt_one
  have huPos : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [hpPos, hpLt, hD] with n hp₀ hp₁ hn
    change 0 < -(d n : ℝ) * Real.log (1 - p n)
    rw [neg_mul, ← mul_neg]
    exact mul_pos (Nat.cast_pos.mpr hn)
      (neg_pos.mpr (Real.log_neg (sub_pos.mpr hp₁) (sub_lt_self _ hp₀)))
  have hExp : Tendsto (fun n => (1 - Real.exp (-u n)) / u n) atTop
      (𝓝 (if lam = 0 then 1 else (1 - Real.exp (-lam)) / lam)) := by
    split_ifs with h
    · exact transition_ExpSlope_zero (h ▸ hu) huPos
    · have hExp' : Tendsto (fun n => Real.exp (-u n)) atTop (𝓝 (Real.exp (-lam))) :=
        Real.continuous_exp.continuousAt.tendsto.comp hu.neg
      exact (tendsto_const_nhds.sub hExp').div hu h
  have hProd := hExp.mul hLog
  rw [mul_one] at hProd
  refine hProd.congr' ?_
  filter_upwards [hpPos, hpLt, hD, huPos] with n hp₀ hp₁ hn hu₀
  have hw : Real.exp (-u n) = (1 - p n) ^ d n := by
    dsimp only [u]
    rw [neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hp₁)]
  rw [hw]
  change (1 - (1 - p n) ^ d n) / u n * (-Real.log (1 - p n) / p n) =
    (1 - (1 - p n) ^ d n) / ((d n : ℝ) * p n)
  have hLogNe : Real.log (1 - p n) ≠ 0 :=
    (Real.log_neg (sub_pos.mpr hp₁) (sub_lt_self 1 hp₀)).ne
  dsimp only [u]
  field_simp [hp₀.ne', hLogNe, (Nat.cast_pos.mpr hn : (0 : ℝ) < d n).ne']
  ring


/-- The independent maximum tail at a finite limiting expected count. -/
theorem transitionIndependentExit_tendsto {d : ℕ → ℕ} {p : ℕ → ℝ} {lam : ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hpPos : ∀ᶠ n in atTop, 0 < p n)
    (hRare : Tendsto (fun n => (d n : ℝ) * p n) atTop (𝓝 lam)) :
    Tendsto (fun n => transitionIndependentExit (d n) (p n)) atTop (𝓝 (1 - Real.exp (-lam))) := by
  have h := (transitionIndependentExit_normalized_limit hp hD hpPos hRare).mul hRare
  have hLim : (if lam = 0 then 1 else (1 - Real.exp (-lam)) / lam) * lam =
      1 - Real.exp (-lam) := by
    by_cases h : lam = 0
    · simp [h]
    · simp [h]
  rw [hLim] at h
  refine h.congr' ?_
  filter_upwards [hD, hpPos] with n hn hpn
  exact div_mul_cancel₀ _ (mul_pos (Nat.cast_pos.mpr hn) hpn).ne'

theorem transitionScalarGaussianTail_pos (kind : MaximumKind) (x : ℝ) :
    0 < transitionScalarGaussianTail kind x := by
  cases kind
  · exact normalSurvival_pos _
  · exact mul_pos (by norm_num) (normalSurvival_pos _)

theorem transitionScalarGaussianTail_tendsto_zero (kind : MaximumKind) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => transitionScalarGaussianTail kind (x n)) atTop (𝓝 0) := by
  have hNormal : Tendsto (fun n => normalSurvival (x n)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_standardNormalCDF_atTop.comp hx)
    simpa only [Function.comp_apply, ← standardNormalUpperTail_eq_one_sub, sub_self] using h
  cases kind
  · exact hNormal
  · simpa only [transitionScalarGaussianTail, mul_zero] using hNormal.const_mul 2

/-- The actual independent Gaussian maximum exits with the stated
limiting significance. -/
theorem transitionGaussianMaximumExit_tendsto (kind : MaximumKind) {x : ℕ → ℝ}
    {d : ℕ → ℕ} {lam : ℝ} (hx : Tendsto x atTop atTop) (hd : ∀ᶠ n in atTop, 0 < d n)
    (hCount : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam)) :
    Tendsto (fun n => maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 (1 - Real.exp (-lam))) := by
  refine (transitionIndependentExit_tendsto (transitionScalarGaussianTail_tendsto_zero kind hx)
    hd (Eventually.of_forall (fun n => transitionScalarGaussianTail_pos kind (x n))) hCount).congr' ?_
  filter_upwards [hx.eventually_ge_atTop 0] with n hn
  exact (transitionIndependentExit_gaussian kind (d n) hn).symm

/-- At a positive or vanishing Gaussian exit level, the maximum lift
transfers a fixed conditional column ratio to the printed limiting ratio. -/
theorem transitionIndependentExit_ratio_tendsto {d : ℕ → ℕ} {p z : ℕ → ℝ} {lam r : ℝ}
    (hLam : 0 ≤ lam) (hr : 0 < r)
    (hD : ∀ᶠ n in atTop, 0 < d n) (hz : Tendsto z atTop (𝓝 0))
    (hzPos : ∀ᶠ n in atTop, 0 < z n)
    (hRare : Tendsto (fun n => (d n : ℝ) * z n) atTop (𝓝 lam))
    (hRatio : Tendsto (fun n => p n / z n) atTop (𝓝 r)) :
    Tendsto (fun n => transitionIndependentExit (d n) (p n) /
      transitionIndependentExit (d n) (z n)) atTop (𝓝 (transitionIndependentExitLimit lam r)) := by
  have hpPos : ∀ᶠ n in atTop, 0 < p n := by
    filter_upwards [hzPos, hRatio.eventually (eventually_gt_nhds hr)] with n hn hq
    exact (div_pos_iff_of_pos_right hn).mp hq
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := hRatio.mul hz
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hzPos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hPRare : Tendsto (fun n => (d n : ℝ) * p n) atTop (𝓝 (lam * r)) := by
    refine (hRare.mul hRatio).congr' ?_
    filter_upwards [hzPos] with n hz'
    field_simp [hz'.ne']
    ring
  let A := if lam * r = 0 then 1 else (1 - Real.exp (-(lam * r))) / (lam * r)
  let B := if lam = 0 then 1 else (1 - Real.exp (-lam)) / lam
  have hA := transitionIndependentExit_normalized_limit hp hD hpPos hPRare
  have hB := transitionIndependentExit_normalized_limit hz hD hzPos hRare
  have hBPos : 0 < B := by
    dsimp only [B]
    split_ifs with h
    · norm_num
    · have hLam' : 0 < lam := lt_of_le_of_ne hLam (Ne.symm h)
      exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hLam'))) hLam'
  have hProduct := ((hA.div hB hBPos.ne').mul hRatio)
  have hId : A / B * r = transitionIndependentExitLimit lam r := by
    by_cases h : lam = 0
    · simp [A, B, h, transitionIndependentExitLimit]
    · have hLam' : 0 < lam := lt_of_le_of_ne hLam (Ne.symm h)
      have hD' : 1 - Real.exp (-lam) ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hLam'))).ne'
      simp only [A, B, transitionIndependentExitLimit, mul_eq_zero, h, hr.ne', or_self, if_false]
      rw [neg_mul]
      field_simp [h, hr.ne', hD']
      ring
  change Tendsto _ atTop (𝓝 (A / B * r)) at hProduct
  rw [hId] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [hD, hzPos, hpPos, (hz.eventually_lt_const zero_lt_one),
    (hp.eventually_lt_const zero_lt_one)] with n hd hz₀ hp₀ hz₁ hp₁
  have hd' : (0 : ℝ) < d n := Nat.cast_pos.mpr hd
  have hNZ : transitionIndependentExit (d n) (z n) ≠ 0 := by
    unfold transitionIndependentExit
    exact (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hz₁.le) (sub_lt_self 1 hz₀) hd.ne')).ne'
  change (transitionIndependentExit (d n) (p n) / ((d n : ℝ) * p n)) /
    (transitionIndependentExit (d n) (z n) / ((d n : ℝ) * z n)) * (p n / z n) = _
  field_simp [hd'.ne', hz₀.ne', hp₀.ne', hNZ]
  ring

/-- Given any fixed number of marks, either conditional maximum tail,
divided by the actual independent Gaussian maximum tail, tends to the
printed ratio. -/
theorem sharedAmplitudeCountExit_maximum_ratio_tendsto {x : ℕ → ℝ} {d : ℕ → ℕ} {lam : ℝ}
    (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < d n) (hLam : 0 ≤ lam)
    (kind : MaximumKind) (k : ℕ) (t : ℝ)
    (hRare : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam)) :
    Tendsto (fun n =>
      transitionIndependentExit (d n)
        (sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)) /
          maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 (transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t ^ k))) := by
  have hz := transitionScalarGaussianTail_tendsto_zero kind hx
  have hzPos : ∀ᶠ n in atTop, 0 < transitionScalarGaussianTail kind (x n) := Eventually.of_forall (fun n => transitionScalarGaussianTail_pos kind (x n))
  have hScalar : Tendsto (fun n =>
      sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n) /
        transitionScalarGaussianTail kind (x n)) atTop (𝓝 (sharedAmplitudeLimitingRatio t ^ k)) := by
    cases kind
    · exact sharedAmplitudeCountExit_oneSided_ratio_tendsto hx hQuartic k t
    · exact sharedAmplitudeCountExit_absolute_ratio_tendsto hx hQuartic k t
  have hLift := transitionIndependentExit_ratio_tendsto hLam
    (pow_pos (sharedAmplitudeLimitingRatio_pos t) k) hD hz hzPos hRare hScalar
  refine hLift.congr' ?_
  filter_upwards [hx.eventually_ge_atTop 0] with n hn
  rw [transitionIndependentExit_gaussian kind (d n) hn]

/-- The fixed-count conditional limit is strictly below one for any
positive mark count and nonzero amplitude, including vanishing tail levels. -/
theorem sharedAmplitudeCountExit_maximum_limit_lt_one {lam t : ℝ} {k : ℕ}
    (hLam : 0 ≤ lam) (hk : 0 < k) (ht : t ≠ 0) :
    transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t ^ k) < 1 :=
  transitionIndependentExitLimit_lt_one hLam (pow_lt_one₀
    (sharedAmplitudeLimitingRatio_pos _).le (sharedAmplitudeLimitingRatio_lt_one ht) hk.ne')

end

end ModerateDeviations
