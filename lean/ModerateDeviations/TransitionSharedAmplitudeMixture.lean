import ModerateDeviations.TransitionSharedAmplitudeMaximumLimit

/-! First-order binomial mixture of the normalized conditional tails. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Topology

noncomputable section

/-- A binomial mass with success probability p. -/
def transitionBinomialWeight (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem transitionBinomialWeight_nonneg {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ transitionBinomialWeight n p k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem transitionBinomialWeight_sum (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n p k) = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  unfold transitionBinomialWeight
  ring

private theorem transition_one_sub_pow_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    1 - (1 - p) ^ n ≤ (n : ℝ) * p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp' : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    have hPow : (1 - p) ^ n ≤ 1 := pow_le_one₀ hp' (sub_le_self 1 hp)
    have hh := mul_le_mul_of_nonneg_left hPow hp
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [ih, hh]

private theorem transition_sum_range_first_two {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), f k) =
      f 0 + f 1 + ∑ k ∈ Finset.range (n - 1), f (k + 2) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ' f (m + 1),
      Finset.sum_range_succ' (fun k => f (k + 1)) m]
    simp only [Nat.add_sub_cancel, zero_add]
    have hEq : (fun k : ℕ => f (k + 1 + 1)) = fun k => f (k + 2) := rfl
    rw [hEq]
    ring

/-- The probability of two or more marks is quadratic in the expected
number of marks. The proof uses the exact one-mark mass. -/
theorem transitionBinomialWeight_two_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ k ∈ Finset.range (n - 1), transitionBinomialWeight n p (k + 2)) ≤ ((n : ℝ) * p) ^ 2 := by
  let s := (n : ℝ) * p
  have hS : 0 ≤ s := by dsimp only [s]; positivity
  have hW₀ : transitionBinomialWeight n p 0 = (1 - p) ^ n := by
    simp [transitionBinomialWeight]
  have hW₁ : transitionBinomialWeight n p 1 = s * (1 - p) ^ (n - 1) := by
    simp [transitionBinomialWeight, s]
  have hTotal := transitionBinomialWeight_sum n p
  rw [transition_sum_range_first_two hn, hW₀, hW₁] at hTotal
  have hTail : 1 - (1 - p) ^ n ≤ s := transition_one_sub_pow_le n hp hp₁
  have hTail' := transition_one_sub_pow_le (n - 1) hp hp₁
  have hDiff : 1 - (1 - p) ^ (n - 1) ≤ s :=
    hTail'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hp)
  have hRest : s * (1 - (1 - p) ^ (n - 1)) ≤ s ^ 2 :=
    (mul_le_mul_of_nonneg_left hDiff hS).trans_eq (by ring)
  change _ ≤ s ^ 2
  linarith only [hTotal, hTail, hRest]

/-- The second-order contribution is isolated from the no-mark and
one-mark terms. The conditional ratios enter with their actual binomial masses. -/
theorem transitionBinomialMixture_firstOrder_error {n : ℕ} (hn : 0 < n)
    {p C : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hC : 0 ≤ C) (g : ℕ → ℝ)
    (hRest : ∀ k, 2 ≤ k → k ≤ n → |g k - 1| ≤ C) :
    |((∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n p k * g k) - 1) -
        ((n : ℝ) * p) * (g 1 - 1)| ≤
      |g 0 - 1| + ((n : ℝ) * p) ^ 2 * (|g 1 - 1| + C) := by
  let s := (n : ℝ) * p
  let w := transitionBinomialWeight n p
  let diff := fun k => w k * (g k - 1)
  have hS : 0 ≤ s := by dsimp only [s]; positivity
  have hw₀ : w 0 = (1 - p) ^ n := by simp [w, transitionBinomialWeight]
  have hw₁ : w 1 = s * (1 - p) ^ (n - 1) := by simp [w, transitionBinomialWeight, s]
  have hDiff : |w 1 - s| ≤ s ^ 2 := by
    have hPow : (1 - p) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self 1 hp)
    rw [hw₁, abs_of_nonpos (sub_nonpos.mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow hS))]
    have hs : 1 - (1 - p) ^ (n - 1) ≤ s :=
      (transition_one_sub_pow_le (n - 1) hp hp₁).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hp)
    exact (show -(s * (1 - p) ^ (n - 1) - s) = s * (1 - (1 - p) ^ (n - 1)) by ring) ▸
      ((mul_le_mul_of_nonneg_left hs hS).trans_eq (by ring))
  have hZero : |w 0 * (g 0 - 1)| ≤ |g 0 - 1| := by
    rw [abs_mul, hw₀, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp₁) _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self 1 hp))
  have hTail : |∑ k ∈ Finset.range (n - 1), diff (k + 2)| ≤ s ^ 2 * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (n - 1), w (k + 2) * C := by
        apply Finset.sum_le_sum
        intro k hk
        dsimp only [diff]
        rw [abs_mul, abs_of_nonneg (transitionBinomialWeight_nonneg hp hp₁)]
        have hk' := Finset.mem_range.mp hk
        exact mul_le_mul_of_nonneg_left (hRest _ (by omega) (by omega))
          (transitionBinomialWeight_nonneg hp hp₁)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (transitionBinomialWeight_two_le hn hp hp₁) hC
  have hEq : (∑ k ∈ Finset.range (n + 1), w k * g k) - 1 =
      ∑ k ∈ Finset.range (n + 1), diff k := by
    simp only [diff, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [transitionBinomialWeight_sum]
  change |((∑ k ∈ Finset.range (n + 1), w k * g k) - 1) - s * (g 1 - 1)| ≤ _
  rw [hEq, transition_sum_range_first_two hn]
  have hAlgebra : diff 0 + diff 1 + (∑ k ∈ Finset.range (n - 1), diff (k + 2)) -
      s * (g 1 - 1) =
      diff 0 + (w 1 - s) * (g 1 - 1) + ∑ k ∈ Finset.range (n - 1), diff (k + 2) := by
    dsimp only [diff]
    ring
  rw [hAlgebra]
  calc
    _ ≤ |diff 0| + |(w 1 - s) * (g 1 - 1)| + |∑ k ∈ Finset.range (n - 1), diff (k + 2)| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ |g 0 - 1| + s ^ 2 * |g 1 - 1| + s ^ 2 * C := by
      have hOne : |(w 1 - s) * (g 1 - 1)| ≤ s ^ 2 * |g 1 - 1| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hDiff (abs_nonneg _)
      exact add_le_add (add_le_add hZero hOne) hTail
    _ = _ := by dsimp only [s]; ring

set_option maxHeartbeats 600000 in
/-- Sum the first-order expansion when the no-mark relative error is
negligible and the component of two or more marks is uniformly controlled. -/
theorem transitionBinomialMixture_firstOrder_tendsto
    {p C : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {r : ℝ}
    (hInput : ∀ᶠ n in atTop, 0 < n ∧ 0 < p n ∧ p n ≤ 1 ∧ 0 ≤ C n)
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 0))
    (hBase : Tendsto (fun n => (g n 0 - 1) / ((n : ℝ) * p n)) atTop (𝓝 0))
    (hOne : Tendsto (fun n => g n 1) atTop (𝓝 r))
    (hRest : ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ n → |g n k - 1| ≤ C n)
    (hRestBudget : Tendsto (fun n : ℕ => ((n : ℝ) * p n) * C n) atTop (𝓝 0)) :
    Tendsto (fun n =>
      ((∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n (p n) k * g n k) - 1) /
        ((n : ℝ) * p n)) atTop (𝓝 (r - 1)) := by
  let s := fun n : ℕ => (n : ℝ) * p n
  let T := fun n => ((∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n (p n) k * g n k) - 1) / s n
  let U := fun n => |(g n 0 - 1) / s n| + s n * |g n 1 - 1| + s n * C n
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U, abs_zero, zero_mul, zero_add] using
      ((hBase.abs.add (hs.mul (hOne.sub_const 1).abs)).add hRestBudget)
  have hDelta : Tendsto (fun n => T n - (g n 1 - 1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hU
    filter_upwards [hInput, hRest] with n ⟨hn, hp, hp₁, hC⟩ hTail
    have hsPos : 0 < s n := mul_pos (Nat.cast_pos.mpr hn) hp
    obtain hErr := transitionBinomialMixture_firstOrder_error hn hp.le hp₁ hC (g n) hTail
    let M := (∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n (p n) k * g n k) - 1
    have hEq : T n - (g n 1 - 1) = (M - s n * (g n 1 - 1)) / s n := by
      change M / s n - (g n 1 - 1) = _
      field_simp [hsPos.ne']
    rw [Real.norm_eq_abs, hEq, abs_div, abs_of_pos hsPos]
    apply (div_le_iff₀ hsPos).2
    refine hErr.trans_eq ?_
    change |g n 0 - 1| + s n ^ 2 * (|g n 1 - 1| + C n) = U n * s n
    dsimp only [U]
    rw [abs_div, abs_of_pos hsPos]
    field_simp [hsPos.ne']
    ring
  have h := hDelta.add (hOne.sub_const 1)
  rw [zero_add] at h
  exact h.congr (fun n => sub_add_cancel _ _)

set_option maxHeartbeats 600000 in
/-- The actual small-mark sampling ratio converges to the first-order
deficit when the no-mark error is negligible and the mark rate is
negligible relative to the Gaussian exit. This includes fixed significance. -/
theorem sharedAmplitudeSample_maximumExit_firstOrder_of_rate_small_relative
    {d : ℕ → ℕ} {x : ℕ → ℝ} {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    {lam : ℝ} (hLam : 0 ≤ lam) (kind : MaximumKind) (t : ℝ)
    (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < d n)
    (hRare : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam))
    (hpPos : ∀ᶠ n in atTop, 0 < (p n).toReal)
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop (𝓝 0))
    (hSmallRel : Tendsto (fun n : ℕ => ((n : ℝ) * (p n).toReal) /
      maximumExit kind (standardGaussian (d n)) id (x n)) atTop (𝓝 0))
    (hBase : Tendsto (fun n =>
      (transitionIndependentExit (d n)
        (sharedAmplitudeCountExit kind n 0 (sharedAmplitudeSpike n t (x n)) (x n)) /
        maximumExit kind (standardGaussian (d n)) id (x n) - 1) /
          ((n : ℝ) * (p n).toReal)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n) - 1) /
          ((n : ℝ) * (p n).toReal))
      atTop (𝓝 (transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t) - 1)) := by
  let Q := fun n => maximumExit kind (standardGaussian (d n)) id (x n)
  let g := fun n k => transitionIndependentExit (d n)
    (sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)) / Q n
  let C := fun n => 1 + (Q n)⁻¹
  have hQ : ∀ᶠ n in atTop, 0 < Q n := by
    filter_upwards [hD, hx.eventually_ge_atTop 0] with n hd hx₀
    change 0 < maximumExit kind (standardGaussian (d n)) id (x n)
    rw [transitionIndependentExit_gaussian kind (d n) hx₀]
    have hP₀ : 0 < transitionScalarGaussianTail kind (x n) := by
      cases kind
      · exact normalSurvival_pos _
      · exact mul_pos (by norm_num) (normalSurvival_pos _)
    have hP₁ := (transitionScalarGaussianTail_eq kind hx₀) ▸
      (measureReal_le_one (μ := gaussianReal 0 1) (s := {u | x n < kind.scalarScore u}))
    exact sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hP₁) (sub_lt_self _ hP₀) hd.ne')
  have hInput : ∀ᶠ n in atTop, 0 < n ∧ 0 < (p n).toReal ∧ (p n).toReal ≤ 1 ∧ 0 ≤ C n := by
    filter_upwards [eventually_gt_atTop 0, hpPos, hQ] with n hn hp₀ hq
    have hp₁ := ENNReal.toReal_mono ENNReal.one_ne_top (hp n).le
    rw [ENNReal.toReal_one] at hp₁
    exact ⟨hn, hp₀, hp₁, add_nonneg zero_le_one (inv_nonneg.mpr hq.le)⟩
  have hgOne : Tendsto (fun n => g n 1) atTop (𝓝 (transitionIndependentExitLimit lam
      (sharedAmplitudeLimitingRatio t))) := by
    simpa only [g, Q, pow_one] using
      sharedAmplitudeCountExit_maximum_ratio_tendsto hx hQuartic hD hLam kind 1 t hRare
  have hRest : ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ n → |g n k - 1| ≤ C n := by
    filter_upwards [hQ] with n hq
    intro k _ _
    let v := sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)
    have hv₀ : 0 ≤ v := measureReal_nonneg
    have hv₁ : v ≤ 1 := measureReal_le_one
    have hF : 0 ≤ transitionIndependentExit (d n) v :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hv₁) (sub_le_self _ hv₀))
    have hF₁ : transitionIndependentExit (d n) v ≤ 1 :=
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr hv₁) _)
    have hg₀ : 0 ≤ g n k := div_nonneg hF hq.le
    have hg₁ : g n k ≤ (Q n)⁻¹ :=
      (div_le_div_of_nonneg_right hF₁ hq.le).trans_eq (one_div _)
    have hC : 0 ≤ (Q n)⁻¹ := inv_nonneg.mpr hq.le
    change |g n k - 1| ≤ 1 + (Q n)⁻¹
    exact abs_le.mpr ⟨by linarith only [hg₀, hC], by linarith only [hg₁]⟩
  have hCBudget : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal * C n) atTop (𝓝 0) := by
    refine (by simpa only [zero_add] using hs.add hSmallRel : Tendsto
      (fun n : ℕ => (n : ℝ) * (p n).toReal + ((n : ℝ) * (p n).toReal) / Q n) atTop (𝓝 0)).congr ?_
    intro n
    dsimp only [C]
    rw [div_eq_mul_inv]
    ring
  have h := transitionBinomialMixture_firstOrder_tendsto hInput hs hBase hgOne hRest hCBudget
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hQ] with n hn hq
  rw [sharedAmplitudeSample_maximumExit_binomial hn (p n) (hp n).le _ _
    (activationSigma_pos (hp n) _) kind]
  congr 2
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [transitionBinomialWeight, g, transitionIndependentExit]
  rw [mul_div_assoc]

end

end ModerateDeviations
