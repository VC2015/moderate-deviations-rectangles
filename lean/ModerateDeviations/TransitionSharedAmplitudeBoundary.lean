import ModerateDeviations.TransitionSharedAmplitudePoisson
import ModerateDeviations.TransitionSharedAmplitudeDomination

/-! Boundary deficit in the shared-amplitude construction. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The Poisson average of the fixed-count limits. -/
def sharedAmplitudeBoundaryLimit (s lam t : ℝ) : ℝ :=
  ∑' k : ℕ, transitionPoissonWeight s k *
    transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t ^ k)

private theorem transitionIndependentExitLimit_nonneg {lam r : ℝ}
    (hLam : 0 ≤ lam) (hr : 0 ≤ r) : 0 ≤ transitionIndependentExitLimit lam r := by
  unfold transitionIndependentExitLimit
  split_ifs with h
  · exact hr
  · apply div_nonneg
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam) hr))
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hLam))

private theorem transitionIndependentExitLimit_le_one {lam r : ℝ}
    (hLam : 0 ≤ lam) (hr : r ≤ 1) : transitionIndependentExitLimit lam r ≤ 1 := by
  rcases hr.eq_or_lt with h | h
  · subst r
    by_cases hz : lam = 0
    · simp [transitionIndependentExitLimit, hz]
    · have hPos := sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (neg_neg_of_pos (lt_of_le_of_ne hLam (Ne.symm hz))))
      simp [transitionIndependentExitLimit, hz, hPos.ne']
  · exact (transitionIndependentExitLimit_lt_one hLam h).le

/-- The Poisson-limit tail ratio is strictly less than one, even when the
Gaussian limiting significance vanishes. -/
theorem sharedAmplitudeBoundaryLimit_lt_one {s lam t : ℝ}
    (hs : 0 < s) (hLam : 0 ≤ lam) (ht : t ≠ 0) :
    sharedAmplitudeBoundaryLimit s lam t < 1 := by
  let g := fun k : ℕ => transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t ^ k)
  let w := transitionPoissonWeight s
  let f := fun k => w k * g k
  have hw : HasSum w 1 := transitionPoissonWeight_hasSum s
  have hW₀ (k : ℕ) : 0 ≤ w k := by
    dsimp [w, transitionPoissonWeight]
    positivity
  have hg₀ (k : ℕ) : 0 ≤ g k :=
    transitionIndependentExitLimit_nonneg hLam (pow_nonneg (sharedAmplitudeLimitingRatio_pos t).le _)
  have hg₁ (k : ℕ) : g k ≤ 1 :=
    transitionIndependentExitLimit_le_one hLam
      (pow_le_one₀ (sharedAmplitudeLimitingRatio_pos t).le (sharedAmplitudeLimitingRatio_lt_one ht).le)
  have hLe : f ≤ w := fun k => mul_le_of_le_one_right (hW₀ k) (hg₁ k)
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hW₀ k) (hg₀ k)) hLe hw.summable
  have hStrict : f 1 < w 1 := by
    apply mul_lt_of_lt_one_right
    · dsimp [w, transitionPoissonWeight]
      positivity
    · exact sharedAmplitudeCountExit_maximum_limit_lt_one hLam Nat.one_pos ht
  simpa only [sharedAmplitudeBoundaryLimit, f, g, w, hw.tsum_eq] using
    Summable.tsum_lt_tsum hLe hStrict hf hw.summable

set_option maxHeartbeats 500000 in
/-- If all normalized conditional exits have a uniform exponential
envelope in their mark counts, the actual construction has the Poisson
boundary limit at any finite Gaussian significance. -/
theorem sharedAmplitudeSample_maximumExit_boundary_of_count_bound
    {d : ℕ → ℕ} {x : ℕ → ℝ} {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    {lam s C A : ℝ} (hLam : 0 ≤ lam) (kind : MaximumKind) (t : ℝ)
    (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < d n)
    (hRare : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam))
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop (𝓝 s))
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hBound : ∀ᶠ n in atTop, ∀ k, k ≤ n →
      |transitionIndependentExit (d n)
        (sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)) /
          maximumExit kind (standardGaussian (d n)) id (x n)| ≤ C * A ^ k) :
    Tendsto (fun n =>
      maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 (sharedAmplitudeBoundaryLimit s lam t)) := by
  let Q := fun n => maximumExit kind (standardGaussian (d n)) id (x n)
  let g := fun n k => transitionIndependentExit (d n)
    (sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)) / Q n
  have hP : ∀ᶠ n in atTop, 0 ≤ (p n).toReal ∧ (p n).toReal ≤ 1 :=
    Eventually.of_forall (fun n => ⟨ENNReal.toReal_nonneg, by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hp n).le⟩)
  have hFixed (k : ℕ) : Tendsto (fun n => g n k) atTop
      (𝓝 (transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t ^ k))) :=
    sharedAmplitudeCountExit_maximum_ratio_tendsto hx hQuartic hD hLam kind k t hRare
  refine (transitionBinomialMixture_tendsto_poisson hP hMean hC hA hBound hFixed).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [sharedAmplitudeSample_maximumExit_binomial hn (p n) (hp n).le _ _
    (activationSigma_pos (hp n) _) kind, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [transitionBinomialWeight, g, transitionIndependentExit]
  rw [mul_div_assoc]

set_option maxHeartbeats 500000 in
/-- At every fixed positive Gaussian significance the actual construction
has the Poisson boundary limit, with no extra conditional-tail assumption. -/
theorem sharedAmplitudeSample_maximumExit_boundary_fixed_significance
    {d : ℕ → ℕ} {x : ℕ → ℝ} {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    {lam s : ℝ} (hLam : 0 < lam) (kind : MaximumKind) (t : ℝ)
    (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < d n)
    (hRare : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam))
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop (𝓝 s)) :
    Tendsto (fun n =>
      maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 (sharedAmplitudeBoundaryLimit s lam t)) := by
  let L := 1 - Real.exp (-lam)
  let Q := fun n => maximumExit kind (standardGaussian (d n)) id (x n)
  have hQ : Tendsto Q atTop (𝓝 L) := transitionGaussianMaximumExit_tendsto kind hx hD hRare
  have hL : 0 < L := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hLam))
  have hHalf : 0 < L / 2 := half_pos hL
  apply sharedAmplitudeSample_maximumExit_boundary_of_count_bound hp hLam.le kind t
    hx hQuartic hD hRare hMean (inv_nonneg.mpr hHalf.le) (A := 1) zero_le_one
  filter_upwards [hQ.eventually (eventually_gt_nhds (half_lt_self hL))] with n hn
  intro k _
  let v := sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)
  have hv₀ : 0 ≤ v := measureReal_nonneg
  have hv₁ : v ≤ 1 := measureReal_le_one
  have hF₀ : 0 ≤ transitionIndependentExit (d n) v :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hv₁) (sub_le_self _ hv₀))
  have hF₁ : transitionIndependentExit (d n) v ≤ 1 :=
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr hv₁) _)
  have hQ₀ := hHalf.trans hn
  change |transitionIndependentExit (d n) v / Q n| ≤ (L / 2)⁻¹ * 1 ^ k
  rw [abs_of_nonneg (div_nonneg hF₀ hQ₀.le), one_pow, mul_one, ← one_div]
  exact (div_le_div_of_nonneg_right hF₁ hQ₀.le).trans
    (div_le_div_of_nonneg_left zero_le_one hHalf hn.le)


/-- For both actual maxima, Poisson mixing holds at every finite limiting
Gaussian significance, including when it vanishes. -/
theorem sharedAmplitudeSample_maximumExit_boundary
    {d : ℕ → ℕ} {x : ℕ → ℝ} {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    {lam s : ℝ} (hLam : 0 ≤ lam) (kind : MaximumKind) (t : ℝ)
    (hx : Tendsto x atTop atTop)
    (hQuartic : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < d n)
    (hRare : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam))
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop (𝓝 s)) :
    Tendsto (fun n =>
      maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 (sharedAmplitudeBoundaryLimit s lam t)) := by
  obtain ⟨C, A, hC, hA, hBound⟩ :=
    sharedAmplitudeCountExit_maximum_exponential_bound hx hQuartic hD kind t
  exact sharedAmplitudeSample_maximumExit_boundary_of_count_bound hp hLam kind t hx hQuartic
    hD hRare hMean hC (zero_le_one.trans hA) hBound

set_option maxHeartbeats 500000 in
/-- A bounded expected mark count at the printed envelope scale implies the
quartic scalar regime needed for the fixed-count comparison. -/
theorem sharedAmplitude_quartic_of_rate_tendsto {B x : ℕ → ℝ} {q s : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hB : ∀ᶠ n in atTop, 1 ≤ B n)
    (hx : Tendsto x atTop atTop)
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 s)) :
    Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
  let C := max 1 (s + 1)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hq₀ : 0 < q := by linarith only [hq]
  have hRule : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 4 / q)) atTop (𝓝 0) := by
    have hPow : 1 - 4 / q = -((4 - q) / q) := by field_simp [hq₀.ne']
    rw [hPow]
    exact (tendsto_rpow_neg_atTop (div_pos (by linarith only [hq₃]) hq₀)).comp
      tendsto_natCast_atTop_atTop
  have hLimit := hRule.const_mul (C ^ (4 / q))
  rw [mul_zero] at hLimit
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hLimit
  filter_upwards [hB, hx.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ),
    hRate.eventually_le_const (lt_add_one s)] with n hBn hX hn hRn
  let N : ℝ := n
  let X := x n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hBelow : N ^ (1 - q / 2) * X ^ q ≤ C := by
    have hBq : 1 ≤ (B n) ^ q := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hBn hq₀.le
    have h := mul_le_mul_of_nonneg_right hBq (show 0 ≤ N ^ (1 - q / 2) * X ^ q by positivity)
    rw [one_mul, ← mul_assoc] at h
    exact h.trans (hRn.trans (le_max_right _ _))
  have hMulRaw := (le_div_iff₀ (Real.rpow_pos_of_pos hN (1 - q / 2))).2
    (mul_comm (X ^ q) (N ^ (1 - q / 2)) ▸ hBelow)
  have hMul : X ^ q ≤ C * N ^ (q / 2 - 1) := by
    refine hMulRaw.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hN.le]
    congr 2
    ring
  have hQuart := Real.rpow_le_rpow (Real.rpow_nonneg hX₀.le _) hMul (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hq₀.le)
  have hPower : (X ^ q) ^ (4 / q) = X ^ (4 : ℕ) := by
    rw [← Real.rpow_mul hX₀.le, show q * (4 / q) = 4 by field_simp [hq₀.ne']]
    exact Real.rpow_natCast X 4
  rw [hPower, Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le] at hQuart
  change X ^ 4 / N ≤ C ^ (4 / q) * N ^ (1 - 4 / q)
  apply (div_le_iff₀ hN).2
  refine hQuart.trans_eq ?_
  have h := Real.rpow_add hN (1 - 4 / q) 1
  rw [Real.rpow_one] at h
  rw [mul_assoc, ← h]
  congr 2
  field_simp [hq₀.ne']
  ring

/-- The exact printed boundary scale yields the Poisson limit in both
maximum variants. -/
theorem sharedAmplitudeSample_maximumExit_boundary_printed
    {d : ℕ → ℕ} {B x : ℕ → ℝ} {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n < 1)
    {lam q s : ℝ} (hLam : 0 ≤ lam) (hq : 2 < q) (hq₃ : q ≤ 3)
    (kind : MaximumKind) (t : ℝ)
    (hx : Tendsto x atTop atTop)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hRare : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam))
    (hMark : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = sharedAmplitudeRate n (B n) q (x n))
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 s)) :
    Tendsto (fun n =>
      maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 (sharedAmplitudeBoundaryLimit s lam t)) :=
  sharedAmplitudeSample_maximumExit_boundary hp hLam kind t hx
    (sharedAmplitude_quartic_of_rate_tendsto hq hq₃ hB hx hRate) hD hRare
    (hRate.congr' (hMark.mono (fun _ hn => hn.symm)))

end

end ModerateDeviations
