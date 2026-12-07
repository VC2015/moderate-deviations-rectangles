import ModerateDeviations.SharpnessActivationMultiplier
import ModerateDeviations.SharpnessGaussianAbsSum

/-! The raw conditional sharpness tail along any typical sequence of samples. -/

namespace ModerateDeviations

open MeasureTheory Filter RectangleCLT RectangleCLT.Companion
open scoped BigOperators Topology ENNReal

noncomputable section

/-- The absolute-Gaussian mixture gives the Appendix C.2 raw multiplier
constant along every sequence of complete activation samples with count
asymptotic to the target scale. -/
theorem tendsto_activationMultiplier_rawTail_ratio_of_threshold
    {N d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    (s : ∀ n, Fin (N n) → ActivationRowState (d n))
    (p : ℕ → ℝ≥0∞) {a L x : ℕ → ℝ} {κ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n))
    (hPat : ∀ᶠ n in atTop, activationSampleAllPatterns (s n))
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hxCut : ∀ᶠ n in atTop, x n ^ 2 ≤ L n)
    (hN : ∀ᶠ n in atTop, 0 < N n)
    (hSmall : Tendsto (fun n => L n / (N n : ℝ)) atTop (𝓝 0))
    (hCount : Tendsto (fun n => (activationSampleCount (s n) : ℝ) / L n) atTop (𝓝 1))
    (hBalance : Tendsto (fun n => x n * a n * L n / Real.sqrt (N n : ℝ))
      atTop (𝓝 κ)) :
    Tendsto (fun n => (multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i (s n))).real
      (oneSidedMaximumRectangle (d n) (x n)).carrierᶜ /
        normalSurvival (x n)) atTop (𝓝 (Real.exp (κ * Real.sqrt (2 / Real.pi)))) := by
  let k n := activationSampleCount (s n)
  let m n := (N n : ℝ) - (k n : ℝ)
  let u n := (k n : ℝ) * a n ^ 2 / m n
  let c n := (Real.sqrt (1 + u n))⁻¹
  let b n := (c n * a n) / Real.sqrt (m n)
  change Tendsto (fun n =>
    (multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i (s n))).real
      (oneSidedMaximumRectangle (d n) (x n)).carrierᶜ / normalSurvival (x n)) atTop _
  have hKle (n : ℕ) : k n ≤ N n := by
    simpa only [k, activationSampleCount, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (N n)))) (fun i => (s n i).1 = true))
  have hm₀ (n : ℕ) : 0 ≤ m n := sub_nonneg.mpr (by exact_mod_cast hKle n)
  have hu₀ (n : ℕ) : 0 ≤ u n := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hm₀ n)
  have hc (n : ℕ) : 0 < c n :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hu₀ n]))
  have hb (n : ℕ) : 0 ≤ b n :=
    div_nonneg (mul_nonneg (hc n).le (ha n)) (Real.sqrt_nonneg _)
  have hKN : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 0) := by
    have h := hCount.mul hSmall
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    change (k n : ℝ) / L n * (L n / (N n : ℝ)) = _
    rw [div_mul_div_comm, mul_comm (L n) (N n : ℝ), mul_div_mul_right _ _ hn.ne']
  have hm : Tendsto (fun n => m n / (N n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hKN
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hN] with n hn
    dsimp only [m]
    rw [sub_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hmPos : ∀ᶠ n in atTop, 0 < m n := by
    filter_upwards [hm.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)), hN]
      with n hn hNn
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hNn)).mp hn
  have hHalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (k n : ℝ) / L n :=
    hCount.eventually (eventually_gt_nhds (by norm_num))
  have hxk : ∀ᶠ n in atTop, x n ^ 2 ≤ 2 * (k n : ℝ) := by
    filter_upwards [hHalf, hL.eventually_gt_atTop 0, hxCut] with n hn hl hxLn
    have h := (lt_div_iff₀ hl).mp hn
    linarith only [h, hxLn]
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hHalf, hL.eventually_gt_atTop (2 * (j : ℝ))] with n hn hl
    have hL₀ : 0 < L n := (by positivity : 0 ≤ 2 * (j : ℝ)).trans_lt hl
    have h := (lt_div_iff₀ hL₀).mp hn
    exact_mod_cast (show (j : ℝ) ≤ k n by linarith)
  have hSq : Tendsto (fun n => x n ^ 2 * u n) atTop (𝓝 0) := by
    have h := (((hBalance.pow 2).mul hCount).mul hL.inv_tendsto_atTop).div hm
      (show (1 : ℝ) ≠ 0 by norm_num)
    simp only [mul_zero, div_zero, zero_div] at h
    apply h.congr'
    filter_upwards [hN, hmPos, hL.eventually_gt_atTop 0] with n hn hmN hLn
    have hnR : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
    change (x n * a n * L n / Real.sqrt (N n : ℝ)) ^ 2 *
      ((k n : ℝ) / L n) * (L n)⁻¹ / (m n / (N n : ℝ)) = x n ^ 2 * u n
    rw [div_pow, Real.sq_sqrt hnR.le]
    dsimp only [u]
    field_simp [hnR.ne', hmN.ne', hLn.ne']
    ring
  have hScale : Tendsto (fun n => x n ^ 2 * (1 - c n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ?_) (fun n => ?_) hSq
    · have hr : 1 ≤ Real.sqrt (1 + u n) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := 1) (hu₀ n))
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr))
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      let r := Real.sqrt (1 + u n)
      have hr : 1 ≤ r := by
        simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := 1) (hu₀ n))
      have hrPos : 0 < r := zero_lt_one.trans_le hr
      have hrSq : r ^ 2 = 1 + u n := Real.sq_sqrt (by linarith [hu₀ n])
      change 1 - r⁻¹ ≤ u n
      calc
        _ = (r - 1) / r := by rw [sub_div, div_self hrPos.ne', one_div]
        _ ≤ r - 1 := (div_le_iff₀ hrPos).2 (by nlinarith [sq_nonneg (r - 1)])
        _ ≤ u n := by nlinarith [sq_nonneg (r - 1)]
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hSq.mul (hx.inv_tendsto_atTop.pow 2)
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    change x n ^ 2 * u n * (x n)⁻¹ ^ 2 = u n
    field_simp [hn.ne']
  have hc₁ : Tendsto c atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hu
    simpa only [c, add_zero, Real.sqrt_one, inv_one] using
      ((Real.continuous_sqrt.tendsto _).comp h).inv₀ (by norm_num)
  have hShift : Tendsto (fun n => x n * b n * (k n : ℝ)) atTop (𝓝 κ) := by
    have hR : Tendsto (fun n => Real.sqrt (m n / (N n : ℝ))) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one] using (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hm
    have h := ((hBalance.mul hCount).mul hc₁).div hR (show (1 : ℝ) ≠ 0 by norm_num)
    simp only [mul_one, div_one] at h
    apply h.congr'
    filter_upwards [hN, hmPos, hL.eventually_gt_atTop 0] with n hn hmn hLn
    have hNR : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
    have hSR := Real.sqrt_pos.mpr hNR
    have hSM := Real.sqrt_pos.mpr hmn
    change (x n * a n * L n / Real.sqrt (N n : ℝ)) * ((k n : ℝ) / L n) * c n /
      Real.sqrt (m n / (N n : ℝ)) = x n * b n * (k n : ℝ)
    rw [Real.sqrt_div hmn.le]
    dsimp only [b]
    field_simp [hSR.ne', hSM.ne', hLn.ne']
    ring
  have h := tendsto_gaussianAbsSum_survival_ratio hk hx hxk hc hb hScale hShift
  apply h.congr'
  filter_upwards [hmPos, hσ, hPat] with n hmN hσn hPatn
  have hKn : k n < N n := by exact_mod_cast (sub_pos.mp hmN)
  rw [activationMultiplier_rawTail_eq_integral (hd n) (p n) (ha n) hσn (s n) hPatn hKn,
    ← integral_div]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro e
  have hArg : (x n - b n * gaussianAbsSum e) / c n =
      x n * Real.sqrt (1 + u n) - a n * gaussianAbsSum e / Real.sqrt (m n) := by
    have hC : 0 < Real.sqrt (1 + u n) := Real.sqrt_pos.mpr (by linarith [hu₀ n])
    dsimp only [b, c]
    field_simp [hC.ne', (Real.sqrt_pos.mpr hmN).ne']
    ring
  change normalSurvival ((x n - b n * gaussianAbsSum e) / c n) / normalSurvival (x n) =
    normalSurvival (x n * Real.sqrt (1 + u n) -
      a n * gaussianAbsSum e / Real.sqrt (m n)) / normalSurvival (x n)
  rw [hArg]

/-- The raw multiplier ratio at the square root of the activation scale. -/
theorem tendsto_activationMultiplier_rawTail_ratio
    {N d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    (s : ∀ n, Fin (N n) → ActivationRowState (d n))
    (p : ℕ → ℝ≥0∞) {a L : ℕ → ℝ} {κ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n))
    (hPat : ∀ᶠ n in atTop, activationSampleAllPatterns (s n))
    (hL : Tendsto L atTop atTop)
    (hN : ∀ᶠ n in atTop, 0 < N n)
    (hSmall : Tendsto (fun n => L n / (N n : ℝ)) atTop (𝓝 0))
    (hCount : Tendsto (fun n => (activationSampleCount (s n) : ℝ) / L n) atTop (𝓝 1))
    (hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (N n : ℝ))
      atTop (𝓝 κ)) :
    Tendsto (fun n => (multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i (s n))).real
      (oneSidedMaximumRectangle (d n) (Real.sqrt (L n))).carrierᶜ /
        normalSurvival (Real.sqrt (L n))) atTop (𝓝 (Real.exp (κ * Real.sqrt (2 / Real.pi)))) := by
  let x n := Real.sqrt (L n)
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [hL.eventually_ge_atTop ((max y 0) ^ 2)] with n hn
    exact (le_max_left y 0).trans (by
      simpa only [x, Real.sqrt_sq (le_max_right y 0)] using Real.sqrt_le_sqrt hn)
  have hxCut : ∀ᶠ n in atTop, x n ^ 2 ≤ L n := by
    filter_upwards [hL.eventually_ge_atTop 0] with n hn
    exact (Real.sq_sqrt hn).le
  exact tendsto_activationMultiplier_rawTail_ratio_of_threshold hd s p ha hσ hPat hL hx hxCut
    hN hSmall hCount hBalance

end

end ModerateDeviations
