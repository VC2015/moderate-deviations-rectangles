import ModerateDeviations.TransitionSharedAmplitudeMaximumLimit
import RectangleCLTCompanion.SplitV4.RademacherLocalComparison
import Mathlib.Algebra.GeomSum

/-! Quantitative transfer of the no-mark scalar error to either maximum. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators Topology

noncomputable section

private theorem transitionIndependentExit_eq_geometric (d : ℕ) (z : ℝ) :
    transitionIndependentExit d z = z * ∑ i ∈ Finset.range d, (1 - z) ^ i := by
  unfold transitionIndependentExit
  have h := geom_sum_mul (1 - z) d
  linarith only [h]

private theorem transitionIndependentExit_monotone {d : ℕ} {p z : ℝ}
    (hp : p ≤ 1) (hz : z ≤ p) :
    transitionIndependentExit d z ≤ transitionIndependentExit d p :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hp) (sub_le_sub_left hz 1) d) 1

/-- Relative accuracy of a scalar tail passes to independent maxima with
constant one, including at vanishing significance. -/
theorem transitionIndependentExit_relative_le {d : ℕ} (hd : 0 < d) {p z : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    |transitionIndependentExit d p / transitionIndependentExit d z - 1| ≤ |p / z - 1| := by
  let G := fun u : ℝ => ∑ i ∈ Finset.range d, (1 - u) ^ i
  have hExit : 0 < transitionIndependentExit d z :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hz₁) (sub_lt_self _ hz₀) hd.ne')
  have hG (a b : ℝ) (hb : b ≤ 1) (hab : a ≤ b) : G b ≤ G a :=
    Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_left hab _) _)
  have hP := transitionIndependentExit_eq_geometric d p
  have hZ := transitionIndependentExit_eq_geometric d z
  change transitionIndependentExit d p = p * G p at hP
  change transitionIndependentExit d z = z * G z at hZ
  rcases le_total p z with hpz | hzp
  · have hMP := transitionIndependentExit_monotone hz₁ hpz (d := d)
    have hDiff₁ : transitionIndependentExit d p / transitionIndependentExit d z ≤ 1 :=
      (div_le_iff₀ hExit).2 (by simpa using hMP)
    have hDiff₂ : p / z ≤ 1 := (div_le_iff₀ hz₀).2 (by simpa using hpz)
    rw [abs_of_nonpos (sub_nonpos.mpr hDiff₁), abs_of_nonpos (sub_nonpos.mpr hDiff₂),
      neg_sub, neg_sub]
    apply sub_le_sub_left
    apply (div_le_div_iff₀ hz₀ hExit).2
    rw [hP, hZ]
    have hi := mul_le_mul_of_nonneg_left (hG p z hz₁ hpz) (mul_nonneg hp₀ hz₀.le)
    nlinarith only [hi]
  · have hMP := transitionIndependentExit_monotone hp₁ hzp (d := d)
    have hDiff₁ : 1 ≤ transitionIndependentExit d p / transitionIndependentExit d z :=
      (le_div_iff₀ hExit).2 (by simpa using hMP)
    have hDiff₂ : 1 ≤ p / z := (le_div_iff₀ hz₀).2 (by simpa using hzp)
    rw [abs_of_nonneg (sub_nonneg.mpr hDiff₁), abs_of_nonneg (sub_nonneg.mpr hDiff₂)]
    apply sub_le_sub_right
    apply (div_le_div_iff₀ hExit hz₀).2
    rw [hP, hZ]
    have hi := mul_le_mul_of_nonneg_left (hG z p hp₁ hzp) (mul_nonneg hp₀ hz₀.le)
    nlinarith only [hi]

/-- The normalized no-mark error is controlled by the pinned symmetric
Rademacher remainder divided by the expected number of marks. -/
theorem sharedAmplitudeCountExit_zero_relative_tendsto {d : ℕ → ℕ} {x s : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hs : Tendsto s atTop (𝓝 0)) (hsPos : ∀ᶠ n in atTop, 0 < s n)
    (hRem : Tendsto (fun n => rademacherRelativeTailError n (x n) / s n) atTop (𝓝 0))
    (kind : MaximumKind) (t : ℝ) :
    Tendsto (fun n =>
      (transitionIndependentExit (d n)
        (sharedAmplitudeCountExit kind n 0 (sharedAmplitudeSpike n t (x n)) (x n)) /
        maximumExit kind (standardGaussian (d n)) id (x n) - 1) / s n) atTop (𝓝 0) := by
  let err := fun n => rademacherRelativeTailError n (x n)
  let lin := fun n => (1 + x n) / Real.sqrt (n : ℝ)
  have hErr : Tendsto err atTop (𝓝 0) := by
    refine (show Tendsto (fun n => err n / s n * s n) atTop (𝓝 0) from by
      simpa only [mul_zero] using hRem.mul hs).congr' ?_
    filter_upwards [hsPos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hLin : Tendsto lin atTop (𝓝 0) := by
    have h := hErr.div_const moderateTailRemainderConstant
    simp only [zero_div] at h
    apply squeeze_zero' _ _ h
    · filter_upwards [hx.eventually_ge_atTop 0] with n h₀
      dsimp only [lin]
      positivity
    · filter_upwards [hx.eventually_ge_atTop 0] with n h₀
      have hConst : 0 < moderateTailRemainderConstant := by
        have hOne := moderateSmallTailConstant_pos
        have hTwo := moderateWeightedConstant_pos
        unfold moderateTailRemainderConstant moderateCancellationConstant moderateLegendreConstant
          moderateInverseDisplacementConstant moderateTaylorConstant
        positivity
      change lin n ≤ err n / moderateTailRemainderConstant
      unfold err rademacherRelativeTailError
      rw [mul_comm, mul_div_cancel_right₀ _ hConst.ne']
      exact le_add_of_nonneg_right (by positivity)
  have hReady : ∀ᶠ n in atTop, moderateTailSmallConstant * lin n ≤ 1 := by
    have h := hLin.const_mul moderateTailSmallConstant
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  have hU := hRem.const_mul (Real.exp 1)
  simp only [mul_zero] at hU
  apply squeeze_zero_norm' _ hU
  filter_upwards [eventually_gt_atTop 0, hD, hx.eventually_ge_atTop 0, hsPos,
    hErr.eventually_le_const (show (0 : ℝ) < 1 by norm_num), hReady]
    with n hn hd hx₀ hs₀ hErr₀ hSm
  let A := sharedAmplitudeSpike n t (x n)
  let a := sharedAmplitudeCountExit kind n 0 A (x n)
  let b := transitionScalarGaussianTail kind (x n)
  let r := familyRademacherUpperTail n (x n) / normalSurvival (x n)
  have ha : a / b = r := by
    cases kind
    · exact congrArg (fun z => z / normalSurvival (x n)) (sharedAmplitudeCountExit_zero hn A _)
    · change sharedAmplitudeCountExit .absolute n 0 A (x n) /
        (2 * normalSurvival (x n)) = _
      rw [sharedAmplitudeCountExit_absolute A hx₀, sharedAmplitudeCountExit_zero hn,
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hSmall : moderateTailSmallConstant * ((1 / Real.sqrt n) * (1 + x n)) ≤ 1 := by
    change moderateTailSmallConstant * ((1 + x n) / Real.sqrt (n : ℝ)) ≤ 1 at hSm
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm ((Real.sqrt (n : ℝ))⁻¹)] using hSm
  obtain ⟨hr, hl⟩ := familyRademacher_log_tail hn hx₀ hSmall
  have hrPos : 0 < r := div_pos hr (normalSurvival_pos _)
  have hl' : |Real.log r| ≤ err n := hl
  have hR : |r - 1| ≤ Real.exp 1 * err n := by
    have hh := abs_exp_sub_one_le_exp_one_mul (hl'.trans hErr₀)
    rw [Real.exp_log hrPos] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hl' (Real.exp_nonneg _))
  have hb₁ : b ≤ 1 := by
    rw [show b = (gaussianReal 0 1).real {u | x n < kind.scalarScore u} from
      (transitionScalarGaussianTail_eq kind hx₀).symm]
    exact measureReal_le_one
  have hb : 0 < b := by
    cases kind
    · exact normalSurvival_pos _
    · exact mul_pos (by norm_num) (normalSurvival_pos _)
  have hL := transitionIndependentExit_relative_le hd
    (show 0 ≤ a from measureReal_nonneg) (show a ≤ 1 from measureReal_le_one) hb hb₁
  rw [ha] at hL
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs₀, transitionIndependentExit_gaussian kind (d n) hx₀]
  exact (div_le_div_of_nonneg_right (hL.trans hR) hs₀.le).trans_eq (by rw [mul_div_assoc])

theorem transitionModerateTailRemainderConstant_pos : 0 < moderateTailRemainderConstant := by
  have hOne := moderateSmallTailConstant_pos
  have hTwo := moderateWeightedConstant_pos
  unfold moderateTailRemainderConstant moderateCancellationConstant moderateLegendreConstant
    moderateInverseDisplacementConstant moderateTaylorConstant
  positivity

/-- For the printed shared-amplitude scale with q at most three, the
symmetric scalar remainder is of smaller order than the expected mark count. -/
theorem sharedAmplitude_scalarRemainder_div_rate_tendsto {B x : ℕ → ℝ} {q : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hB : ∀ᶠ n in atTop, 1 ≤ B n)
    (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => rademacherRelativeTailError n (x n) /
      sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 0) := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hL : Tendsto (fun n => x n ^ (1 - q)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ => x ^ (1 - q)) atTop (𝓝 0) from by
      rw [show 1 - q = -(q - 1) by ring]
      exact tendsto_rpow_neg_atTop (by linarith only [hq])).comp hx
  have hQ : Tendsto (fun n : ℕ => (n : ℝ) ^ ((q - 4) / q)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ => x ^ ((q - 4) / q)) atTop (𝓝 0) from by
      rw [show (q - 4) / q = -((4 - q) / q) by ring]
      exact tendsto_rpow_neg_atTop (div_pos (by linarith only [hq₃]) hq₀)).comp
        tendsto_natCast_atTop_atTop
  have hU := ((hL.const_mul 2).add hQ).const_mul moderateTailRemainderConstant
  simp only [mul_zero, add_zero] at hU
  apply squeeze_zero' _ _ hU
  · filter_upwards [hB, eventually_ge_atTop (1 : ℕ), hx.eventually_ge_atTop 1] with n hnB hn hx
    unfold rademacherRelativeTailError sharedAmplitudeRate
    have hC := transitionModerateTailRemainderConstant_pos.le
    positivity
  · filter_upwards [hB, eventually_ge_atTop (1 : ℕ), hx.eventually_ge_atTop 1,
      hs.eventually_le_const zero_lt_one] with n hnB hn hx₁ hRate
    let N : ℝ := n
    let X := x n
    let b := N ^ (1 - q / 2)
    let S := sharedAmplitudeRate n (B n) q (x n)
    have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
    have hN : 0 < N := zero_lt_one.trans_le hN₁
    have hX : 0 < X := zero_lt_one.trans_le hx₁
    have hb : 0 < b := Real.rpow_pos_of_pos hN _
    have hXq : 0 < X ^ q := Real.rpow_pos_of_pos hX _
    have hBq : 1 ≤ (B n) ^ q := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hnB hq₀.le
    have hBelow : b * X ^ q ≤ S :=
      (le_mul_of_one_le_left (mul_nonneg hb.le hXq.le) hBq).trans_eq (by
        dsimp [S, sharedAmplitudeRate, X, N, b]; ring)
    have hS : 0 < S := (mul_pos hb hXq).trans_le hBelow
    have hI : b * X ^ q ≤ 1 := hBelow.trans hRate
    have hbInv : b⁻¹ = N ^ (q / 2 - 1) := by
      dsimp only [b]
      rw [← Real.rpow_neg hN.le]
      congr 1
      ring
    have hXsmall : X ^ q ≤ N ^ (q / 2 - 1) := by
      rw [← hbInv, ← one_div]
      exact (le_div_iff₀ hb).2 (by rw [mul_comm]; exact hI)
    have hLine : (1 + X) / Real.sqrt N / S ≤ 2 * X ^ (1 - q) := by
      have hP : 1 / (Real.sqrt N * b) = N ^ ((q - 3) / 2) := by
        dsimp only [b]
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_add hN, ← Real.rpow_neg hN.le]
        congr 1
        ring
      calc
        _ ≤ (2 * X) / Real.sqrt N / (b * X ^ q) := by
          apply div_le_div₀ (by positivity) _ (mul_pos hb hXq) hBelow
          exact div_le_div_of_nonneg_right
            (by change 1 ≤ X at hx₁; linarith only [hx₁]) (Real.sqrt_nonneg _)
        _ = (2 * X ^ (1 - q)) * N ^ ((q - 3) / 2) := by
          rw [Real.rpow_sub hX, Real.rpow_one, ← hP]
          ring
        _ ≤ _ := by
          refine mul_le_of_le_one_right (by positivity) ?_
          simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁
            (show (q - 3) / 2 ≤ 0 by linarith only [hq₃])
    have hFourth : X ^ 4 / N / S ≤ N ^ ((q - 4) / q) := by
      have hNu : 1 / (N * b) = N ^ (q / 2 - 2) := by
        dsimp only [b]
        rw [one_div]
        have hMul : N * N ^ (1 - q / 2) = N ^ (1 + (1 - q / 2)) := by
          nth_rw 1 [← Real.rpow_one N]
          rw [← Real.rpow_add hN]
        rw [hMul, ← Real.rpow_neg hN.le]
        congr 1
        ring
      have hExpo : X ^ (4 - q) ≤ N ^ ((q / 2 - 1) * ((4 - q) / q)) := by
        rw [Real.rpow_mul hN.le]
        have hEq : X ^ (4 - q) = (X ^ q) ^ ((4 - q) / q) := by
          rw [← Real.rpow_mul hX.le]
          congr 1
          field_simp [hq₀.ne']
        rw [hEq]
        exact Real.rpow_le_rpow hXq.le hXsmall (div_nonneg (by linarith only [hq₃]) hq₀.le)
      calc
        _ ≤ X ^ 4 / N / (b * X ^ q) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hb hXq) hBelow
        _ = X ^ (4 - q) * N ^ (q / 2 - 2) := by
          rw [Real.rpow_sub hX, show X ^ (4 : ℝ) = X ^ (4 : ℕ) from Real.rpow_natCast X 4, ← hNu]
          ring
        _ ≤ N ^ ((q / 2 - 1) * ((4 - q) / q)) * N ^ (q / 2 - 2) :=
          mul_le_mul_of_nonneg_right hExpo (Real.rpow_nonneg hN.le _)
        _ = _ := by
          rw [← Real.rpow_add hN]
          congr 1
          field_simp [hq₀.ne']
          ring
    change rademacherRelativeTailError n X / S ≤
      moderateTailRemainderConstant * (2 * X ^ (1 - q) + N ^ ((q - 4) / q))
    unfold rademacherRelativeTailError
    rw [mul_div_assoc, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add hLine hFourth)
      transitionModerateTailRemainderConstant_pos.le

end

end ModerateDeviations
