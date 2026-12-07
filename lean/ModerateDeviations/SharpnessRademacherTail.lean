import ModerateDeviations.SharpnessActivationAsymptotic
import ModerateDeviations.HazardFaces
import RectangleCLTCompanion.SplitV4.RademacherCalibration
import RectangleCLTCompanion.WeightedGaussianTailLimits

/-!
# The scalar sampling tail in the activation construction

The inactive signs are compared to a normal tail at the exact shifted
threshold. All estimates are uniform over activation counts up to `4L`.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open Filter Set Asymptotics
open scoped Topology ENNReal

/-- The exact threshold for the normalized sum of the inactive signs when
all active signs in a column are positive. -/
def activationRetainedThreshold (n k : ℕ) (x a : ℝ) : ℝ :=
  x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / ((n - k : ℕ) : ℝ)) -
    (k : ℝ) * a / Real.sqrt ((n - k : ℕ) : ℝ)

/-- The threshold written as a single quotient, as in the sample event. -/
theorem activationRetainedThreshold_eq_div {n k : ℕ} (hk : k < n) (x a : ℝ) :
    activationRetainedThreshold n k x a =
      (x * Real.sqrt (((n - k : ℕ) : ℝ) + (k : ℝ) * a ^ 2) - (k : ℝ) * a) /
        Real.sqrt ((n - k : ℕ) : ℝ) := by
  let m : ℝ := (n - k : ℕ)
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  change x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / m) - (k : ℝ) * a / Real.sqrt m = _
  rw [sub_div, mul_div_assoc x (Real.sqrt (m + (k : ℝ) * a ^ 2)),
    ← Real.sqrt_div (show 0 ≤ m + (k : ℝ) * a ^ 2 by positivity), add_div, div_self hm.ne']

/-- The exact balance gives a uniform error for the threshold expansion in
Appendix C.2. The error is measured in units of the inverse threshold. -/
theorem activationRetainedThreshold_scaled_error_le_at_threshold {n k : ℕ} {L a x κ : ℝ}
    (_hx : 0 < x) (hL : 0 < L) (hκ : 0 ≤ κ) (hk : (k : ℝ) ≤ 4 * L) (hn : 8 * L ≤ (n : ℝ))
    (hBalance : x * a * L / Real.sqrt (n : ℝ) = κ) :
    |x * (x - activationRetainedThreshold n k (x) a) - κ * (k : ℝ) / L| ≤
      32 * κ * (L / (n : ℝ)) + 8 * κ ^ 2 / L := by
  let N : ℝ := n
  let m : ℝ := (n - k : ℕ)
  have hN : 0 < N := lt_of_lt_of_le (by positivity : 0 < 8 * L) hn
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkN : (k : ℝ) < N := by linarith only [hk, hn, hL]
  have hkn : k < n := by exact_mod_cast (show (k : ℝ) < (n : ℝ) from hkN)
  have hm_eq : m = N - (k : ℝ) := Nat.cast_sub hkn.le
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hmN : m ≤ N := by rw [hm_eq]; linarith only [hk₀]
  have hmHalf : N / 2 ≤ m := by rw [hm_eq]; linarith only [hk, hn]
  have hSN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hSm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hSqN := Real.sq_sqrt hN.le
  have hSqm := Real.sq_sqrt hm.le
  have hRatio₀ : 0 ≤ Real.sqrt N / Real.sqrt m - 1 :=
    sub_nonneg.mpr ((le_div_iff₀ hSm).mpr (by simpa using Real.sqrt_le_sqrt hmN))
  have hRatio : Real.sqrt N / Real.sqrt m - 1 ≤ 8 * (L / N) := by
    have hEq : Real.sqrt N / Real.sqrt m - 1 = (k : ℝ) / (m + Real.sqrt m * Real.sqrt N) := by
      have hSum : 0 < m + Real.sqrt m * Real.sqrt N := by positivity
      apply (eq_div_iff hSum.ne').mpr
      calc
        _ = (Real.sqrt N - Real.sqrt m) * (Real.sqrt N + Real.sqrt m) := by
          rw [show m + Real.sqrt m * Real.sqrt N = Real.sqrt m * (Real.sqrt N + Real.sqrt m) by
            nlinarith only [hSqm]]
          field_simp
          ring
        _ = _ := by nlinarith only [hSqN, hSqm, hm_eq]
    rw [hEq]
    calc
      _ ≤ (k : ℝ) / m := div_le_div_of_nonneg_left hk₀ hm (le_add_of_nonneg_right (by positivity))
      _ ≤ (4 * L) / (N / 2) := (div_le_div_of_nonneg_right hk hm.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hmHalf)
      _ = 8 * (L / N) := by ring
  have hBal : x * a * L = κ * Real.sqrt N := (div_eq_iff hSN.ne').mp hBalance
  have hASq : x ^ 2 * a ^ 2 * L ^ 2 = κ ^ 2 * N := by
    have h := congrArg (fun z : ℝ => z ^ 2) hBal
    simp only [mul_pow, hSqN] at h
    exact h
  let w := (k : ℝ) * a ^ 2 / m
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hSqrt₀ : 0 ≤ Real.sqrt (1 + w) - 1 :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith only [hw]))
  have hSqrt : Real.sqrt (1 + w) - 1 ≤ w := by
    have hs : Real.sqrt (1 + w) ≤ 1 + w := (Real.sqrt_le_left (by positivity)).mpr (by
      nlinarith only [hw, sq_nonneg w])
    linarith only [hs]
  have hwBound : x ^ 2 * w ≤ 8 * κ ^ 2 / L := by
    have hEq : x ^ 2 * w = κ ^ 2 * (N / m) * ((k : ℝ) / L) / L := by
      have ha : x ^ 2 * a ^ 2 = κ ^ 2 * N / L ^ 2 :=
        (eq_div_iff (by positivity : (L ^ 2 : ℝ) ≠ 0)).mpr hASq
      dsimp [w]
      rw [show x ^ 2 * ((k : ℝ) * a ^ 2 / m) = (x ^ 2 * a ^ 2) * (k : ℝ) / m by ring, ha]
      field_simp [hL.ne', hm.ne']
      ring_nf
      simp
    rw [hEq]
    have h₁ : N / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith only [hmHalf])
    have h₂ : (k : ℝ) / L ≤ 4 := (div_le_iff₀ hL).mpr (by linarith only [hk])
    apply div_le_div_of_nonneg_right _ hL.le
    calc
      _ ≤ (κ ^ 2 * 2) * 4 := mul_le_mul
        (mul_le_mul_of_nonneg_left h₁ (sq_nonneg κ)) h₂ (by positivity) (by positivity)
      _ = _ := by ring
  have hID : x * (x - activationRetainedThreshold n k x a) - κ * (k : ℝ) / L =
      (κ * (k : ℝ) / L) * (Real.sqrt N / Real.sqrt m - 1) - x ^ 2 * (Real.sqrt (1 + w) - 1) := by
    have hLin : x * ((k : ℝ) * a / Real.sqrt m) = (κ * (k : ℝ) / L) * (Real.sqrt N / Real.sqrt m) := by
      have hh : x * a = κ * Real.sqrt N / L := (eq_div_iff hL.ne').mpr hBal
      calc
        _ = (x * a) * ((k : ℝ) / Real.sqrt m) := by ring
        _ = _ := by rw [hh]; ring
    change x * (x - (x * Real.sqrt (1 + w) - (k : ℝ) * a / Real.sqrt m)) - _ = _
    calc
      _ = x * ((k : ℝ) * a / Real.sqrt m) - x ^ 2 * (Real.sqrt (1 + w) - 1) - κ * (k : ℝ) / L := by ring
      _ = _ := by rw [hLin]; ring
  rw [hID]
  calc
    _ ≤ (κ * (k : ℝ) / L) * (Real.sqrt N / Real.sqrt m - 1) + x ^ 2 * (Real.sqrt (1 + w) - 1) := by
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (mul_nonneg (by positivity) hRatio₀), abs_of_nonneg (mul_nonneg (sq_nonneg x) hSqrt₀)])
    _ ≤ (4 * κ) * (8 * (L / N)) + 8 * κ ^ 2 / L := by
      apply add_le_add _ ((mul_le_mul_of_nonneg_left hSqrt (sq_nonneg x)).trans hwBound)
      exact mul_le_mul ((div_le_iff₀ hL).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hk hκ]))
        hRatio hRatio₀ (by positivity)
    _ = _ := by ring

/-- The threshold expansion at the square root of the activation level. -/
theorem activationRetainedThreshold_scaled_error_le {n k : ℕ} {L a κ : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hk : (k : ℝ) ≤ 4 * L) (hn : 8 * L ≤ (n : ℝ))
    (hBalance : Real.sqrt L * a * L / Real.sqrt (n : ℝ) = κ) :
    |Real.sqrt L * (Real.sqrt L - activationRetainedThreshold n k (Real.sqrt L) a) - κ * (k : ℝ) / L| ≤
      32 * κ * (L / (n : ℝ)) + 8 * κ ^ 2 / L :=
  activationRetainedThreshold_scaled_error_le_at_threshold (Real.sqrt_pos.mpr hL) hL hκ hk hn hBalance

/-- The pinned log-tail estimate gives a scalar relative Gaussian comparison
along any filter where its linear and fourth-order remainders vanish. -/
theorem tendsto_familyRademacherUpperTail_ratio {I : Type*} {l : Filter I} {m : I → ℕ} {y : I → ℝ}
    (hm : ∀ᶠ i in l, 1 ≤ m i) (hy : ∀ᶠ i in l, 0 ≤ y i)
    (hLin : Tendsto (fun i => (1 + y i) / Real.sqrt (m i : ℝ)) l (𝓝 0))
    (hQuartic : Tendsto (fun i => y i ^ 4 / (m i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => familyRademacherUpperTail (m i) (y i) / standardNormalUpperTail (y i)) l (𝓝 1) := by
  let R i := familyRademacherUpperTail (m i) (y i) / standardNormalUpperTail (y i)
  have hs := (hLin.const_mul moderateTailSmallConstant)
  rw [mul_zero] at hs
  have hs' := hs.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  have hTail : ∀ᶠ i in l, 0 < R i ∧ |Real.log (R i)| ≤
      moderateTailRemainderConstant * ((1 + y i) / Real.sqrt (m i : ℝ) + y i ^ 4 / (m i : ℝ)) := by
    filter_upwards [hm, hy, hs'] with i hmi hyi hsi
    have hh := familyRademacher_log_tail hmi hyi
      (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hsi)
    exact ⟨div_pos hh.1 (standardNormalUpperTail_pos _), hh.2⟩
  have hBound := (hLin.add hQuartic).const_mul moderateTailRemainderConstant
  rw [add_zero, mul_zero] at hBound
  have hLog : Tendsto (fun i => Real.log (R i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hBound
    filter_upwards [hTail] with i hi
    simpa only [Real.norm_eq_abs] using hi.2
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hLog
  rw [Real.exp_zero] at hExp
  refine hExp.congr' ?_
  filter_upwards [hTail] with i hi
  exact Real.exp_log hi.1

private def typicalActivations (L : ℕ → ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p | (p.2 : ℝ) ≤ 4 * L p.1}

private theorem tendsto_typicalActivations_fst (L : ℕ → ℝ) :
    Tendsto Prod.fst (typicalActivations L) atTop := tendsto_comap.mono_left inf_le_left

private theorem eventually_typicalActivations_count (L : ℕ → ℝ) :
    ∀ᶠ p in typicalActivations L, (p.2 : ℝ) ≤ 4 * L p.1 := by
  rw [typicalActivations, eventually_inf_principal]
  exact Eventually.of_forall fun _ h => h

private theorem eventually_typicalActivations_iff {L : ℕ → ℝ} {P : (ℕ × ℕ) → Prop} :
    (∀ᶠ p in typicalActivations L, P p) ↔
      ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n → P (n, k) := by
  rw [typicalActivations, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with n hn
    exact fun k hk => hn (n, k) rfl hk
  · intro h
    filter_upwards [h] with n hn
    rintro ⟨j, k⟩ (rfl : j = n) hk
    exact hn k hk

/-- Uniform scalar tail comparison at the activation threshold. The scale
hypotheses include both the finite-envelope power and the bounded example. -/
theorem eventually_activation_retained_tail_ratio_at_threshold {L a level : ℕ → ℝ} {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hL : Tendsto L atTop atTop) (hLevel : Tendsto level atTop atTop)
    (hCut : ∀ᶠ n in atTop, level n ^ 2 ≤ L n)
    (hLn : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0))
    (hLsq : Tendsto (fun n => L n ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hBalance : ∀ᶠ n in atTop, level n * a n * L n / Real.sqrt (n : ℝ) = κ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |familyRademacherUpperTail (n - k) (activationRetainedThreshold n k (level n) (a n)) /
        normalSurvival (level n) - Real.exp (κ * (k : ℝ) / L n)| ≤ ε := by
  let F := typicalActivations L
  let N (p : ℕ × ℕ) : ℝ := p.1
  let m (p : ℕ × ℕ) := p.1 - p.2
  let x (p : ℕ × ℕ) := level p.1
  let y (p : ℕ × ℕ) := activationRetainedThreshold p.1 p.2 (x p) (a p.1)
  let b (p : ℕ × ℕ) := κ * (p.2 : ℝ) / L p.1
  let δ (p : ℕ × ℕ) := x p - y p
  let err (p : ℕ × ℕ) := x p * δ p - b p
  have hF : Tendsto Prod.fst F atTop := tendsto_typicalActivations_fst L
  have hN : Tendsto N F atTop := tendsto_natCast_atTop_atTop.comp hF
  have hL' : Tendsto (fun p : ℕ × ℕ => L p.1) F atTop := hL.comp hF
  have hx : Tendsto x F atTop := hLevel.comp hF
  have hNpos := hN.eventually_gt_atTop (0 : ℝ)
  have hLpos := hL'.eventually_gt_atTop (0 : ℝ)
  have hk := eventually_typicalActivations_count L
  have hRate : Tendsto (fun p : ℕ × ℕ => L p.1 / N p) F (𝓝 0) := hLn.comp hF
  have hBig : ∀ᶠ p : ℕ × ℕ in F, 8 * L p.1 ≤ N p := by
    filter_upwards [hNpos, hRate.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)] with p hn hp
    have hh := (div_le_iff₀ hn).mp hp
    linarith only [hh]
  have hmk : ∀ᶠ p : ℕ × ℕ in F, p.2 < p.1 := by
    filter_upwards [hLpos, hk, hBig] with p hp hkp hn
    exact_mod_cast (show (p.2 : ℝ) < (p.1 : ℝ) by dsimp [N] at hn; linarith only [hp, hkp, hn])
  have hm₁ : ∀ᶠ p in F, 1 ≤ m p := hmk.mono fun _ h => Nat.sub_pos_of_lt h
  have hErrBd : ∀ᶠ p in F, |err p| ≤ 32 * κ * (L p.1 / N p) + 8 * κ ^ 2 / L p.1 := by
    filter_upwards [hLpos, hx.eventually_gt_atTop 0, hk, hBig, hF.eventually hBalance] with p hp hxp hkp hn hb
    exact activationRetainedThreshold_scaled_error_le_at_threshold hxp hp hκ hkp hn hb
  have hErr : Tendsto err F (𝓝 0) := by
    apply squeeze_zero_norm' (hErrBd.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
    have hInv := hL'.inv_tendsto_atTop.const_mul (8 * κ ^ 2)
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using (hRate.const_mul (32 * κ)).add hInv
  have hb : ∀ᶠ p in F, 0 ≤ b p ∧ b p ≤ 4 * κ := by
    filter_upwards [hLpos, hk] with p hl hk
    exact ⟨by dsimp [b]; positivity, (div_le_iff₀ hl).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hk hκ])⟩
  have hXδ : ∀ᶠ p in F, |x p * δ p| ≤ 1 + 4 * κ := by
    have h := ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp hErr)
    rw [abs_zero] at h
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 by norm_num), hb] with p hp hb
    have hp' : |err p| ≤ 1 := hp
    calc
      _ = |err p + b p| := by dsimp [err]; rw [sub_add_cancel]
      _ ≤ |err p| + |b p| := abs_add _ _
      _ ≤ _ := by rw [abs_of_nonneg hb.1]; exact add_le_add hp' hb.2
  have hδ : Tendsto δ F (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun p => (1 + 4 * κ) / x p) F (𝓝 0) by
      simpa only [div_eq_mul_inv, mul_zero] using hx.inv_tendsto_atTop.const_mul (1 + 4 * κ))
    filter_upwards [hx.eventually_gt_atTop 0, hXδ] with p hp h
    rw [Real.norm_eq_abs, le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, mul_comm]
    exact h
  have hyx : Tendsto (fun p => y p / x p) F (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ.mul hx.inv_tendsto_atTop)
    simp only [zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with p hp
    dsimp only [Pi.inv_apply, δ]
    field_simp [hp.ne']
  have hy : Tendsto y F atTop := by
    refine (hx.atTop_mul_pos zero_lt_one hyx).congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with p hp
    field_simp [hp.ne']
  have hmRatio : Tendsto (fun p => (m p : ℝ) / N p) F (𝓝 1) := by
    have hkn : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / N p) F (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun p => 4 * (L p.1 / N p)) F (𝓝 0) by
        simpa only [mul_zero] using hRate.const_mul 4)
      filter_upwards [hk, hNpos] with p hp hn
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hp hn.le
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hkn
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hmk, hNpos] with p hp hn
    dsimp only [m, N]
    rw [Nat.cast_sub hp.le, sub_div, div_self hn.ne']
  have hM : Tendsto (fun p => (m p : ℝ)) F atTop := by
    refine (hN.atTop_mul_pos zero_lt_one hmRatio).congr' ?_
    filter_upwards [hNpos] with p hp
    field_simp [hp.ne']
  have hMroot : Tendsto (fun p => Real.sqrt (m p : ℝ)) F atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_apply] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hM
  have hXroot : Tendsto (fun p => x p / Real.sqrt (m p : ℝ)) F (𝓝 0) := by
    have h := hRate.sqrt.div hmRatio.sqrt (by simp)
    simp only [Real.sqrt_zero, Real.sqrt_one, zero_div] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [hLpos, hNpos, hm₁, hx.eventually_gt_atTop 0, hF.eventually hCut]
      with p hl hn hm hp hc
    have hS : x p ≤ Real.sqrt (L p.1) := Real.le_sqrt_of_sq_le hc
    change ‖x p / Real.sqrt (m p : ℝ)‖ ≤ Real.sqrt (L p.1 / N p) /
      Real.sqrt ((m p : ℝ) / N p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_div hl.le _,
      Real.sqrt_div (Nat.cast_nonneg _) _, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hn).ne']
    exact div_le_div_of_nonneg_right hS (Real.sqrt_nonneg _)
  have hYroot : Tendsto (fun p => y p / Real.sqrt (m p : ℝ)) F (𝓝 0) := by
    have h := hyx.mul hXroot
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with p hp
    field_simp [hp.ne']
  have hLin : Tendsto (fun p => (1 + y p) / Real.sqrt (m p : ℝ)) F (𝓝 0) := by
    have h := hMroot.inv_tendsto_atTop.add hYroot
    rw [zero_add] at h
    apply h.congr
    intro p
    dsimp only [Pi.inv_apply]
    rw [add_div, one_div]
  have hXQuart : Tendsto (fun p => x p ^ 4 / (m p : ℝ)) F (𝓝 0) := by
    have h := (hLsq.comp hF).div hmRatio one_ne_zero
    simp only [zero_div] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [hNpos, hm₁, hF.eventually hCut] with p hn hm hc
    have hPow := pow_le_pow_left₀ (sq_nonneg (x p)) hc 2
    rw [← pow_mul] at hPow
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change x p ^ 4 / (m p : ℝ) ≤ (L p.1 ^ 2 / N p) / ((m p : ℝ) / N p)
    rw [div_div_div_cancel_right₀ hn.ne']
    exact div_le_div_of_nonneg_right hPow (Nat.cast_nonneg _)
  have hQuart : Tendsto (fun p => y p ^ 4 / (m p : ℝ)) F (𝓝 0) := by
    have h := (hyx.pow 4).mul hXQuart
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with p hp
    rw [div_pow]
    field_simp [hp.ne']
  have hRad := tendsto_familyRademacherUpperTail_ratio hm₁
    ((hy.eventually_gt_atTop 0).mono fun _ h => h.le) hLin hQuart
  have hW := tendsto_normalWeightedTail_ratio hy hx hyx
  let z (p : ℕ × ℕ) := (x p ^ 2 - y p ^ 2) / 2 - b p
  have hz : Tendsto z F (𝓝 0) := by
    have h := hErr.sub ((hδ.pow 2).div_const 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] at h
    refine h.congr ?_
    intro p
    dsimp only [z, err, δ]
    ring
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hz
  rw [Real.exp_zero] at hExp
  let S (p : ℕ × ℕ) := (familyRademacherUpperTail (m p) (y p) / standardNormalUpperTail (y p)) *
    (normalWeightedTail (y p) / normalWeightedTail (x p)) * Real.exp (z p)
  have hS : Tendsto S F (𝓝 1) := by
    simpa only [S, Function.comp_apply, mul_one] using (hRad.mul hW).mul hExp
  have hS' : Tendsto (fun p => |S p - 1|) F (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (continuous_abs.continuousAt.tendsto.comp (hS.sub_const 1))
  have hExact (p : ℕ × ℕ) : familyRademacherUpperTail (m p) (y p) / normalSurvival (x p) =
      Real.exp (b p) * S p := by
    have hpY := (standardNormalUpperTail_pos (y p)).ne'
    have hpX := (standardNormalUpperTail_pos (x p)).ne'
    have hW₀ := (normalWeightedTail_pos (x p)).ne'
    change familyRademacherUpperTail (m p) (y p) / standardNormalUpperTail (x p) = _
    have hGauss : standardNormalUpperTail (y p) / standardNormalUpperTail (x p) =
        normalWeightedTail (y p) / normalWeightedTail (x p) * Real.exp (b p + z p) := by
      rw [standardNormalUpperTail_eq_exp_mul_weighted, standardNormalUpperTail_eq_exp_mul_weighted,
        mul_div_mul_comm, ← Real.exp_sub]
      rw [mul_comm]
      congr 2
      dsimp only [z]
      ring
    rw [show familyRademacherUpperTail (m p) (y p) / standardNormalUpperTail (x p) =
      (familyRademacherUpperTail (m p) (y p) / standardNormalUpperTail (y p)) *
        (standardNormalUpperTail (y p) / standardNormalUpperTail (x p)) by field_simp [hpY, hpX]]
    rw [hGauss, Real.exp_add]
    dsimp only [S]
    ring
  suffices hFinal : ∀ᶠ p in F,
      |familyRademacherUpperTail (m p) (y p) / normalSurvival (x p) - Real.exp (b p)| ≤ ε from
    (eventually_typicalActivations_iff (L := L)).mp hFinal
  filter_upwards [hb, hS'.eventually_le_const (div_pos hε (Real.exp_pos (4 * κ)))] with p hbp hp
  rw [hExact p, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (Real.exp_le_exp.mpr hbp.2) hp (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by
    field_simp)

/-- Uniform scalar comparison at the square root of the activation level. -/
theorem eventually_activation_retained_tail_ratio {L a : ℕ → ℝ} {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hL : Tendsto L atTop atTop)
    (hLn : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0))
    (hLsq : Tendsto (fun n => L n ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hBalance : ∀ᶠ n in atTop, Real.sqrt (L n) * a n * L n / Real.sqrt (n : ℝ) = κ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |familyRademacherUpperTail (n - k) (activationRetainedThreshold n k (Real.sqrt (L n)) (a n)) /
        normalSurvival (Real.sqrt (L n)) - Real.exp (κ * (k : ℝ) / L n)| ≤ ε := by
  have hx : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_apply] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL
  have hCut : ∀ᶠ n in atTop, (Real.sqrt (L n)) ^ 2 ≤ L n := by
    filter_upwards [hL.eventually_ge_atTop 0] with n hn
    exact (Real.sq_sqrt hn).le
  exact eventually_activation_retained_tail_ratio_at_threshold hκ hε hL hx hCut hLn hLsq hBalance

private theorem activationPowerScale_limits {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ β / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) ^ β) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · exact (tendsto_rpow_atTop hβ).comp hn
  · constructor
    · have h := (tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith only [hβ'])).comp hn
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
      have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
      change (n : ℝ) ^ (-(1 - β)) = (n : ℝ) ^ β / (n : ℝ)
      rw [show -(1 - β) = β - 1 by ring, Real.rpow_sub hn₀, Real.rpow_one]
    · have h := (tendsto_rpow_neg_atTop (show 0 < 1 - β * 2 by linarith only [hβ'])).comp hn
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
      have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
      change (n : ℝ) ^ (-(1 - β * 2)) = ((n : ℝ) ^ β) ^ 2 / (n : ℝ)
      rw [show -(1 - β * 2) = β * 2 - 1 by ring, Real.rpow_sub hn₀, Real.rpow_one,
        ← Real.rpow_two ((n : ℝ) ^ β), ← Real.rpow_mul hn₀.le]

/-- The exact finite-moment parameters of the paper satisfy the uniform
scalar comparison, with the leading factor `exp (κ k / L)`. -/
theorem eventually_activationSharpness_retained_tail_ratio {q κ ε : ℝ}
    (hq : 2 < q) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let a := fun n : ℕ => κ * (activationSharpnessProbability n q).toReal ^ (-(1 / q))
    ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |familyRademacherUpperTail (n - k) (activationRetainedThreshold n k (Real.sqrt (L n)) (a n)) /
        normalSurvival (Real.sqrt (L n)) - Real.exp (κ * (k : ℝ) / L n)| ≤ ε := by
  intro L a
  have hden : 0 < 3 * q - 2 := by linarith only [hq]
  have hβ : 0 < activationSharpnessExponent q := div_pos (sub_pos.mpr hq) hden
  have hβ' : activationSharpnessExponent q < 1 / 2 := (div_lt_iff₀ hden).mpr (by linarith only [hq])
  obtain ⟨hL, hRatio, hSq⟩ := activationPowerScale_limits hβ hβ'
  apply eventually_activation_retained_tail_ratio hκ hε hL hRatio hSq
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact activationSharpness_threshold_balance hn hq κ

/-- The symmetric bounded example uses the same tail comparison at the
boundary point `x = n^(1/6)`. -/
theorem eventually_activationBounded_retained_tail_ratio {ε : ℝ} (hε : 0 < ε) :
    let L := fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)
    ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |familyRademacherUpperTail (n - k) (activationRetainedThreshold n k (Real.sqrt (L n)) 1) /
        normalSurvival (Real.sqrt (L n)) - Real.exp ((k : ℝ) / L n)| ≤ ε := by
  intro L
  obtain ⟨hL, hRatio, hSq⟩ := activationPowerScale_limits
    (show (0 : ℝ) < 1 / 3 by norm_num) (by norm_num)
  have hBalance : ∀ᶠ n : ℕ in atTop, Real.sqrt (L n) * (1 : ℝ) * L n / Real.sqrt (n : ℝ) = 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ := (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    dsimp only [L]
    rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀, Real.sqrt_eq_rpow,
      ← Real.rpow_sub hn₀]
    norm_num
  simpa only [one_mul] using eventually_activation_retained_tail_ratio zero_le_one hε hL hRatio hSq hBalance

/-- The logarithmically reduced sub-Weibull threshold has the same uniform
sampling comparison. -/
theorem eventually_activationWeibull_retained_tail_ratio {γ κ ε : ℝ}
    (hγ : 1 ≤ γ) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    let L := fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ) ^ (2 / γ)) ^ (1 / 3 : ℝ)
    let a := fun n : ℕ => κ * Real.log (n : ℝ) ^ (1 / γ)
    ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |familyRademacherUpperTail (n - k) (activationRetainedThreshold n k (Real.sqrt (L n)) (a n)) /
        normalSurvival (Real.sqrt (L n)) - Real.exp (κ * (k : ℝ) / L n)| ≤ ε := by
  intro L a
  let D (n : ℕ) := Real.log (n : ℝ) ^ (2 / γ)
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have ht : (0 : ℝ) < 2 / γ := by positivity
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  have hD : ∀ᶠ n in atTop, 1 ≤ D n := hLog.mono fun _ h => Real.one_le_rpow h ht.le
  have hDiv : Tendsto (fun n => D n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [D, Function.comp_apply, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (2 / γ) (s := 1) zero_lt_one).comp_tendsto hNat).tendsto_div_nhds_zero
  have hPos : ∀ᶠ n : ℕ in atTop, (D n / (n : ℝ)) ∈ Ioi 0 := by
    filter_upwards [hD, eventually_gt_atTop (0 : ℕ)] with n hd hn
    exact div_pos (zero_lt_one.trans_le hd) (Nat.cast_pos.mpr hn)
  have hBase : Tendsto (fun n : ℕ => (n : ℝ) / D n) atTop atTop := by
    have hWithin : Tendsto (fun n => D n / (n : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hDiv, hPos⟩
    refine (tendsto_inv_nhdsGT_zero.comp hWithin).congr ?_
    intro n
    change (D n / (n : ℝ))⁻¹ = _
    exact inv_div _ _
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hBase
  have hBound : ∀ᶠ n : ℕ in atTop, 0 ≤ L n ∧ L n ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    filter_upwards [hD] with n hd
    exact ⟨Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hd)) _,
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hd))
        (div_le_self (Nat.cast_nonneg _) hd) (by norm_num)⟩
  obtain ⟨_, hPow, hPowSq⟩ := activationPowerScale_limits
    (show (0 : ℝ) < 1 / 3 by norm_num) (by norm_num)
  have hRatio : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hPow
    filter_upwards [hBound] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn.1 (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg _)
  have hSq : Tendsto (fun n => L n ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hPowSq
    filter_upwards [hBound] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn.1 hn.2 2) (Nat.cast_nonneg _)
  have hBalance : ∀ᶠ n : ℕ in atTop, Real.sqrt (L n) * a n * L n / Real.sqrt (n : ℝ) = κ := by
    filter_upwards [hLog, hD, eventually_gt_atTop (0 : ℕ)] with n hl hd hn
    have hl₀ : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hl
    have hd₀ := zero_lt_one.trans_le hd
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h₀ : 0 < (n : ℝ) / D n := div_pos hn₀ hd₀
    have hL₀ : 0 < L n := Real.rpow_pos_of_pos h₀ _
    have hRootD : Real.sqrt (D n) = Real.log (n : ℝ) ^ (1 / γ) := by
      dsimp only [D]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl₀.le]
      congr 1
      ring
    have hRootL : Real.sqrt (L n) * L n = Real.sqrt ((n : ℝ) / D n) := by
      calc
        _ = (L n) ^ ((1 / 2 : ℝ) + 1) := by
          rw [Real.rpow_add hL₀, ← Real.sqrt_eq_rpow, Real.rpow_one]
        _ = _ := by
          change (((n : ℝ) / D n) ^ (1 / 3 : ℝ)) ^ ((1 / 2 : ℝ) + 1) = _
          rw [← Real.rpow_mul h₀.le, Real.sqrt_eq_rpow]
          norm_num
    calc
      _ = κ * (Real.sqrt (L n) * L n) * Real.sqrt (D n) / Real.sqrt (n : ℝ) := by
        rw [hRootD]
        dsimp only [a]
        ring
      _ = _ := by
        rw [hRootL, Real.sqrt_div hn₀.le]
        field_simp [(Real.sqrt_pos.mpr hd₀).ne', (Real.sqrt_pos.mpr hn₀).ne']
  exact eventually_activation_retained_tail_ratio hκ hε hL hRatio hSq hBalance

end ModerateDeviations
