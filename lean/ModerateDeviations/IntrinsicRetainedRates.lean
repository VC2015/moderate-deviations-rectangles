import ModerateDeviations.IntrinsicRetainedMoments

/-! Deterministic rate absorption for the intrinsic multiplier comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

universe u

noncomputable section

private theorem intrinsicRate_lower_bounds {n : ℕ} (hn : 0 < n) {a s v : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hv : 1 ≤ v) :
    s / Real.sqrt (n : ℝ) ≤ intrinsicRetainedEmpiricalRate n a s v ∧
    dimensionLog n ^ a / Real.sqrt (n : ℝ) ≤ intrinsicRetainedEmpiricalRate n a s v := by
  let ℓ := dimensionLog n
  have hℓ : 1 ≤ ℓ := log_exp_mul_nat_ge_one hn
  have hv₁ : 1 ≤ Real.sqrt v := by simpa using Real.sqrt_le_sqrt hv
  have hPower := Real.one_le_rpow hℓ ha
  have hNum : 0 ≤ s + Real.sqrt v := by positivity
  have hTail : 0 ≤ ℓ ^ (2 * a) * (s ^ 2 * ℓ + v) / (n : ℝ) := by positivity
  constructor
  · change s / Real.sqrt (n : ℝ) ≤ ℓ ^ a * (s + Real.sqrt v) / Real.sqrt (n : ℝ) + _
    refine (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right hTail)
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_mul_of_one_le_left hNum hPower)
  · change ℓ ^ a / Real.sqrt (n : ℝ) ≤ ℓ ^ a * (s + Real.sqrt v) / Real.sqrt (n : ℝ) + _
    refine (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right hTail)
    exact le_mul_of_one_le_right (by positivity) (by linarith)

private theorem intrinsicRate_shift_le {n : ℕ} (hn : 0 < n) {a s v M : ℝ}
    (hs : 0 ≤ s) (hv : 1 ≤ v) (hM : 1 ≤ M) :
    intrinsicRetainedEmpiricalRate n a s (v + Real.log M) ≤
      (1 + Real.log M) * intrinsicRetainedEmpiricalRate n a s v := by
  let ℓ := dimensionLog n
  let q := Real.sqrt (n : ℝ)
  let L := 1 + Real.log M
  have hLog := Real.log_nonneg hM
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hℓ : 1 ≤ ℓ := log_exp_mul_nat_ge_one hn
  have hV : v + Real.log M ≤ L * v := by
    dsimp [L]
    nlinarith only [mul_nonneg hLog (sub_nonneg.mpr hv)]
  have hV₀ : 0 ≤ v + Real.log M := by linarith
  have hSqrt : Real.sqrt (v + Real.log M) ≤ L * Real.sqrt v := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hV₀, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ v)]
    exact hV.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (L - 1)]) (by linarith))
  have hTop : s + Real.sqrt (v + Real.log M) ≤ L * (s + Real.sqrt v) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hs hL) hSqrt
  have hBottom : s^2 * ℓ + (v + Real.log M) ≤ L * (s^2 * ℓ + v) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hL) hV
  change ℓ^a * (s + Real.sqrt (v + Real.log M)) / q +
    ℓ^(2*a) * (s^2*ℓ + (v + Real.log M)) / (n : ℝ) ≤ _
  calc
    _ ≤ ℓ^a * (L * (s + Real.sqrt v)) / q + ℓ^(2*a) * (L * (s^2*ℓ + v)) / (n : ℝ) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTop (by positivity)) (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBottom (by positivity)) (Nat.cast_nonneg n))
    _ = _ := by unfold intrinsicRetainedEmpiricalRate q ℓ L; ring

private theorem intrinsicRowRadius_log_bound {n : ℕ} (hn : 0 < n) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) :
    intrinsicRepresentativeRowRadius n K a ≤
      (2 * (K * contrastLogScaleConstant a * (2 : ℝ)^a)) * (dimensionLog n ^ a / (n : ℝ)^2) := by
  let x := (n : ℝ)
  let e := Real.exp 1
  let ℓ := dimensionLog n
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from hn)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have he : 2 ≤ e := (show (2 : ℝ) = 1 + 1 by norm_num).trans_le (Real.add_one_le_exp 1)
  have he₀ : 0 < e := Real.exp_pos _
  have hArg : e + x^2 ≤ (e*x)^2 := by
    calc
      _ ≤ (e + 1) * x^2 := by
        have hxSq : 1 ≤ x^2 := by simpa using (pow_le_pow_left₀ zero_le_one hx 2)
        nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr hxSq)]
      _ ≤ e^2 * x^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [he, mul_nonneg he₀.le (sub_nonneg.mpr he)]
      _ = _ := by ring
  have hLog : Real.log (e + x^2) ≤ 2 * ℓ := by
    have h := Real.log_le_log (by positivity : 0 < e + x^2) hArg
    rw [Real.log_pow] at h
    exact h
  change 2 * (K * contrastLogScaleConstant a * ((1 / x^2) *
    Real.log (e + 1 / (1 / x^2)) ^ a)) ≤ _
  rw [one_div_one_div]
  have hPow : Real.log (e + x^2) ^ a ≤ (2 : ℝ)^a * ℓ^a := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by
      exact zero_le_one.trans (log_exp_mul_nat_ge_one hn))]
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith only [he, sq_nonneg x])) hLog ha
  have hR := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow
    (show 0 ≤ 1/x^2 by positivity))
    (show 0 ≤ 2 * (K * contrastLogScaleConstant a) by unfold contrastLogScaleConstant; positivity)
  convert hR using 1 <;> ring

/-- At the manuscript's confidence level, the replicated restoration charges
exactly `2 exp(-2) / n²` for the two coupling failures. -/
theorem intrinsicRestorationConfidence_failure_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    2 * (k : ℝ) * Real.exp (-intrinsicRestorationConfidence n k) =
      2 * Real.exp (-2) / (n : ℝ) ^ 2 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold intrinsicRestorationConfidence dimensionLog
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (k : ℝ)), Real.exp_log hk',
    show -(2 * Real.log (Real.exp 1 * (n : ℝ))) = -((2 : ℕ) * Real.log (Real.exp 1 * n)) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_neg (2 : ℝ)]
  rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  field_simp [hn'.ne', hk'.ne', Real.exp_ne_zero 1]
  rw [← show Real.exp 1 ^ 2 = Real.exp 2 by rw [← Real.exp_nat_mul]; norm_num]
  ring

private theorem width_for_intrinsic_rates {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d)
    (hUnit : ∀ j, (P * P.transpose) j j = 1) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    1 / 2 ≤ tailAdjustedWidth (gaussianMaximumMean P) α ∧
    2 * Real.log (1/α) ≤ (tailAdjustedWidth (gaussianMaximumMean P) α)^2 := by
  have hLog : 0 ≤ Real.log (1/α) := Real.log_nonneg (by
    apply (le_div_iff₀ hα).mpr
    simpa using hα₁)
  have hG : 1 / 2 ≤ gaussianMaximumMean P := by
    refine (le_trans ?_ (sqrt_two_div_pi_le_gaussianMaximumMean hd P hUnit))
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    apply (le_div_iff₀ Real.pi_pos).mpr
    nlinarith only [Real.pi_lt_four]
  have hW : Real.sqrt (2 * Real.log (1/α)) ≤ tailAdjustedWidth (gaussianMaximumMean P) α :=
    le_add_of_nonneg_left (by linarith)
  exact ⟨hG.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)), by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (1/α))] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hW 2⟩

/-- The complete deterministic restoration budget is absorbed by a constant
times the original squared tail width and the printed empirical rate. -/
theorem intrinsicMultiplierRestoration_printedRate_absorption {K a C M G : ℝ}
    (hK : 1 ≤ K) (ha : 0 ≤ a) (hC : 0 < C) (hM : 1 ≤ M) (hG : 0 ≤ G) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ {n d k : ℕ}, 0 < n → 0 < d → 0 < k →
        ∀ (P : Matrix (Fin d) (Fin d) ℝ), (∀ j, (P * P.transpose) j j = 1) →
        ∀ {α u : ℝ}, 0 < α → α ≤ 1 → 1 ≤ u → (k : ℝ) ≤ 1 / α →
      let s := standardizedSignedContrastWidth P
      let η := intrinsicRetainedEmpiricalRate n a s u
      let w := tailAdjustedWidth (gaussianMaximumMean P) α
      let τS := intrinsicRepresentativeRowRadius n K a
      let δ := intrinsicRetainedContrastRadius n a s u C M
      let r := intrinsicMultiplierRestorationError (n := n) P k τS (1 / (n : ℝ)^2)
        (intrinsicRestorationConfidence n k) (G * w^2 * δ) δ w
      w^2 * η ≤ c → τS + δ ≤ 1/2 ∧ r ≤ 1/8 ∧ r ≤ L * (w^2 * η) := by
  let A := M * C * (1 + Real.log M)
  let V := A + A^2
  let R := 2 * (K * contrastLogScaleConstant a * (2 : ℝ)^a)
  let H := 6 * R + 36 * GenericChaining.gaussianMajorizingConstant + 84
  let L := 8 + 4 * H + 2 * gaussianRectangleMultiplicativeConstant * (R + V) + G * V
  let den := 1 + L + R + V
  let c := min (1 / 4 : ℝ) (1 / (8 * den))
  have hLogM := Real.log_nonneg hM
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hR : 0 ≤ R := by dsimp [R, contrastLogScaleConstant]; positivity
  have hMajor := GenericChaining.gaussianMajorizingConstant_pos
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hComp : 0 ≤ gaussianRectangleMultiplicativeConstant := by
    unfold gaussianRectangleMultiplicativeConstant multiplicativeThresholdHazardConstant
    positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hDen : 0 < den := by dsimp [den]; positivity
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c,L,hc,hL,?_⟩
  intro n d k hn hd hk P hUnit α u hα hα₁ hu hkα s η w τS δ r hSmall
  let x := (n : ℝ)
  let q := Real.sqrt x
  let ℓ := dimensionLog n
  let τ := 1 / x ^ 2
  let v := intrinsicRestorationConfidence n k
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from hn)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq : 0 < q := Real.sqrt_pos.mpr hx₀
  have hq₁ : 1 ≤ q := by dsimp [q]; simpa using Real.sqrt_le_sqrt hx
  have hqX : q ≤ x := (Real.sqrt_le_iff).mpr ⟨hx₀.le, by nlinarith⟩
  have hℓ : 1 ≤ ℓ := log_exp_mul_nat_ge_one hn
  have hℓX : ℓ ≤ x := by
    dsimp [ℓ, dimensionLog]
    rw [Real.log_mul (Real.exp_ne_zero _) hx₀.ne', Real.log_exp]
    linarith only [Real.log_le_sub_one_of_pos hx₀]
  have hs : 0 ≤ s := GenericChaining.gaussianWidth_nonneg _
  have hη : 0 ≤ η := by dsimp [η, intrinsicRetainedEmpiricalRate]; positivity
  have hPower := Real.one_le_rpow hℓ ha
  have hLower := intrinsicRate_lower_bounds hn ha hs hu
  have hS : s / q ≤ η := hLower.1
  have hQ : 1 / q ≤ η :=
    (div_le_div_of_nonneg_right hPower hq.le).trans hLower.2
  have hW := width_for_intrinsic_rates P hd hUnit hα hα₁
  have hw : 1 / 2 ≤ w := hW.1
  have hw₀ : 0 ≤ w := by linarith
  have hwSq : 1 / 4 ≤ w ^ 2 := by
    rw [← show (1 / 2 : ℝ)^2 = 1/4 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) hw 2
  have hηOne : η ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_right hwSq hη).trans (hSmall.trans (min_le_left _ _))
    linarith only [hh]
  have hWQ : w ^ 2 ≤ q := by
    have hDiv : w^2 / q ≤ 1 := by
      calc
        _ = w ^ 2 * (1/q) := by ring
        _ ≤ w ^ 2 * η := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
        _ ≤ c := hSmall
        _ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    simpa only [one_mul] using (div_le_iff₀ hq).mp hDiv
  have hLogK := Real.log_le_log (Nat.cast_pos.mpr hk) hkα
  have hVx : v ≤ 3*x := by
    have hwLog := hW.2
    change 2 * Real.log (1 / α) ≤ w^2 at hwLog
    dsimp [v, intrinsicRestorationConfidence]
    change Real.log (k : ℝ) + 2 * ℓ ≤ 3 * x
    linarith only [hLogK, hwLog, hWQ, hqX, hℓX, hx]
  have hv₀ : 0 ≤ v := by
    have hLogK₀ := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    change 0 ≤ Real.log (k : ℝ) + 2 * ℓ
    linarith only [hLogK₀, hℓ]
  have hSqrtV : Real.sqrt v ≤ 2*q := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hv₀, mul_pow, show q^2 = x from Real.sq_sqrt hx₀.le]
    linarith only [hVx,hx]
  have hSqrtN : Real.sqrt (2*x) ≤ 2*q := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, show q^2 = x from Real.sq_sqrt hx₀.le]
    linarith only [hx]
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτQ : τ * q ≤ 1 / q := by
    change 1 / x^2 * q ≤ 1 / q
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_div_iff₀ (by positivity : 0 < x^2) hq).mpr
    rw [← pow_two, show q^2 = x from Real.sq_sqrt hx₀.le, one_mul]
    nlinarith only [mul_nonneg hx₀.le (sub_nonneg.mpr hx)]
  have hτ₁ : τ ≤ 1 / q := (le_mul_of_one_le_right hτ hq₁).trans hτQ
  have hτS : 0 ≤ τS := by
    have hK₀ := zero_le_one.trans hK
    have hArg : 1 ≤ Real.exp 1 + 1 / τ := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans
      (le_add_of_nonneg_right (by positivity))
    have hh := Real.log_nonneg hArg
    change 0 ≤ 2 * (K * contrastLogScaleConstant a * (τ * Real.log (Real.exp 1 + 1 / τ)^a))
    unfold contrastLogScaleConstant
    positivity
  have hτSq : τS * q ≤ R * η := by
    have hh := intrinsicRowRadius_log_bound hn (zero_le_one.trans hK) ha
    change τS ≤ R * (ℓ^a / x^2) at hh
    calc
      _ ≤ (R * (ℓ^a / x^2)) * q := mul_le_mul_of_nonneg_right hh hq.le
      _ = R * (ℓ^a * (τ * q)) := by dsimp [τ]; ring
      _ ≤ R * (ℓ^a * (1 / q)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hτQ (by positivity)) hR
      _ = R * (ℓ^a / q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower.2 hR
  have hτSE : τS ≤ R * η := (le_mul_of_one_le_right hτS hq₁).trans hτSq
  have hδ : δ ≤ V * η := by
    let t := M * C * intrinsicRetainedEmpiricalRate n a s (u + Real.log M)
    have ht : 0 ≤ t := by
      have hM₀ := zero_le_one.trans hM
      unfold t intrinsicRetainedEmpiricalRate
      positivity
    have hT : t ≤ A * η := by
      calc
        _ ≤ M * C * ((1 + Real.log M) * η) := mul_le_mul_of_nonneg_left
          (intrinsicRate_shift_le (a := a) hn hs hu hM) (mul_nonneg (zero_le_one.trans hM) hC.le)
        _ = _ := by unfold A; ring
    have hηSq : η^2 ≤ η := by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hηOne)]
    change t + t^2 ≤ _
    calc
      _ ≤ A*η + (A*η)^2 := add_le_add hT (pow_le_pow_left₀ ht hT 2)
      _ ≤ A*η + A^2*η := by rw [mul_pow]; gcongr
      _ = _ := by unfold V; ring
  have hRestore : signedRestorationWidthRadius (n := n) P τS τ v ≤ H * η := by
    have hSW : τ * s ≤ η := (mul_le_mul_of_nonneg_right hτ₁ hs).trans (by
      rw [one_div_mul_eq_div]; exact hS)
    have hSQ : τ * q ≤ η := hτQ.trans hQ
    have hSBound : τS * (Real.sqrt (2*x) + 2 * Real.sqrt v) ≤ 6*R*η := by
      have hR₁ : Real.sqrt (2*x) + 2 * Real.sqrt v ≤ 6*q := by linarith only [hSqrtN,hSqrtV]
      have h := mul_le_mul_of_nonneg_left hR₁ hτS
      have hh := mul_le_mul_of_nonneg_left hτSq (by norm_num : (0 : ℝ) ≤ 6)
      linarith only [h, hh]
    have hGBound : τ * (36 * GenericChaining.gaussianMajorizingConstant * s + 42 * Real.sqrt v) ≤
        (36 * GenericChaining.gaussianMajorizingConstant + 84) * η := by
      have h := mul_le_mul_of_nonneg_left hSqrtV (show 0 ≤ 42 * τ by positivity)
      have h1 := mul_le_mul_of_nonneg_left hSW (show 0 ≤ 36 * GenericChaining.gaussianMajorizingConstant by positivity)
      have h2 := mul_le_mul_of_nonneg_left hSQ (by norm_num : (0 : ℝ) ≤ 84)
      linarith only [h,h1,h2]
    change τS * (Real.sqrt (2*x) + 2 * Real.sqrt v) +
      τ * (36 * GenericChaining.gaussianMajorizingConstant * s + 42 * Real.sqrt v) ≤ _
    unfold H
    linarith only [hSBound, hGBound]
  have hFail : 2 * (k : ℝ) * Real.exp (-v) ≤ 8 * (w^2 * η) := by
    change 2 * (k : ℝ) * Real.exp (-intrinsicRestorationConfidence n k) ≤ _
    rw [intrinsicRestorationConfidence_failure_eq hn hk]
    have hExp : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hτE := hτ₁.trans hQ
    have hWη := mul_le_mul_of_nonneg_right hwSq hη
    have h := mul_le_mul_of_nonneg_right hExp (show 0 ≤ 2 * τ by positivity)
    calc
      _ = Real.exp (-2) * (2 * τ) := by unfold τ x; ring
      _ ≤ 1 * (2 * τ) := h
      _ ≤ _ := by linarith only [hτE, hWη]
  have hShell : 2 * signedRestorationWidthRadius (n := n) P τS τ v * w ≤ 4 * H * (w^2 * η) := by
    have hWsq : w ≤ 2*w^2 := by nlinarith only [mul_nonneg hw₀ (show 0 ≤ 2*w - 1 by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hRestore (show 0 ≤ 2*w by positivity)
    have h2 := mul_le_mul_of_nonneg_left hWsq (show 0 ≤ 2*(H*η) by positivity)
    linarith only [h1,h2]
  have hVar : gaussianRectangleMultiplicativeConstant * (2 * (τS + δ)) * w^2 ≤
      2 * gaussianRectangleMultiplicativeConstant * (R + V) * (w^2 * η) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hτSE hδ)
      (show 0 ≤ 2 * gaussianRectangleMultiplicativeConstant * w^2 by positivity)
    linarith only [h]
  have hNet : G * w^2 * δ ≤ G * V * (w^2 * η) := by
    have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ G*w^2 by positivity)
    linarith only [h]
  have hTotal : r ≤ L * (w^2 * η) := by
    change G * w^2 * δ + 2 * (k : ℝ) * Real.exp (-v) +
      2 * signedRestorationWidthRadius (n := n) P τS τ v * w +
      gaussianRectangleMultiplicativeConstant * (2 * (τS + δ)) * w^2 ≤ _
    unfold L
    linarith only [hNet,hFail,hShell,hVar]
  have hFraction : w^2 * η ≤ 1 / (8 * den) := hSmall.trans (min_le_right _ _)
  have hEight : (w^2 * η) * (8*den) ≤ 1 := (le_div_iff₀ (by positivity)).mp hFraction
  have hVarSmall : τS + δ ≤ 1 / 2 := by
    have hWη := mul_le_mul_of_nonneg_right hwSq hη
    have hRV : R + V ≤ den := by dsimp [den]; linarith
    calc
      _ ≤ R * η + V * η := add_le_add hτSE hδ
      _ = 4 * (R + V) * (1 / 4 * η) := by ring
      _ ≤ 4 * (R + V) * (w^2 * η) := mul_le_mul_of_nonneg_left hWη (by positivity)
      _ ≤ 4 * den * (w^2 * η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRV (by norm_num)) (by positivity)
      _ = (w^2 * η) * (8 * den) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hEight (by norm_num)
  have hTotalSmall : r ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left (show L ≤ den by dsimp [den]; linarith)
      (show 0 ≤ w^2*η by positivity)
    linarith only [hTotal,h,hEight]
  exact ⟨hVarSmall,hTotalSmall,hTotal⟩

/-- Under the signed Gaussian and mixture comparison inputs and the exact iid
moment concentration input, the four actual multiplier laws obey the printed
rate with the original width, simultaneously over all eligible rectangles. -/
theorem Observations.intrinsicMultiplier_relative_tail_of_retainedInputs_printedRate
    {K a C M G : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hC : 0 < C) (hG : 0 ≤ G)
    (hGaussian : SignedContrastGaussianInput G)
    (hMSP : MontgomerySmithPrussInput.{u, 0} M) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B v : ℝ},
      IntrinsicRetainedMixtureConcentrationInput.{u} B K a C →
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      (∀ w : Fin d × Fin d, w.1 ≠ w.2 →
        0 < sampleContrastVariance (correlation μ X) w →
        ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
          K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w))) →
      1 ≤ v →
      let η := intrinsicRetainedEmpiricalRate n a (standardizedSignedContrastWidth h.gaussianFactor) v
      μ.real {ω | ¬ ∀ (α : ℝ) (A : ClosedRectangle d), 0 < α →
        α ≤ gaussianExitProbability h.gaussianTarget A →
        let w := tailAdjustedWidth h.gaussianWidth α
        w^2 * η ≤ c → ∀ centered standardized,
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤ L * (w^2 * η)} ≤ 2 * Real.exp (-v) := by
  obtain ⟨c, L, hc, hL, hAbsorb⟩ := intrinsicMultiplierRestoration_printedRate_absorption
    hK ha hC hMSP.1 hG
  refine ⟨c, 16 * L, hc, by positivity, ?_⟩
  intro Ω _ μ _ n d X h B v hIID hEnvelope hContrastEnvelope hv η
  let P := h.gaussianFactor
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  have hUnit (j : Fin d) : (P * P.transpose) j j = 1 := by
    dsimp [P]
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hTail := h.intrinsicMultiplier_relative_tail_of_retainedInputs
    hC hK ha hG hGaussian hMSP hIID hEnvelope hContrastEnvelope hv
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans hTail
  intro ω hBad hGood
  apply hBad
  intro α A hα hEligible w hSmall centered standardized
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  have hp : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos (hα.trans_le hEligible) hp
  obtain ⟨hVar, hRadius, hBound⟩ := hAbsorb hn h.dimension hk P hUnit hα
    (hEligible.trans hp) hv (replicationCount_le_inv hα hEligible hp) hSmall
  exact (hGood α A hα hEligible hVar hRadius centered standardized).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBound (show (0 : ℝ) ≤ 16 by norm_num))

end

end ModerateDeviations
