import ModerateDeviations.OrliczBootstrapMean
import ModerateDeviations.OrliczBootstrapConcentration
import ModerateDeviations.OrliczMultiplierCoupling
import ModerateDeviations.OrliczBootstrapRate
import ModerateDeviationsV2.OrliczBootstrapRate

namespace ModerateDeviations.V2

open Asymptotics Filter RectangleCLT
open scoped Topology

noncomputable section

/-- The common leading rate without its fixed moment-budget coefficient. -/
def orliczBootstrapScale (n : ℕ) (H γ : ℝ) : ℝ :=
  H * Real.sqrt H * (dimensionLog n) ^ (1 / γ) /
    Real.sqrt (n : ℝ)

/-- The prescribed tail logarithm dominates the sample-size logarithm. -/
theorem orliczBootstrap_dimensionLog_le {n d : ℕ} {α : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hα : 0 < α) (hα₁ : α ≤ 1) : dimensionLog n ≤ rectangleLogScale n d α := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold dimensionLog rectangleLogScale
  apply Real.log_le_log (by positivity)
  apply (le_div_iff₀ hα).mpr
  exact mul_le_mul_of_nonneg_left (hα₁.trans hdR) (by positivity)

/-- The coefficient-free scale tends to zero at the growth rate of Theorem 3.3. -/
theorem orliczBootstrapScale_tendsto_zero {H : ℕ → ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hH : ∀ᶠ n in atTop, 1 ≤ H n)
    (hScale : H =o[atTop] fun n => (n : ℝ) ^ (1 / 3 : ℝ) /
      (dimensionLog n) ^ (2 / (3 * γ))) :
    Tendsto (fun n => orliczBootstrapScale n (H n) γ) atTop (𝓝 0) := by
  let C := (16 : ℝ) ^ (1 / γ)
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have h := (orliczBootstrap_clippedBridge_product_tendsto_zero (K := 1) hγ hH hScale).div_const C
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hH, eventually_ge_atTop (1 : ℕ)] with n hHn hn
  have hH₀ := zero_lt_one.trans_le hHn
  have hℓ : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  rw [orliczBootstrap_clippedBridge_product n hn 1 γ (H n) hH₀, one_mul]
  change C * (H n ^ (3 / 2 : ℝ) * dimensionLog n ^ (1 / γ) /
    Real.sqrt (n : ℝ)) / C = _
  rw [mul_div_cancel_left₀ _ hC.ne']
  unfold orliczBootstrapScale
  have hHPow : H n ^ (3 / 2 : ℝ) = H n * Real.sqrt (H n) := by
    calc
      _ = H n ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hH₀, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hHPow]

/-- The clipped-square Bernstein radius is one of the nonnegative terms in
the radius for the full empirical second moment. -/
theorem orliczBootstrap_clippedVarianceRadius_le {n : ℕ} {K γ a u : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    orliczClippedSquareRadius n K (orliczClipThreshold K γ a) u ≤
      orliczEmpiricalSecondMomentRadius n K γ a u := by
  have hA := orliczClipThreshold_nonneg (γ := γ) hK ha
  have hU := orliczClipThreshold_nonneg (γ := γ) hK hu
  unfold orliczEmpiricalSecondMomentRadius
  exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))

private theorem exp_neg_dimensionLog_le_inv {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-dimensionLog n) ≤ (n : ℝ)⁻¹ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP := zero_lt_one.trans_le hnR
  unfold dimensionLog
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  exact inv_anti₀ hnP (le_mul_of_one_le_left hnP.le (Real.one_le_exp zero_le_one))

private theorem orliczClipThreshold_le_mul {K γ z : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ)
    (hz : 1 ≤ z) : orliczClipThreshold K γ z ≤ K * z := by
  unfold orliczClipThreshold
  have hγ0 := zero_lt_one.trans_le hγ
  have hExp : 1 / γ ≤ 1 := (div_le_iff₀ hγ0).mpr (by simpa using hγ)
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hz hExp).trans_eq (Real.rpow_one z)) hK

private theorem orliczBootstrapScale_sq {n : ℕ} {H γ : ℝ} (hH : 0 ≤ H)
    (_hell : 0 ≤ dimensionLog n) :
    orliczBootstrapScale n H γ ^ 2 =
      H ^ 3 * ((dimensionLog n) ^ (1 / γ)) ^ 2 / (n : ℝ) := by
  unfold orliczBootstrapScale
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hH,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- The empirical mean and variance radii multiplied by the face-shift
logarithm vanish at the scale of the clipped bridge. -/
theorem orliczBootstrap_empirical_radii_le {n : ℕ} {H K γ : ℝ}
    (hn : 1 ≤ n) (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hHell : dimensionLog n ≤ H) :
    let a := 16 * dimensionLog n
    let u := 2 * H
    let E := orliczBootstrapScale n H γ
    let m := orliczBootstrapMeanRadius n K γ a u
    let v := orliczEmpiricalSecondMomentRadius n K γ a u
    H * m ≤ 4 * E + (130 + 4 * Real.exp 1) * K * E ^ 2 ∧
      H * v ≤ 4 * Real.sqrt (48 * Real.exp 1 * K ^ 4) * E +
        (1032 + 76 * Real.exp 1) * K ^ 2 * E ^ 2 := by
  let ell := dimensionLog n
  let a := 16 * ell
  let u := 2 * H
  let P := ell ^ (1 / γ)
  let E := orliczBootstrapScale n H γ
  let N := (n : ℝ)
  let T := orliczClipThreshold K γ a
  let L := orliczClipThreshold K γ u
  have hnR : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast hn
  have hnP := zero_lt_one.trans_le hnR
  have hN := Real.sqrt_pos.mpr hnP
  have hell : 1 ≤ ell := log_exp_mul_nat_ge_one hn
  have hellP := zero_lt_one.trans_le hell
  have hH := hell.trans hHell
  have hH0 := zero_lt_one.trans_le hH
  have hγP := zero_lt_one.trans_le hγ
  have hq : 1 / γ ≤ 1 := (div_le_iff₀ hγP).mpr (by simpa using hγ)
  have hP : 1 ≤ P := Real.one_le_rpow hell (one_div_nonneg.mpr hγP.le)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hT₀ : 0 ≤ T := orliczClipThreshold_nonneg hK ha
  have hL₀ : 0 ≤ L := orliczClipThreshold_nonneg hK hu
  have hT : T ≤ 16 * K * P := by
    unfold T a orliczClipThreshold
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hellP.le]
    have h16 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hq).trans_eq
      (Real.rpow_one 16)
    calc
      _ ≤ K * (16 * P) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h16 (zero_le_one.trans hP)) hK
      _ = _ := by ring
  have hL : L ≤ 2 * K * H := by
    have hu₁ : 1 ≤ u := by dsimp [u]; linarith only [hH]
    exact (orliczClipThreshold_le_mul hK hγ hu₁).trans_eq (by dsimp [u]; ring)
  have hE₂ : E ^ 2 = H ^ 3 * P ^ 2 / N := orliczBootstrapScale_sq hH0.le hellP.le
  have hsqrtU : Real.sqrt u ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hH0.le]
    dsimp only [u]
    linarith only [hH]
  have hLead : H * Real.sqrt u / Real.sqrt N ≤ 2 * E := by
    calc
      _ ≤ H * (2 * Real.sqrt H) / Real.sqrt N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtU hH0.le) hN.le
      _ ≤ (H * (2 * Real.sqrt H)) * P / Real.sqrt N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact le_mul_of_one_le_right (by positivity)
          hP
      _ = _ := by dsimp [E, orliczBootstrapScale]; ring
  have hPowP : P ≤ P ^ 2 := by nlinarith only [hP, sq_nonneg (P - 1)]
  have hJ₁ : H ^ 3 / N ≤ E ^ 2 := by
    rw [hE₂]
    apply div_le_div_of_nonneg_right _ hnP.le
    calc
      _ ≤ H ^ 3 * P ^ 2 := le_mul_of_one_le_right (by positivity)
        (hP.trans hPowP)
      _ = _ := by ring
  have hJ₂ : H ^ 2 * P ^ 2 / N ≤ E ^ 2 := by
    rw [hE₂]
    apply div_le_div_of_nonneg_right _ hnP.le
    have hHL := hH
    calc
      _ ≤ (H ^ 2 * P ^ 2) * H := le_mul_of_one_le_right (by positivity) hHL
      _ = _ := by ring
  have hJ₃ : H ^ 2 * P / N ≤ E ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPowP (sq_nonneg H)) hnP.le).trans hJ₂
  have heA : Real.exp (-a) ≤ N⁻¹ := by
    apply le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_dimensionLog_le_inv hn)
    dsimp [a]
    linarith only [hell]
  have heAN : N * Real.exp (-a) ≤ 1 := by
    simpa only [mul_inv_cancel₀ hnP.ne'] using mul_le_mul_of_nonneg_left heA hnP.le
  have hJ₄ : H / N ≤ E ^ 2 := by
    refine (div_le_div_of_nonneg_right ?_ hnP.le).trans hJ₁
    simpa only [pow_succ, pow_zero, one_mul] using pow_le_pow_right₀ hH (by decide : 1 ≤ 3)
  have heAH : H * Real.exp (-a) ≤ E ^ 2 := by
    exact ((mul_le_mul_of_nonneg_left heA hH0.le).trans_eq (by rw [div_eq_mul_inv])).trans hJ₄
  have heATH : H * T * Real.exp (-a) ≤ (16 * K) * E ^ 2 := by
    have hHP : H * P ≤ H ^ 2 * P := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hH0.le hH) (zero_le_one.trans hP)
    calc
      _ ≤ H * (16 * K * P) * N⁻¹ := mul_le_mul
        (mul_le_mul_of_nonneg_left hT hH0.le) heA (Real.exp_nonneg _) (by positivity)
      _ = (16 * K) * (H * P / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hHP hnP.le).trans hJ₃)
        (by positivity)
  have huB : u + N * (2 * Real.exp 1 * Real.exp (-a)) ≤ (2 + 2 * Real.exp 1) * H := by
    have h := mul_le_mul_of_nonneg_left heAN (show 0 ≤ 2 * Real.exp 1 by positivity)
    dsimp only [u]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ Real.exp 1 by positivity)]
  have hMeanLin : H * u * (4 * T) / N ≤ (128 * K) * E ^ 2 := by
    calc
      _ ≤ H * u * (4 * (16 * K * P)) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hT (by norm_num)) (by positivity)) hnP.le
      _ = (128 * K) * (H ^ 2 * P / N) := by dsimp [u]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ₃ (by positivity)
  have hMeanTail : H * (K * (u + 2 * (N * (2 * Real.exp 1 * Real.exp (-a))))) / N ≤
      ((2 + 4 * Real.exp 1) * K) * E ^ 2 := by
    have hBound : u + 2 * (N * (2 * Real.exp 1 * Real.exp (-a))) ≤ (2 + 4 * Real.exp 1) * H := by
      have h := mul_le_mul_of_nonneg_left heAN (show 0 ≤ 4 * Real.exp 1 by positivity)
      dsimp only [u]
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ Real.exp 1 by positivity)]
    calc
      _ ≤ H * (K * ((2 + 4 * Real.exp 1) * H)) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hBound hK) hH0.le) hnP.le
      _ = ((2 + 4 * Real.exp 1) * K) * (H ^ 2 / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (by exact pow_le_pow_right₀ hH (by decide : 2 ≤ 3)) hnP.le).trans hJ₁)
        (by positivity)
  let G := Real.sqrt (48 * Real.exp 1 * K ^ 4)
  have hClipLin : H * u * (2 * T ^ 2) / N ≤ (1024 * K ^ 2) * E ^ 2 := by
    calc
      _ ≤ H * u * (2 * (16 * K * P) ^ 2) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hT 2) (by norm_num)) (by positivity)) hnP.le
      _ = (1024 * K ^ 2) * (H ^ 2 * P ^ 2 / N) := by dsimp [u]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ₂ (by positivity)
  have hRawTail : H * (2 * L * (K * (u + N * (2 * Real.exp 1 * Real.exp (-a))))) / N ≤
      (4 * (2 + 2 * Real.exp 1) * K ^ 2) * E ^ 2 := by
    calc
      _ ≤ H * (2 * (2 * K * H) * (K * ((2 + 2 * Real.exp 1) * H))) / N := by
        apply div_le_div_of_nonneg_right _ hnP.le
        apply mul_le_mul_of_nonneg_left _ hH0.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num))
          (mul_le_mul_of_nonneg_left huB hK) (by positivity) (by positivity)
      _ = (4 * (2 + 2 * Real.exp 1) * K ^ 2) * (H ^ 3 / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ₁ (by positivity)
  have hDiv : Real.sqrt N / N = 1 / Real.sqrt N :=
    (div_eq_div_iff hnP.ne' hN.ne').mpr (by simpa only [one_mul] using Real.mul_self_sqrt hnP.le)
  have hGaussian : H * (Real.sqrt u * (2 * Real.sqrt (N * (48 * Real.exp 1 * K ^ 4)))) / N =
      2 * G * (H * Real.sqrt u / Real.sqrt N) := by
    rw [Real.sqrt_mul hnP.le]
    change H * (Real.sqrt u * (2 * (Real.sqrt N * G))) / N = _
    calc
      _ = (2 * G * (H * Real.sqrt u)) * (Real.sqrt N / N) := by ring
      _ = _ := by rw [hDiv]; ring
  refine ⟨?_, ?_⟩
  · change H * ((Real.sqrt u * (2 * Real.sqrt N) + u * (4 * T) +
      K * (u + 2 * (N * (2 * Real.exp 1 * Real.exp (-a))))) / N) ≤
      4 * E + (130 + 4 * Real.exp 1) * K * E ^ 2
    have hEq : H * (Real.sqrt u * (2 * Real.sqrt N)) / N =
        2 * (H * Real.sqrt u / Real.sqrt N) := by
      calc
        _ = (2 * (H * Real.sqrt u)) * (Real.sqrt N / N) := by ring
        _ = _ := by rw [hDiv]; ring
    calc
      _ = H * (Real.sqrt u * (2 * Real.sqrt N)) / N + H * u * (4 * T) / N +
          H * (K * (u + 2 * (N * (2 * Real.exp 1 * Real.exp (-a))))) / N := by ring
      _ ≤ (2 * (2 * E) + (128 * K) * E ^ 2) + ((2 + 4 * Real.exp 1) * K) * E ^ 2 := by
        rw [hEq]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLead (by norm_num)) hMeanLin) hMeanTail
      _ = _ := by ring
  · change H * (orliczClippedSquareRadius n K T u +
        2 * L * (K * (u + N * (2 * Real.exp 1 * Real.exp (-a)))) / N +
        (2 * T * (K * (2 * Real.exp 1 * Real.exp (-a))) +
          4 * Real.exp 1 * K ^ 2 * Real.exp (-a))) ≤
        4 * G * E + (1032 + 76 * Real.exp 1) * K ^ 2 * E ^ 2
    have h₁ := mul_le_mul_of_nonneg_left hLead (show 0 ≤ 2 * G by positivity)
    have h₂ := mul_le_mul_of_nonneg_left heATH (show 0 ≤ 4 * Real.exp 1 * K by positivity)
    have h₃ := mul_le_mul_of_nonneg_left heAH (show 0 ≤ 4 * Real.exp 1 * K ^ 2 by positivity)
    calc
      _ = H * (Real.sqrt u * (2 * Real.sqrt (N * (48 * Real.exp 1 * K ^ 4)))) / N +
          H * u * (2 * T ^ 2) / N +
          H * (2 * L * (K * (u + N * (2 * Real.exp 1 * Real.exp (-a))))) / N +
          (4 * Real.exp 1 * K) * (H * T * Real.exp (-a)) +
          (4 * Real.exp 1 * K ^ 2) * (H * Real.exp (-a)) := by
        change H * ((Real.sqrt u * (2 * Real.sqrt (N * (48 * Real.exp 1 * K ^ 4))) +
          u * (2 * T ^ 2)) / N + _ + _) = _
        ring
      _ ≤ 2 * G * (2 * E) + (1024 * K ^ 2) * E ^ 2 +
          (4 * (2 + 2 * Real.exp 1) * K ^ 2) * E ^ 2 +
          (4 * Real.exp 1 * K) * (16 * K * E ^ 2) + (4 * Real.exp 1 * K ^ 2) * E ^ 2 := by
        rw [hGaussian]
        exact add_le_add (add_le_add (add_le_add (add_le_add h₁ hClipLin) hRawTail) h₂) h₃
      _ = _ := by ring

/-- Restoring the discarded entries with bounded Gaussian weights costs the
same rate after weighting the displacement by the threshold scale. -/
theorem orliczBootstrap_residual_and_tilt_le {n : ℕ} {H K γ : ℝ}
    (hn : 1 ≤ n) (hK : 0 < K) (hγ : 1 ≤ γ) (hHell : dimensionLog n ≤ H) :
    let a := 16 * dimensionLog n
    let u := 2 * H
    let v := 4 * Real.sqrt (dimensionLog n)
    let B := 12 * Real.sqrt H
    let M := 2 * orliczClipThreshold K γ u / Real.sqrt (n : ℝ)
    let η := v * ((u + (n : ℝ) * (2 * Real.exp (-(a / 2)))) /
      multiplierTruncationTilt K γ (orliczClipThreshold K γ a)) / Real.sqrt (n : ℝ)
    let E := orliczBootstrapScale n H γ
    Real.sqrt H * η ≤ 32 * K * E ∧
      multiplierTiltFailure n v B M ≤
        (2 / (n : ℝ)) * Real.exp (1 + (104 * Real.exp (3 / 2) * K) * E) := by
  let ell := dimensionLog n
  let a := 16 * ell
  let u := 2 * H
  let v := 4 * Real.sqrt ell
  let B := 12 * Real.sqrt H
  let N := (n : ℝ)
  let M := 2 * orliczClipThreshold K γ u / Real.sqrt N
  let r := u + N * (2 * Real.exp (-(a / 2)))
  let τ := orliczClipThreshold K γ a
  let E := orliczBootstrapScale n H γ
  have hnR : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast hn
  have hnP := zero_lt_one.trans_le hnR
  have hN := Real.sqrt_pos.mpr hnP
  have hell : 1 ≤ ell := log_exp_mul_nat_ge_one hn
  have hell0 := zero_le_one.trans hell
  have hH := hell.trans hHell
  have hH0 := zero_le_one.trans hH
  have hγP := zero_lt_one.trans_le hγ
  have hq : 1 / γ ≤ 1 := (div_le_iff₀ hγP).mpr (by simpa using hγ)
  have hP := Real.one_le_rpow hell (one_div_nonneg.mpr hγP.le)
  have ha : 1 ≤ a := by dsimp [a]; linarith only [hell]
  have haP := zero_lt_one.trans_le ha
  have hu : 1 ≤ u := by dsimp [u]; linarith only [hH]
  have hva : 0 ≤ v := by dsimp [v]; positivity
  have hMa : 0 ≤ M := by
    have hT := orliczClipThreshold_nonneg (γ := γ) hK.le (zero_le_one.trans hu)
    dsimp only [M]
    positivity
  -- Keep the power in the tilt. Its denominator absorbs the maximum weight.
  let D := ell ^ (1 - 1 / γ)
  have hepos : 0 < ell := zero_lt_one.trans_le hell
  have hdpos : 0 < D := Real.rpow_pos_of_pos hepos _
  have hExp : 0 ≤ 1 - 1 / γ := sub_nonneg.mpr hq
  have hInv : (multiplierTruncationTilt K γ τ)⁻¹ ≤ 2 * K / D := by
    rw [show multiplierTruncationTilt K γ τ = a ^ (1 - 1 / γ) / (2 * K) from
      multiplierTruncationTilt_at_cutoff hK hγ haP.le, inv_div]
    exact div_le_div_of_nonneg_left (by positivity) hdpos
      (Real.rpow_le_rpow hell0 (show ell ≤ a by dsimp [a]; linarith only [hell]) hExp)
  have hPowers (x : ℝ) (hx : 0 < x) :
      x ^ (1 / γ) * x ^ (1 - 1 / γ) = x := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
  have hClip : u ^ (1 / γ) ≤ u / D := by
    apply (le_div_iff₀ hdpos).mpr
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hell0 (show ell ≤ u by dsimp [u]; linarith only [hHell, hH]) hExp)
      (Real.rpow_nonneg (zero_le_one.trans hu) (1 / γ))).trans_eq
      (hPowers u (zero_lt_one.trans_le hu))
  have hAbsorb : Real.sqrt ell / D ≤ ell ^ (1 / γ) := by
    rw [div_le_iff₀ hdpos, show ell ^ (1 / γ) * D = ell from hPowers ell hepos]
    exact (Real.sqrt_le_left hell0).mpr (by nlinarith only [hell])
  have he : Real.exp (-(a / 2)) ≤ N⁻¹ := by
    apply (Real.exp_le_exp.mpr ?_).trans (exp_neg_dimensionLog_le_inv hn)
    dsimp only [a]
    linarith only [hell]
  have hEN : N * Real.exp (-(a / 2)) ≤ 1 := by
    simpa only [mul_inv_cancel₀ hnP.ne'] using mul_le_mul_of_nonneg_left he hnP.le
  have hr : r ≤ 4 * H := by
    change 2 * H + N * (2 * Real.exp (-(a / 2))) ≤ 4 * H
    nlinarith only [hEN, hH]
  have hCore : H * Real.sqrt H * (Real.sqrt ell / D) / Real.sqrt N ≤ E := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAbsorb (by positivity)) hN.le
  have hCoeff : M ≤ 4 * K * H / D / Real.sqrt N := by
    calc
      _ ≤ 2 * (K * (u / D)) / Real.sqrt N := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hClip hK.le) (by norm_num)) hN.le
      _ = _ := by dsimp [u]; ring
  have hB : 1 + B ≤ 13 * Real.sqrt H := by
    dsimp only [B]
    linarith only [Real.one_le_sqrt.mpr hH]
  have hWeight : (1 + B) * (v / 2 * M) ≤ 104 * K * E := by
    calc
      _ ≤ (13 * Real.sqrt H) * (v / 2 * (4 * K * H / D / Real.sqrt N)) :=
        mul_le_mul hB (mul_le_mul_of_nonneg_left hCoeff (by positivity))
          (by positivity) (by positivity)
      _ = (104 * K) * (H * Real.sqrt H * (Real.sqrt ell / D) / Real.sqrt N) := by dsimp [v]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCore (by positivity)
  refine ⟨?_, ?_⟩
  · change Real.sqrt H * (v * (r / multiplierTruncationTilt K γ τ) / Real.sqrt N) ≤ _
    rw [div_eq_mul_inv r]
    have hrT : r * (multiplierTruncationTilt K γ τ)⁻¹ ≤ (4 * H) * (2 * K / D) :=
      mul_le_mul hr hInv
        (inv_nonneg.mpr (multiplierTruncationTilt_pos (γ := γ) hK
          (mul_pos hK (Real.rpow_pos_of_pos haP _))).le) (by positivity)
    calc
      _ ≤ Real.sqrt H * (v * ((4 * H) * (2 * K / D)) / Real.sqrt N) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrT hva) hN.le) (Real.sqrt_nonneg _)
      _ = (32 * K) * (H * Real.sqrt H * (Real.sqrt ell / D) / Real.sqrt N) := by dsimp [v]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCore (by positivity)
  · change multiplierTiltFailure n v B M ≤ _
    unfold multiplierTiltFailure
    have hvSq : v ^ 2 = 16 * ell := by
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt hell0]
      norm_num
    have hRate : Real.exp (-(2 * ell)) ≤ N⁻¹ ^ 2 := by
      rw [show -(2 * ell) = -ell + -ell by ring, Real.exp_add, ← pow_two]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_dimensionLog_le_inv hn) 2
    calc
      _ ≤ 2 * N * Real.exp (-(2 * ell) + (1 + (104 * Real.exp (3 / 2) * K) * E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hWeighted := mul_le_mul_of_nonneg_left hWeight (Real.exp_nonneg (3 / 2))
        rw [hvSq]
        nlinarith only [hWeighted, hell0]
      _ ≤ (2 * N) * (N⁻¹ ^ 2 * Real.exp (1 + (104 * Real.exp (3 / 2) * K) * E)) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRate (Real.exp_nonneg _))
          (by positivity)
      _ = _ := by
        change (2 * N) * (N⁻¹ ^ 2 * Real.exp (1 + (104 * Real.exp (3 / 2) * K) * E)) =
          (2 / N) * Real.exp (1 + (104 * Real.exp (3 / 2) * K) * E)
        field_simp [hnP.ne']
        ring

/-- The variance and face-shift cost of the population discarded part. -/
theorem orliczBootstrap_population_radius_le {n : ℕ} {H K γ : ℝ}
    (hn : 1 ≤ n) (hγ : 1 ≤ γ) (hHell : dimensionLog n ≤ H) :
    let P := 16 * Real.exp (1 / 2) * K ^ 2
    let vPop := P * ((n : ℝ) ^ 8)⁻¹
    let rPop := Real.sqrt vPop * Real.sqrt (2 * H)
    let E := orliczBootstrapScale n H γ
    H * vPop ≤ P * E ^ 2 ∧
      Real.sqrt H * rPop ≤ 2 * Real.sqrt P * E ^ 2 := by
  let N := (n : ℝ)
  let P := 16 * Real.exp (1 / 2) * K ^ 2
  let E := orliczBootstrapScale n H γ
  have hnR : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast hn
  have hnP := zero_lt_one.trans_le hnR
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hℓ := log_exp_mul_nat_ge_one hn
  have hℓ₀ := zero_le_one.trans hℓ
  have hH := hℓ.trans hHell
  have hH₀ := zero_le_one.trans hH
  have hγ₀ := zero_le_one.trans hγ
  have hq : 1 ≤ dimensionLog n ^ (1 / γ) := Real.one_le_rpow hℓ (one_div_nonneg.mpr hγ₀)
  have hInv : (N ^ 8)⁻¹ ≤ (N ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hnR (by decide : 2 ≤ 8))
  have hInv₁ : (N ^ 2)⁻¹ ≤ N⁻¹ :=
    inv_anti₀ hnP (by simpa only [pow_one] using pow_le_pow_right₀ hnR (by decide : 1 ≤ 2))
  have hLead : H / N ≤ E ^ 2 := by
    rw [show E ^ 2 = H ^ 3 * (dimensionLog n ^ (1 / γ)) ^ 2 / N from
      orliczBootstrapScale_sq hH₀ hℓ₀]
    apply div_le_div_of_nonneg_right _ hnP.le
    calc
      _ ≤ H ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 3)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
  have hS : Real.sqrt (2 * H) ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hH₀]
    linarith only [hH]
  have hRow : Real.sqrt (P * (N ^ 8)⁻¹) ≤ Real.sqrt P * N⁻¹ := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hInv hP)).trans_eq ?_
    rw [Real.sqrt_mul hP, Real.sqrt_inv, Real.sqrt_sq hnP.le]
  refine ⟨?_, ?_⟩
  · change H * (P * (N ^ 8)⁻¹) ≤ P * E ^ 2
    calc
      _ ≤ H * (P * N⁻¹) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hInv.trans hInv₁) hP) hH₀
      _ = P * (H / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLead hP
  · change Real.sqrt H * (Real.sqrt (P * (N ^ 8)⁻¹) * Real.sqrt (2 * H)) ≤
      2 * Real.sqrt P * E ^ 2
    calc
      _ ≤ Real.sqrt H * ((Real.sqrt P * N⁻¹) * (2 * Real.sqrt H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hRow hS (Real.sqrt_nonneg _) (by positivity))
          (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt P) * (H / N) := by
        calc
          _ = (2 * Real.sqrt P) * ((Real.sqrt H) ^ 2 / N) := by ring
          _ = _ := by rw [Real.sq_sqrt hH₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLead (by positivity)

end
end ModerateDeviations.V2
