import ModerateDeviations.OrliczBootstrapEndpoint
import ModerateDeviations.OrliczBootstrapRadiusRates
import ModerateDeviations.OrliczBootstrapTrimming
import ModerateDeviations.OrliczAdditive
import ModerateDeviationsV2.OrliczBootstrapRadiusRates
import ModerateDeviationsV2.OrliczBootstrapEndpoint

namespace ModerateDeviations.V2

open Asymptotics Filter MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

private theorem orliczBootstrap_tendsto_zero_of_polynomial_bound {f r : ℕ → ℝ} {C D : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (hBound : ∀ᶠ n in atTop, f n ≤ C * r n + D * (r n) ^ 2) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero' hf hBound
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] using
    (hr.const_mul C).add ((hr.pow 2).const_mul D)

private theorem exp_neg_rectangleLogScale {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) :
    Real.exp (-rectangleLogScale n d α) = α / (Real.exp 1 * (n : ℝ) * (d : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold rectangleLogScale
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

set_option maxHeartbeats 800000 in
/-- Theorem 3.3 with uniform sample-size thresholds over the stated model,
the four multiplier variants and the prescribed rectangles. -/
theorem eventually_orliczMultiplier_relative {d : ℕ → ℕ} {α : ℕ → ℝ} {K γ ε β : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hε : 0 < ε) (hβ : 0 < β)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n => (n : ℝ) ^ (1 / 3 : ℝ) / (dimensionLog n) ^ (2 / (3 * γ))) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K) →
        ∀ (c s : Bool) (A : ClosedRectangle (d n)),
          α n ≤ gaussianExitProbability h.gaussianTarget A →
          μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
            gaussianExitProbability h.gaussianTarget A - 1|} ≤ β := by
  let K' := K + 1
  have hK' : 0 < K' := by unfold K'; linarith only [hK]
  let H (n : ℕ) := rectangleLogScale n (d n) (α n)
  let u (n : ℕ) := 2 * H n
  let a (n : ℕ) := 16 * dimensionLog n
  let τ (n : ℕ) := orliczClipThreshold K' γ (a n)
  let P := 16 * Real.exp (1 / 2) * K' ^ 2
  let vPop (n : ℕ) := P * ((n : ℝ) ^ 8)⁻¹
  let rPop (n : ℕ) := Real.sqrt (vPop n) * Real.sqrt (2 * H n)
  let w (n : ℕ) := 4 * Real.sqrt (dimensionLog n)
  let B (n : ℕ) := 12 * Real.sqrt (H n)
  let T (n : ℕ) := 4 * Real.sqrt (H n)
  let η (n : ℕ) := w n * ((u n + (n : ℝ) * (2 * Real.exp (-(a n / 2)))) /
    multiplierTruncationTilt K' γ (τ n)) / Real.sqrt (n : ℝ)
  let cTilt (n : ℕ) := multiplierTiltFailure n (w n) (B n)
    (2 * orliczClipThreshold K' γ (u n) / Real.sqrt (n : ℝ))
  let m (n : ℕ) := orliczBootstrapMeanRadius n K' γ (a n) (u n)
  let v (n : ℕ) := orliczEmpiricalSecondMomentRadius n K' γ (a n) (u n)
  let rVar (n : ℕ) := (2 * m n + v n) * Real.sqrt (2 * u n)
  let zPop (n : ℕ) := Real.exp (3 / 2) * (1 + B n) * rPop n
  let zRaw (n : ℕ) := Real.exp (3 / 2) * (1 + B n) * (η n / (1 / 2))
  let zVar (n : ℕ) := Real.exp (3 / 2) * (1 + B n) * (rVar n / (1 / 2))
  let cPop (n : ℕ) := 2 / (Real.exp 1 * (n : ℝ))
  let cVar (n : ℕ) := 2 * (d n : ℝ) * Real.exp (-u n) / α n
  let R (n : ℕ) := orliczBootstrapScale n (H n) γ
  let aux := min ε 1 / 32
  let e := (aux * (1 + aux) + aux) * (1 + aux) + aux
  have hAuxPos : 0 < aux := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have hAuxSmall : aux ≤ 1 / 2 := by
    have he := min_le_right ε 1
    unfold aux
    linarith only [div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 32)]
  have he : e < ε / 2 := by
    have he₁ : aux ≤ (1 : ℝ) := hAuxSmall.trans (by norm_num)
    have he₂ : aux * (1 + aux) + aux ≤ 3 * aux := by
      have hh := mul_le_mul_of_nonneg_left (show 1 + aux ≤ 2 by linarith only [he₁]) hAuxPos.le
      linarith only [hh]
    have he₃ : e ≤ 7 * aux := by
      have hh := mul_le_mul he₂ (show 1 + aux ≤ 2 by linarith only [he₁])
        (by positivity : 0 ≤ 1 + aux) (mul_nonneg (by norm_num) hAuxPos.le)
      dsimp only [e]
      linarith only [hh]
    have he₄ : aux ≤ ε / 32 := div_le_div_of_nonneg_right (min_le_left ε 1) (by norm_num)
    calc
      e ≤ 7 * aux := he₃
      _ ≤ 7 * (ε / 32) := mul_le_mul_of_nonneg_left he₄ (by norm_num)
      _ < ε / 2 := by nlinarith only [hε]
  have hBase : ∀ᶠ n in atTop, 1 ≤ n ∧ 0 < d n ∧ 0 < α n ∧ α n ≤ 1 ∧ dimensionLog n ≤ H n := by
    filter_upwards [hInputs, eventually_ge_atTop (1 : ℕ)] with n hin hn
    rcases hin with ⟨hd, hα, hα₁⟩
    exact ⟨hn, hd, hα, hα₁, orliczBootstrap_dimensionLog_le (zero_lt_one.trans_le hn) hd hα hα₁⟩
  have hH : ∀ᶠ n in atTop, 1 ≤ H n := hBase.mono (fun n hn =>
    (log_exp_mul_nat_ge_one hn.1).trans hn.2.2.2.2)
  have hR : Tendsto R atTop (𝓝 0) := orliczBootstrapScale_tendsto_zero hγ hH hScale
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hNonneg : ∀ᶠ n in atTop, 0 ≤ m n ∧ 0 ≤ v n ∧ 0 ≤ vPop n ∧
      0 ≤ rPop n ∧ 0 ≤ η n ∧ 0 ≤ rVar n := by
    filter_upwards [hBase, hH] with n hb hh
    have ha : 0 ≤ a n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hb.1))
    have hu : 0 ≤ u n := mul_nonneg (by norm_num) (zero_le_one.trans hh)
    have hτ : 0 ≤ τ n := orliczClipThreshold_nonneg hK'.le ha
    have hL : 0 ≤ orliczClipThreshold K' γ (u n) := orliczClipThreshold_nonneg hK'.le hu
    have hm : 0 ≤ m n := by unfold m orliczBootstrapMeanRadius; positivity
    have hv : 0 ≤ v n := by unfold v orliczEmpiricalSecondMomentRadius orliczClippedSquareRadius; positivity
    have hp : 0 ≤ vPop n := by unfold vPop P; positivity
    have hη : 0 ≤ η n := by
      have hTilt : 0 ≤ multiplierTruncationTilt K' γ (τ n) := by
        unfold multiplierTruncationTilt
        positivity
      unfold η w
      positivity
    exact ⟨hm, hv, hp, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hη,
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)⟩
  have hEmp : ∀ᶠ n in atTop,
      H n * m n ≤ 4 * R n + (130 + 4 * Real.exp 1) * K' * (R n) ^ 2 ∧
      H n * v n ≤ 4 * Real.sqrt (48 * Real.exp 1 * K' ^ 4) * R n +
        (1032 + 76 * Real.exp 1) * K' ^ 2 * (R n) ^ 2 :=
    hBase.mono (fun n hb => orliczBootstrap_empirical_radii_le hb.1 hK'.le hγ hb.2.2.2.2)
  have hPop : ∀ᶠ n in atTop, H n * vPop n ≤ P * (R n) ^ 2 ∧
      Real.sqrt (H n) * rPop n ≤ 2 * Real.sqrt P * (R n) ^ 2 :=
    hBase.mono (fun n hb => orliczBootstrap_population_radius_le (K := K') hb.1 hγ hb.2.2.2.2)
  have hW : ∀ᶠ n in atTop, Real.sqrt (H n) * η n ≤ 32 * K' * R n ∧
      cTilt n ≤ (2 / (n : ℝ)) * Real.exp (1 + (104 * Real.exp (3 / 2) * K') * R n) :=
    hBase.mono (fun n hb => orliczBootstrap_residual_and_tilt_le hb.1 hK' hγ hb.2.2.2.2)
  have hm0 : Tendsto (fun n => H n * m n) atTop (𝓝 0) :=
    orliczBootstrap_tendsto_zero_of_polynomial_bound hR
      ((hH.and hNonneg).mono (fun _ hh => mul_nonneg (zero_le_one.trans hh.1) hh.2.1))
      (hEmp.mono (fun _ hh => hh.1))
  have hv0 : Tendsto (fun n => H n * v n) atTop (𝓝 0) :=
    orliczBootstrap_tendsto_zero_of_polynomial_bound hR
      ((hH.and hNonneg).mono (fun _ hh => mul_nonneg (zero_le_one.trans hh.1) hh.2.2.1))
      (hEmp.mono (fun _ hh => hh.2))
  have hp0 : Tendsto (fun n => H n * vPop n) atTop (𝓝 0) := by
    apply orliczBootstrap_tendsto_zero_of_polynomial_bound (C := 0) (D := P) hR
      ((hH.and hNonneg).mono (fun _ hh => mul_nonneg (zero_le_one.trans hh.1) hh.2.2.2.1))
    exact hPop.mono (fun _ hh => by simpa only [zero_mul, zero_add] using hh.1)
  have hUnweight {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n)
      (hf0 : Tendsto (fun n => H n * f n) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
    squeeze_zero' hf ((hf.and hH).mono (fun _ hh => le_mul_of_one_le_left hh.1 hh.2)) hf0
  have hm' := hUnweight (hNonneg.mono (fun _ hh => hh.1)) hm0
  have hv' := hUnweight (hNonneg.mono (fun _ hh => hh.2.1)) hv0
  have hp' := hUnweight (hNonneg.mono (fun _ hh => hh.2.2.1)) hp0
  have hSmall := (by simpa only [zero_add] using hm'.add hv' :
    Tendsto (fun n => m n + v n) atTop (𝓝 0)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hClipSmall := (by simpa only [zero_add] using hv'.add hp' :
    Tendsto (fun n => v n + vPop n) atTop (𝓝 0)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hrPop0 : Tendsto (fun n => Real.sqrt (H n) * rPop n) atTop (𝓝 0) := by
    apply orliczBootstrap_tendsto_zero_of_polynomial_bound (C := 0) (D := 2 * Real.sqrt P) hR
      (hNonneg.mono (fun _ hh => mul_nonneg (Real.sqrt_nonneg _) hh.2.2.2.1))
    exact hPop.mono (fun _ hh => by simpa only [zero_mul, zero_add] using hh.2)
  have hη0 : Tendsto (fun n => Real.sqrt (H n) * η n) atTop (𝓝 0) := by
    apply orliczBootstrap_tendsto_zero_of_polynomial_bound (C := 32 * K') (D := 0) hR
      (hNonneg.mono (fun _ hh => mul_nonneg (Real.sqrt_nonneg _) hh.2.2.2.2.1))
    exact hW.mono (fun _ hh => by simpa only [zero_mul, add_zero] using hh.1)
  have hrVar0 : Tendsto (fun n => Real.sqrt (H n) * rVar n) atTop (𝓝 0) := by
    have hsum := (((hm0.const_mul 2).add hv0).const_mul 2)
    simp only [mul_zero, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hH] with n hn
    have hh := zero_le_one.trans hn
    unfold rVar u
    rw [show 2 * (2 * H n) = 4 * H n by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = (2 : ℝ) by norm_num]
    calc
      _ = (Real.sqrt (H n)) ^ 2 * (2 * (2 * m n + v n)) := by rw [Real.sq_sqrt hh]; ring
      _ = _ := by ring
  have hzWeighted {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n)
      (hf0 : Tendsto (fun n => Real.sqrt (H n) * f n) atTop (𝓝 0)) :
      Tendsto (fun n => Real.exp (3 / 2) * (1 + B n) * f n) atTop (𝓝 0) := by
    have hBound : ∀ᶠ n in atTop,
        Real.exp (3 / 2) * (1 + B n) * f n ≤
          (13 * Real.exp (3 / 2)) * (Real.sqrt (H n) * f n) := by
      filter_upwards [hf, hH] with n hf' hHn
      have hSq := Real.one_le_sqrt.mpr hHn
      have hh : 1 + B n ≤ 13 * Real.sqrt (H n) := by dsimp only [B]; linarith only [hSq]
      calc
        _ ≤ Real.exp (3 / 2) * (13 * Real.sqrt (H n)) * f n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)) hf'
        _ = _ := by ring
    exact squeeze_zero' (hf.mono (fun n hh => by unfold B; positivity)) hBound
      (by simpa only [mul_zero] using hf0.const_mul (13 * Real.exp (3 / 2)))
  have hzPop : Tendsto zPop atTop (𝓝 0) :=
    hzWeighted (hNonneg.mono (fun _ hh => hh.2.2.2.1)) hrPop0
  have hzRaw : Tendsto zRaw atTop (𝓝 0) := by
    apply hzWeighted (f := fun n => η n / (1 / 2))
      (hNonneg.mono (fun _ hh => div_nonneg hh.2.2.2.2.1 (by norm_num)))
    simpa only [mul_div_assoc, zero_div] using hη0.div_const (1 / 2)
  have hzVar : Tendsto zVar atTop (𝓝 0) := by
    apply hzWeighted (f := fun n => rVar n / (1 / 2))
      (hNonneg.mono (fun _ hh => div_nonneg hh.2.2.2.2.2 (by norm_num)))
    simpa only [mul_div_assoc, zero_div] using hrVar0.div_const (1 / 2)
  have hSlack : ∀ᶠ n in atTop, T n + max (max (rPop n) (η n)) (rVar n) ≤ B n / 2 := by
    filter_upwards [hH, hNonneg, hrPop0.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hη0.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hrVar0.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hHn hn hp hη hv
    have hs := Real.one_le_sqrt.mpr hHn
    have hmax : max (max (rPop n) (η n)) (rVar n) ≤ 1 := max_le
      (max_le ((le_mul_of_one_le_left hn.2.2.2.1 hs).trans hp)
        ((le_mul_of_one_le_left hn.2.2.2.2.1 hs).trans hη))
      ((le_mul_of_one_le_left hn.2.2.2.2.2 hs).trans hv)
    dsimp only [T, B]
    linarith only [hs, hmax]
  have hcTilt0 : Tendsto cTilt atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => by unfold cTilt multiplierTiltFailure; positivity))
      (hW.mono (fun _ hh => hh.2))
    have he := (tendsto_const_nhds (x := (1 : ℝ))).add (hR.const_mul (104 * Real.exp (3 / 2) * K'))
    have hExp := (Real.continuous_exp.continuousAt.tendsto.comp he)
    have hh := (hInv.const_mul 2).mul hExp
    simp only [mul_zero, zero_mul, add_zero] at hh
    refine hh.congr' (Eventually.of_forall (fun n => ?_))
    rfl
  have hcPop0 : Tendsto cPop atTop (𝓝 0) := by
    have hh := hInv.const_mul (2 / Real.exp 1)
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall (fun n => by
      change (2 / Real.exp 1) / (n : ℝ) = _
      rw [div_div]))
  have hcVar0 : Tendsto cVar atTop (𝓝 0) := by
    apply squeeze_zero' (hBase.mono (fun n hb =>
      div_nonneg (by positivity) hb.2.2.1.le)) _ hcPop0
    filter_upwards [hBase, hH] with n hb hHn
    have hα := hb.2.2.1
    have hn : 0 < n := zero_lt_one.trans_le hb.1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d n := by exact_mod_cast hb.2.1
    have hExp : Real.exp (-H n) = α n / (Real.exp 1 * (n : ℝ) * (d n : ℝ)) :=
      exp_neg_rectangleLogScale hn hb.2.1 hα
    have hE : 2 * (d n : ℝ) * Real.exp (-H n) / α n = cPop n := by
      rw [hExp]
      unfold cPop
      field_simp [hnR.ne', hdR.ne', hα.ne', (Real.exp_pos 1).ne']
      ring
    unfold u
    rw [show -(2 * H n) = -H n + -H n by ring, Real.exp_add]
    have hSmallExp : Real.exp (-H n) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [hHn])
    calc
      _ = (2 * (d n : ℝ) * Real.exp (-H n) / α n) * Real.exp (-H n) := by ring
      _ ≤ _ := (mul_le_of_le_one_right (by positivity) hSmallExp).trans_eq hE
  have hExpPop : Tendsto (fun n => Real.exp (zPop n)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hzPop
  have hExpRaw : Tendsto (fun n => Real.exp (zRaw n)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hzRaw
  have hExpVar : Tendsto (fun n => Real.exp (zVar n)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hzVar
  have hOneTilt : Tendsto (fun n => 1 - cTilt n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcTilt0
  have hPLimit : Tendsto (fun n => (Real.exp (zPop n))⁻¹ - cPop n) atTop (𝓝 1) := by
    simpa only [inv_one, sub_zero] using (hExpPop.inv₀ one_ne_zero).sub hcPop0
  have hPopLower := hPLimit.eventually_const_le (sub_lt_self 1 hAuxPos)
  have hPULimit : Tendsto (fun n => Real.exp (zPop n) + cPop n) atTop (𝓝 1) := by
    simpa only [add_zero] using hExpPop.add hcPop0
  have hPopUpper := hPULimit.eventually_le_const (lt_add_of_pos_right 1 hAuxPos)
  have hTiltSmall := hcTilt0.eventually_lt_const zero_lt_one
  have hRLLimit : Tendsto (fun n => (1 - cTilt n) / Real.exp (zRaw n)) atTop (𝓝 1) := by
    simpa only [div_one] using hOneTilt.div hExpRaw one_ne_zero
  have hRawLower := hRLLimit.eventually_const_le (sub_lt_self 1 hAuxPos)
  have hRULimit : Tendsto (fun n => Real.exp (zRaw n) / (1 - cTilt n)) atTop (𝓝 1) := by
    simpa only [div_one] using hExpRaw.div hOneTilt one_ne_zero
  have hRawUpper := hRULimit.eventually_le_const (lt_add_of_pos_right 1 hAuxPos)
  have hVLLimit : Tendsto (fun n => (1 - e) / Real.exp (zVar n) - cVar n) atTop (𝓝 (1 - e)) := by
    simpa only [div_one, sub_zero] using ((tendsto_const_nhds (x := 1 - e)).div hExpVar one_ne_zero).sub hcVar0
  have hVarLower := hVLLimit.eventually_const_le (by linarith only [he] : 1 - ε / 2 < 1 - e)
  have hVULimit : Tendsto (fun n => Real.exp (zVar n) * (1 + e) + cVar n) atTop (𝓝 (1 + e)) := by
    simpa only [one_mul, add_zero] using (hExpVar.mul (tendsto_const_nhds (x := 1 + e))).add hcVar0
  have hVarUpper := hVULimit.eventually_le_const (by linarith only [he] : 1 + e < 1 + ε / 2)
  let failure (n : ℕ) := 768 * (16 * cltConstant * τ n *
    (rectangleLogScale n (d n) (α n / 2) * Real.sqrt (rectangleLogScale n (d n) (α n / 2)) *
      Real.sqrt (1 : ℝ) / Real.sqrt (n : ℝ)) + 10 / (n : ℝ)) / aux ^ 2 + 20 / (n : ℝ)
  have hFailure : Tendsto failure atTop (𝓝 0) :=
    orliczBootstrap_boundedFace_failure_tendsto_zero (K := K') (ε := aux) hγ hInputs hScale
  have hBudget := (by simpa only [div_eq_mul_inv, mul_zero, zero_add] using hFailure.add (hInv.const_mul 10) :
    Tendsto (fun n => failure n + 10 / (n : ℝ)) atTop (𝓝 0)).eventually_le_const hβ
  have hTrimLimit : Tendsto (fun n : ℕ => (ε / 2) * (1 + 2 / (n : ℝ)) + 2 / (n : ℝ))
      atTop (𝓝 (ε / 2)) := by
    have hh := hInv.const_mul 2
    have hh' := ((tendsto_const_nhds (x := (1 : ℝ))).add hh).const_mul (ε / 2)
    simpa only [mul_zero, add_zero, mul_one, div_eq_mul_inv] using hh'.add hh
  have hTrimε := hTrimLimit.eventually_le_const (by linarith only [hε] : ε / 2 < ε)
  filter_upwards [hBase, hH, hNonneg, hSmall, hClipSmall, hSlack, hPopLower, hPopUpper,
    hTiltSmall, hRawLower, hRawUpper, hVarLower, hVarUpper, hBudget, hTrimε] with N
    hbase hHN hnn hsm hcs hsl hpl hpu hTilt hrl hru hvl hvu hb ht
  intro Ω _ μ _ X h hNorm c s A hTail
  have hMom (i : Fin N) (j : Fin (d N)) : OrliczMomentBound μ (fun ω => X i ω j) K' γ :=
    OrliczMomentBound.of_orliczNorm_le ((measurable_pi_apply j).comp (h.measurable i)) hK
      (by unfold K'; linarith) (zero_le_one.trans hγ) (hNorm i j)
  obtain ⟨hn, hd, hα, hα₁, hHell⟩ := hbase
  have ha : 0 ≤ a N := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hu : 0 < u N := mul_pos (by norm_num) (zero_lt_one.trans_le hHN)
  have hvle : v N ≤ 1 / 2 := (le_add_of_nonneg_left hnn.1).trans hsm
  have hVar : μ.real {ω | ∃ j, 2 < empiricalSecondMoment X ω j} ≤ 10 / (N : ℝ) := by
    refine (measureReal_mono (s₂ := {ω | ∃ j, v N < |empiricalSecondMoment X ω j - 1|}) ?_).trans ?_
    · rintro ω ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [abs_of_pos (by linarith only [hj])]
      linarith only [hvle, hj]
    · refine (orliczEmpiricalSecondMoment_tail h hK' hMom hγ ha hu).trans ?_
      refine le_trans ?_ (orliczBootstrap_rawException_bound hn hd hα hα₁)
      change (d N : ℝ) * ((3 + 2 * (N : ℝ)) * Real.exp (-u N)) ≤
        (d N : ℝ) * (6 + 4 * (N : ℝ)) * Real.exp (-u N)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [Nat.cast_nonneg (α := ℝ) N]) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  have hFailureNonneg : 0 ≤ failure N := by
    have hH' : 0 ≤ rectangleLogScale N (d N) (α N / 2) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ (half_pos hα)).mpr
      rw [one_mul]
      have hnR : (1 : ℝ) ≤ N := by exact_mod_cast hn
      have hdR : (1 : ℝ) ≤ d N := by exact_mod_cast hd
      have he₁ : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      exact (half_le_self hα.le).trans (hα₁.trans
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he₁ hnR) hdR))
    have hτ : 0 ≤ τ N := orliczClipThreshold_nonneg hK'.le ha
    have hC := cltConstant_pos.le
    unfold failure
    positivity
  have hTrim := orliczMultiplier_relative_prob_of_boundedFaces h c s A hα hα₁
    (half_pos hε).le hFailureNonneg hTail hVar
  refine ((measureReal_mono ?_).trans (hTrim ?_)).trans hb
  · intro ω hω
    exact ht.trans_lt hω
  · intro Q lo hi hLo hHi hEndpoints hQ
    have hEnd (j : Fin (d N)) : |lo j| ≤ T N ∧ |hi j| ≤ T N := by
      have hEq : 2 * Real.sqrt (2 * H N) ≤ T N := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        unfold T
        have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hh := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (H N))
        linarith only [hh]
      exact ⟨(hEndpoints j).1.trans hEq, (hEndpoints j).2.trans hEq⟩
    have hClip : orliczClippedSquareRadius N K' (τ N) (u N) + vPop N ≤ 1 / 2 :=
      (add_le_add_right (orliczBootstrap_clippedVarianceRadius_le hK'.le ha hu.le) _).trans hcs
    cases N with
    | zero => omega
    | succ n =>
      exact orliczMultiplier_relative_of_boundedThresholds h hK' hMom hγ hα hα₁
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn))))
        hAuxPos hAuxSmall hAuxSmall hAuxPos.le hsm hClip hsl hpl hpu hTilt hrl hru hvl hvu
        c s Q lo hi hLo hHi hEnd hQ

end
end ModerateDeviations.V2
