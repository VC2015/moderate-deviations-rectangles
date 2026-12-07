import ModerateDeviations.HeterogeneousBetaJitterHessian
import ModerateDeviations.HeterogeneousBetaThirdProduct

/-! The mixed third directional derivative of the expected beta-jittered maximum. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory Filter Set
open scoped BigOperators Topology

private theorem betaCDFProductMixedThird_eq_zero_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v w : ι → ℝ) (i : ι) (hi : t i < 0) : betaCDFProductMixedThird t u v w = 0 := by
  have hc : Continuous (fun a : ℝ => t i + a * w i) := by fun_prop
  have hn : ∀ᶠ a : ℝ in 𝓝 0, t i + a * w i ∈ Iio 0 :=
    hc.continuousAt.tendsto (Iio_mem_nhds (by simpa only [zero_mul, add_zero] using hi))
  have hEq : (fun a => betaCDFProductMixedSecond (fun j => t j + a * w j) u v) =ᶠ[𝓝 0] fun _ => 0 :=
    hn.mono fun a ha => betaCDFProductMixedSecond_eq_zero_of_nonpos _ u v i (le_of_lt ha)
  have h := (betaCDFProductMixedSecond_hasDerivAt t u v w 0).deriv
  rw [hEq.deriv_eq, deriv_const] at h
  simpa only [zero_mul, add_zero] using h.symm

private theorem betaCDFProductMixedThird_eq_zero_of_one_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v w : ι → ℝ) (hi : ∀ i, 1 < t i) : betaCDFProductMixedThird t u v w = 0 := by
  have hn (i : ι) : ∀ᶠ a : ℝ in 𝓝 0, t i + a * w i ∈ Ioi 1 := by
    have hc : Continuous (fun a : ℝ => t i + a * w i) := by fun_prop
    exact hc.continuousAt.tendsto (Ioi_mem_nhds (by simpa only [zero_mul, add_zero] using hi i))
  have hEq : (fun a => betaCDFProductMixedSecond (fun j => t j + a * w j) u v) =ᶠ[𝓝 0] fun _ => 0 :=
    (Filter.eventually_all.mpr hn).mono fun _ ha => betaCDFProductMixedSecond_eq_zero_of_one_le _ u v
      (fun i => le_of_lt (ha i))
  have h := (betaCDFProductMixedSecond_hasDerivAt t u v w 0).deriv
  rw [hEq.deriv_eq, deriv_const] at h
  simpa only [zero_mul, add_zero] using h.symm

private theorem betaCDFProductMixedThird_level_eq_zero_off_interval {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (z u v w : ι → ℝ) {s x : ℝ} (hs : 0 < s)
    (hx : x ∉ Set.Icc (Finset.univ.sup' Finset.univ_nonempty z)
      (Finset.univ.sup' Finset.univ_nonempty z + s)) :
    betaCDFProductMixedThird (fun i => (x - z i) / s) u v w = 0 := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  by_cases hLow : x < m
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
    rw [show m = z i from hi] at hLow
    exact betaCDFProductMixedThird_eq_zero_of_neg _ u v w i (div_neg_of_neg_of_pos (sub_neg.mpr hLow) hs)
  · have hHigh : m + s < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt hLow, h⟩)
    apply betaCDFProductMixedThird_eq_zero_of_one_lt
    intro i
    apply (lt_div_iff₀ hs).mpr
    have h : z i ≤ m := Finset.le_sup' z (Finset.mem_univ i)
    linarith only [h, hHigh]

/-- Integrating the third mixed CDF derivative over a finite interval
commutes with taking that last derivative. -/
theorem betaCDFProduct_interval_integral_mixedThird {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ → ι → ℝ) (ht : ∀ i, Measurable (fun x => t x i)) (u v w : ι → ℝ) (a b : ℝ) :
    HasDerivAt (fun γ => ∫ x in Set.Icc a b, betaCDFProductMixedSecond (fun i => t x i + γ * w i) u v)
      (∫ x in Set.Icc a b, betaCDFProductMixedThird (t x) u v w) 0 := by
  let ν := volume.restrict (Set.Icc a b)
  let H (γ x : ℝ) := betaCDFProductMixedSecond (fun i => t x i + γ * w i) u v
  let D (γ x : ℝ) := betaCDFProductMixedThird (fun i => t x i + γ * w i) u v w
  have hH (γ : ℝ) : Measurable (H γ) := measurable_betaCDFProductMixedSecond _ (fun i => (ht i).add_const _) u v
  have hD (γ : ℝ) : Measurable (D γ) := measurable_betaCDFProductMixedThird _
    (fun i => (ht i).add_const _) u v w
  have hIH : Integrable (H 0) ν := (integrable_const _).mono' (hH 0).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact betaCDFProduct_mixedSecond_abs_le _ _ _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (ε := 1)
    (bound := fun _ => betaCDFProductThirdConstant * (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w))
    (by norm_num) (Eventually.of_forall fun γ => (hH γ).aestronglyMeasurable)
    hIH (hD 0).aestronglyMeasurable
    (ae_of_all _ fun x γ _ => by rw [Real.norm_eq_abs]; exact betaCDFProduct_mixedThird_abs_le _ _ _ _)
    (integrable_const _) (ae_of_all _ fun x γ _ => betaCDFProductMixedSecond_hasDerivAt (t x) u v w γ)).2
  simpa only [D, zero_mul, add_zero] using h

/-- The third product derivative is supported in the jitter interval.
The integral of its absolute value pays only its width, yielding `C/s²`. -/
theorem betaCDFProduct_integralThird_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (z u v w : ι → ℝ) {s a b : ℝ} (hs : 0 < s)
    (ha : a ≤ Finset.univ.sup' Finset.univ_nonempty z)
    (hb : Finset.univ.sup' Finset.univ_nonempty z + s ≤ b) :
    |∫ x in Set.Icc a b, betaCDFProductMixedThird (fun i => (x - z i) / s)
        (fun i => -u i / s) (fun i => -v i / s) (fun i => -w i / s)| ≤
      betaCDFProductThirdConstant / s ^ 2 * (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w) := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  let U := fun i => -u i / s
  let V := fun i => -v i / s
  let W := fun i => -w i / s
  let C := betaCDFProductThirdConstant
  let f (x : ℝ) := betaCDFProductMixedThird (fun i => (x - z i) / s) U V W
  have hRestr : Set.Icc m (m + s) ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hEq : (∫ x in Set.Icc a b, f x) = ∫ x in Set.Icc m (m + s), f x :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc hRestr fun x hx =>
      betaCDFProductMixedThird_level_eq_zero_off_interval z U V W hs hx.2
  have hf : Measurable f := measurable_betaCDFProductMixedThird _
    (fun i => (measurable_id.sub_const (z i)).div_const s) U V W
  have hFBound (x : ℝ) : |f x| ≤ C * (manyGroupL3 U * manyGroupL3 V * manyGroupL3 W) :=
    betaCDFProduct_mixedThird_abs_le (fun i => (x - z i) / s) U V W
  have hInt : IntegrableOn (fun x => |f x|) (Set.Icc m (m + s)) volume :=
    (integrable_const (C * (manyGroupL3 U * manyGroupL3 V * manyGroupL3 W))).mono'
      hf.abs.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hFBound x)
  have hScale (g : ι → ℝ) : manyGroupL3 (fun i => -g i / s) = manyGroupL3 g / s := by
    have hEq : (fun i => -g i / s) = fun i => (-s⁻¹) * g i := by funext i; ring
    rw [hEq, manyGroupL3_const_mul, abs_neg, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
  change |∫ x in Set.Icc a b, f x| ≤ C / s ^ 2 * (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w)
  rw [hEq]
  calc
    _ ≤ ∫ x in Set.Icc m (m + s), |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Icc m (m + s), C * (manyGroupL3 U * manyGroupL3 V * manyGroupL3 W) :=
      integral_mono hInt (integrable_const _) hFBound
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hs.le), add_sub_cancel_left,
        smul_eq_mul]
      dsimp only [U, V, W]
      rw [hScale, hScale, hScale]
      field_simp
      ring

set_option maxHeartbeats 600000 in
/-- The expected beta-jittered exact maximum satisfies the mixed third
directional estimate in (5.19), with constant independent of dimension. -/
theorem betaJitteredMaximum_mixedThird_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (z u v w : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ L : ℝ, HasDerivAt (fun γ => deriv (fun α => deriv (fun β =>
      betaJitteredMaximum (fun i => z i + γ * w i + α * v i + β * u i) s) 0) 0) L 0 ∧
      |L| ≤ betaCDFProductThirdConstant / s ^ 2 *
        (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w) := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  let R := ‖u‖ + ‖v‖ + ‖w‖
  let a := m - R
  let b := m + s + R
  let T (x : ℝ) (i : ι) := (x - z i) / s
  let U (i : ι) := -u i / s
  let V (i : ι) := -v i / s
  let W (i : ι) := -w i / s
  let Z (γ α β : ℝ) (i : ι) := z i + γ * w i + α * v i + β * u i
  let Tγ (γ x : ℝ) (i : ι) := T x i + γ * W i
  let G (γ α β : ℝ) := ∫ x in Set.Icc a b, ∏ i, smoothMaximumBetaCDF (Tγ γ x i + α * V i + β * U i)
  let L := -(∫ x in Set.Icc a b, betaCDFProductMixedThird (T x) U V W)
  have hR : 0 ≤ R := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have ha : a ≤ m := sub_le_self _ hR
  have hb : m + s ≤ b := le_add_of_nonneg_right hR
  have ht (i : ι) : Measurable (fun x => T x i) := (measurable_id.sub_const _).div_const _
  have htγ (γ : ℝ) (i : ι) : Measurable (fun x => Tγ γ x i) := (ht i).add_const _
  have hLocal (γ α β : ℝ) (hγ : |γ| ≤ 1) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
      betaJitteredMaximum (Z γ α β) s = b - G γ α β := by
    have hCoord (i : ι) : |Z γ α β i - z i| ≤ R := by
      rw [show Z γ α β i - z i = γ * w i + α * v i + β * u i by dsimp [Z]; ring]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have hw : |w i| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
      have hu : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
      have hW : |γ| * |w i| ≤ ‖w‖ := (mul_le_of_le_one_left (abs_nonneg _) hγ).trans hw
      have hV : |α| * |v i| ≤ ‖v‖ := (mul_le_of_le_one_left (abs_nonneg _) hα).trans hv
      have hU : |β| * |u i| ≤ ‖u‖ := (mul_le_of_le_one_left (abs_nonneg _) hβ).trans hu
      change _ ≤ ‖u‖ + ‖v‖ + ‖w‖
      linarith only [hW, hV, hU]
    let n := Finset.univ.sup' Finset.univ_nonempty (Z γ α β)
    have hl : a ≤ n := by
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
      have hN : Z γ α β i ≤ n := Finset.le_sup' (Z γ α β) hi
      change m - R ≤ n
      rw [show m = z i from he]
      linarith only [hN, (abs_le.mp (hCoord i)).1]
    have hh : n + s ≤ b := by
      have hN : n ≤ m + R := Finset.sup'_le Finset.univ_nonempty (Z γ α β) (fun i hi => by
        have hz : z i ≤ m := Finset.le_sup' z hi
        linarith only [hz, (abs_le.mp (hCoord i)).2])
      change n + s ≤ m + s + R
      linarith only [hN]
    rw [betaJitteredMaximum_eq_sub_integral_cdf (Z γ α β) hs hl hh]
    unfold G
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => Finset.prod_congr rfl fun i _ => by
      congr 1
      dsimp [T, Tγ, U, V, W, Z]
      ring
  have hSmall : ∀ᶠ a : ℝ in 𝓝 0, |a| ≤ 1 := by
    have h : ∀ᶠ a : ℝ in 𝓝 0, a ∈ Set.Ioo (-1) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
    exact h.mono fun _ ha => abs_le.mpr ⟨ha.1.le, ha.2.le⟩
  have hSecond (γ : ℝ) (hγ : |γ| ≤ 1) :
      (deriv (fun α => deriv (fun β => betaJitteredMaximum (Z γ α β) s) 0) 0) =
        -(∫ x in Set.Icc a b, betaCDFProductMixedSecond (Tγ γ x) U V) := by
    have hEq : (fun α => deriv (fun β => betaJitteredMaximum (Z γ α β) s) 0) =ᶠ[𝓝 0]
        (fun α => -deriv (G γ α) 0) := by
      filter_upwards [hSmall] with α hα
      have hInner : (fun β => betaJitteredMaximum (Z γ α β) s) =ᶠ[𝓝 0] fun β => b - G γ α β :=
        hSmall.mono fun β hβ => hLocal γ α β hγ hα hβ
      exact hInner.deriv_eq.trans (deriv_const_sub b)
    have hDeriv : HasDerivAt (fun α => deriv (G γ α) 0)
        (∫ x in Set.Icc a b, betaCDFProductMixedSecond (Tγ γ x) U V) 0 :=
      betaCDFProduct_interval_integral_mixedSecond (Tγ γ) (htγ γ) U V a b
    exact (hDeriv.neg.congr_of_eventuallyEq hEq).deriv
  have hThird : HasDerivAt (fun γ => ∫ x in Set.Icc a b, betaCDFProductMixedSecond (Tγ γ x) U V)
      (∫ x in Set.Icc a b, betaCDFProductMixedThird (T x) U V W) 0 :=
    betaCDFProduct_interval_integral_mixedThird T ht U V W a b
  refine ⟨L, hThird.neg.congr_of_eventuallyEq (hSmall.mono hSecond), ?_⟩
  dsimp only [L]
  rw [abs_neg]
  exact betaCDFProduct_integralThird_abs_le z u v w hs ha hb

end ModerateDeviations
