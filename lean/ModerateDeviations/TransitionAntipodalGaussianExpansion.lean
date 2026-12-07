import ModerateDeviations.TransitionAntipodalDomination
import ModerateDeviations.SharpnessGaussianAbsSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Gaussian first-order expansion in the nearly opposite pair example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1 Filter
open scoped Topology

noncomputable section

private theorem antipodal_integrable_exp_abs (t : ℝ) :
    Integrable (fun g : ℝ => Real.exp (t * |g|)) (gaussianReal 0 1) := by
  have hId : (gaussianReal 0 1).map id = gaussianReal 0 1 := Measure.map_id
  have hM (s : ℝ) : Integrable (fun g : ℝ => Real.exp (s * g)) (gaussianReal 0 1) := by
    change Integrable (fun g : ℝ => Real.exp (s * id g)) (gaussianReal 0 1)
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal hId]
    exact Real.exp_pos _
  apply ((hM t).add (hM (-t))).mono' (measurable_abs.const_mul t).exp.aestronglyMeasurable
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  by_cases hg : 0 ≤ g
  · rw [abs_of_nonneg hg]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge hg), mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

private theorem antipodal_sqrt_one_add_sub_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ Real.sqrt (1 + u) - 1 ∧ Real.sqrt (1 + u) - 1 ≤ u := by
  have hL : 1 ≤ Real.sqrt (1 + u) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + u by linarith)
  have hEq : (1 + u - Real.sqrt (1 + u)) * (1 + u + Real.sqrt (1 + u)) = (1 + u) * u := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + u by linarith)]
  have hU : Real.sqrt (1 + u) ≤ 1 + u := by
    have hProd := mul_nonneg (show 0 ≤ 1 + u by linarith) hu
    rw [← hEq] at hProd
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hProd (by linarith))
  exact ⟨sub_nonneg.mpr hL, by linarith⟩

private theorem antipodal_gaussian_shift_integral {x h v : ℕ → ℝ} {s ν : ℝ}
    (hs : 0 ≤ s) (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hh : ∀ᶠ n in atTop, 0 < h n)
    (hScale : Tendsto (fun n => h n * x n) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 ν))
    (hv₀ : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ 1) :
    Tendsto (fun n => ∫ g : ℝ,
      (antipodalGaussianBaseTailFormula n
          (max 0 (x n * Real.sqrt (1 + h n ^ 2 * v n) - h n * Real.sqrt (v n) * |g|)) -
        antipodalGaussianBaseTailFormula n (x n)) /
          (antipodalGaussianBaseTailFormula n (x n) * (h n * x n)) ∂gaussianReal 0 1)
      atTop (𝓝 (antipodalDerivativeLimit s * Real.sqrt (2 * ν / Real.pi))) := by
  let y (n : ℕ) (g : ℝ) := x n * Real.sqrt (1 + h n ^ 2 * v n) - h n * Real.sqrt (v n) * |g|
  let δ (n : ℕ) := Real.sqrt (1 + h n ^ 2 * v n) - 1
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let T (n : ℕ) (g : ℝ) := (antipodalGaussianBaseTailFormula n (max 0 (y n g)) - P n) / (P n * (h n * x n))
  have hSmall : Tendsto h atTop (𝓝 0) := by
    refine (hScale.div_atTop hx).congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hδ : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ h n ^ 2 * v n :=
    hv₀.mono fun n hn => antipodal_sqrt_one_add_sub_bounds _ (mul_nonneg (sq_nonneg _) hn.1)
  have hErr : Tendsto (fun n => x n * δ n / h n) atTop (𝓝 0) := by
    have ht := hScale.mul hv
    rw [zero_mul] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [hδ, hh, hx.eventually_gt_atTop 0] with n hn hhₙ hxₙ
      exact div_nonneg (mul_nonneg hxₙ.le hn.1) hhₙ.le
    · filter_upwards [hδ, hh, hx.eventually_gt_atTop 0] with n hn hhₙ hxₙ
      apply (div_le_iff₀ hhₙ).2
      calc
        x n * δ n ≤ x n * (h n ^ 2 * v n) := mul_le_mul_of_nonneg_left hn.2 hxₙ.le
        _ = _ := by ring
  have hPoint (g : ℝ) : Tendsto (fun n => T n g) atTop
      (𝓝 ((antipodalDerivativeLimit s * Real.sqrt ν) * |g|)) := by
    have hV := hv.sqrt.mul_const |g|
    have hShift : Tendsto (fun n => (x n - y n g) / h n) atTop (𝓝 (Real.sqrt ν * |g|)) := by
      have ht := hV.sub hErr
      simp only [sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hh] with n hn
      unfold y δ
      field_simp [hn.ne']
      ring
    have hProd : Tendsto (fun n => h n * Real.sqrt (v n) * |g|) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hSmall.mul hv.sqrt).mul_const |g|
    have hY : ∀ᶠ n in atTop, 0 ≤ y n g := by
      filter_upwards [hx.eventually_ge_atTop 1, hProd.eventually_lt_const zero_lt_one, hδ] with n hxn hp hd
      unfold y
      have h := mul_nonneg (show 0 ≤ x n by linarith) hd.1
      dsimp only [δ] at h
      nlinarith
    have hp := antipodalGaussianBaseTailFormula_local_increment hs hx hLevel hh hScale hShift
    rw [← mul_assoc] at hp
    refine hp.congr' ?_
    filter_upwards [hY] with n hn
    simp only [T, P, max_eq_right hn]
  obtain ⟨C, hC, hBound⟩ := antipodalGaussianBaseDensityEnvelope_eventually_bounded hs hx hLevel
  let B (g : ℝ) := (C * Real.exp 2) * Real.exp (2 * |g|)
  have hB : Integrable B (gaussianReal 0 1) := (antipodal_integrable_exp_abs 2).const_mul _
  have hTmeas (n : ℕ) : Measurable (T n) := by
    have hF : Continuous (antipodalGaussianBaseTailFormula n) := continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_antipodalGaussianBaseTailFormula n t).continuousAt
    have hY : Measurable (y n) := measurable_const.sub (measurable_abs.const_mul _)
    exact ((hF.measurable.comp (measurable_const.max hY)).sub_const _).div_const _
  have hTbound : ∀ᶠ n in atTop, ∀ g, ‖T n g‖ ≤ B g := by
    filter_upwards [hBound, hh, hx.eventually_gt_atTop 0, hδ, hv₀, hScale.eventually_le_const zero_lt_one]
        with n hBn hhn hxn hδn hvn hSc
    intro g
    let t := max 0 (y n g)
    have hDist : |x n - t| ≤ h n * (1 + |g|) := by
      have hS : Real.sqrt (v n) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hvn.2
      have hMain : |x n - y n g| ≤ h n * (1 + |g|) := by
        have hR : x n * δ n ≤ h n := by
          calc
            _ ≤ x n * (h n ^ 2 * v n) := mul_le_mul_of_nonneg_left hδn.2 hxn.le
            _ = h n * v n * (h n * x n) := by ring
            _ ≤ h n * v n := mul_le_of_le_one_right (mul_nonneg hhn.le hvn.1) hSc
            _ ≤ h n := mul_le_of_le_one_right hhn.le hvn.2
        have hG : h n * Real.sqrt (v n) * |g| ≤ h n * |g| :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hhn.le hS) (abs_nonneg _)
        calc
          _ = |h n * Real.sqrt (v n) * |g| - x n * δ n| := by unfold y δ; congr 1; ring
          _ ≤ abs (h n * Real.sqrt (v n) * |g|) + |x n * δ n| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hxn.le hδn.1)]
            linarith
      by_cases ht : 0 ≤ y n g
      · simpa only [t, max_eq_right ht] using hMain
      · unfold t
        rw [max_eq_left (le_of_not_ge ht), sub_zero, abs_of_pos hxn]
        calc
          x n ≤ x n - y n g := by linarith
          _ ≤ |x n - y n g| := le_abs_self _
          _ ≤ _ := hMain
    have hExp : Real.exp (x n * |x n - t|) ≤ Real.exp (1 + |g|) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ x n * (h n * (1 + |g|)) := mul_le_mul_of_nonneg_left hDist hxn.le
        _ = (1 + |g|) * (h n * x n) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hSc
    have hP : 0 < P n := hBn.1
    have hProd : 0 < P n * (h n * x n) := mul_pos hP (mul_pos hhn hxn)
    have hEqProd : P n * (h n * x n) = h n * (x n * P n) := by ring
    unfold B
    rw [mul_assoc, ← Real.exp_add]
    change ‖T n g‖ ≤ C * Real.exp (2 + 2 * |g|)
    rw [Real.norm_eq_abs]
    change |(antipodalGaussianBaseTailFormula n t - P n) / (P n * (h n * x n))| ≤ _
    rw [abs_div, abs_of_pos hProd, hEqProd, ← div_div]
    have hStep : |antipodalGaussianBaseTailFormula n t - P n| / h n ≤
        (1 + |g|) * ((2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) * Real.exp (1 + |g|)) := by
      apply (div_le_iff₀ hhn).2
      calc
        _ ≤ |x n - t| * ((2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) * Real.exp (x n * |x n - t|)) :=
          antipodalGaussianBaseTailFormula_increment_bound n hxn.le (le_max_left _ _)
        _ ≤ (h n * (1 + |g|)) * ((2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) * Real.exp (1 + |g|)) := by
          have hPDF₀ : 0 ≤ 2 * (n : ℝ) * gaussianPDFReal 0 1 (x n) :=
            mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)
          exact mul_le_mul hDist (mul_le_mul_of_nonneg_left hExp hPDF₀)
            (mul_nonneg hPDF₀ (Real.exp_nonneg _)) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (1 + |g|) * ((2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) * Real.exp (1 + |g|)) / (x n * P n) :=
        div_le_div_of_nonneg_right hStep (mul_pos hxn hP).le
      _ = ((2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) / (x n * P n)) *
          ((1 + |g|) * Real.exp (1 + |g|)) := by ring
      _ ≤ C * (Real.exp (1 + |g|) * Real.exp (1 + |g|)) := by
        refine mul_le_mul hBn.2 (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) (by positivity) hC.le
        linarith [Real.add_one_le_exp (1 + |g|)]
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hLimit : (∫ g : ℝ, (antipodalDerivativeLimit s * Real.sqrt ν) * |g| ∂gaussianReal 0 1) =
      antipodalDerivativeLimit s * Real.sqrt (2 * ν / Real.pi) := by
    rw [integral_const_mul, standardNormal_integral_abs, mul_assoc, ← Real.sqrt_mul' ν (by positivity : 0 ≤ 2 / Real.pi)]
    congr 2
    ring
  rw [← hLimit]
  exact tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun n => (hTmeas n).aestronglyMeasurable)
    (hTbound.mono fun n hn => ae_of_all _ hn) hB (ae_of_all _ hPoint)

/-- The actual Gaussian comparator has the printed first-order expansion,
with no remainder assumption. -/
theorem antipodalPrintedGaussian_expansion {q ν s : ℝ} (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hs : 0 ≤ s)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hScale : Tendsto (fun n => antipodalShiftScale n q * x n) atTop (𝓝 0)) :
    AntipodalGaussianExpansionInput q ν x := by
  let h (n : ℕ) := antipodalShiftScale n q
  let v (n : ℕ) := antipodalCountVariance n ν
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let G (n : ℕ) := antipodalPrintedGaussianTail n q ν (x n)
  have hh : ∀ᶠ n in atTop, 0 < h n := (eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hv : Tendsto v atTop (𝓝 ν) := antipodalCountVariance_tendsto ν
  have hv₀ : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hu₀ : 0 ≤ ν / (n : ℝ) := div_nonneg hν (Nat.cast_nonneg _)
    have hu₁ : ν / (n : ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hn')).2 (hν₁.trans hn')
    exact ⟨mul_nonneg hν (sub_nonneg.mpr hu₁),
      (mul_le_of_le_one_right hν (sub_le_self _ hu₀)).trans hν₁⟩
  have hG : Tendsto (fun n => (G n - P n) / (P n * (h n * x n))) atTop
      (𝓝 (antipodalDerivativeLimit s * Real.sqrt (2 * ν / Real.pi))) := by
    have ht := antipodal_gaussian_shift_integral hs hx hLevel hh hScale hv hv₀
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ), hh] with n hn hhn
    have hn₀ : 0 < n := (by decide : 0 < 2).trans_le hn
    let y (g : ℝ) := max 0 (x n * Real.sqrt (1 + h n ^ 2 * v n) - h n * Real.sqrt (v n) * |g|)
    let F := antipodalGaussianBaseTailFormula n
    have hG_eq : G n = ∫ g : ℝ, F (y g) ∂gaussianReal 0 1 := by
      unfold G
      rw [antipodalPrintedGaussianTail_eq_target hn q ν hν₁,
        antipodalSample_gaussian_absoluteTail_eq hn hn₀]
      have hvEq := antipodalCommonVariance_eq_shiftScale (q := q) hn₀ hν
      change _ = ∫ g : ℝ, antipodalGaussianBaseTailFormula n (y g) ∂gaussianReal 0 1
      simp only [antipodalRowSigma, hvEq, antipodalGaussianBaseTail_eq_formula_max hn₀]
      change (∫ g : ℝ, F (max 0 (x n * Real.sqrt (1 + h n ^ 2 * v n) -
        Real.sqrt (h n ^ 2 * v n) * |g|)) ∂gaussianReal 0 1) = _
      rw [Real.sqrt_mul (sq_nonneg (h n)), Real.sqrt_sq hhn.le]
    have hI : Integrable (fun g => F (y g)) (gaussianReal 0 1) := by
      have hF : Continuous F := continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_antipodalGaussianBaseTailFormula n t).continuousAt
      have hY : Measurable y := measurable_const.max (measurable_const.sub (measurable_abs.const_mul _))
      apply (integrable_const 1).mono' (hF.measurable.comp hY).aestronglyMeasurable
      filter_upwards with g
      rw [Real.norm_eq_abs, Function.comp_apply, show F (y g) = antipodalGaussianBaseTail n (y g) from
        (antipodalGaussianBaseTail_eq n (le_max_left _ _)).symm]
      unfold antipodalGaussianBaseTail
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    change (∫ g, (F (y g) - P n) / (P n * (h n * x n)) ∂gaussianReal 0 1) = _
    rw [integral_div, integral_sub hI (integrable_const _), integral_const,
      measureReal_univ_eq_one, one_smul, ← hG_eq]
  have hD := antipodalGaussianBaseDensity_tendsto hs hx hLevel
  have hV := (((hv.const_mul 2).div_const Real.pi).sqrt)
  have ht := hG.sub (hD.mul hV)
  rw [sub_self] at ht
  unfold AntipodalGaussianExpansionInput
  refine ht.congr' ?_
  obtain ⟨_, _, hP⟩ := antipodalGaussianBaseDensityEnvelope_eventually_bounded hs hx hLevel
  filter_upwards [hP, hh, hx.eventually_gt_atTop 0] with n hp hhₙ hxₙ
  change (G n - P n) / (P n * (h n * x n)) - antipodalGaussianBaseDensity n (x n) /
    (x n * P n) * Real.sqrt (2 * v n / Real.pi) =
      (G n - P n - antipodalGaussianBaseDensity n (x n) * h n * Real.sqrt (2 * v n / Real.pi)) /
        (P n * (h n * x n))
  have hPn : 0 < P n := hp.1
  generalize Real.sqrt (2 * v n / Real.pi) = w
  field_simp [hPn.ne', hhₙ.ne', hxₙ.ne']
  ring

/-- The exact lower bound once the sample expansion is supplied. The Gaussian
expansion comes from the actual comparator law. -/
theorem antipodalPrinted_relative_error_limit_of_sampling_expansion
    {q ν s : ℝ} (hν : 0 < ν) (hν₀ : ν < 1 / 16) (hν₁ : ν ≤ 1) (hs : 0 ≤ s)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hScale : Tendsto (fun n => antipodalShiftScale n q * x n) atTop (𝓝 0))
    (hSample : AntipodalSamplingExpansionInput q ν hν₁ x) :
    Tendsto (fun n =>
      |antipodalPrintedSampleTail n q ν hν₁ (x n) / antipodalPrintedGaussianTail n q ν (x n) - 1| /
        (antipodalShiftScale n q * x n)) atTop
      (𝓝 (antipodalDerivativeLimit s * (Real.sqrt (2 * ν / Real.pi) - 2 * ν * Real.exp (-ν)))) :=
  antipodalPrinted_relative_error_limit_of_expansions hν hν₀ hν₁ hs hx hLevel hScale hSample
    (antipodalPrintedGaussian_expansion hν.le hν₁ hs hx hLevel hScale)

end

end ModerateDeviations
