import ModerateDeviations.TransitionAntipodalSampleAverage
import ModerateDeviations.TransitionAntipodalExceptionalCount
import ModerateDeviations.TransitionAntipodalRateLimits

/-! The sample's first-order expansion from its averaged finite remainder. -/

namespace ModerateDeviations

open Asymptotics MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped ENNReal Topology

noncomputable section

private theorem antipodalProbability_all (n : ℕ) {ν : ℝ} (hν : ν ≤ 1) :
    antipodalActivationProbability n ν ≤ 1 := by
  by_cases hn : 0 < n
  · exact antipodalActivationProbability_le_one hn hν
  · simp [Nat.eq_zero_of_not_pos hn, antipodalActivationProbability]

private theorem antipodalGaussian_formula_positive {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    0 < antipodalGaussianBaseTailFormula n y := by
  have hQ : 2 * normalSurvival y ≤ 1 := by
    rw [show 2 * normalSurvival y = (gaussianReal 0 1).real {x | y < MaximumKind.absolute.scalarScore x} from
      (transitionScalarGaussianTail_eq .absolute hy).symm]
    exact measureReal_le_one
  have h₀ : 0 < 2 * normalSurvival y := mul_pos two_pos (normalSurvival_pos _)
  unfold antipodalGaussianBaseTailFormula
  exact sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hQ) (sub_lt_self _ h₀) hn.ne')

/-- The actual self-normalized sample has the printed centered-count
coefficient at the calibrated log scale. The lower bound on the scale
is checked by both exact calibrations. -/
theorem antipodalPrintedSample_expansion {q ν s : ℝ} (hq : 2 < q)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (hs : 0 ≤ s) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (hLevel : Tendsto (fun n : ℕ => 2 * (n : ℝ) * normalSurvival (x n)) atTop (𝓝 s))
    (hSq : Tendsto (fun n : ℕ => x n ^ 2 / (2 * Real.log (n : ℝ))) atTop (𝓝 1))
    (hFloor : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-2 : ℝ) ≤
      antipodalGaussianBaseTailFormula n (x n) * (antipodalShiftScale n q * x n)) :
    AntipodalSamplingExpansionInput q ν hν₁ x := by
  let h (n : ℕ) := antipodalShiftScale n q
  let P (n : ℕ) := antipodalGaussianBaseTailFormula n (x n)
  let D (n : ℕ) := antipodalGaussianBaseDensity n (x n)
  let R (n : ℕ) := P n * (h n * x n)
  let L (n : ℕ) := Real.log (n : ℝ)
  let u (n : ℕ) := max 0 ((h n + x n * (3 * h n ^ 2)) * (L n + ν))
  let B (n : ℕ) := |D n| / (x n * P n)
  let K := antipodalDerivativeLimit s
  obtain ⟨hScale, hLogScale, hErr, hSc⟩ := antipodalPrinted_sample_rate_limits hq hx hSq
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH : Tendsto h atTop (𝓝 0) := by
    refine (hScale.div_atTop hx).congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
    rfl
  have hPos : ∀ᶠ n in atTop, 0 < h n ∧ 0 < x n ∧ 0 ≤ L n ∧ 0 < P n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hx.eventually_gt_atTop 0, hL.eventually_ge_atTop 0] with n hn hxn hLn
    exact ⟨Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _, hxn, hLn, antipodalGaussian_formula_positive hn hxn.le⟩
  have hB : Tendsto B atTop (𝓝 K) := by
    have hK : 0 ≤ K := (antipodalDerivativeLimit_pos hs).le
    have ht := (antipodalGaussianBaseDensity_tendsto hs hx hLevel).abs
    rw [abs_of_nonneg hK] at ht
    refine ht.congr' ?_
    filter_upwards [hPos] with n hn
    change |D n / (x n * P n)| = _
    rw [abs_div, abs_of_pos (mul_pos hn.2.1 hn.2.2.2)]
  have hPlus : Tendsto (fun n => h n * x n * (L n + ν)) atTop (𝓝 0) := by
    have ht := hLogScale.add (hScale.mul_const ν)
    simpa only [zero_mul, add_zero, mul_add] using ht
  have hu : Tendsto (fun n => x n * u n) atTop (𝓝 0) := by
    have ht := hPlus.mul ((hScale.const_mul 3).const_add 1)
    rw [mul_zero, add_zero, zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hPos] with n hn
    unfold u
    have hRaw : 0 ≤ (h n + x n * (3 * h n ^ 2)) * (L n + ν) := by
      exact mul_nonneg (add_nonneg hn.1.le (mul_nonneg hn.2.1.le (mul_nonneg (by norm_num) (sq_nonneg _))))
        (add_nonneg hn.2.2.1 hν.le)
    rw [max_eq_right hRaw]
    ring
  have hU : Tendsto u atTop (𝓝 0) := by
    refine (hu.div_atTop hx).congr' ?_
    filter_upwards [hPos] with n hn
    field_simp [hn.2.1.ne']
  have hSmallRadius : ∀ᶠ n in atTop, u n < x n := by
    filter_upwards [hU.eventually_lt_const zero_lt_one, hx.eventually_ge_atTop 1] with n huₙ hxₙ
    exact huₙ.trans_le hxₙ
  have hDen : ∀ᶠ n in atTop, 3 * h n ^ 2 * (L n + ν) < 1 := by
    have ht := (hPlus.const_mul 3).eventually_lt_const (show (3 : ℝ) * 0 < 1 by norm_num)
    filter_upwards [ht, hPos, hH.eventually_le_const zero_lt_one, hx.eventually_ge_atTop 1] with n hn hp hh hxₙ
    apply lt_of_le_of_lt _ hn
    have hhx : h n ≤ x n := hh.trans hxₙ
    have hW : 0 ≤ L n + ν := add_nonneg hp.2.2.1 hν.le
    have hCmp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhx hW) (mul_nonneg (show 0 ≤ (3 : ℝ) by norm_num) hp.1.le)
    nlinarith
  have hErrAbs : Tendsto (fun n => rademacherRelativeTailError n (2 * x n)) atTop (𝓝 0) := by
    have ht := hErr.mul hScale
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hPos] with n hn
    exact div_mul_cancel₀ _ (mul_ne_zero hn.1.ne' hn.2.1.ne')
  obtain ⟨C, hC, hBound⟩ := antipodalGaussianBaseDensityEnvelope_eventually_bounded hs hx hLevel
  have hTail : ∀ᶠ n in atTop, ∀ y : ℝ, |y - x n| ≤ u n →
      0 < antipodalGaussianBaseTailFormula n y ∧ antipodalGaussianBaseTailFormula n y ≤ 2 * P n := by
    have ht := (hu.const_mul C).mul (Real.continuous_exp.continuousAt.tendsto.comp hu)
    simp only [mul_zero, zero_mul] at ht
    filter_upwards [ht.eventually_le_const zero_lt_one, hBound, hPos, hSmallRadius,
      eventually_gt_atTop (0 : ℕ)] with n hMaj hBd hp huₙ hn
    intro y hy
    have hy₀ : 0 ≤ y := by linarith [(abs_le.mp hy).1]
    refine ⟨antipodalGaussian_formula_positive hn hy₀, ?_⟩
    have hDP := (div_le_iff₀ (mul_pos hp.2.1 hp.2.2.2)).1 hBd.2
    have hy' : |x n - y| ≤ u n := by rwa [abs_sub_comm]
    have hk : |antipodalGaussianBaseTailFormula n y - P n| ≤ P n := by
      calc
        _ ≤ |x n - y| * ((2 * (n : ℝ) * gaussianPDFReal 0 1 (x n)) * Real.exp (x n * |x n - y|)) :=
          antipodalGaussianBaseTailFormula_increment_bound n hp.2.1.le hy₀
        _ ≤ u n * ((C * (x n * P n)) * Real.exp (x n * u n)) := by
          have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy' hp.2.1.le)
          have hDP₀ : 0 ≤ 2 * (n : ℝ) * gaussianPDFReal 0 1 (x n) :=
            mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)
          have hRight₀ : 0 ≤ C * (x n * P n) := mul_nonneg hC.le (mul_nonneg hp.2.1.le hp.2.2.2.le)
          exact mul_le_mul hy' (mul_le_mul hDP hE (Real.exp_nonneg _) hRight₀)
            (mul_nonneg hDP₀ (Real.exp_nonneg _)) (le_max_left _ _)
        _ = P n * ((C * (x n * u n)) * Real.exp (x n * u n)) := by ring
        _ ≤ P n := mul_le_of_le_one_right hp.2.2.2.le hMaj
    linarith [le_abs_self (antipodalGaussianBaseTailFormula n y - P n)]
  let μ (n : ℕ) := activationSampleLaw n n (antipodalActivationProbability n ν) (antipodalProbability_all n hν₁)
  let E (n : ℕ) : Set (Fin n → ActivationRowState n) := {s | L n < (activationSampleCount s : ℝ)}
  let M (n : ℕ) := ∫ s in E n, |(activationSampleCount s : ℝ) - ν| ∂μ n
  have hM : Tendsto M atTop (𝓝 0) := by
    have hZ : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_div_atTop _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
    · exact Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _
    · filter_upwards [antipodalCount_exception_integral_eventually_le_rpow hν hν₁
        (fun n => antipodalProbability_all n hν₁) id 1] with n hn
      change M n ≤ _
      simpa only [M, μ, E, L, id_eq, Real.rpow_neg_one, div_eq_mul_inv] using hn
  have hBeta : Tendsto (fun n => (μ n).real (E n) / R n) atTop (𝓝 0) := by
    have hZ : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_div_atTop _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
    · filter_upwards [hPos] with n hn
      exact div_nonneg measureReal_nonneg (mul_nonneg hn.2.2.2.le (mul_nonneg hn.1.le hn.2.1.le))
    · filter_upwards [hPos, hFloor, eventually_gt_atTop (0 : ℕ),
        antipodalCount_exception_eventually_le_rpow hν (fun n => antipodalProbability_all n hν₁) id 3] with n hp hf hn hb
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hR : 0 < R n := mul_pos hp.2.2.2 (mul_pos hp.1 hp.2.1)
      have hPow : (n : ℝ) ^ (-3 : ℝ) / (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) := by
        rw [← Real.rpow_sub hn', show (-3 - -2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      calc
        _ ≤ (n : ℝ) ^ (-3 : ℝ) / R n := div_le_div_of_nonneg_right hb hR.le
        _ ≤ (n : ℝ) ^ (-3 : ℝ) / (n : ℝ) ^ (-2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hn'.le _) (Real.rpow_pos_of_pos hn' _) hf
        _ = _ := hPow
  unfold AntipodalSamplingExpansionInput
  apply Metric.tendsto_nhds.2
  intro η hη
  let e := η / (1 + 4 * ν * K)
  have hK : 0 < K := antipodalDerivativeLimit_pos hs
  have hBase : 0 < 1 + 4 * ν * K := by positivity
  have he : 0 < e := div_pos hη hBase
  have heBound : K * (e * (2 * ν)) < η := by
    unfold e
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    apply (div_lt_iff₀ hBase).2
    nlinarith only [hη, mul_pos (mul_pos hη hν) hK]
  let Q (n : ℕ) := B n * (e * (2 * ν) + (1 + e) * 3 * (h n * x n) * (2 * ν)) +
    (2 * Real.exp 1) * (rademacherRelativeTailError n (2 * x n) / (h n * x n)) +
    (μ n).real (E n) / R n + B n * M n
  have hQ : Tendsto Q atTop (𝓝 (K * (e * (2 * ν)))) := by
    have hScale' := ((hScale.const_mul ((1 + e) * 3)).mul_const (2 * ν)).const_add (e * (2 * ν))
    have ht := (((hB.mul hScale').add (hErr.const_mul (2 * Real.exp 1))).add hBeta).add (hB.mul hM)
    simpa only [mul_zero, zero_mul, add_zero] using ht
  have hunif := antipodalGaussianBaseTailFormula_uniform_increment hx hLevel hu (fun n => le_max_left _ _) he
  filter_upwards [hQ.eventually_lt_const heBound, hunif, hTail, hDen, hPos, hSmallRadius,
    hErrAbs.eventually_le_const zero_lt_one, hSc.eventually_le_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hQn hUnif hTailn hDenn hp hUn hEn hSce hn
  have hR : 0 < R n := mul_pos hp.2.2.2 (mul_pos hp.1 hp.2.1)
  have hPr := antipodalPrintedSampleTail_average_remainder hn (show 0 < q by linarith) hν.le hν₁ hp.2.1.le
    he.le hUn (show x n + u n ≤ 2 * x n by linarith) (mul_nonneg two_pos.le hp.2.1.le)
    hSce hEn hUnif hTailn hDenn (le_max_right _ _)
  have hNorm := div_le_div_of_nonneg_right hPr hR.le
  apply lt_of_le_of_lt _ hQn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR]
  refine hNorm.trans_eq ?_
  unfold Q B R
  change (|D n| * (e * h n * (2 * ν) + (1 + e) * x n * (3 * h n ^ 2) * (2 * ν)) +
    Real.exp 1 * rademacherRelativeTailError n (2 * x n) * (2 * P n) + (μ n).real (E n) +
      |D n| * h n * M n) / (P n * (h n * x n)) = _
  have hhₙ : h n ≠ 0 := hp.1.ne'
  have hxₙ : x n ≠ 0 := hp.2.1.ne'
  have hPₙ : P n ≠ 0 := hp.2.2.2.ne'
  generalize h n = h₀ at hhₙ ⊢
  generalize x n = x₀ at hxₙ ⊢
  generalize P n = P₀ at hPₙ ⊢
  field_simp [hhₙ, hxₙ, hPₙ]
  ring

end

end ModerateDeviations
