import ModerateDeviations.TransitionClippedGaussianAverage

/-! Joint replacement using the operator norm for the first and third derivatives. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators Matrix

noncomputable section

/-- On a finite maximum-norm vector, the absolute sum of a linear form's
coordinate coefficients is bounded by its operator norm. -/
theorem transition_coordinate_sum_le_linear_norm {d : ℕ} (L : Vector d →L[ℝ] ℝ) :
    (∑ j, |L (Pi.single j 1)|) ≤ ‖L‖ := by
  classical
  let e (j : Fin d) : Vector d := Pi.single j 1
  let w (j : Fin d) : ℝ := if 0 ≤ L (e j) then 1 else -1
  have hW : ‖w‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    change |w j| ≤ 1
    unfold w
    split_ifs <;> norm_num
  have hBasis : (∑ j, w j • e j) = w := by
    funext j
    simp [e, Pi.smul_apply, Pi.single_apply, mul_ite]
  have hAbs (j : Fin d) : |L (e j)| = w j * L (e j) := by
    by_cases h : 0 ≤ L (e j)
    · simp [w, h, abs_of_nonneg h]
    · simp [w, h, abs_of_neg (lt_of_not_ge h)]
  calc
    _ = ∑ j, w j * L (e j) := Finset.sum_congr rfl (fun j _ => hAbs j)
    _ = L (∑ j, w j • e j) := by rw [map_sum]; simp [map_smul]
    _ = L w := congrArg (fun y => L y) hBasis
    _ ≤ ‖L w‖ := le_abs_self _
    _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hW

/-- A positive measurable unit-bounded test has positive expectation under
any probability law. -/
theorem transition_clipped_integral_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hPos : ∀ ω, 0 < f ω) (hOne : ∀ ω, f ω ≤ 1) :
    0 < ∫ ω, f ω ∂μ := by
  have hInt := (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ).mono'
    hf.aestronglyMeasurable (ae_of_all μ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_pos (hPos ω)] using hOne ω)
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hPos ω).le) hInt]
  have hSupport : Function.support f = univ := Set.eq_univ_of_forall (fun ω => (hPos ω).ne')
  rw [hSupport, measure_univ]
  exact zero_lt_one

/-- The three log costs for the actual clipped rows. The covariance step
uses the absolute sum of Hessian entries, while the first and third
derivatives are needed only in operator norm. -/
theorem transition_clipped_jointLogComparison_norm_third
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {D : Fin n → Ω → Vector d} {F : Vector d → ℝ} {A₁ A₂ A₃ t C₀ : ℝ}
    (hRows : BoundedIndependentHypotheses μ D t) (hF : ContDiff ℝ 3 F)
    (hPos : ∀ w, 0 < F w) (hOne : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w)
    (h₂ : ∀ w, (∑ j : Fin d, ∑ k : Fin d,
      |iteratedFDeriv ℝ 2 F w (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)|) ≤ A₂ * F w)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃ * F w)
    (hC₀ : A₁ * t ≤ C₀) (v : Vector d)
    (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (sumVector D)) :
    |Real.log ((∫ ω, F (v + sumVector D ω) ∂μ) / (∫ x, F x ∂gaussianLaw B))| ≤
      (5 * Real.exp (4 * C₀) / (6 * (1 - (Real.sqrt 2)⁻¹))) * A₃ *
        (∑ i, ∫ ω, ‖D i ω‖ ^ 3 ∂μ) + A₁ * ‖v‖ +
      A₂ * ‖fun j k => (B * B.transpose) j k - (A * A.transpose) j k‖ / 2 := by
  let M := ∫ ω, F (v + sumVector D ω) ∂μ
  let P := ∫ x, F (v + x) ∂gaussianLaw A
  let R := ∫ x, F x ∂gaussianLaw A
  let S := ∫ x, F x ∂gaussianLaw B
  have hD : Measurable (sumVector D) := Finset.measurable_sum _ (fun i _ => hRows.measurable i)
  have hMp : 0 < M := transition_clipped_integral_pos
    (hF.continuous.measurable.comp (measurable_const.add hD)) (fun ω => hPos _) (fun ω => hOne _)
  have hPp : 0 < P := transition_clipped_integral_pos (μ := gaussianLaw A)
    (hF.continuous.measurable.comp (measurable_const.add measurable_id)) (fun x => hPos _) (fun x => hOne _)
  have hRp : 0 < R := transition_clipped_integral_pos (μ := gaussianLaw A) hF.continuous.measurable hPos hOne
  have hSp : 0 < S := transition_clipped_integral_pos (μ := gaussianLaw B) hF.continuous.measurable hPos hOne
  have hRep := transitionMultiplicativeReplacement hRows hF hPos hOne h₁ h₃ hC₀ v A hA
  have hMean := transition_test_meanShift_log_le (gaussianLaw A) (hF.differentiable (by norm_num))
    hPos hOne h₁ v
  have hCov := gaussianLogExpectation_comparison F (hF.of_le (by decide)) hPos hOne
    (fun w => (transition_coordinate_sum_le_linear_norm _).trans (h₁ w)) h₂ A B 0
  simp only [zero_add] at hCov
  change |Real.log (M / S)| ≤ _
  have hLog : Real.log (M / S) = Real.log (M / P) + Real.log (P / R) - Real.log (S / R) := by
    rw [Real.log_div hMp.ne' hSp.ne', Real.log_div hMp.ne' hPp.ne', Real.log_div hPp.ne' hRp.ne',
      Real.log_div hSp.ne' hRp.ne']
    ring
  rw [hLog, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add hRep hMean)) hCov

/-- Multiplying a log-controlled ratio by an endpoint with additive corridor
error yields the averaged relative budget. -/
theorem transition_clipped_average_of_log_and_endpoint {M S p B θ K L : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hp : 0 < p) (hB : 0 ≤ B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hLog : |Real.log (M/S)| ≤ K*θ) (hEnd : |S/p-1| ≤ L*θ+B/p) :
    |M/p-1| ≤ (Real.exp K * (K+L+1)) * (θ+B/p) := by
  let u := K*θ
  have hu : 0 ≤ u := mul_nonneg hK hθ
  have huK : u ≤ K := by
    dsimp only [u]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ' hK
  have hRatio : 0 < M/S := div_pos hM hS
  have hLo : Real.exp (-u) ≤ M/S := by
    rw [← Real.exp_log hRatio]
    exact Real.exp_le_exp.mpr (abs_le.mp hLog).1
  have hHi : M/S ≤ Real.exp u := by
    rw [← Real.exp_log hRatio]
    exact Real.exp_le_exp.mpr (abs_le.mp hLog).2
  have hHi' : M/S ≤ Real.exp K := hHi.trans (Real.exp_le_exp.mpr huK)
  have hExp : Real.exp u-1 ≤ u*Real.exp u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    nlinarith only [h]
  have hDev : |M/S-1| ≤ u*Real.exp K := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := le_mul_of_one_le_right hu (Real.one_le_exp_iff.mpr hK)
      linarith only [h, hLo, Real.add_one_le_exp (-u)]
    · have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huK) hu
      linarith only [h, hHi, hExp]
  have hRe : M/p-1 = (M/S)*(S/p-1)+(M/S-1) := by
    field_simp [hS.ne', hp.ne']
    ring
  rw [hRe]
  calc
    _ ≤ |(M/S)*(S/p-1)| + |M/S-1| := abs_add_le _ _
    _ ≤ Real.exp K * (L*θ+B/p) + u*Real.exp K := by
      rw [abs_mul, abs_of_pos hRatio]
      exact add_le_add (mul_le_mul hHi' hEnd (abs_nonneg _) (Real.exp_nonneg _)) hDev
    _ ≤ _ := by
      have hTail := div_nonneg hB hp.le
      have h := mul_nonneg (Real.exp_pos K).le
        (add_nonneg hθ (mul_nonneg (add_nonneg hK hL) hTail))
      dsimp only [u]
      nlinarith only [h]

end

end ModerateDeviations
