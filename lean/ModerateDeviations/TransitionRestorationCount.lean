import ModerateDeviations.EnvelopeCount

/-! Exponentially weighted discard counts in the transition comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

omit [MeasurableSpace Ω] in
/-- Positive discard counts are at least one. -/
theorem discardedEnvelopeCount_zero_or_one_le (X : Fin n → Ω → Vector d) (T : ℝ) (ω : Ω) :
    discardedEnvelopeCount X T ω = 0 ∨ 1 ≤ discardedEnvelopeCount X T ω := by
  classical
  unfold discardedEnvelopeCount exceptionalCount
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h : ((Finset.univ : Finset (Fin n)).filter
      (fun i => observedTruncationMask T (fun i => X i ω) i = true)).card = 0
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast Nat.pos_of_ne_zero h)

/-- A constant for the exponentially weighted mass of samples with discards. -/
def transitionDiscardWeightConstant (t : ℝ) : ℝ :=
  (Real.exp (t + 1) - 1) * Real.exp (Real.exp (t + 1) - 1)

private theorem exp_sub_one_le_mul_exp (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

/-- The exponential weight of the event of at least one discarded row
is proportional to the expected number of discarded rows. -/
theorem integral_exp_discardedEnvelopeCount_pos_le (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) {t T budget : ℝ} (ht : 0 ≤ t) (hBudget : budget ≤ 1)
    (hMean : (∑ i, μ.real {ω | T < ‖X i ω‖}) ≤ budget) :
    (∫ ω in {ω | 0 < discardedEnvelopeCount X T ω},
      Real.exp (t * discardedEnvelopeCount X T ω) ∂μ) ≤ transitionDiscardWeightConstant t * budget := by
  let N := discardedEnvelopeCount X T
  let S : Set Ω := {ω | 0 < N ω}
  let a := Real.exp (t + 1) - 1
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_discardedEnvelopeCount hMeas T)
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hBudgetNonneg : 0 ≤ budget := (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)).trans hMean
  obtain ⟨hExp, _⟩ := discardedEnvelopeCount_mgf_bound hMeas hIndep t T
  obtain ⟨hBigExp, hBigMgf⟩ := discardedEnvelopeCount_mgf_bound hMeas hIndep (t + 1) T
  have hPoint (ω : Ω) : S.indicator (fun ω => Real.exp (t * N ω)) ω ≤
      Real.exp ((t + 1) * N ω) - 1 := by
    rcases discardedEnvelopeCount_zero_or_one_le X T ω with hZero | hOne
    · have hw : ω ∉ S := by simpa only [S, Set.mem_setOf_eq, N, hZero] using (lt_irrefl (0 : ℝ))
      simp only [Set.indicator_of_not_mem hw, N, hZero, mul_zero, Real.exp_zero, sub_self, le_refl]
    · have hw : ω ∈ S := zero_lt_one.trans_le hOne
      rw [Set.indicator_of_mem hw, add_mul, one_mul, Real.exp_add, le_sub_iff_add_le]
      have hFirst : 1 ≤ Real.exp (t * N ω) := Real.one_le_exp (mul_nonneg ht (zero_le_one.trans hOne))
      have hSecond : 2 ≤ Real.exp (N ω) := by linarith only [Real.add_one_le_exp (N ω), hOne]
      calc
        Real.exp (t * N ω) + 1 ≤ Real.exp (t * N ω) * 2 := by linarith only [hFirst]
        _ ≤ Real.exp (t * N ω) * Real.exp (N ω) :=
          mul_le_mul_of_nonneg_left hSecond (Real.exp_nonneg _)
  have hIntegral := integral_mono (hExp.indicator hS) (hBigExp.sub (integrable_const (1 : ℝ))) hPoint
  rw [integral_indicator hS] at hIntegral
  simp only [Pi.sub_apply, integral_sub hBigExp (integrable_const (1 : ℝ)),
    integral_const, measureReal_univ_eq_one, one_smul] at hIntegral
  have hMgf : (∫ ω, Real.exp ((t + 1) * N ω) ∂μ) ≤ Real.exp (a * budget) :=
    hBigMgf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMean ha))
  change (∫ ω in S, Real.exp (t * N ω) ∂μ) ≤ a * Real.exp a * budget
  calc
    _ ≤ Real.exp (a * budget) - 1 := hIntegral.trans (sub_le_sub_right hMgf _)
    _ ≤ (a * budget) * Real.exp (a * budget) := exp_sub_one_le_mul_exp _
    _ ≤ (a * budget) * Real.exp a := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hBudget ha))
      (mul_nonneg ha hBudgetNonneg)
    _ = _ := by ring

/-- The weighted estimate gives an absolute bound on a large discard count
in units of any reference tail above the specified exponential. -/
theorem discardedEnvelopeCount_large_le_relative (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) {t T a budget p : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hBudget : budget ≤ 1)
    (hMean : (∑ i, μ.real {ω | T < ‖X i ω‖}) ≤ budget) (hp : Real.exp (-(t * a)) ≤ p) :
    μ.real {ω | a < discardedEnvelopeCount X T ω} ≤ transitionDiscardWeightConstant t * budget * p := by
  let N := discardedEnvelopeCount X T
  let S : Set Ω := {ω | 0 < N ω}
  let W := S.indicator (fun ω => Real.exp (t * N ω))
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_discardedEnvelopeCount hMeas T)
  have hW : Integrable W μ := (discardedEnvelopeCount_mgf_bound hMeas hIndep t T).1.indicator hS
  have hW₀ : 0 ≤ᵐ[μ] W := ae_of_all _ fun _ => indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  have hSub : {ω | a < N ω} ⊆ {ω | Real.exp (t * a) ≤ W ω} := by
    intro ω hw
    have haN : a < N ω := hw
    have hPositive : ω ∈ S := ha.trans_lt haN
    change Real.exp (t * a) ≤ S.indicator (fun ω => Real.exp (t * N ω)) ω
    rw [Set.indicator_of_mem hPositive]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haN.le ht)
  have hMark := mul_meas_ge_le_integral_of_nonneg hW₀ hW (Real.exp (t * a))
  have hIntegral : (∫ ω, W ω ∂μ) ≤ transitionDiscardWeightConstant t * budget := by
    change (∫ ω, S.indicator (fun ω => Real.exp (t * N ω)) ω ∂μ) ≤ _
    rw [integral_indicator hS]
    exact integral_exp_discardedEnvelopeCount_pos_le hMeas hIndep ht hBudget hMean
  have hMul : Real.exp (t * a) * μ.real {ω | a < N ω} ≤ transitionDiscardWeightConstant t * budget :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSub) (Real.exp_nonneg _)).trans
      (hMark.trans hIntegral)
  have hNonneg : 0 ≤ transitionDiscardWeightConstant t * budget := by
    have hBudgetNonneg : 0 ≤ budget := (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)).trans hMean
    have hCoefficient : 0 ≤ Real.exp (t + 1) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    unfold transitionDiscardWeightConstant
    positivity
  calc
    _ ≤ (transitionDiscardWeightConstant t * budget) / Real.exp (t * a) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hMul
    _ = transitionDiscardWeightConstant t * budget * Real.exp (-(t * a)) := by
      rw [div_eq_mul_inv, Real.exp_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hNonneg

end

end ModerateDeviations
