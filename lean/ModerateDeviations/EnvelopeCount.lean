import ModerateDeviations.BoundedRelative
import ModerateDeviations.EnvelopeTruncation
import Mathlib.Probability.Moments.Basic

/-! The exceptional discarded-count bound in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The number of discarded observations, using the mask of the conditional product law. -/
def discardedEnvelopeCount (X : Fin n → Ω → Vector d) (T : ℝ) (ω : Ω) : ℝ :=
  exceptionalCount (observedTruncationMask T (fun i => X i ω))

private def discardedEnvelopeIndicator (T : ℝ) (x : Vector d) : ℝ :=
  {y : Vector d | T < ‖y‖}.indicator (fun _ => 1) x

omit [MeasurableSpace Ω] in
private theorem discardedEnvelopeCount_eq_sum (X : Fin n → Ω → Vector d) (T : ℝ) :
    discardedEnvelopeCount X T = ∑ i, discardedEnvelopeIndicator T ∘ X i := by
  funext ω
  unfold discardedEnvelopeCount exceptionalCount observedTruncationMask
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ‖X i ω‖ ≤ T
  · simp [hi, not_lt.mpr hi, discardedEnvelopeIndicator, Set.indicator]
  · simp [hi, lt_of_not_ge hi, discardedEnvelopeIndicator, Set.indicator]

theorem measurable_discardedEnvelopeCount (hMeas : ∀ i, Measurable (X i)) (T : ℝ) :
    Measurable (discardedEnvelopeCount X T) :=
  (measurable_of_countable exceptionalCount).comp
    ((measurable_observedTruncationMask T).comp (measurable_pi_lambda _ hMeas))

/-- The expected count is the sum of the individual discard probabilities. -/
theorem integral_discardedEnvelopeCount (hMeas : ∀ i, Measurable (X i)) (T : ℝ) :
    (∫ ω, discardedEnvelopeCount X T ω ∂μ) = ∑ i, μ.real {ω | T < ‖X i ω‖} := by
  have hs (i : Fin n) : MeasurableSet {ω | T < ‖X i ω‖} :=
    measurableSet_lt measurable_const (hMeas i).norm
  rw [discardedEnvelopeCount_eq_sum]
  simp only [Finset.sum_apply]
  change (∫ ω, ∑ i, {y | T < ‖X i y‖}.indicator (fun _ => (1 : ℝ)) ω ∂μ) = _
  rw [integral_finset_sum _ (fun i _ => (integrable_const (1 : ℝ)).indicator (hs i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (hs i), smul_eq_mul, mul_one]

omit [MeasurableSpace Ω] in
private theorem bernoulli_exp_eq (s : Set Ω) (t : ℝ) :
    (fun ω => Real.exp (t * s.indicator (fun _ => (1 : ℝ)) ω)) =
      (fun ω => 1 + s.indicator (fun _ => Real.exp t - 1) ω) := by
  funext ω
  by_cases hω : ω ∈ s <;> simp [hω]

private theorem bernoulli_mgf_eq (s : Set Ω) (hs : MeasurableSet s) (t : ℝ) :
    mgf (s.indicator (fun _ => (1 : ℝ))) μ t = 1 + (Real.exp t - 1) * μ.real s := by
  rw [mgf, bernoulli_exp_eq, integral_add (integrable_const _)
    ((integrable_const _).indicator hs), integral_indicator_const _ hs]
  simp [smul_eq_mul, mul_comm]

/-- The discarded count has an exponential moment bounded by the Poisson
moment generating function at its mean. -/
theorem discardedEnvelopeCount_mgf_bound (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) (t T : ℝ) :
    Integrable (fun ω => Real.exp (t * discardedEnvelopeCount X T ω)) μ ∧
      mgf (discardedEnvelopeCount X T) μ t ≤
        Real.exp ((Real.exp t - 1) * ∑ i, μ.real {ω | T < ‖X i ω‖}) := by
  let Y (i : Fin n) := discardedEnvelopeIndicator T ∘ X i
  let s (i : Fin n) : Set Ω := {ω | T < ‖X i ω‖}
  have hs (i : Fin n) : MeasurableSet (s i) := measurableSet_lt measurable_const (hMeas i).norm
  have hY (i : Fin n) : Measurable (Y i) := measurable_const.indicator (hs i)
  have hI : iIndepFun Y μ := hIndep.comp (fun _ => discardedEnvelopeIndicator T)
    (fun _ => measurable_const.indicator (measurableSet_lt measurable_const measurable_norm))
  have hInt (i : Fin n) : Integrable (fun ω => Real.exp (t * Y i ω)) μ := by
    change Integrable (fun ω => Real.exp (t * (s i).indicator (fun _ => (1 : ℝ)) ω)) μ
    rw [bernoulli_exp_eq]
    exact (integrable_const _).add ((integrable_const _).indicator (hs i))
  rw [discardedEnvelopeCount_eq_sum]
  refine ⟨hI.integrable_exp_mul_sum hY (fun i _ => hInt i), ?_⟩
  change mgf (∑ i, Y i) μ t ≤ _
  calc
    _ ≤ ∏ i, Real.exp ((Real.exp t - 1) * μ.real (s i)) := by
      rw [hI.mgf_sum hY Finset.univ]
      apply Finset.prod_le_prod (fun _ _ => mgf_nonneg)
      intro i _
      change mgf ((s i).indicator (fun _ => (1 : ℝ))) μ t ≤ _
      rw [bernoulli_mgf_eq _ (hs i)]
      simpa only [add_comm] using Real.add_one_le_exp ((Real.exp t - 1) * μ.real (s i))
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]

/-- Chernoff's bound for the actual mask, with the sum of the individual
discard probabilities in the exponent. -/
theorem discardedEnvelopeCount_chernoff (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) (T a : ℝ) :
    μ.real {ω | a < discardedEnvelopeCount X T ω} ≤
      Real.exp ((Real.exp t - 1) * (∑ i, μ.real {ω | T < ‖X i ω‖}) - t * a) := by
  obtain ⟨hInt, hMgf⟩ := discardedEnvelopeCount_mgf_bound hMeas hIndep t T
  calc
    μ.real {ω | a < discardedEnvelopeCount X T ω} ≤
        μ.real {ω | a ≤ discardedEnvelopeCount X T ω} :=
      measureReal_mono (fun _ h => (show a < discardedEnvelopeCount X T _ from h).le)
    _ ≤ Real.exp (-t * a) * mgf (discardedEnvelopeCount X T) μ t :=
      measure_ge_le_exp_mul_mgf a ht hInt
    _ ≤ Real.exp (-t * a) * Real.exp ((Real.exp t - 1) *
        ∑ i, μ.real {ω | T < ‖X i ω‖}) :=
      mul_le_mul_of_nonneg_left hMgf (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The envelope moment upper bounds each discard probability by Markov's inequality. -/
theorem discardedEnvelopeProbability_le {T q K : ℝ} (hT : 0 < T) (hq : 0 < q)
    {i : Fin n} (hMom : Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    μ.real {ω | T < ‖X i ω‖} ≤ K * T ^ (-q) := by
  have hPow : 0 < T ^ q := Real.rpow_pos_of_pos hT _
  have hSubset : {ω | T < ‖X i ω‖} ⊆ {ω | T ^ q ≤ ‖X i ω‖ ^ q} := by
    intro ω hω
    exact Real.rpow_le_rpow hT.le (le_of_lt hω) hq.le
  have hMul := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSubset) hPow.le).trans
    ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg (X i ω)) q) hMom (T ^ q)).trans hBudget)
  rw [Real.rpow_neg hT.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ hPow).2 (by simpa only [mul_comm] using hMul)

/-- An explicit choice of the discarded-count constant for envelope moment bound `K`. -/
def discardedEnvelopeCountConstant (K : ℝ) : ℝ := (Real.exp 1 - 1) * K + 4

theorem discardedEnvelopeCount_le_exp (hMeas : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ) {T q K : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    μ.real {ω | discardedEnvelopeCountConstant K * (n : ℝ) * T ^ (-q) <
      discardedEnvelopeCount X T ω} ≤ Real.exp (-4 * ((n : ℝ) * T ^ (-q))) := by
  have hSum : (∑ i, μ.real {ω | T < ‖X i ω‖}) ≤ (n : ℝ) * (K * T ^ (-q)) := by
    calc
      _ ≤ ∑ _i : Fin n, K * T ^ (-q) :=
        Finset.sum_le_sum fun i _ => discardedEnvelopeProbability_le hT hq (hMom i) (hBudget i)
      _ = _ := by simp
  have hExp : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one)
  refine (discardedEnvelopeCount_chernoff hMeas hIndep zero_le_one T _).trans ?_
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (Real.exp 1 - 1) * ((n : ℝ) * (K * T ^ (-q))) -
      1 * (discardedEnvelopeCountConstant K * (n : ℝ) * T ^ (-q)) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hSum hExp) _
    _ = _ := by unfold discardedEnvelopeCountConstant; ring

private theorem rectangleLogScale_ge_one {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    1 ≤ rectangleLogScale n d α := by
  have hInv : 1 ≤ 1 / α := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hα₁)
  have hD : dimensionLog d ≤ rectangleLogScale n d α := by
    simpa only [Nat.one_mul] using copied_dimensionLog_le (k := 1) hn hd
      (by decide : 0 < (1 : ℕ)) hα (by simpa only [Nat.cast_one] using hInv)
  exact (log_exp_mul_nat_ge_one hd).trans hD

theorem exp_neg_four_rectangleLogScale_le {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) :
    Real.exp (-4 * rectangleLogScale n d α) ≤ α / (n : ℝ) ^ 2 := by
  let H := rectangleLogScale n d α
  have hH : 0 ≤ H := zero_le_one.trans (rectangleLogScale_ge_one hn hd hα hα₁)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hED : (1 : ℝ) ≤ Real.exp 1 * d := by
    exact le_trans (Real.one_le_exp_iff.mpr zero_le_one)
      (le_mul_of_one_le_right (Real.exp_nonneg _) hdR)
  have hnH : (n : ℝ) / α ≤ Real.exp H := by
    unfold H rectangleLogScale
    rw [Real.exp_log (by positivity)]
    apply div_le_div_of_nonneg_right _ hα.le
    rw [show Real.exp 1 * (n : ℝ) * d = (n : ℝ) * (Real.exp 1 * d) by ring]
    exact le_mul_of_one_le_right hnR.le hED
  have hInv : Real.exp (-H) ≤ α / (n : ℝ) := by
    rw [Real.exp_neg]
    simpa only [inv_div] using (inv_le_inv₀ (Real.exp_pos H) (div_pos hnR hα)).mpr hnH
  calc
    _ ≤ Real.exp (-(2 * H)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-H) ^ 2 := by rw [show -(2 * H) = -H + -H by ring, Real.exp_add, pow_two]
    _ ≤ (α / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) hInv _
    _ ≤ _ := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hα₁ hα.le]) (sq_nonneg _)

/-- At the balanced cutoff in Appendix C.1 the bad mask has probability at
most `exp (-4 H)`, which is at most `α / n²`. -/
theorem discardedEnvelopeCount_at_balanced_cutoff (h : Observations μ X)
    {α q K ell : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hq : 0 < q) (hell : 1 ≤ ell)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H ell q
    μ.real {ω | discardedEnvelopeCountConstant K * (n : ℝ) * T ^ (-q) <
      discardedEnvelopeCount X T ω} ≤ Real.exp (-4 * H) ∧
        Real.exp (-4 * H) ≤ α / (n : ℝ) ^ 2 := by
  let H := rectangleLogScale n d α
  let T := envelopeTruncationCutoff (n : ℝ) H ell q
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : 0 < H := zero_lt_one.trans_le (rectangleLogScale_ge_one hn h.dimension hα hα₁)
  have hT : 0 < T := envelopeTruncationCutoff_pos hnR hH (zero_lt_one.trans_le hell)
  have hScale : (n : ℝ) * T ^ (-q) = H * Real.sqrt ell := by
    rw [Real.rpow_neg hT.le, envelopeTruncationCutoff_pow hnR hH hq,
      inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hnR.ne']
  have hScaleLower : H ≤ (n : ℝ) * T ^ (-q) := by
    rw [hScale]
    exact le_mul_of_one_le_right hH.le (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hell)
  exact ⟨(discardedEnvelopeCount_le_exp h.measurable h.independent hT hq hMom hBudget).trans
    (Real.exp_le_exp.mpr (by linarith)), exp_neg_four_rectangleLogScale_le hn h.dimension hα hα₁⟩

/-- At the balanced cutoff in Appendix C.1 the bad mask has probability at
most `exp (-4 H)`, which is at most `α / n²`. -/
theorem discardedEnvelopeCount_at_paper_cutoff (h : Observations μ X)
    {α q K : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hq : 0 < q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
    μ.real {ω | discardedEnvelopeCountConstant K * (n : ℝ) * T ^ (-q) <
      discardedEnvelopeCount X T ω} ≤ Real.exp (-4 * H) ∧
        Real.exp (-4 * H) ≤ α / (n : ℝ) ^ 2 := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  exact discardedEnvelopeCount_at_balanced_cutoff h hα hα₁ hq
    (log_exp_mul_nat_ge_one hn) hMom hBudget

end

end ModerateDeviations
