import ModerateDeviations.EnvelopeMaximum
import ModerateDeviationsV2.EnvelopeRelative

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT Asymptotics Filter
open scoped Topology

noncomputable section

/-- Monotonicity of the finite-envelope rate in its nonnegative log scale. -/
theorem finiteEnvelopeRate_mono_logScale {n : ℕ} {H H' q : ℝ}
    (hq : 2 < q) (hH : 0 ≤ H) (hHH' : H ≤ H') :
    finiteEnvelopeRate n H q ≤ finiteEnvelopeRate n H' q := by
  have hPow : H ^ (3 * q - 2) ≤ H' ^ (3 * q - 2) :=
    Real.rpow_le_rpow hH hHH' (by linarith only [hq])
  have hN : 0 ≤ (n : ℝ) ^ (q - 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact Real.rpow_le_rpow
    (div_nonneg (Real.rpow_nonneg hH _) hN)
    (div_le_div_of_nonneg_right hPow hN)
    (one_div_nonneg.mpr (by linarith only [hq]))

/-- A multiplicative enlargement of the logarithmic scale has at most
quadratic cost in the finite-envelope rate. -/
theorem finiteEnvelopeRate_le_mul_sq_of_logScale {n : ℕ} {q H J M : ℝ}
    (hn : 0 < n) (hq : 2 < q) (hH : 0 ≤ H) (hJ : 0 < J) (hM : 1 ≤ M)
    (hBound : H ≤ M * J) :
    finiteEnvelopeRate n H q ≤ M ^ 2 * finiteEnvelopeRate n J q := by
  have hJ' : J ≤ M * J := le_mul_of_one_le_left hJ.le hM
  have hMJ : 0 < M * J := hJ.trans_le hJ'
  have hq' : 0 < q := by linarith only [hq]
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ : 0 < (1 : ℝ) := zero_lt_one.trans_le (le_refl (1 : ℝ))
  refine (finiteEnvelopeRate_mono_logScale hq hH hBound).trans ?_
  rw [finiteEnvelopeRate_eq_balance hn hMJ hq', finiteEnvelopeRate_eq_balance hn hJ hq']
  exact envelopeTruncation_balance_le_of_logScale hN hJ hℓ hq' hM hJ' le_rfl

/-- The constants for the finite-envelope maximum comparison in Theorem 2.7. -/
def finiteEnvelopeMaximumSmallConstant (B q : ℝ) : ℝ :=
  finiteEnvelopeSmallConstant B q / finiteEnvelopeMaximumLogFactor ^ 2

def finiteEnvelopeMaximumComparisonConstant (B q : ℝ) : ℝ :=
  finiteEnvelopeComparisonConstant B q * finiteEnvelopeMaximumLogFactor ^ 2

theorem finiteEnvelopeMaximumSmallConstant_pos {B q : ℝ} (hB : 0 < B) :
    0 < finiteEnvelopeMaximumSmallConstant B q :=
  div_pos (finiteEnvelopeSmallConstant_pos hB)
    (sq_pos_of_pos (zero_lt_one.trans_le finiteEnvelopeMaximumLogFactor_ge_one))

theorem finiteEnvelopeMaximumComparisonConstant_pos (B q : ℝ) :
    0 < finiteEnvelopeMaximumComparisonConstant B q := by
  unfold finiteEnvelopeMaximumComparisonConstant finiteEnvelopeComparisonConstant
  exact mul_pos (by positivity) (sq_pos_of_pos (zero_lt_one.trans_le
    finiteEnvelopeMaximumLogFactor_ge_one))

/-- The finite-envelope comparison gives both maxima uniformly on the
interval up to the prescribed cutoff. -/
theorem finiteEnvelope_maximum_relative_of_momentRoot
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q b : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hb : 0 ≤ b)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : finiteEnvelopeRate n (finiteEnvelopeMaximumLogScale n d b) q ≤
      finiteEnvelopeMaximumSmallConstant B q) :
    ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b →
      |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
        finiteEnvelopeMaximumComparisonConstant B q *
          (finiteEnvelopeRate n (finiteEnvelopeMaximumLogScale n d b) q + 1 / (n : ℝ) ^ 2) := by
  let α := (gaussianReal 0 1).real (Set.Ioi b)
  let H := rectangleLogScale n d α
  let J := finiteEnvelopeMaximumLogScale n d b
  let M := finiteEnvelopeMaximumLogFactor
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hα : 0 < α := standardUpperTail_pos hb
  have hα₁ : α ≤ 1 := measureReal_le_one
  have hM : 1 ≤ M := finiteEnvelopeMaximumLogFactor_ge_one
  have hM₂ : 0 < M ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hM)
  have hJ : 0 < J := zero_lt_one.trans_le (finiteEnvelopeMaximumLogScale_ge_one hn h.dimension b)
  have hLog := rectangleLogScale_le_finiteEnvelopeMaximumLogScale hn h.dimension hb
  have hRate : finiteEnvelopeRate n H q ≤ M ^ 2 * finiteEnvelopeRate n J q :=
    finiteEnvelopeRate_le_mul_sq_of_logScale hn hq hLog.1.le hJ hM hLog.2
  have hSmallH : finiteEnvelopeRate n H q ≤ finiteEnvelopeSmallConstant B q := by
    have h := (le_div_iff₀ hM₂).mp hSmall
    exact hRate.trans (by simpa only [mul_comm] using h)
  have hC : 0 ≤ finiteEnvelopeComparisonConstant B q := by
    unfold finiteEnvelopeComparisonConstant
    positivity
  intro kind x _hx hxb
  have hTail : α ≤ gaussianExitProbability h.gaussianTarget (kind.rectangle d x) :=
    gaussianMaximumExit_ge_standardUpperTail h.dimension kind h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal]) hxb
  have hRect := finiteEnvelope_relative_of_momentRoot h hB hq hα hα₁ hMom hBudget hSmallH
    (kind.rectangle d x) hTail
  change |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ _
    at hRect
  refine hRect.trans ?_
  unfold finiteEnvelopeMaximumComparisonConstant
  change _ ≤ finiteEnvelopeComparisonConstant B q * M ^ 2 *
    (finiteEnvelopeRate n J q + 1 / (n : ℝ) ^ 2)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [mul_add]
  exact add_le_add hRate (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))



/-- The manuscript's uniform envelope-moment budget gives constants for
both finite-envelope maximum comparisons. -/
theorem finiteEnvelope_maximum_relative {K q : ℝ} (hK : 0 ≤ K) (hq : 2 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {b : ℝ},
        0 ≤ b →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) →
        finiteEnvelopeRate n (finiteEnvelopeMaximumLogScale n d b) q ≤ c →
        ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
            C * (finiteEnvelopeRate n (finiteEnvelopeMaximumLogScale n d b) q + 1 / (n : ℝ) ^ 2) := by
  let B := max 1 (K ^ (1 / q))
  have hB : 1 ≤ B := le_max_left _ _
  have hq' : 0 < q := by linarith only [hq]
  have hPower : K ≤ B ^ q := by
    calc
      K = (K ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul hK, one_div_mul_cancel hq'.ne', Real.rpow_one]
      _ ≤ B ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hK _) (le_max_right _ _) hq'.le
  refine ⟨finiteEnvelopeMaximumSmallConstant B q, finiteEnvelopeMaximumComparisonConstant B q,
    finiteEnvelopeMaximumSmallConstant_pos (zero_lt_one.trans_le hB),
    finiteEnvelopeMaximumComparisonConstant_pos B q, ?_⟩
  intro Ω _ μ _ n d X h b hb hMom hBudget hSmall
  exact finiteEnvelope_maximum_relative_of_momentRoot h hB hq hb hMom
    (fun i => (hBudget i).trans hPower) hSmall

/-- The printed little-o condition makes the finite-envelope rate vanish. -/
theorem finiteEnvelopeRate_tendsto_zero {H : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hScale : (fun n => H n ^ (3 * q - 2)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (q - 2)) :
    Tendsto (fun n => finiteEnvelopeRate n (H n) q) atTop (𝓝 0) := by
  have hp : 0 < (1 / (2 * q) : ℝ) := one_div_pos.mpr (by linarith only [hq])
  simpa only [finiteEnvelopeRate, Real.zero_rpow hp.ne'] using
    hScale.tendsto_div_nhds_zero.rpow_const (Or.inr hp.le)

/-- Under the maximum log-scale condition, the relative accuracy is uniform
over both maxima, all cutoffs in the prescribed interval, and the moment class. -/
theorem eventually_finiteEnvelope_maximum_relative_of_momentRoot
    {d : ℕ → ℕ} {b : ℕ → ℝ} {B q : ℝ} (hB : 1 ≤ B) (hq : 2 < q)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hScale : (fun n => finiteEnvelopeMaximumLogScale n (d n) (b n) ^ (3 * q - 2)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q) →
        ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  have hRate := finiteEnvelopeRate_tendsto_zero hq hScale
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRemainder : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hPow := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
    simpa only [one_div] using hPow.inv_tendsto_atTop
  have hAll : Tendsto (fun n => finiteEnvelopeMaximumComparisonConstant B q *
      (finiteEnvelopeRate n (finiteEnvelopeMaximumLogScale n (d n) (b n)) q + 1 / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hRate.add hRemainder).const_mul
      (finiteEnvelopeMaximumComparisonConstant B q)
  have hSmall := finiteEnvelopeMaximumSmallConstant_pos (q := q) (zero_lt_one.trans_le hB)
  filter_upwards [hb, hRate.eventually_le_const hSmall, hAll.eventually_le_const hε] with n hn hRateSmall hAllSmall
  intro Ω _ μ _ X h hMom hBudget kind x hx hxb
  exact (finiteEnvelope_maximum_relative_of_momentRoot h hB hq hn hMom hBudget hRateSmall kind x hx hxb).trans
    hAllSmall

/-- The rectangular finite-envelope comparison is uniform over the moment
class and every rectangle with Gaussian exit probability at least `α n`. -/
theorem eventually_finiteEnvelope_relative_of_momentRoot
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B q : ℝ} (hB : 1 ≤ B) (hq : 2 < q)
    (hα : ∀ᶠ n in atTop, 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n) ^ (3 * q - 2)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q) →
        ∀ Q : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget Q →
          |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤ ε := by
  have hRate := finiteEnvelopeRate_tendsto_zero hq hScale
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRemainder : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hPow := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
    simpa only [one_div] using hPow.inv_tendsto_atTop
  have hAll : Tendsto (fun n => finiteEnvelopeComparisonConstant B q *
      (finiteEnvelopeRate n (rectangleLogScale n (d n) (α n)) q + 1 / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hRate.add hRemainder).const_mul
      (finiteEnvelopeComparisonConstant B q)
  have hSmall := finiteEnvelopeSmallConstant_pos (q := q) (zero_lt_one.trans_le hB)
  filter_upwards [hα, hRate.eventually_le_const hSmall, hAll.eventually_le_const hε] with n hn hRateSmall hAllSmall
  intro Ω _ μ _ X h hMom hBudget Q hTail
  exact (finiteEnvelope_relative_of_momentRoot h hB hq hn.1 hn.2 hMom hBudget hRateSmall Q hTail).trans hAllSmall

end
end ModerateDeviations.V2
