import ModerateDeviations.FiniteEnvelopeBridge
import ModerateDeviations.EnvelopeRelative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform prescribed-rectangle limits for the finite-envelope multiplier. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

private theorem invSampleSizeSq_tendsto_zero :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat
  simpa only [one_div] using hPow.inv_tendsto_atTop

/-- The finite-envelope multiplier rate tends to zero under the logarithmic
criterion in Theorem 3.2. -/
theorem finiteEnvelopeBridgeRate_tendsto_zero {d : ℕ → ℕ} {α : ℕ → ℝ} {q : ℝ}
    (hq : 2 < q)
    (hScale : (fun n => rectangleLogScale n (d n) (α n) ^ (3 * q - 2) *
      dimensionLog n ^ (q - 2)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2)) :
    Tendsto (fun n => finiteEnvelopeBridgeRate n (d n) (α n) q) atTop (𝓝 0) := by
  have hp : 0 < (1 / (2 * q) : ℝ) := by positivity
  have hRpow := hScale.tendsto_div_nhds_zero.rpow_const (Or.inr hp.le)
  simpa only [finiteEnvelopeBridgeRate, Real.zero_rpow hp.ne', zero_add] using
    hRpow.add invSampleSizeSq_tendsto_zero

/-- The convergence in probability is uniform over the aggregate moment
class, prescribed rectangles, and all four multiplier variants. -/
theorem eventually_finiteEnvelopeMultiplier_bridge_relative {d : ℕ → ℕ} {α : ℕ → ℝ}
    {K q ε β : ℝ} (hK : 0 ≤ K) (hq : 2 < q) (hε : 0 < ε) (hβ : 0 < β)
    (hα : ∀ᶠ n in atTop, 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n) ^ (3 * q - 2) *
      dimensionLog n ^ (q - 2)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2)) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        ((n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) →
        ∀ (c s : Bool) (A : ClosedRectangle (d n)),
          α n ≤ gaussianExitProbability h.gaussianTarget A →
          μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
            gaussianExitProbability h.gaussianTarget A - 1|} ≤ β := by
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hRate := finiteEnvelopeBridgeRate_tendsto_zero hq hScale
  have hSmall : 0 < 1 / (2 * (8 + K)) := by positivity
  have hErr : Tendsto (fun n => 768 * (finiteEnvelopeBridgeConstant K *
      finiteEnvelopeBridgeRate n (d n) (α n) q) / δ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((hRate.const_mul (finiteEnvelopeBridgeConstant K)).const_mul 768).div_const (δ ^ 2)
  filter_upwards [hα, hRate.eventually_le_const hSmall, hErr.eventually_le_const hβ] with n hn hS hE
  intro Ω _ μ _ X h hMom hBudget c s A hTail
  have hEvent : {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ⊆
      {ω | δ < |multiplierConditionalExit c s X A.carrier ω /
        gaussianExitProbability h.gaussianTarget A - 1|} := by
    intro ω hω
    change ε < _ at hω
    change δ < _
    exact lt_of_le_of_lt (show δ ≤ ε from min_le_left _ _) hω
  exact (measureReal_mono (μ := μ) hEvent).trans
    ((finiteEnvelopeMultiplier_bridge_paper_rate h hK hq hMom hBudget c s hn.1 hn.2 hTail hδ
      (min_le_right _ _) hS).trans hE)

private theorem bridgeScale_of_samplingScale {d : ℕ → ℕ} {α : ℕ → ℝ} {q : ℝ}
    (hScale : (fun n => rectangleLogScale n (d n) (α n) ^ (3 * q - 2) *
      dimensionLog n ^ (q - 1)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2)) :
    (fun n => rectangleLogScale n (d n) (α n) ^ (3 * q - 2) *
      dimensionLog n ^ (q - 2)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2) := by
  apply IsBigO.trans_isLittleO _ hScale
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hell : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  let M := rectangleLogScale n (d n) (α n) ^ (3 * q - 2)
  have hPower : dimensionLog n ^ (q - 2) ≤ dimensionLog n ^ (q - 1) :=
    Real.rpow_le_rpow_of_exponent_le hell (by linarith)
  have hL := zero_le_one.trans hell
  change ‖M * dimensionLog n ^ (q - 2)‖ ≤ ‖M * dimensionLog n ^ (q - 1)‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hL _)]
  exact mul_le_mul_of_nonneg_left hPower (norm_nonneg M)

/-- Under the rowwise envelope bound and the stronger sampling log
criterion, the Gaussian multiplier also estimates the actual
self-normalized exit probability uniformly in probability. -/
theorem eventually_finiteEnvelopeMultiplier_bridge_sampling_relative
    {d : ℕ → ℕ} {α : ℕ → ℝ} {K q ε β : ℝ}
    (hK : 0 ≤ K) (hq : 2 < q) (hε : 0 < ε) (hβ : 0 < β)
    (hα : ∀ᶠ n in atTop, 0 < α n ∧ α n ≤ 1)
    (hScale : (fun n => rectangleLogScale n (d n) (α n) ^ (3 * q - 2) *
      dimensionLog n ^ (q - 1)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (q - 2)) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) →
        ∀ (c s : Bool) (A : ClosedRectangle (d n)),
          α n ≤ gaussianExitProbability h.gaussianTarget A →
          0 < exitProbability μ (selfNormalizedSum X) A ∧
          μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
            exitProbability μ (selfNormalizedSum X) A - 1|} ≤ β := by
  classical
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hSmall : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : 4 * δ ≤ ε := by linarith only [min_le_left (ε / 4) (1 / 2)]
  have hBridge := eventually_finiteEnvelopeMultiplier_bridge_relative hK hq hδ hβ hα
    (bridgeScale_of_samplingScale hScale)
  obtain ⟨c₀, C₀, hc₀, _hC₀, hSampling⟩ := finiteEnvelope_relative hK hq
  have hp : 0 < (1 / (2 * q) : ℝ) := by positivity
  have hSamplingRate : Tendsto (fun n => finiteEnvelopeRate n (rectangleLogScale n (d n) (α n)) q)
      atTop (𝓝 0) := by
    simpa only [finiteEnvelopeRate, Real.zero_rpow hp.ne'] using
      hScale.tendsto_div_nhds_zero.rpow_const (Or.inr hp.le)
  have hSamplingErr : Tendsto (fun n => C₀ * (finiteEnvelopeRate n
      (rectangleLogScale n (d n) (α n)) q + 1 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hSamplingRate.add invSampleSizeSq_tendsto_zero).const_mul C₀
  filter_upwards [hα, hBridge, hSamplingRate.eventually_le_const hc₀,
    hSamplingErr.eventually_le_const hδ] with n hn hBoot hRate hErr
  intro Ω _ μ _ X h hMom hBudget c s A hTail
  let p := gaussianExitProbability h.gaussianTarget A
  let b := exitProbability μ (selfNormalizedSum X) A
  have hpA : 0 < p := hn.1.trans_le hTail
  have hb : |b / p - 1| ≤ δ :=
    (hSampling h hn.1 hn.2 hMom hBudget hRate A hTail).trans hErr
  have hbPos : 0 < b := (abs_div_sub_one_le_of_common_tail hpA hSmall
    (show |p / p - 1| ≤ δ by simpa [hpA.ne'] using hδ.le) hb).1
  have hAvg : (n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K := by
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
    calc
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hBudget i)) (inv_nonneg.mpr hn0.le)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
  have hEvent : {ω | ε < |multiplierConditionalExit c s X A.carrier ω / b - 1|} ⊆
      {ω | δ < |multiplierConditionalExit c s X A.carrier ω / p - 1|} := by
    intro ω hω
    change ε < _ at hω
    change δ < _
    apply lt_of_not_ge
    intro hGood
    have hRatio := (abs_div_sub_one_le_of_common_tail hpA hSmall hGood hb).2
    exact (not_le_of_gt hω) (hRatio.trans hδε)
  exact ⟨hbPos, (measureReal_mono (μ := μ) hEvent).trans
    (hBoot Ω μ X h hMom hAvg c s A hTail)⟩

end

end ModerateDeviations
