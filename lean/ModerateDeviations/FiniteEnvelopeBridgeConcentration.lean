import ModerateDeviations.Denominator
import ModerateDeviations.Multipliers
import ModerateDeviations.FiniteEnvelopeClipping

/-! Bernstein concentration for the actual clipped sample in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} {τ u q : ℝ}

/-- The average clipped population second moment in a given coordinate. -/
def envelopeClippedPopulationSecondMoment (μ : Measure Ω) (X : Fin n → Ω → Vector d)
    (τ : ℝ) (j : Fin d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ∫ ω, envelopeClippedObservation τ (X i ω) j ^ 2 ∂μ

private theorem abs_average_sub_expectation_tail (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ) (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i ω, |Y i ω| ≤ B)
    {b : ℝ} (hb : 0 ≤ b) (hCentered : ∀ i ω, |Y i ω - ∫ w, Y i w ∂μ| ≤ b)
    (L : ℝ≥0) (hSecond : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ (L : ℝ) ^ 2)
    (hu : 0 < u) :
    μ.real {ω | (Real.sqrt u * (2 * (L : ℝ)) + u * (2 * b)) / (n : ℝ) <
      |(n : ℝ)⁻¹ * (∑ i, Y i ω) - (n : ℝ)⁻¹ * (∑ i, ∫ w, Y i w ∂μ)|} ≤
      2 * Real.exp (-u) := by
  let Z : Fin n → Ω → ℝ := fun i ω => Y i ω - ∫ w, Y i w ∂μ
  have hInt (i : Fin n) : Integrable (Y i) μ ∧ Integrable (fun ω => Y i ω ^ 2) μ :=
    integrable_and_sq_of_ae_bound (Y i) (hY i) B hB (ae_of_all _ (hBound i))
  have hM (i : Fin n) : Measurable (Z i) := (hY i).sub_const _
  have hMean (i : Fin n) : (∫ ω, Z i ω ∂μ) = 0 := by
    dsimp only [Z]
    rw [integral_sub (hInt i).1 (integrable_const _)]
    simp
  have hVar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (L : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans hSecond
    calc
      _ = variance (Y i) μ := (variance_eq_integral (hY i).aemeasurable).symm
      _ = (∫ ω, Y i ω ^ 2 ∂μ) - (∫ ω, Y i ω ∂μ) ^ 2 :=
        variance_def' ((memLp_two_iff_integrable_sq (hY i).aestronglyMeasurable).mpr (hInt i).2)
      _ ≤ _ := sub_le_self _ (sq_nonneg _)
  have hIndZ : iIndepFun Z μ :=
    hInd.comp (fun i x => x - ∫ ω, Y i ω ∂μ) (fun i => measurable_id.sub_const _)
  have hTail := bounded_sum_abs_tail_of_bound Z hM hIndZ hMean b hb L
    (fun i => ae_of_all _ (hCentered i)) hVar hu
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  convert hTail using 2
  ext ω
  simp only [Set.mem_setOf_eq, Z, Finset.sum_sub_distrib, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hnR.le)]
  rw [mul_comm ((n : ℝ)⁻¹), ← div_eq_mul_inv, div_lt_div_iff_of_pos_right hnR]

private theorem abs_integral_le_bound {f : Ω → ℝ} (hB : 0 ≤ τ) (hM : Measurable f)
    (hBound : ∀ ω, |f ω| ≤ τ) :
    |∫ ω, f ω ∂μ| ≤ τ := by
  have hI := (integrable_and_sq_of_ae_bound f hM τ hB (ae_of_all μ hBound)).1
  calc
    _ ≤ ∫ ω, |f ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
    _ ≤ _ := by simpa using integral_mono hI.abs (integrable_const τ) hBound

private theorem envelopeClipped_populationSquareSum_le (h : Observations μ X) (hτ : 0 ≤ τ)
    (j : Fin d) :
    (∑ i, ∫ ω, envelopeClippedObservation τ (X i ω) j ^ 2 ∂μ) ≤ (n : ℝ) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hAgg := (div_eq_iff hN.ne').mp (show (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / (n : ℝ) = 1 by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using h.aggregateVariance j)
  rw [one_mul] at hAgg
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans_eq hAgg
  let Y := fun ω => envelopeClippedObservation τ (X i ω) j
  have hYm : Measurable Y := (measurable_pi_apply j).comp
    ((measurable_envelopeClippedObservation τ).comp (h.measurable i))
  have hBound (ω : Ω) : |Y ω| ≤ τ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans (norm_envelopeClippedObservation_le hτ _)
  apply integral_mono (integrable_and_sq_of_ae_bound Y hYm τ hτ (ae_of_all _ hBound)).2
    ((memLp_two_iff_integrable_sq (h.squareIntegrable i j).aestronglyMeasurable).mp
      (h.squareIntegrable i j))
  intro ω
  change Y ω ^ 2 ≤ X i ω j ^ 2
  by_cases hClip : ‖X i ω‖ ≤ τ
  · simp [Y, envelopeClippedObservation, hClip]
  · simp [Y, envelopeClippedObservation, hClip, sq_nonneg]

theorem envelopeClipped_mean_coordinate_tail (h : Observations μ X) (hτ : 0 ≤ τ) (hu : 0 < u)
    (j : Fin d) :
    let Y := fun i ω => envelopeClippedObservation τ (X i ω)
    μ.real {ω | ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ) <
      |multiplierSampleMean (fun i => Y i ω) j - (n : ℝ)⁻¹ * (∑ i, ∫ w, Y i w j ∂μ)|} ≤
      2 * Real.exp (-u) := by
  let Y : Fin n → Ω → ℝ := fun i ω => envelopeClippedObservation τ (X i ω) j
  have hYr : Measurable (fun x : Vector d => envelopeClippedObservation τ x j) :=
    (measurable_pi_apply j).comp (measurable_envelopeClippedObservation τ)
  have hYm (i : Fin n) : Measurable (Y i) := hYr.comp (h.measurable i)
  have hInd : iIndepFun Y μ := h.independent.comp (fun _ x => envelopeClippedObservation τ x j) (fun _ => hYr)
  have hBound (i : Fin n) (ω : Ω) : |Y i ω| ≤ τ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans (norm_envelopeClippedObservation_le hτ _)
  have hCentered (i : Fin n) (ω : Ω) : |Y i ω - ∫ w, Y i w ∂μ| ≤ 2 * τ :=
    (abs_sub _ _).trans (by linarith only [hBound i ω, abs_integral_le_bound (μ := μ) hτ (hYm i) (hBound i)])
  let L : ℝ≥0 := ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩
  have hSecond : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ (L : ℝ) ^ 2 := by
    simpa only [L, NNReal.coe_mk, Real.sq_sqrt (Nat.cast_nonneg n)] using
      envelopeClipped_populationSquareSum_le h hτ j
  have hh := abs_average_sub_expectation_tail Y hYm hInd ((by decide : 0 < 2).trans_le h.sampleSize)
    hτ hBound (by positivity) hCentered L hSecond hu
  simp only [ordinarySumRadius, div_div, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact hh

theorem envelopeClipped_secondMoment_coordinate_tail (h : Observations μ X) (hτ : 0 ≤ τ)
    (hu : 0 < u) (j : Fin d) :
    let Y := fun i ω => envelopeClippedObservation τ (X i ω)
    μ.real {ω | empiricalSecondMomentRadius τ n u <
      |empiricalSecondMoment Y ω j - envelopeClippedPopulationSecondMoment μ X τ j|} ≤
      2 * Real.exp (-u) := by
  let Y : Fin n → Ω → ℝ := fun i ω => envelopeClippedObservation τ (X i ω) j ^ 2
  have hYr : Measurable (fun x : Vector d => envelopeClippedObservation τ x j ^ 2) :=
    ((measurable_pi_apply j).comp (measurable_envelopeClippedObservation τ)).pow_const 2
  have hYm (i : Fin n) : Measurable (Y i) := hYr.comp (h.measurable i)
  have hInd : iIndepFun Y μ :=
    h.independent.comp (fun _ x => envelopeClippedObservation τ x j ^ 2) (fun _ => hYr)
  have hY0 (i : Fin n) (ω : Ω) : 0 ≤ Y i ω := sq_nonneg _
  have hUpper (i : Fin n) (ω : Ω) : Y i ω ≤ τ ^ 2 := by
    have hh : |envelopeClippedObservation τ (X i ω) j| ≤ τ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ j).trans (norm_envelopeClippedObservation_le hτ _)
    simpa only [Y, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hBound (i : Fin n) (ω : Ω) : |Y i ω| ≤ τ ^ 2 := by rw [abs_of_nonneg (hY0 i ω)]; exact hUpper i ω
  have hInt (i : Fin n) : Integrable (Y i) μ ∧ Integrable (fun ω => Y i ω ^ 2) μ :=
    integrable_and_sq_of_ae_bound (Y i) (hYm i) (τ ^ 2) (sq_nonneg _) (ae_of_all _ (hBound i))
  have hCentered (i : Fin n) (ω : Ω) : |Y i ω - ∫ w, Y i w ∂μ| ≤ τ ^ 2 := by
    have hE0 : (0 : ℝ) ≤ ∫ w, Y i w ∂μ := integral_nonneg (hY0 i)
    have hEU : (∫ w, Y i w ∂μ) ≤ τ ^ 2 := by
      simpa using integral_mono (hInt i).1 (integrable_const (τ ^ 2)) (hUpper i)
    exact abs_le.mpr ⟨by linarith only [hY0 i ω, hEU], by linarith only [hUpper i ω, hE0]⟩
  let L : ℝ≥0 := ⟨τ * Real.sqrt (n : ℝ), by positivity⟩
  have hFourth (i : Fin n) : (∫ ω, Y i ω ^ 2 ∂μ) ≤ τ ^ 2 * (∫ ω, Y i ω ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono (hInt i).2 ((hInt i).1.const_mul _)
      (fun ω => by simpa only [pow_two] using mul_le_mul_of_nonneg_right (hUpper i ω) (hY0 i ω))
  have hSecond : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) ≤ (L : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ i, τ ^ 2 * (∫ ω, Y i ω ∂μ) := Finset.sum_le_sum (fun i _ => hFourth i)
      _ ≤ τ ^ 2 * (n : ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (envelopeClipped_populationSquareSum_le h hτ j) (sq_nonneg _)
      _ = _ := by simp only [L, NNReal.coe_mk, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [empiricalSecondMoment, one_div] using
    abs_average_sub_expectation_tail Y hYm hInd ((by decide : 0 < 2).trans_le h.sampleSize)
      (sq_nonneg _) hBound (sq_nonneg _) hCentered L hSecond hu

private theorem abs_integral_envelopeClipped_sub_power_le (h : Observations μ X)
    (hτ : 0 < τ) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (i : Fin n) (j : Fin d) (k : ℕ) (hk : (k : ℝ) ≤ q)
    (hOriginal : Integrable (fun ω => X i ω j ^ k) μ) :
    |(∫ ω, envelopeClippedObservation τ (X i ω) j ^ k ∂μ) -
      (∫ ω, X i ω j ^ k ∂μ)| ≤ ∫ ω, envelopeTailPower τ (k : ℝ) (X i ω) ∂μ := by
  let Y := fun ω => envelopeClippedObservation τ (X i ω) j ^ k
  have hYm : Measurable Y :=
    ((measurable_pi_apply j).comp ((measurable_envelopeClippedObservation τ).comp (h.measurable i))).pow_const k
  have hY : Integrable Y μ := by
    apply (integrable_and_sq_of_ae_bound Y hYm (τ ^ k) (by positivity) ?_).1
    apply ae_of_all _
    intro ω
    have hBound : |envelopeClippedObservation τ (X i ω) j| ≤ τ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ j).trans (norm_envelopeClippedObservation_le hτ.le _)
    exact (abs_pow _ _).le.trans (pow_le_pow_left₀ (abs_nonneg _) hBound _)
  rw [← integral_sub hY hOriginal]
  have hTriangle : |∫ ω, Y ω - X i ω j ^ k ∂μ| ≤ ∫ ω, |Y ω - X i ω j ^ k| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ) (fun ω => Y ω - X i ω j ^ k)
  refine hTriangle.trans ?_
  apply integral_mono (hY.sub hOriginal).abs (integrable_envelopeTailPower h.measurable hτ hk hMom i)
  intro ω
  have hCoord : |X i ω j| ≤ ‖X i ω‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  by_cases hClip : ‖X i ω‖ ≤ τ
  · simp [Y, envelopeClippedObservation, envelopeTailPower, hClip, not_lt_of_ge hClip]
  · cases k with
    | zero => simp [Y, envelopeClippedObservation, envelopeTailPower, hClip, lt_of_not_ge hClip]
    | succ k =>
      change |envelopeClippedObservation τ (X i ω) j ^ (k + 1) - X i ω j ^ (k + 1)| ≤ _
      simpa only [Y, envelopeClippedObservation, if_neg hClip, Pi.zero_apply, zero_pow (Nat.succ_ne_zero _),
        zero_sub, abs_neg, abs_pow, envelopeTailPower, if_pos (lt_of_not_ge hClip), Real.rpow_natCast]
        using pow_le_pow_left₀ (abs_nonneg _) hCoord (k + 1)

theorem abs_envelopeClipped_populationMean_le (h : Observations μ X)
    (hτ : 0 < τ) (hq : 2 ≤ q) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (j : Fin d) :
    |(n : ℝ)⁻¹ * (∑ i, ∫ ω, envelopeClippedObservation τ (X i ω) j ∂μ)| ≤
      envelopeTailMoment μ X τ 1 := by
  have hInt (i : Fin n) := (h.squareIntegrable i j).integrable (by norm_num)
  have hBias (i : Fin n) := abs_integral_envelopeClipped_sub_power_le h hτ hMom i j 1
    (by norm_num; linarith only [hq]) (by simpa only [pow_one] using hInt i)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [pow_one, h.centered i j, sub_zero, Nat.cast_one] using hBias i

theorem envelopeClippedPopSecondMoment_sub_one_le (h : Observations μ X)
    (hτ : 0 < τ) (hq : 2 ≤ q) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (j : Fin d) :
    |envelopeClippedPopulationSecondMoment μ X τ j - 1| ≤ envelopeTailMoment μ X τ 2 := by
  have hInt (i : Fin n) :=
    (memLp_two_iff_integrable_sq (h.squareIntegrable i j).aestronglyMeasurable).mp (h.squareIntegrable i j)
  have hBias (i : Fin n) := abs_integral_envelopeClipped_sub_power_le h hτ hMom i j 2
    (by simpa only [Nat.cast_ofNat] using hq) (hInt i)
  rw [← h.aggregateVariance j, envelopeClippedPopulationSecondMoment, one_div, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [Nat.cast_ofNat] using hBias i

/-- The common exceptional event for the retained sample means and variances. -/
def finiteEnvelopeBridgeBad (μ : Measure Ω) (X : Fin n → Ω → Vector d) (τ u : ℝ) : Set Ω :=
  let Y := fun i ω => envelopeClippedObservation τ (X i ω)
  {ω | (∃ j, ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ) + envelopeTailMoment μ X τ 1 <
      |multiplierSampleMean (fun i => Y i ω) j|) ∨
    (∃ j, empiricalSecondMomentRadius τ n u + envelopeTailMoment μ X τ 2 <
      |empiricalSecondMoment Y ω j - 1|)}

omit [IsProbabilityMeasure μ] in
theorem measurableSet_finiteEnvelopeBridgeBad (h : Observations μ X) :
    MeasurableSet (finiteEnvelopeBridgeBad μ X τ u) := by
  let Y := fun i ω => envelopeClippedObservation τ (X i ω)
  have hY (i : Fin n) : Measurable (Y i) :=
    (measurable_envelopeClippedObservation τ).comp (h.measurable i)
  have hYj (i : Fin n) (j : Fin d) : Measurable (fun ω => Y i ω j) :=
    (measurable_pi_apply j).comp (hY i)
  simp only [finiteEnvelopeBridgeBad, Set.setOf_or, Set.setOf_exists]
  refine (MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_).union
    (MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ?_)
  · exact (measurable_const.mul (Finset.measurable_sum _ (fun i _ => hYj i j))).abs
  · exact ((measurable_const.mul (Finset.measurable_sum _ (fun i _ => (hYj i j).pow_const 2))).sub_const _).abs

/-- Clipped empirical means and second moments lie simultaneously within
their Bernstein radii and the respective discarded moment biases. -/
theorem envelopeClippedBernstein (h : Observations μ X) (hτ : 0 < τ) (hu : 0 < u)
    (hq : 2 ≤ q) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    μ.real (finiteEnvelopeBridgeBad μ X τ u) ≤ 4 * (d : ℝ) * Real.exp (-u) := by
  let Y := fun i ω => envelopeClippedObservation τ (X i ω)
  let E (j : Fin d) := {ω | ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ) <
    |multiplierSampleMean (fun i => Y i ω) j - (n : ℝ)⁻¹ * (∑ i, ∫ w, Y i w j ∂μ)|}
  let D (j : Fin d) := {ω | empiricalSecondMomentRadius τ n u <
    |empiricalSecondMoment Y ω j - envelopeClippedPopulationSecondMoment μ X τ j|}
  have hSub : finiteEnvelopeBridgeBad μ X τ u ⊆ (⋃ j, E j) ∪ ⋃ j, D j := by
    intro ω hω
    rcases hω with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Or.inl (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      change ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ) <
        |multiplierSampleMean (fun i => Y i ω) j - (n : ℝ)⁻¹ * (∑ i, ∫ w, Y i w j ∂μ)|
      have hm := abs_envelopeClipped_populationMean_le h hτ hq hMom j
      have ht := abs_sub_le (multiplierSampleMean (fun i => Y i ω) j)
        ((n : ℝ)⁻¹ * (∑ i, ∫ w, Y i w j ∂μ)) 0
      simp only [sub_zero] at ht
      exact lt_of_not_ge (fun hw => (not_le_of_gt hj) (ht.trans (add_le_add hw hm)))
    · refine Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      change empiricalSecondMomentRadius τ n u <
        |empiricalSecondMoment Y ω j - envelopeClippedPopulationSecondMoment μ X τ j|
      have hm := envelopeClippedPopSecondMoment_sub_one_le h hτ hq hMom j
      have ht := abs_sub_le (empiricalSecondMoment Y ω j)
        (envelopeClippedPopulationSecondMoment μ X τ j) 1
      exact lt_of_not_ge (fun hw => (not_le_of_gt hj) (ht.trans (add_le_add hw hm)))
  calc
    _ ≤ μ.real (⋃ j, E j) + μ.real (⋃ j, D j) :=
      (measureReal_mono hSub).trans (measureReal_union_le _ _)
    _ ≤ (∑ j, μ.real (E j)) + ∑ j, μ.real (D j) :=
      add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ (∑ _ : Fin d, 2 * Real.exp (-u)) + ∑ _ : Fin d, 2 * Real.exp (-u) :=
      add_le_add
        (Finset.sum_le_sum (fun j _ => envelopeClipped_mean_coordinate_tail h hτ.le hu j))
        (Finset.sum_le_sum (fun j _ => envelopeClipped_secondMoment_coordinate_tail h hτ.le hu j))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The variance floor needed by the conditional sign comparison holds on
the common Bernstein event. -/
theorem envelopeClipped_empiricalSecondMoment_floor_tail (h : Observations μ X)
    (hτ : 0 < τ) (hu : 0 < u) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : empiricalSecondMomentRadius τ n u + envelopeTailMoment μ X τ 2 ≤ 1 / 2) :
    let Y := fun i ω => envelopeClippedObservation τ (X i ω)
    μ.real {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ≤ 4 * (d : ℝ) * Real.exp (-u) := by
  apply (measureReal_mono (s₂ := finiteEnvelopeBridgeBad μ X τ u) ?_).trans
    (envelopeClippedBernstein h hτ hu hq hMom)
  rintro ω ⟨j, hj⟩
  right
  refine ⟨j, hSmall.trans_lt ?_⟩
  rw [abs_of_neg (by linarith only [hj])]
  linarith only [hj]

end

end ModerateDeviations
