import ModerateDeviations.EnvelopeOneSidedTrimmed
import ModerateDeviations.EnvelopeRelative
import ModerateDeviations.MaximumScales
import ModerateDeviations.MaximumSlepian

/-! The fixed-gap finite-envelope comparison for rectangles and the two maxima. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The finite-envelope rate without the unrestricted sample logarithm. -/
def finiteEnvelopeGapRate (n : ℕ) (H q : ℝ) : ℝ :=
  (H ^ (3 * q - 2) / (n : ℝ) ^ (q - 2)) ^ (1 / (2 * q))

theorem finiteEnvelopeGapRate_eq_balance {n : ℕ} {H q : ℝ}
    (hn : 1 ≤ n) (hH : 0 < H) (hq : 0 < q) :
    finiteEnvelopeGapRate n H q =
      Real.sqrt ((n : ℝ) * H) * envelopeTruncationCutoff (n : ℝ) H 1 q ^ (1 - q) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPos : 0 ≤ Real.sqrt ((n : ℝ) * H) *
      envelopeTruncationCutoff (n : ℝ) H 1 q ^ (1 - q) := by
    have hT := envelopeTruncationCutoff_pos (q := q) hN hH zero_lt_one
    positivity
  have hBal : (Real.sqrt ((n : ℝ) * H) * envelopeTruncationCutoff (n : ℝ) H 1 q ^ (1 - q)) ^
      (2 * q) = H ^ (3 * q - 2) / (n : ℝ) ^ (q - 2) := by
    simpa only [Real.one_rpow, mul_one] using
      envelopeTruncation_balance_power hN hH zero_lt_one hq
  rw [finiteEnvelopeGapRate, ← hBal, ← Real.rpow_mul hPos,
    mul_one_div_cancel (by positivity : (2 * q) ≠ 0), Real.rpow_one]

private theorem finiteEnvelopeGapRate_mono {n : ℕ} {H H' q : ℝ}
    (hq : 2 < q) (hH : 0 ≤ H) (hHH' : H ≤ H') :
    finiteEnvelopeGapRate n H q ≤ finiteEnvelopeGapRate n H' q := by
  have hPow := Real.rpow_le_rpow hH hHH' (by linarith : 0 ≤ 3 * q - 2)
  have hN := Real.rpow_nonneg (Nat.cast_nonneg n) (q - 2)
  exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hH _) hN)
    (div_le_div_of_nonneg_right hPow hN) (one_div_nonneg.mpr (by linarith only [hq]))

private theorem finiteEnvelopeGapRate_scale {n : ℕ} {q H J L : ℝ}
    (hn : 1 ≤ n) (hq : 2 < q) (hH : 0 ≤ H) (hJ : 0 < J) (hL : 1 ≤ L)
    (hBound : H ≤ L * J) :
    finiteEnvelopeGapRate n H q ≤ L ^ 2 * finiteEnvelopeGapRate n J q := by
  have hJ' : J ≤ L * J := le_mul_of_one_le_left hJ.le hL
  have hLJ : 0 < L * J := hJ.trans_le hJ'
  have hq₀ : 0 < q := by linarith
  refine (finiteEnvelopeGapRate_mono hq hH hBound).trans ?_
  rw [finiteEnvelopeGapRate_eq_balance hn hLJ hq₀, finiteEnvelopeGapRate_eq_balance hn hJ hq₀]
  exact envelopeTruncation_balance_le_of_logScale (Nat.cast_pos.mpr hn) hJ zero_lt_one hq₀ hL hJ' le_rfl

/-- Sufficient smallness for all fixed-gap rectangles at a given level. -/
def finiteEnvelopeGapSmallConstant (B q c J : ℝ) : ℝ :=
  min (envelopeGapTrimmedSmallConstant B q c J)
    (1 / (1 + |envelopeRestorationComparisonConstant B q (envelopeGapRetainedConstant B q J)|)) /
    envelopeTrimmingLogFactor ^ 2

theorem finiteEnvelopeGapSmallConstant_pos {B q c J : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hJ : 0 ≤ J) : 0 < finiteEnvelopeGapSmallConstant B q c J := by
  unfold finiteEnvelopeGapSmallConstant
  exact div_pos (lt_min (envelopeGapTrimmedSmallConstant_pos hB hc hJ) (by positivity))
    (sq_pos_of_pos (zero_lt_one.trans_le envelopeTrimmingLogFactor_ge_one))

/-- The leading constant for the sharper arbitrary-rectangle rate. -/
def finiteEnvelopeGapComparisonConstant (B q J : ℝ) : ℝ :=
  55 * |envelopeRestorationComparisonConstant B q (envelopeGapRetainedConstant B q J)| + 5500

/-- Arbitrary-rectangle relative comparison at the sharper fixed-gap rate. -/
theorem finiteEnvelope_relative_of_oneSidedGapInput
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q α c J : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : finiteEnvelopeGapRate n (rectangleLogScale n d α) q ≤ finiteEnvelopeGapSmallConstant B q c J)
    (Q : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability h.gaussianTarget Q) :
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      finiteEnvelopeGapComparisonConstant B q J *
        (finiteEnvelopeGapRate n (rectangleLogScale n d α) q + 1 / (n : ℝ) ^ 2) := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hαInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa using hα₁)
  have hH : 0 < rectangleLogScale n d α := zero_lt_one.trans_le
    (replicated_log_confidence_bounds (k := 1) h.sampleSize h.dimension Nat.one_pos
      hα hα₁ (by simpa only [Nat.cast_one] using hαInv)).1
  have hq₀ : 0 < q := by linarith
  have hSmall' := hSmall
  rw [finiteEnvelopeGapRate_eq_balance hn hH hq₀] at hSmall' ⊢
  exact finiteEnvelope_relative_of_balanced_trimmed h hq₀ hα hα₁ zero_lt_one (fun hβ hβ₁ =>
    finiteEnvelope_trimmed_relative_of_oneSidedGapInput h hB hq hβ hβ₁ hc hc₁ hJ hInput hGap hMom hBudget)
    hSmall' Q hTail

private theorem firstEnvelopeMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hm : 0 < m) (hmd : m ≤ d)
    {q K : ℝ} (hq : 0 ≤ q) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    ∀ i, Integrable (fun ω => ‖firstObservationArray hmd X i ω‖ ^ q) μ ∧
      (∫ ω, ‖firstObservationArray hmd X i ω‖ ^ q ∂μ) ≤ K := by
  intro i
  let Y := firstObservationArray hmd X
  have hY := (h.firstObservations hm hmd).measurable i
  have hPoint (ω : Ω) : ‖Y i ω‖ ^ q ≤ ‖X i ω‖ ^ q := by
    apply Real.rpow_le_rpow (norm_nonneg _) _ hq
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      (fun j => norm_le_pi_norm (X i ω) (Fin.castLE hmd j))
  have hI : Integrable (fun ω => ‖Y i ω‖ ^ q) μ := by
    apply (hMom i).mono' ((Real.continuous_rpow_const hq).measurable.comp
      hY.norm).aestronglyMeasurable
    exact ae_of_all μ (fun ω => by
      change ‖‖Y i ω‖ ^ q‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hPoint ω)
  exact ⟨hI, (integral_mono_ae hI (hMom i) (ae_of_all μ hPoint)).trans (hBudget i)⟩

private def gapMaximumLogFactor (c : ℝ) : ℝ :=
  maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4

private theorem gapMaximumLogFactor_ge_one {c : ℝ} (hc : 0 < c) :
    1 ≤ gapMaximumLogFactor c := by
  have hC : 0 ≤ maximumCutoffConstant c :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hc.le).trans (le_max_left _ _)
  unfold gapMaximumLogFactor
  linarith [abs_nonneg (Real.log gaussianTailLowerConstant)]

/-- Cutoff smallness for the dimension-uniform fixed-gap maximum comparison. -/
def finiteEnvelopeGapMaximumSmallConstant (B q c J : ℝ) : ℝ :=
  finiteEnvelopeGapSmallConstant B q c J / gapMaximumLogFactor c ^ 2

theorem finiteEnvelopeGapMaximumSmallConstant_pos {B q c J : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hJ : 0 ≤ J) : 0 < finiteEnvelopeGapMaximumSmallConstant B q c J :=
  div_pos (finiteEnvelopeGapSmallConstant_pos hB hc hJ)
    (sq_pos_of_pos (zero_lt_one.trans_le (gapMaximumLogFactor_ge_one hc)))

/-- Leading constant for the two dimension-uniform maximum comparisons. -/
def finiteEnvelopeGapMaximumComparisonConstant (B q c J : ℝ) : ℝ :=
  2 * (1 + finiteEnvelopeGapComparisonConstant B q J * gapMaximumLogFactor c ^ 2)

/-- Both maxima satisfy the rate in Corollary 2.9. The only explicit comparison
input is the bounded fixed-gap distance on the pinned class of rectangles. -/
theorem finiteEnvelope_maximum_relative_of_oneSidedGapInput
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q b c J : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hb : 0 ≤ b)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : finiteEnvelopeGapRate n (maximaLogScale n b) q ≤ finiteEnvelopeGapMaximumSmallConstant B q c J) :
    ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b →
      |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
        finiteEnvelopeGapMaximumComparisonConstant B q c J *
          (finiteEnvelopeGapRate n (maximaLogScale n b) q + 1 / (n : ℝ) ^ 2) := by
  let H₀ := maximaLogScale n b
  let m := maximumDimensionCutoff n b c
  let α := if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2
  let A := finiteEnvelopeGapRate n H₀ q
  let L := gapMaximumLogFactor c
  let C := finiteEnvelopeGapComparisonConstant B q J
  let δ := 1 / (n : ℝ) ^ 2
  let ε := C * L ^ 2 * (A + δ)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hm : 0 < m := maximumDimensionCutoff_pos n b c
  have hH₀ : 0 < H₀ := zero_lt_one.trans_le
    ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b)))
  have hL : 1 ≤ L := gapMaximumLogFactor_ge_one hc
  have hL₂ : 0 < L ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hL)
  have hC : 0 ≤ C := by unfold C finiteEnvelopeGapComparisonConstant; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN₂ 2]
  have hA : 0 ≤ A := by unfold A finiteEnvelopeGapRate; positivity
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hα : 0 < α := by
    unfold α
    split_ifs
    · exact standardUpperTail_pos hb
    · norm_num
  have hα₁ : α ≤ 1 := by
    unfold α
    split_ifs
    · exact measureReal_le_one
    · norm_num
  have hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * H₀ := by
    unfold α
    split_ifs
    · exact (maximaLogScale_tail_cost hn hb).1
    · exact (maximaLogScale_tail_cost hn hb).2
  intro kind x _ hxb
  have hClose : |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      2 * (δ + ε) := by
    apply maximumExit_dimension_reduction h hm kind .selfNormalized hxb hε hδ hδhalf
    · intro r hr hrd hrm
      let hObs := h.firstObservations hr hrd
      change ∀ Q : ClosedRectangle r, α ≤ gaussianExitProbability hObs.gaussianTarget Q →
        |exitProbability μ (selfNormalizedSum (firstObservationArray hrd X)) Q /
          gaussianExitProbability hObs.gaussianTarget Q - 1| ≤ ε
      intro Q hTail
      have hGap' (j l : Fin r) (hjl : j ≠ l) :
          correlation μ (firstObservationArray hrd X) j l ≤ 1 - c := by
        rw [h.correlation_firstObservations hr hrd]
        exact hGap _ _ (fun he => hjl (Fin.castLE_injective hrd he))
      have hMB := firstEnvelopeMoments h hr hrd (by linarith : 0 ≤ q) hMom hBudget
      let H := rectangleLogScale n r α
      have hαInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa using hα₁)
      have hH : 0 ≤ H := zero_le_one.trans
        (replicated_log_confidence_bounds (k := 1) h.sampleSize hr Nat.one_pos hα hα₁
          (by simpa only [Nat.cast_one] using hαInv)).1
      have hLog : H ≤ L * H₀ := rectangleLogScale_le_at_maximumCutoff hn hr hc hα hrm hTailCost
      have hScale := finiteEnvelopeGapRate_scale hn hq hH hH₀ hL hLog
      have hSmall' : finiteEnvelopeGapRate n H q ≤ finiteEnvelopeGapSmallConstant B q c J :=
        hScale.trans (by
          have hB := (le_div_iff₀ hL₂).mp hSmall
          simpa only [mul_comm] using hB)
      have hComp := finiteEnvelope_relative_of_oneSidedGapInput hObs hB hq hα hα₁ hc hc₁ hJ hInput hGap'
        (fun i => (hMB i).1) (fun i => (hMB i).2) hSmall' Q hTail
      refine hComp.trans ?_
      change C * (finiteEnvelopeGapRate n H q + δ) ≤ ε
      unfold ε
      rw [mul_assoc, mul_add (L ^ 2) A δ]
      exact mul_le_mul_of_nonneg_left (add_le_add hScale
        (le_mul_of_one_le_left hδ (one_le_pow₀ hL))) hC
    · intro hmd _
      exact h.maximumExit_saturation_at_cutoff slepianEquicorrelatedInput_proved hb hc hc₁ hxb hGap hmd
  refine hClose.trans ?_
  change 2 * (δ + C * L ^ 2 * (A + δ)) ≤ (2 * (1 + C * L ^ 2)) * (A + δ)
  nlinarith only [hA]

/-- The constants in the dimension-uniform bound depend only on the finite
envelope-moment budget, its exponent, and the one-sided comparison. -/
theorem finiteEnvelopeGap_maximum_relative_of_input {K q c J : ℝ}
    (hK : 0 ≤ K) (hq : 2 < q) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hJ : 0 ≤ J) (hInput : FixedGapRectangleDistanceInput.{0} (c / 2) J) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {b : ℝ},
        0 ≤ b →
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) →
        finiteEnvelopeGapRate n (maximaLogScale n b) q ≤ s →
        ∀ (kind : MaximumKind) (x : ℝ), 0 ≤ x → x ≤ b →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
            C * (finiteEnvelopeGapRate n (maximaLogScale n b) q + 1 / (n : ℝ) ^ 2) := by
  let B := max 1 (K ^ (1 / q))
  have hB : 1 ≤ B := le_max_left _ _
  have hq' : 0 < q := by linarith only [hq]
  have hPower : K ≤ B ^ q := by
    calc
      K = (K ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul hK, one_div_mul_cancel hq'.ne', Real.rpow_one]
      _ ≤ B ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hK _) (le_max_right _ _) hq'.le
  have hC : 0 < finiteEnvelopeGapMaximumComparisonConstant B q c J := by
    unfold finiteEnvelopeGapMaximumComparisonConstant finiteEnvelopeGapComparisonConstant
    positivity
  refine ⟨finiteEnvelopeGapMaximumSmallConstant B q c J, finiteEnvelopeGapMaximumComparisonConstant B q c J,
    finiteEnvelopeGapMaximumSmallConstant_pos (zero_lt_one.trans_le hB) hc hJ, hC, ?_⟩
  intro Ω _ μ _ n d X h b hb hGap hMom hBudget hSmall
  exact finiteEnvelope_maximum_relative_of_oneSidedGapInput h hB hq hb hc hc₁ hJ hInput hGap hMom
    (fun i => (hBudget i).trans hPower) hSmall

end

end ModerateDeviations
