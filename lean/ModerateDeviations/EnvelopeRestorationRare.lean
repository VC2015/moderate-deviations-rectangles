import ModerateDeviations.EnvelopeRestorationBrackets
import ModerateDeviations.FiniteMoment

/-! The three-way sample split in rare finite-envelope restoration. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators NNReal

noncomputable section

variable {n d : ℕ}

/-- The large discarded rows at reciprocal threshold `u`. -/
def envelopeLargeMask (T u : ℝ) (x : Fin n → Vector d) (i : Fin n) : Bool :=
  decide (T < ‖x i‖ ∧ 1 < u * ‖x i‖)

/-- The number of rows in a fixed large-observation mask. -/
def envelopeLargeCount (large : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => large i = true).card

/-- The contribution of the intermediate discarded rows. -/
def envelopeIntermediateRows (mask large : Fin n → Bool) (bad : Fin n → Vector d)
    (i : Fin n) : Vector d := if large i then 0 else maskedExceptionalArray mask bad i

private def envelopeLargeRows (mask large : Fin n → Bool) (bad : Fin n → Vector d)
    (i : Fin n) : Vector d := if large i then maskedExceptionalArray mask bad i else 0

/-- A lower tail bound at the saturation threshold for a positive count. -/
theorem normalSurvival_sqrt_nat_lower_exp {r : ℕ} (hr : 1 ≤ r) :
    Real.exp (-(3 * Real.exp (3 / 2) * (r : ℝ))) ≤ normalSurvival (Real.sqrt (r : ℝ)) := by
  let t := Real.sqrt (r : ℝ)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
  have h := normalCumulativeHazard_square_decrement_le (r := r) ht (by rw [htSq])
  rw [htSq, sub_self, Real.sqrt_zero] at h
  have hAtZero : normalCumulativeHazard 0 = Real.log 2 := by
    rw [normalCumulativeHazard, normalSurvival_zero, one_div, Real.log_inv, neg_neg]
  have hLog : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    norm_num at hh
    exact hh
  have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hCoeff : 1 ≤ Real.exp (3 / 2) * (r : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hrReal
  rw [hAtZero] at h
  have hBound : normalCumulativeHazard t ≤ 3 * Real.exp (3 / 2) * (r : ℝ) := by
    linarith only [h, hLog, hCoeff]
  exact (Real.exp_le_exp.mpr (neg_le_neg hBound)).trans_eq (by
    rw [normalCumulativeHazard, neg_neg, Real.exp_log (normalSurvival_pos _)])


theorem signed_selfNormalizedSum_eq {Ω : Type*} (hn : 0 < n) (X : Fin n → Ω → Vector d)
    (ω : Ω) (j : Fin d) (s : ℝ) :
    s * selfNormalizedSum X ω j =
      (∑ i, s * X i ω j) / Real.sqrt (∑ i, X i ω j ^ 2) := by
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hc₀ : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hc : 1 / (n : ℝ) = c ^ 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment]
  change s * ((c * ∑ i, X i ω j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, X i ω j ^ 2)) = _
  rw [hc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc₀.le,
    mul_div_mul_left _ _ hc₀.ne', ← Finset.mul_sum, mul_div_assoc]

private theorem envelopeLargeRows_sum_le (mask large : Fin n → Bool) (bad : Fin n → Vector d)
    (j : Fin d) (s : ℝ) (hs : |s| = 1) :
    (∑ i, s * envelopeLargeRows mask large bad i j) ≤ Real.sqrt
      ((envelopeLargeCount large : ℝ) * ∑ i, envelopeLargeRows mask large bad i j ^ 2) := by
  let I := (Finset.univ : Finset (Fin n)).filter fun i => large i = true
  let W := envelopeLargeRows mask large bad
  have hOutside (i : Fin n) (hi : i ∉ I) : W i j = 0 := by
    have hFalse : large i ≠ true := by simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    simp [W, envelopeLargeRows, hFalse]
  have hL : (∑ i ∈ I, s * W i j) = ∑ i, s * W i j := by
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    rw [hOutside i hi, mul_zero]
  have hSquare (i : Fin n) : (s * W i j) ^ 2 = W i j ^ 2 := by
    rw [mul_pow, ← sq_abs s, hs, one_pow, one_mul]
  have hQ : (∑ i ∈ I, (s * W i j) ^ 2) = ∑ i, W i j ^ 2 := by
    simp_rw [hSquare]
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    rw [hOutside i hi, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt I (fun _ => (1 : ℝ)) (fun i => s * W i j)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [hL, hQ, ← Real.sqrt_mul (Nat.cast_nonneg I.card)] at h
  exact h

/-- The signed sum of the exceptional observations satisfies the
Cauchy–Schwarz bound with the number of marked rows. -/
theorem maskedExceptionalArray_signed_sum_le (mask : Fin n → Bool) (bad : Fin n → Vector d)
    (j : Fin d) (s : ℝ) (hs : |s| = 1) :
    (∑ i, s * maskedExceptionalArray mask bad i j) ≤ Real.sqrt
      (exceptionalCount mask * ∑ i, maskedExceptionalArray mask bad i j ^ 2) := by
  have hRows : envelopeLargeRows mask mask bad = maskedExceptionalArray mask bad := by
    funext i
    cases h : mask i <;> simp [envelopeLargeRows, maskedExceptionalArray, h]
  have hCount : (envelopeLargeCount mask : ℝ) = exceptionalCount mask := by
    unfold envelopeLargeCount exceptionalCount
    rw [← Finset.sum_filter]
    simp
  simpa only [hRows, hCount] using envelopeLargeRows_sum_le mask mask bad j s hs

/-- The actual rare-event face implication on a good retained denominator,
when each face remains above the large-observation square budget. -/
theorem envelopeRare_selectConditionalArrays_sandwich (hn : 0 < n)
    (mask large : Fin n → Bool) (bad good : Fin n → Vector d) (b : Vector (d + d)) {c : ℝ}
    (hc : 0 < c) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ j, (envelopeLargeCount large : ℝ) < b j ^ 2)
    (hFloor : ∀ j, c * (n : ℝ) ≤ ∑ i, rawRetainedEnvelope mask i good j ^ 2) :
    let U := selfNormalizedSum (rawRetainedEnvelope mask) good
    let W := selfNormalizedSum (fun i (g : Fin n → Vector d) => selectConditionalArrays mask (bad, g) i) good
    let h := (∑ i, ‖envelopeIntermediateRows mask large bad i‖) / Real.sqrt (c * (n : ℝ))
    ∀ j, b j < envelopeSignedCoordinates W j →
      Real.sqrt (b j ^ 2 - envelopeLargeCount large) - h < envelopeSignedCoordinates U j := by
  let U := rawRetainedEnvelope (d := d) mask
  let W (i : Fin n) (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g) i
  let I := envelopeIntermediateRows mask large bad
  let L := envelopeLargeRows mask large bad
  let r := envelopeLargeCount large
  let B := ∑ i, ‖I i‖
  let h := B / Real.sqrt (c * (n : ℝ))
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCN : 0 < c * (n : ℝ) := mul_pos hc hN
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hCoord (j : Fin d) (s : ℝ) (hs : |s| = 1) (t : ℝ) (ht : 0 ≤ t)
      (htSq : (r : ℝ) < t ^ 2)
      (hExit : t < s * selfNormalizedSum W good j) :
      Real.sqrt (t ^ 2 - r) - h < s * selfNormalizedSum U good j := by
    let Q := ∑ i, U i good j ^ 2
    let QI := ∑ i, I i j ^ 2
    let QL := ∑ i, L i j ^ 2
    let S := ∑ i, s * U i good j
    let SI := ∑ i, s * I i j
    let SL := ∑ i, s * L i j
    have hQ : 0 < Q := hCN.trans_le (hFloor j)
    have hQI : 0 ≤ QI := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hQL : 0 ≤ QL := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSI : SI ≤ B := by
      apply (le_abs_self _).trans
      unfold SI B
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, hs, one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (I i) j
    have hIntermediate : SI / Real.sqrt Q ≤ h :=
      div_le_div₀ hB hSI (Real.sqrt_pos.mpr hCN) (Real.sqrt_le_sqrt (hFloor j))
    have hAppend := appended_selfNormalized_sq_le (S := S + SI) (Snew := SL)
      (add_pos_of_pos_of_nonneg hQ hQI) hQL
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (envelopeLargeRows_sum_le mask large bad j s hs)
    have hValues (i : Fin n) : W i good j = U i good j + I i j + L i j := by
      unfold W U I L selectConditionalArrays rawRetainedEnvelope envelopeIntermediateRows
        envelopeLargeRows maskedExceptionalArray
      cases hm : mask i <;> cases hl : large i <;> simp [hm, hl]
    have hSquares (i : Fin n) : W i good j ^ 2 = U i good j ^ 2 + I i j ^ 2 + L i j ^ 2 := by
      unfold W U I L selectConditionalArrays rawRetainedEnvelope envelopeIntermediateRows
        envelopeLargeRows maskedExceptionalArray
      cases hm : mask i <;> cases hl : large i <;> simp [hm, hl]
    have hW : s * selfNormalizedSum W good j = (S + SI + SL) / Real.sqrt (Q + QI + QL) := by
      rw [signed_selfNormalizedSum_eq hn W good j s]
      have hSqSum : (∑ i, W i good j ^ 2) = Q + QI + QL := by
        simp only [hSquares, Finset.sum_add_distrib, Q, QI, QL]
      rw [hSqSum]
      simp only [hValues, mul_add, Finset.sum_add_distrib, S, SI, SL]
    rw [hW] at hExit
    rw [signed_selfNormalizedSum_eq hn U good j s]
    exact envelopeRare_exceedance_of_appended_square hQ hQI hQL ht htSq hIntermediate hAppend hExit
  change ∀ j, b j < envelopeSignedCoordinates (selfNormalizedSum W good) j →
    Real.sqrt (b j ^ 2 - r) - h < envelopeSignedCoordinates (selfNormalizedSum U good) j
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simpa only [envelopeSignedCoordinates, Fin.append_left, one_mul] using
      hCoord l 1 (by norm_num) (b (Fin.castAdd d l)) (hb _) (hr _)
  · simpa only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply, neg_mul, one_mul] using
      hCoord l (-1) (by norm_num) (b (Fin.natAdd d l)) (hb _) (hr _)

/-- The actual restoration cost equals the large-row count plus the total
intermediate envelope in denominator units. -/
theorem envelopeRestorationSize_eq_large_add_intermediate {Ω : Type*}
    (X : Fin n → Ω → Vector d) (ω : Ω) (T v c : ℝ) (hc : 0 ≤ c) :
    let u := (1 + v) / Real.sqrt (n : ℝ)
    let rows := fun i => X i ω
    let mask := observedTruncationMask T rows
    let bad := observedExceptionalArray T rows
    let large := envelopeLargeMask T u rows
    envelopeRestorationSize X T u c ω = (envelopeLargeCount large : ℝ) +
      (1 + v) * ((∑ i, ‖envelopeIntermediateRows mask large bad i‖) / Real.sqrt (c * (n : ℝ))) := by
  let u := (1 + v) / Real.sqrt (n : ℝ)
  let rows : Fin n → Vector d := fun i => X i ω
  let mask := observedTruncationMask T rows
  let bad := observedExceptionalArray T rows
  let large := envelopeLargeMask T u rows
  have hCount : (∑ i, if T < ‖X i ω‖ ∧ 1 < u * ‖X i ω‖ then (1 : ℝ) else 0) =
      (envelopeLargeCount large : ℝ) := by
    unfold envelopeLargeCount large envelopeLargeMask
    simp only [decide_eq_true_eq, rows]
    rw [← Finset.sum_filter]
    simp
  have hNorm (i : Fin n) : ‖envelopeIntermediateRows mask large bad i‖ =
      if T < ‖X i ω‖ ∧ u * ‖X i ω‖ ≤ 1 then ‖X i ω‖ else 0 := by
    by_cases hi : T < ‖X i ω‖
    · by_cases hl : 1 < u * ‖X i ω‖
      · simp [envelopeIntermediateRows, large, envelopeLargeMask, rows, hi, hl, not_le.mpr hl]
      · have hle : u * ‖X i ω‖ ≤ 1 := le_of_not_gt hl
        simp [envelopeIntermediateRows, large, envelopeLargeMask, mask, bad, rows, hi, hl,
          hle, observedTruncationMask, observedExceptionalArray, maskedExceptionalArray, not_le.mpr hi]
    · have hi' : ‖X i ω‖ ≤ T := le_of_not_gt hi
      simp [envelopeIntermediateRows, large, envelopeLargeMask, mask, bad, rows, hi,
        hi', observedTruncationMask, observedExceptionalArray, maskedExceptionalArray]
  change envelopeRestorationSize X T u c ω = (envelopeLargeCount large : ℝ) +
    (1 + v) * ((∑ i, ‖envelopeIntermediateRows mask large bad i‖) / Real.sqrt (c * (n : ℝ)))
  rw [envelopeRestorationSize_eq_count_add, hCount]
  simp_rw [← hNorm]
  rw [Real.sqrt_mul hc]
  unfold u
  ring

private theorem envelopeSigned_oneFace_le (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (b : Vector (d + d)) (j : Fin (d + d)) :
    normalSurvival (b j) ≤ gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b) := by
  have hM (k : Fin (d + d)) : Measurable (fun x : Vector d => envelopeSignedCoordinates x k) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [envelopeSignedCoordinates, Fin.append_left] using
        (measurable_pi_apply i : Measurable (fun x : Vector d => x i))
    · simpa only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply] using
        (measurable_pi_apply i : Measurable (fun x : Vector d => x i)).neg
  have hLaw (k : Fin (d + d)) : (gaussianLaw A).map (fun x => envelopeSignedCoordinates x k) = gaussianReal 0 1 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [envelopeSignedCoordinates, Fin.append_left] using gaussianLaw_map_eval_eq_standard A i (hA i)
    · simp only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply]
      change (gaussianLaw A).map ((fun x : ℝ => -x) ∘ fun x => x i) = _
      have hComp : (gaussianLaw A).map ((fun x : ℝ => -x) ∘ fun x => x i) =
          ((gaussianLaw A).map (fun x : Vector d => x i)).map (fun x : ℝ => -x) :=
        (Measure.map_map (measurable_neg : Measurable (fun x : ℝ => -x)) (measurable_pi_apply i)).symm
      rw [hComp, gaussianLaw_map_eval_eq_standard A i (hA i)]
      have hVar : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 := by
        apply NNReal.coe_injective
        norm_num
      simpa only [neg_one_mul, mul_zero, hVar] using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  unfold normalSurvival gaussianExitProbability exitProbability
  rw [← hLaw j, map_measureReal_apply (hM j) measurableSet_Ioi, preimage_compl_envelopeSignedRectangle]
  exact measureReal_mono (fun x hx => ⟨j, hx⟩) (measure_ne_top _ _)

/-- The rare conditional bracket on the actual reconstruction kernel,
covering both saturated and nonsaturated signed thresholds. -/
theorem restoredEnvelopeConditionalExit_rare
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hObs : Observations μ X) (ω : Ω) (T : ℝ)
    (b : Vector (d + d)) {c v ε β : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (hb : ∀ j, |b j| ≤ v)
    (hRare : 1 / 2 < envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω)
    (hε : 0 ≤ ε) (hp : 0 < gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle b))
    (hBad : let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hObs.measurable i).aemeasurable
      let mask := observedTruncationMask T (fun i => X i ω)
      (conditionalGoodProductLaw laws T).real {g | ∃ j, c * (n : ℝ) > ∑ i,
        rawRetainedEnvelope mask i g j ^ 2} ≤ β)
    (hCompare : let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hObs.measurable i).aemeasurable
      let mask := observedTruncationMask T (fun i => X i ω)
      ∀ a : Vector (d + d), gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle b) ≤
            gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle a) →
        |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask))
          (envelopeSignedRectangle a) / gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle a) - 1| ≤ ε) :
    let Q := envelopeSignedRectangle b
    let p := gaussianExitProbability hObs.gaussianTarget Q
    let Δ := envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω
    let z := envelopeRestorationHazardConstant * Δ
    restoredEnvelopeConditionalExit hObs T Q ω ≤ (1 + ε) * Real.exp z * p + β := by
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hObs.measurable i).aemeasurable
  let ν := conditionalGoodProductLaw laws T
  let rows : Fin n → Vector d := fun i => X i ω
  let mask := observedTruncationMask T rows
  let bad := observedExceptionalArray T rows
  let u := (1 + v) / Real.sqrt (n : ℝ)
  let large := envelopeLargeMask T u rows
  let r := envelopeLargeCount large
  let U := selfNormalizedSum (rawRetainedEnvelope (d := d) mask)
  let Y (i : Fin n) (g : Fin n → Vector d) := g i
  let V := selfNormalizedSum (fun i (g : Fin n → Vector d) => selectConditionalArrays mask (bad, g) i)
  let h := (∑ i, ‖envelopeIntermediateRows mask large bad i‖) / Real.sqrt (c * (n : ℝ))
  let E : Set (Fin n → Vector d) := {g | ∃ j, c * (n : ℝ) > ∑ i, rawRetainedEnvelope mask i g j ^ 2}
  let Q := envelopeSignedRectangle b
  let p := gaussianExitProbability hObs.gaussianTarget Q
  let Δ := envelopeRestorationSize X T u c ω
  let z := envelopeRestorationHazardConstant * Δ
  have hn : 0 < n := (by decide : 0 < 2).trans_le hObs.sampleSize
  have hEq : Δ = (r : ℝ) + (1 + v) * h := envelopeRestorationSize_eq_large_add_intermediate X ω T v c hc.le
  have hh : 0 ≤ h := by unfold h; positivity
  have hβ : 0 ≤ β := measureReal_nonneg.trans hBad
  have hC : (3 : ℝ) ≤ envelopeRestorationHazardConstant := by
    unfold envelopeRestorationHazardConstant
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num : 0 ≤ (3 / 2 : ℝ)))
      (by norm_num : 0 ≤ (3 : ℝ))
  have hA (j : Fin d) : (hObs.gaussianFactor * hObs.gaussianFactor.transpose) j j = 1 := by
    rw [hObs.gaussianFactor_covariance, hObs.correlation_diagonal]
  have hP : restoredEnvelopeConditionalExit hObs T Q ω ≤ 1 := by
    unfold restoredEnvelopeConditionalExit envelopeRestorationKernelProbability
    exact measureReal_le_one
  have hTrivial (hProb : 1 ≤ Real.exp z * p) :
      restoredEnvelopeConditionalExit hObs T Q ω ≤ (1 + ε) * Real.exp z * p + β := by
    calc
      _ ≤ 1 := hP
      _ ≤ Real.exp z * p := hProb
      _ ≤ (1 + ε) * (Real.exp z * p) := le_mul_of_one_le_left
        (mul_nonneg (Real.exp_nonneg _) hp.le) (by linarith only [hε])
      _ ≤ _ := by rw [mul_assoc]; exact le_add_of_nonneg_right hβ
  change restoredEnvelopeConditionalExit hObs T Q ω ≤ (1 + ε) * Real.exp z * p + β
  by_cases hpHalf : (1 / 2 : ℝ) ≤ p
  · apply hTrivial
    have hZ : 1 ≤ z := by
      unfold z
      have hΔ : (1 / 2 : ℝ) ≤ Δ := hRare.le
      have hZ₁ := mul_le_mul hC hΔ (by norm_num) ((by norm_num : (0 : ℝ) ≤ 3).trans hC)
      norm_num at hZ₁
      linarith only [hZ₁]
    have hExp : 2 ≤ Real.exp z := by linarith only [hZ, Real.add_one_le_exp z]
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
      mul_le_mul hExp hpHalf (by norm_num : (0 : ℝ) ≤ (1 / 2)) (Real.exp_nonneg z)
  have hPos (j : Fin (d + d)) : 0 < b j := by
    apply lt_of_not_ge
    intro hNeg
    have hTail : normalSurvival 0 ≤ normalSurvival (b j) :=
      measureReal_mono (Ioi_subset_Ioi hNeg) (measure_ne_top _ _)
    rw [normalSurvival_zero] at hTail
    exact hpHalf (hTail.trans (envelopeSigned_oneFace_le hObs.gaussianFactor hA b j))
  by_cases hAll : ∀ j, (r : ℝ) < b j ^ 2
  · have hLocal (g : Fin n → Vector d) (hg : g ∉ E) (j : Fin (d + d))
        (hJ : b j < envelopeSignedCoordinates (V g) j) :
        Real.sqrt (b j ^ 2 - r) - h < envelopeSignedCoordinates (U g) j :=
      envelopeRare_selectConditionalArrays_sandwich hn mask large bad g b hc (fun l => (hPos l).le) hAll
        (fun l => le_of_not_gt (fun hl => hg ⟨l, hl⟩)) j hJ
    have hRareBound := envelopeSigned_rare_conditional_upper ν U V hObs.gaussianFactor hA b hv hh
      (fun j => (hPos j).le) (fun j => (abs_le.mp (hb j)).2) (fun j => (hAll j).le) hε
      (bad := E) hBad hLocal hp hCompare
    have hMeasure : restoredEnvelopeConditionalExit hObs T Q ω = exitProbability ν V Q := by
      let F := (selfNormalizedSum Y ⁻¹' Q.carrier)ᶜ
      have hmY : Measurable (selfNormalizedSum Y) := by
        have he : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) = Y := by
          funext i x
          simp [rawRetainedEnvelope, Y]
        rw [← he]
        exact measurable_selfNormalizedSum_rawRetainedEnvelope _
      have hmF : MeasurableSet F := (Q.measurableSet_carrier.preimage hmY).compl
      let select (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g)
      have hSelect : Measurable select := (measurable_selectConditionalArrays mask).comp
        (measurable_const.prodMk measurable_id)
      have hV : V = selfNormalizedSum Y ∘ select := by
        funext g j
        simp only [V, selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment, Function.comp_apply, Y, select]
      change (conditionalTruncationKernel laws T (mask, bad)).real F = _
      rw [conditionalTruncationKernel_apply, map_measureReal_apply hSelect hmF, exitProbability, hV]
      rfl
    rw [hMeasure]
    unfold z
    rw [hEq]
    exact hRareBound
  · push_neg at hAll
    obtain ⟨j, hj⟩ := hAll
    apply hTrivial
    have hR : 1 ≤ r := by
      have hRPos : (0 : ℝ) < r := (sq_pos_of_pos (hPos j)).trans_le hj
      exact Nat.cast_pos.mp hRPos
    have hFace : b j ≤ Real.sqrt (r : ℝ) := Real.le_sqrt_of_sq_le hj
    have hTail : normalSurvival (Real.sqrt (r : ℝ)) ≤ normalSurvival (b j) :=
      measureReal_mono (Ioi_subset_Ioi hFace) (measure_ne_top _ _)
    have hP₁ : Real.exp (-(envelopeRestorationHazardConstant * (r : ℝ))) ≤ p :=
      (normalSurvival_sqrt_nat_lower_exp hR).trans (hTail.trans (envelopeSigned_oneFace_le hObs.gaussianFactor hA b j))
    have hrΔ : (r : ℝ) ≤ Δ := by rw [hEq]; exact le_add_of_nonneg_right (by positivity)
    have hrz : envelopeRestorationHazardConstant * (r : ℝ) ≤ z :=
      mul_le_mul_of_nonneg_left hrΔ ((by norm_num : (0 : ℝ) ≤ 3).trans hC)
    have hE := (Real.exp_le_exp.mpr (neg_le_neg hrz)).trans hP₁
    have hMul := mul_le_mul_of_nonneg_left hE (Real.exp_nonneg z)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hMul

end

end ModerateDeviations
