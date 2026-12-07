import ModerateDeviations.TransitionModel
import ModerateDeviations.EnvelopeCentering
import Mathlib.Analysis.Convex.Integral

/-! Outer clipping moments for the nearby-threshold comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Matrix

noncomputable section

private theorem integral_bad_norm_pow_le_transition {d : ℕ} (P : Measure (Vector d))
    {v q : ℝ} (hv : 0 < v) (r : ℕ) (hr : (r : ℝ) < q)
    (hM : Integrable (fun x => ‖x‖ ^ q) P) :
    (∫ x in (goodTruncationSet v)ᶜ, ‖x‖ ^ r ∂P) ≤
      (∫ x, ‖x‖ ^ q ∂P) * v ^ ((r : ℝ) - q) := by
  rw [← integral_indicator (measurableSet_goodTruncationSet v).compl]
  refine (integral_mono (integrable_bad_norm_pow P hv r hr hM) (hM.div_const _)
    (fun x => bad_norm_pow_le_moment x hv r hr)).trans_eq ?_
  rw [integral_div, div_eq_mul_inv, ← Real.rpow_neg hv.le, neg_sub]

private theorem transition_bad_probability_le {d : ℕ} (P : Measure (Vector d))
    [IsProbabilityMeasure P] {v q : ℝ} (hv : 0 < v) (hq : 0 < q)
    (hM : Integrable (fun x => ‖x‖ ^ q) P) :
    P.real (goodTruncationSet v)ᶜ ≤ (∫ x, ‖x‖ ^ q ∂P) * v ^ (-q) := by
  have h := integral_bad_norm_pow_le_transition P hv 0 (by simpa using hq) hM
  simpa only [pow_zero, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    mul_one, Nat.cast_zero, zero_sub] using h

private theorem integral_goodConditionalLaw_eq {d : ℕ} (P : Measure (Vector d))
    [IsProbabilityMeasure P] {v : ℝ} (hP : 0 < P.real (goodTruncationSet v))
    (f : Vector d → ℝ) :
    (∫ x, f x ∂goodConditionalLaw P v) =
      (P.real (goodTruncationSet v))⁻¹ * (∫ x in goodTruncationSet v, f x ∂P) := by
  have hne : P (goodTruncationSet v) ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hP
  rw [goodConditionalLaw, conditionalVectorLaw_eq_cond P _ hne, ProbabilityTheory.cond,
    integral_smul_measure]
  simp only [ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

private theorem abs_integral_coordinate_product_le {d : ℕ} (P : Measure (Vector d))
    (hN : Integrable (fun x => ‖x‖ ^ 2) P) (j k : Fin d) :
    |∫ x, x j * x k ∂P| ≤ ∫ x, ‖x‖ ^ 2 ∂P := by
  have hPoint (x : Vector d) : |x j * x k| ≤ ‖x‖ ^ 2 := by
    simp only [← Real.norm_eq_abs, norm_mul, pow_two]
    exact mul_le_mul (norm_le_pi_norm x j) (norm_le_pi_norm x k) (norm_nonneg _) (norm_nonneg _)
  have hi := hN.mono' ((measurable_pi_apply j).mul (measurable_pi_apply k)).abs.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hPoint x)
  exact abs_integral_le_integral_abs.trans (integral_mono hi hN hPoint)

private theorem normSq_moment_le_transition {d : ℕ} (P : Measure (Vector d))
    [IsProbabilityMeasure P] {q : ℝ} (hq : 2 ≤ q) (hM : Integrable (fun x => ‖x‖ ^ q) P) :
    (∫ x, ‖x‖ ^ 2 ∂P) ≤ (∫ x, ‖x‖ ^ q ∂P) ^ (2 / q) := by
  let p := q / 2
  have hp : 1 ≤ p := by unfold p; linarith
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hPoint (x : Vector d) : (‖x‖ ^ 2) ^ p = ‖x‖ ^ q := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp only [p]
    ring
  have hSq := integrable_norm_sq_of_envelope_moment P hq hM
  have hJensen := (convexOn_rpow hp).map_integral_le
    (Real.continuous_rpow_const hp₀).continuousOn isClosed_Ici
    (ae_of_all P fun x => show ‖x‖ ^ 2 ∈ Ici (0 : ℝ) from mem_Ici.mpr (sq_nonneg _)) hSq
    (show Integrable (fun x => (‖x‖ ^ 2) ^ p) P by simpa only [hPoint] using hM)
  simp_rw [hPoint] at hJensen
  rw [show (2 / q : ℝ) = p⁻¹ by unfold p; ring]
  exact (Real.le_rpow_inv_iff_of_pos (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) q) (zero_lt_one.trans_le hp)).mpr hJensen

private theorem transition_clipped_row_bounds {d : ℕ} (P : Measure (Vector d))
    [IsProbabilityMeasure P] {v q : ℝ} (hv : 0 < v) (hq : 2 < q) (hq₃ : q ≤ 3)
    (hM : Integrable (fun x => ‖x‖ ^ q) P)
    (hC : ∀ j : Fin d, (∫ x, x j ∂P) = 0)
    (hGood : (1 / 2 : ℝ) ≤ P.real (goodTruncationSet v)) :
    let m := ∫ x, ‖x‖ ^ q ∂P
    ‖conditionalGoodMean P v‖ ≤ 2 * m * v ^ (1 - q) ∧
    (∀ j k : Fin d, |(∫ x, x j * x k ∂goodConditionalLaw P v) -
      (∫ x, x j * x k ∂P)| ≤ 2 * m * v ^ (2 - q)) ∧
    (∫ x, ‖x‖ ^ 3 ∂goodConditionalLaw P v) ≤ 2 * m * v ^ (3 - q) := by
  let m := ∫ x, ‖x‖ ^ q ∂P
  let S : Set (Vector d) := goodTruncationSet v
  let Q := goodConditionalLaw P v
  let p := P.real S
  let b := P.real Sᶜ
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hGood
  have hb : 0 ≤ b := measureReal_nonneg
  have hm : 0 ≤ m := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) q
  have hp2 : p⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).2 (by linarith only [hGood])
  have hSumP : p + b = 1 := by
    simpa only [measureReal_univ_eq_one] using
      (measureReal_add_measureReal_compl (μ := P) (measurableSet_goodTruncationSet (p := d) v))
  have hTail (r : ℕ) (hr : (r : ℝ) < q) : (∫ x in Sᶜ, ‖x‖ ^ r ∂P) ≤ m * v ^ ((r : ℝ) - q) :=
    integral_bad_norm_pow_le_transition P hv r hr hM
  have hSq := integrable_norm_sq_of_envelope_moment P hq.le hM
  have hNorm : Integrable (fun x : Vector d => ‖x‖) P :=
    ((integrable_const (1 : ℝ)).add hSq).mono' measurable_norm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]
        nlinarith only [sq_nonneg (‖x‖ - 1 / 2)])
  have hGoodMoment (f : Vector d → ℝ) : (∫ x, f x ∂Q) = p⁻¹ * ∫ x in S, f x ∂P :=
    integral_goodConditionalLaw_eq P hp f
  refine ⟨?_, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 2 * m * v ^ (1 - q) by positivity)).mpr
    intro j
    have hCoord := hNorm.mono' (measurable_pi_apply j).aestronglyMeasurable
      (ae_of_all _ fun x => norm_le_pi_norm x j)
    have hRest : (∫ x in S, x j ∂P) = -(∫ x in Sᶜ, x j ∂P) := by
      have h := integral_add_compl (measurableSet_goodTruncationSet v) hCoord
      rw [hC j] at h
      change (∫ x in S, x j ∂P) + (∫ x in Sᶜ, x j ∂P) = 0 at h
      linarith only [h]
    have hAbs : |∫ x in Sᶜ, x j ∂P| ≤ m * v ^ (1 - q) := by
      refine abs_integral_le_integral_abs.trans ((integral_mono hCoord.restrict.norm hNorm.restrict
        (fun x => ?_)).trans ?_)
      · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
      · simpa only [pow_one, Nat.cast_one] using hTail 1 (by norm_num; linarith)
    change ‖∫ x, x j ∂Q‖ ≤ _
    rw [Real.norm_eq_abs, hGoodMoment, hRest, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), abs_neg]
    calc
      _ ≤ 2 * (m * v ^ (1 - q)) := mul_le_mul hp2 hAbs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · intro j k
    let f : Vector d → ℝ := fun x => x j * x k
    have hInt : Integrable f P := integrable_coordinate_pair_of_envelope_moment P hq.le hM j k
    have hFull : (∫ x, f x ∂P) = p * (∫ x, f x ∂Q) + (∫ x in Sᶜ, f x ∂P) := by
      rw [hGoodMoment, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
      exact (integral_add_compl (measurableSet_goodTruncationSet v) hInt).symm
    have hErr : (∫ x, f x ∂Q) - (∫ x, f x ∂P) = b * (∫ x, f x ∂Q) - (∫ x in Sᶜ, f x ∂P) := by
      rw [hFull]
      nlinarith only [hSumP, congrArg (fun t : ℝ => t * (∫ x, f x ∂Q)) hSumP]
    have hSqQ : Integrable (fun x : Vector d => ‖x‖ ^ 2) Q := by
      apply (integrable_const (v ^ 2)).mono' (measurable_norm.pow_const 2).aestronglyMeasurable
      filter_upwards [goodConditionalLaw_ae_norm_le P hv.le] with x hx
      rw [Real.norm_eq_abs, abs_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hBoundsGood : |∫ x, f x ∂Q| ≤ v ^ 2 := by
      refine (abs_integral_coordinate_product_le Q hSqQ j k).trans ?_
      have hIntLe := integral_mono_ae hSqQ (integrable_const (v ^ 2)) (by
        filter_upwards [goodConditionalLaw_ae_norm_le P hv.le] with x hx
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hIntLe
    have hBoundsBad : |∫ x in Sᶜ, f x ∂P| ≤ m * v ^ (2 - q) :=
      (abs_integral_coordinate_product_le _ hSq.restrict j k).trans (hTail 2 (by exact_mod_cast hq))
    have hbPow : b * v ^ 2 ≤ m * v ^ (2 - q) := by
      calc
        _ ≤ (m * v ^ (-q)) * v ^ 2 :=
          mul_le_mul_of_nonneg_right (transition_bad_probability_le P hv (by linarith) hM) (sq_nonneg _)
        _ = _ := by rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hv]; congr 2; ring
    change |(∫ x, f x ∂Q) - (∫ x, f x ∂P)| ≤ _
    rw [hErr]
    calc
      _ ≤ b * |∫ x, f x ∂Q| + |∫ x in Sᶜ, f x ∂P| := by
        simpa only [abs_mul, abs_of_nonneg hb] using abs_sub (b * ∫ x, f x ∂Q) (∫ x in Sᶜ, f x ∂P)
      _ ≤ m * v ^ (2 - q) + m * v ^ (2 - q) :=
        add_le_add ((mul_le_mul_of_nonneg_left hBoundsGood hb).trans hbPow) hBoundsBad
      _ = _ := by ring
  · have hPoint {x : Vector d} (hx : x ∈ S) : ‖x‖ ^ 3 ≤ v ^ (3 - q) * ‖x‖ ^ q := by
      rw [← Real.rpow_natCast _ 3, show ((3 : ℕ) : ℝ) = q + (3 - q) by norm_num,
        Real.rpow_add' (norm_nonneg _) (by norm_num : q + (3 - q) ≠ 0), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hq₃))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hM' := (hM.const_mul (v ^ (3 - q))).restrict (s := S)
    have hCube : Integrable (fun x : Vector d => ‖x‖ ^ 3) (P.restrict S) := by
      apply hM'.mono' (measurable_norm.pow_const 3).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := P) (measurableSet_goodTruncationSet v)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hPoint hx
    have hRest : (∫ x in S, ‖x‖ ^ 3 ∂P) ≤ v ^ (3 - q) * m := by
      refine (integral_mono_ae hCube hM' ?_).trans ?_
      · filter_upwards [ae_restrict_mem (μ := P) (measurableSet_goodTruncationSet v)] with x hx
        exact hPoint hx
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hM
          (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg x) q)) (Real.rpow_nonneg hv.le _)
    change (∫ x, ‖x‖ ^ 3 ∂Q) ≤ _
    rw [hGoodMoment]
    calc
      _ ≤ 2 * (v ^ (3 - q) * m) :=
        mul_le_mul hp2 hRest (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3) (by norm_num)
      _ = _ := by ring

/-- The matrix `M_J` of uncentered conditional second moments of the retained
normalized rows. A true mask entry omits that row. -/
def transitionConditionalRawSecondMoment {n d : ℕ} (P : Fin n → Measure (Vector d))
    (v : ℝ) (mask : Fin n → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∑ i, if mask i then 0 else ∫ x, x j * x k ∂goodConditionalLaw (P i) v

/-- The retained conditional raw second moment, aggregate coordinate mean,
and cubic envelope moment at the outer cutoff. The removed entries cost
only their original uncentered second moments. -/
theorem transitionOuterClipping_moment_bounds {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] {v q : ℝ} (hv : 0 < v) (hq : 2 < q) (hq₃ : q ≤ 3)
    (hM : ∀ i, Integrable (fun x => ‖x‖ ^ q) (P i))
    (hCenter : ∀ i (j : Fin d), (∫ x, x j ∂P i) = 0) (mask : Fin n → Bool) :
    let Rq := ∑ i, ∫ x, ‖x‖ ^ q ∂P i
    let R : Matrix (Fin d) (Fin d) ℝ := fun j k => ∑ i, ∫ x, x j * x k ∂P i
    Rq * v ^ (-q) ≤ 1 / 2 →
    matrixMaxEntryNorm (transitionConditionalRawSecondMoment P v mask - R) ≤
      2 * Rq * v ^ (2 - q) + exceptionalCount mask * Rq ^ (2 / q) ∧
    (∑ i, if mask i then 0 else ‖conditionalGoodMean (P i) v‖) ≤ 2 * Rq * v ^ (1 - q) ∧
    (∑ i, if mask i then 0 else ∫ x, ‖x‖ ^ 3 ∂goodConditionalLaw (P i) v) ≤ 2 * Rq * v ^ (3 - q) := by
  intro Rq R hSmall
  let m (i : Fin n) := ∫ x, ‖x‖ ^ q ∂P i
  have hm (i : Fin n) : 0 ≤ m i := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) q
  have hmRq (i : Fin n) : m i ≤ Rq := Finset.single_le_sum (fun i _ => hm i) (Finset.mem_univ i)
  have hRq : 0 ≤ Rq := Finset.sum_nonneg fun i _ => hm i
  have hK : 0 ≤ exceptionalCount mask := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hGood (i : Fin n) : (1 / 2 : ℝ) ≤ (P i).real (goodTruncationSet v) := by
    have hB := (transition_bad_probability_le (P i) hv (by linarith) (hM i)).trans
      ((mul_le_mul_of_nonneg_right (hmRq i) (Real.rpow_nonneg hv.le _)).trans hSmall)
    have hg := measureReal_add_measureReal_compl (μ := P i) (measurableSet_goodTruncationSet v)
    rw [measureReal_univ_eq_one] at hg
    linarith only [hg, hB]
  have hRow (i : Fin n) := transition_clipped_row_bounds (P i) hv hq hq₃ (hM i) (hCenter i) (hGood i)
  have hProd (i : Fin n) (j k : Fin d) : |∫ x, x j * x k ∂P i| ≤ Rq ^ (2 / q) := by
    have hSq := integrable_norm_sq_of_envelope_moment (P i) hq.le (hM i)
    exact (abs_integral_coordinate_product_le (P i) hSq j k).trans
      ((normSq_moment_le_transition (P i) hq.le (hM i)).trans
        (Real.rpow_le_rpow (hm i) (hmRq i) (by positivity)))
  have hEntry (i : Fin n) (j k : Fin d) :
      |(if mask i then 0 else ∫ x, x j * x k ∂goodConditionalLaw (P i) v) - (∫ x, x j * x k ∂P i)| ≤
        2 * m i * v ^ (2 - q) + (if mask i then 1 else 0) * Rq ^ (2 / q) := by
    cases hMask : mask i with
    | false => simpa only [hMask, Bool.false_eq_true, if_false, zero_mul, add_zero] using (hRow i).2.1 j k
    | true =>
      simp only [hMask, if_true, zero_sub, abs_neg, one_mul]
      exact (hProd i j k).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · unfold matrixMaxEntryNorm
    have hNonneg : 0 ≤ 2 * Rq * v ^ (2-q) + exceptionalCount mask * Rq ^ (2/q) := by positivity
    apply (pi_norm_le_iff_of_nonneg hNonneg).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg hNonneg).mpr
    intro k
    rw [Real.norm_eq_abs]
    change |(∑ i, if mask i then 0 else ∫ x, x j * x k ∂goodConditionalLaw (P i) v) -
      (∑ i, ∫ x, x j * x k ∂P i)| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hEntry i j k))).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  · calc
      _ ≤ ∑ i, 2 * m i * v ^ (1 - q) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · positivity
        · exact (hRow i).1
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  · calc
      _ ≤ ∑ i, 2 * m i * v ^ (3 - q) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · positivity
        · exact (hRow i).2.2
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The laws of the actual variance-normalized input rows. -/
def transitionNormalizedRowLaw {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (i : Fin n) : Measure (Vector d) :=
  μ.map (RectangleCLTArxivV1.normalizedObservationArray X i)

/-- The exact outer-clipping moment estimates for the normalized observation
laws of the nearby-threshold theorem. -/
theorem Observations.transitionOuterClipping_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {v q : ℝ}
    (hv : 0 < v) (hq : 2 < q) (hq₃ : q ≤ 3)
    (hM : ∀ i, Integrable (fun x => ‖X i x‖ ^ q) μ) (mask : Fin n → Bool) :
    let P := transitionNormalizedRowLaw μ X
    let Rq := transitionNormalizedMomentSum μ X q
    Rq * v ^ (-q) ≤ 1 / 2 →
    matrixMaxEntryNorm (transitionConditionalRawSecondMoment P v mask - correlation μ X) ≤
      2 * Rq * v ^ (2 - q) + exceptionalCount mask * Rq ^ (2 / q) ∧
    (∑ i, if mask i then 0 else ‖conditionalGoodMean (P i) v‖) ≤ 2 * Rq * v ^ (1 - q) ∧
    (∑ i, if mask i then 0 else ∫ x, ‖x‖ ^ 3 ∂goodConditionalLaw (P i) v) ≤ 2 * Rq * v ^ (3 - q) := by
  intro P Rq hSmall
  let Y := RectangleCLTArxivV1.normalizedObservationArray X
  let a : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hY (i : Fin n) : Measurable (Y i) := measurable_const.smul (h.measurable i)
  letI (i : Fin n) : IsProbabilityMeasure (P i) := isProbabilityMeasure_map (hY i).aemeasurable
  have hMeas : Measurable (fun x : Vector d => ‖x‖ ^ q) :=
    (Real.continuous_rpow_const (by linarith only [hq] : 0 ≤ q)).measurable.comp measurable_norm
  have hMI (i : Fin n) : Integrable (fun x => ‖x‖ ^ q) (P i) := by
    apply (integrable_map_measure hMeas.aestronglyMeasurable (hY i).aemeasurable).mpr
    change Integrable (fun x => ‖a • X i x‖ ^ q) μ
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.mul_rpow ha (norm_nonneg _)] using (hM i).const_mul (a ^ q)
  have hCenter (i : Fin n) (j : Fin d) : (∫ x, x j ∂P i) = 0 := by
    change (∫ x, x j ∂μ.map (Y i)) = 0
    rw [integral_map (hY i).aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    change (∫ x, a * X i x j ∂μ) = 0
    rw [integral_const_mul, h.centered, mul_zero]
  have hRq : (∑ i, ∫ x, ‖x‖ ^ q ∂P i) = Rq := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_map (hY i).aemeasurable hMeas.aestronglyMeasurable
  have hR : (fun j k => ∑ i, ∫ x, x j * x k ∂P i : Matrix (Fin d) (Fin d) ℝ) = correlation μ X := by
    ext j k
    rw [h.correlation_apply]
    have haSq : a ^ 2 = 1 / (n : ℝ) := by
      unfold a
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]
    rw [← haSq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ x, x j * x k ∂μ.map (Y i)) = _
    rw [integral_map (hY i).aemeasurable ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable,
      ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by change (a * X i x j) * (a * X i x k) = _; ring
  have ht := ModerateDeviations.transitionOuterClipping_moment_bounds P hv hq hq₃ hMI hCenter mask
  dsimp only at ht
  rw [hRq, hR] at ht
  exact ht hSmall

/-- Coordinatewise rescaling of the uncentered retained second moment. -/
def transitionStandardizedRawSecondMoment {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun j k => M j k / (Real.sqrt (M j j) * Real.sqrt (M k k))

/-- Entrywise closeness to a unit-diagonal correlation keeps the retained
marginal scales away from zero and changes the error by at most fourfold. -/
theorem transitionStandardizedRawSecondMoment_bounds {d : ℕ} (M R : Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (hR : ∀ j, R j j = 1) (hEntries : ∀ j k, |R j k| ≤ 1)
    (hM : matrixMaxEntryNorm (M - R) ≤ δ) :
    (∀ j, (1 / 2 : ℝ) ≤ Real.sqrt (M j j)) ∧
    (∀ j, transitionStandardizedRawSecondMoment M j j = 1) ∧
    matrixMaxEntryNorm (transitionStandardizedRawSecondMoment M - R) ≤ 4 * δ := by
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hM
  have hEntry (j k : Fin d) : |M j k - R j k| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm ((M - R) j) k).trans (norm_le_pi_norm (M - R) j)).trans hM
  have hDiag (j : Fin d) : 1 - δ ≤ M j j ∧ M j j ≤ 1 + δ := by
    have he := hEntry j j
    rw [hR j] at he
    rcases abs_le.mp he with ⟨hlo, hhi⟩
    constructor <;> linarith only [hlo, hhi]
  have hLower : 0 < 1 - δ := by linarith only [hδ]
  have hUpper : 0 ≤ 1 + δ := by linarith only [hδ₀]
  have hScale (j : Fin d) : (1 / 2 : ℝ) ≤ Real.sqrt (M j j) := by
    have h := Real.sqrt_le_sqrt (show (1 / 4 : ℝ) ≤ M j j by linarith only [(hDiag j).1, hδ])
    simpa only [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] using h
  have hDiagOne (j : Fin d) : transitionStandardizedRawSecondMoment M j j = 1 := by
    have hj : 0 < M j j := hLower.trans_le (hDiag j).1
    unfold transitionStandardizedRawSecondMoment
    rw [Real.mul_self_sqrt hj.le, div_self hj.ne']
  refine ⟨hScale, hDiagOne, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 4 * δ by positivity)).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 4 * δ by positivity)).mpr
  intro k
  rw [Real.norm_eq_abs]
  let w := Real.sqrt (M j j) * Real.sqrt (M k k)
  have hBounds : 1 - δ ≤ w ∧ w ≤ 1 + δ := by
    have hj : 0 ≤ M j j := hLower.le.trans (hDiag j).1
    have hk : 0 ≤ M k k := hLower.le.trans (hDiag k).1
    have hLo : (1 - δ) ^ 2 ≤ M j j * M k k := by
      rw [pow_two]
      exact mul_le_mul (hDiag j).1 (hDiag k).1 hLower.le hj
    have hHi : M j j * M k k ≤ (1 + δ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hDiag j).2 (hDiag k).2 hk hUpper
    rw [show w = Real.sqrt (M j j * M k k) from (Real.sqrt_mul hj _).symm]
    exact ⟨by simpa only [Real.sqrt_sq hLower.le] using Real.sqrt_le_sqrt hLo,
      by simpa only [Real.sqrt_sq hUpper] using Real.sqrt_le_sqrt hHi⟩
  have hw : 0 < w := hLower.trans_le hBounds.1
  have hwAbs : |1 - w| ≤ δ := abs_le.mpr ⟨by linarith only [hBounds.2], by linarith only [hBounds.1]⟩
  change |M j k / w - R j k| ≤ 4 * δ
  rw [show M j k / w - R j k = ((M j k - R j k) + (1 - w) * R j k) / w by
    field_simp [hw.ne']; ring, abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  calc
    _ ≤ |M j k - R j k| + |(1 - w) * R j k| := abs_add_le _ _
    _ ≤ δ + δ := by
      rw [abs_mul]
      exact add_le_add (hEntry j k) ((mul_le_mul hwAbs (hEntries j k) (abs_nonneg _) hδ₀).trans_eq (mul_one _))
    _ ≤ 4 * δ * w := by
      have hHalf : (1 / 2 : ℝ) ≤ w := by linarith only [hBounds.1, hδ]
      nlinarith only [mul_le_mul_of_nonneg_left hHalf hδ₀]

/-- A small retained raw-moment error preserves at least half the original
two-sided correlation gap after marginal normalization. -/
theorem transitionStandardizedRawSecondMoment_twoSidedGap {d : ℕ}
    (M R : Matrix (Fin d) (Fin d) ℝ) {δ c : ℝ} (hc : 0 < c) (hδ : δ ≤ 1 / 2) (hSmall : δ ≤ c / 8)
    (hR : ∀ j, R j j = 1) (hGap : transitionTwoSidedGap R c)
    (hM : matrixMaxEntryNorm (M - R) ≤ δ) :
    transitionTwoSidedGap (transitionStandardizedRawSecondMoment M) (c / 2) := by
  have hEntries (j k : Fin d) : |R j k| ≤ 1 := by
    by_cases h : j = k
    · subst k; rw [hR]; norm_num
    · exact (hGap j k h).trans (by linarith only [hc])
  have h := (transitionStandardizedRawSecondMoment_bounds M R hδ hR hEntries hM).2.2
  intro j k hjk
  have he : |transitionStandardizedRawSecondMoment M j k - R j k| ≤ 4 * δ := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm ((transitionStandardizedRawSecondMoment M - R) j) k).trans
      (norm_le_pi_norm (transitionStandardizedRawSecondMoment M - R) j)).trans h
  have hTriangle : |transitionStandardizedRawSecondMoment M j k| ≤
      |transitionStandardizedRawSecondMoment M j k - R j k| + |R j k| := by
    simpa only [sub_add_cancel] using abs_add_le (transitionStandardizedRawSecondMoment M j k - R j k) (R j k)
  exact (hTriangle.trans (add_le_add he (hGap j k hjk))).trans (by linarith only [hSmall])

/-- On the fixed-mask conditional product, rescale every retained row by
the raw aggregate marginal standard deviations. -/
def transitionStandardizedRetained {n d : ℕ} (P : Fin n → Measure (Vector d)) (v : ℝ)
    (mask : Fin n → Bool) (i : Fin n) (x : Fin n → Vector d) : Vector d :=
  diagonalScale (fun j => (Real.sqrt (transitionConditionalRawSecondMoment P v mask j j))⁻¹)
    (rawRetainedEnvelope mask i x)

private theorem norm_diagonalScale_transition {d : ℕ} (a x : Vector d) (ha : ∀ j, |a j| ≤ 2) :
    ‖diagonalScale a x‖ ≤ 2 * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * ‖x‖)).mpr
  intro j
  rw [diagonalScale, norm_mul, Real.norm_eq_abs (a j)]
  exact mul_le_mul (ha j) (norm_le_pi_norm x j) (norm_nonneg _) (by norm_num)

/-- Actual retained product-law bounds after raw marginal standardization.
Means incur a factor two and cubic moments a factor eight. -/
theorem transitionStandardizedRetained_properties {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] {v : ℝ} (hv : 0 ≤ v) (mask : Fin n → Bool)
    (hStd : ∀ j, (1 / 2 : ℝ) ≤ Real.sqrt (transitionConditionalRawSecondMoment P v mask j j)) :
    let Q := conditionalGoodProductLaw P v
    let Y := transitionStandardizedRetained P v mask
    (∀ i, Measurable (Y i)) ∧ iIndepFun Y Q ∧ (∀ i, ∀ᵐ x ∂Q, ‖Y i x‖ ≤ 2 * v) ∧
    (∀ j k, (∑ i, ∫ x, Y i x j * Y i x k ∂Q) =
      transitionStandardizedRawSecondMoment (transitionConditionalRawSecondMoment P v mask) j k) ∧
    (∑ i, ‖fun j => ∫ x, Y i x j ∂Q‖) ≤ 2 * (∑ i, if mask i then 0 else ‖conditionalGoodMean (P i) v‖) ∧
    (∑ i, ∫ x, ‖Y i x‖ ^ 3 ∂Q) ≤
      8 * (∑ i, if mask i then 0 else ∫ x, ‖x‖ ^ 3 ∂goodConditionalLaw (P i) v) := by
  intro Q Y
  let M := transitionConditionalRawSecondMoment P v mask
  let a (j : Fin d) := (Real.sqrt (M j j))⁻¹
  let f (i : Fin n) (x : Vector d) := if mask i then 0 else diagonalScale a x
  have hf (i : Fin n) : Measurable (f i) := by
    unfold f
    split_ifs
    · exact measurable_const
    · exact measurable_diagonalScale a
  have hY (i : Fin n) : Y i = fun x => f i (x i) := by
    funext x
    unfold Y transitionStandardizedRetained rawRetainedEnvelope f
    split_ifs
    · ext j; simp [diagonalScale]
    · rfl
  have hYmeas (i : Fin n) : Measurable (Y i) := hY i ▸ (hf i).comp (measurable_pi_apply i)
  have hYind : iIndepFun Y Q := by
    rw [show Y = (fun i x => f i (x i)) from funext hY]
    exact (conditionalGoodProductLaw_independent P v).comp f hf
  have ha (j : Fin d) : |a j| ≤ 2 := by
    have hpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hStd j)
    change |(Real.sqrt (M j j))⁻¹| ≤ 2
    rw [abs_of_pos (inv_pos.mpr hpos), inv_le_iff_one_le_mul₀ hpos]
    linarith only [hStd j]
  have hEval (i : Fin n) : MeasurePreserving (fun x : Fin n → Vector d => x i) Q
      (goodConditionalLaw (P i) v) := ⟨measurable_pi_apply i, conditionalGoodProductLaw_map_eval P v i⟩
  have hAE (i : Fin n) : ∀ᵐ x ∂Q, ‖x i‖ ≤ v :=
    (hEval i).quasiMeasurePreserving.tendsto_ae.eventually (goodConditionalLaw_ae_norm_le (P i) hv)
  have hBound (i : Fin n) : ∀ᵐ x ∂Q, ‖Y i x‖ ≤ 2 * v := by
    filter_upwards [hAE i] with x hx
    rw [hY]
    unfold f
    split_ifs
    · simp [hv]
    · exact (norm_diagonalScale_transition a (x i) ha).trans (by linarith only [hx])
  refine ⟨hYmeas, hYind, hBound, ?_, ?_, ?_⟩
  · intro j k
    have hEntry (i : Fin n) : (∫ x, Y i x j * Y i x k ∂Q) =
        (a j * a k) * (if mask i then 0 else ∫ x, x j * x k ∂goodConditionalLaw (P i) v) := by
      simp only [hY, f]
      split_ifs with hi
      · simp
      · rw [← integral_const_mul]
        have hm : Measurable (fun x : Vector d => (a j * a k) * (x j * x k)) :=
          ((measurable_pi_apply j).mul (measurable_pi_apply k)).const_mul _
        rw [← (hEval i).map_eq, integral_map (hEval i).measurable.aemeasurable hm.aestronglyMeasurable]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by simp only [diagonalScale]; ring
    simp_rw [hEntry]
    rw [← Finset.mul_sum]
    change (a j * a k) * M j k = M j k / (Real.sqrt (M j j) * Real.sqrt (M k k))
    simp only [a, div_eq_mul_inv, mul_inv]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : mask i = true
    · simp [hY, f, hi, Pi.zero_def]
    · have hMean : (fun j => ∫ x, Y i x j ∂Q) = diagonalScale a (conditionalGoodMean (P i) v) := by
        funext j
        simp only [hY, f, if_neg hi, diagonalScale, integral_const_mul, conditionalGoodMean]
        rw [← (hEval i).map_eq, integral_map (hEval i).measurable.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
      rw [if_neg hi, hMean]
      exact norm_diagonalScale_transition a _ ha
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : mask i = true
    · simp [hY, f, hi]
    · rw [if_neg hi, ← (hEval i).map_eq,
        integral_map (hEval i).measurable.aemeasurable (measurable_norm.pow_const 3).aestronglyMeasurable,
        ← integral_const_mul]
      have hCubeInt (Z : (Fin n → Vector d) → Vector d) {C : ℝ} (hZ : Measurable Z)
          (hCZ : ∀ᵐ x ∂Q, ‖Z x‖ ≤ C) : Integrable (fun x => ‖Z x‖ ^ 3) Q := by
        apply (integrable_const (C ^ 3)).mono' (hZ.norm.pow_const 3).aestronglyMeasurable
        filter_upwards [hCZ] with x hx
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 3
      apply integral_mono (hCubeInt (Y i) (hYmeas i) (hBound i))
        ((hCubeInt (fun x => x i) (measurable_pi_apply i) (hAE i)).const_mul (8 : ℝ))
      intro x
      have hPow := pow_le_pow_left₀ (norm_nonneg (diagonalScale a (x i)))
        (norm_diagonalScale_transition a (x i) ha) 3
      simpa only [hY, f, hi, if_false, mul_pow, show (2 : ℝ)^3 = 8 by norm_num] using hPow

/-- The columnwise positive rescaling leaves the self-normalized vector
unchanged, including a sample column with zero sum of squares. -/
theorem selfNormalizedSum_transitionStandardizedRetained {n d : ℕ} (P : Fin n → Measure (Vector d))
    (v : ℝ) (mask : Fin n → Bool)
    (hStd : ∀ j, 0 < transitionConditionalRawSecondMoment P v mask j j)
    (x : Fin n → Vector d) :
    selfNormalizedSum (transitionStandardizedRetained P v mask) x =
      selfNormalizedSum (rawRetainedEnvelope mask) x := by
  ext j
  let a := (Real.sqrt (transitionConditionalRawSecondMoment P v mask j j))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (hStd j))
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment, transitionStandardizedRetained, diagonalScale]
  change ((Real.sqrt (n : ℝ))⁻¹ * ∑ i, a * rawRetainedEnvelope mask i x j) /
    Real.sqrt ((1 / (n : ℝ)) * ∑ i, (a * rawRetainedEnvelope mask i x j)^2) = _
  simp only [← Finset.mul_sum, mul_pow]
  rw [mul_left_comm (1 / (n : ℝ)), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    mul_left_comm (Real.sqrt (n : ℝ))⁻¹, mul_div_mul_left _ _ ha.ne']

end

end ModerateDeviations
