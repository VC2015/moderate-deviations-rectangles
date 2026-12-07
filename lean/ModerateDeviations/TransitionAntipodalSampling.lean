import ModerateDeviations.TransitionAntipodalScale

/-! The sample denominators and absolute-maximum threshold sandwich for the
nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators ENNReal

noncomputable section

def antipodalRawSampleRows {n m : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n)
    (s : Fin n → ActivationRowState m) : Vector (m + m) :=
  antipodalRawRow p a (s i)

def antipodalSignSum {n m : ℕ} (s : Fin n → ActivationRowState m) : Vector m :=
  fun j => (∑ i, activationSign ((s i).2 j.succ)) / Real.sqrt (n : ℝ)

/-- Adding a common displacement to pairs with opposite signs. -/
def antipodalPairVector {m : ℕ} (y : Vector m) (t : ℝ) : Vector (m + m) :=
  fun j => antipodalPairSign j * y (antipodalPairIndex j) + t

private theorem antipodal_pair_abs_max (y t : ℝ) : max |y + t| |-y + t| = |y| + |t| := by
  apply le_antisymm
  · exact max_le (abs_add_le _ _) ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
  · rcases le_total 0 y with hy | hy <;> rcases le_total 0 t with ht | ht
    · have h : |y| + |t| = |y + t| := by
        rw [abs_of_nonneg hy, abs_of_nonneg ht, abs_of_nonneg (add_nonneg hy ht)]
      exact h.le.trans (le_max_left _ _)
    · have h : |y| + |t| = |-y + t| := by
        rw [abs_of_nonneg hy, abs_of_nonpos ht, abs_of_nonpos (add_nonpos (neg_nonpos.mpr hy) ht)]
        ring
      exact h.le.trans (le_max_right _ _)
    · have h : |y| + |t| = |-y + t| := by
        rw [abs_of_nonpos hy, abs_of_nonneg ht, abs_of_nonneg (add_nonneg (neg_nonneg.mpr hy) ht)]
      exact h.le.trans (le_max_right _ _)
    · have h : |y| + |t| = |y + t| := by
        rw [abs_of_nonpos hy, abs_of_nonpos ht, abs_of_nonpos (add_nonpos hy ht)]
        ring
      exact h.le.trans (le_max_left _ _)

/-- The paired maximum chooses the outward sign of the common shift. -/
theorem antipodalPairVector_norm {m : ℕ} (hm : 0 < m) (y : Vector m) (t : ℝ) :
    ‖antipodalPairVector y t‖ = ‖y‖ + |t| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    rw [Real.norm_eq_abs, antipodalPairVector]
    calc
      _ ≤ |antipodalPairSign j * y (antipodalPairIndex j)| + |t| := abs_add_le _ _
      _ = |y (antipodalPairIndex j)| + |t| := by rw [abs_mul, antipodalPairSign_abs, one_mul]
      _ ≤ _ := add_le_add_right (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _) _
  · have hPoint (j : Fin m) : |y j| + |t| ≤ ‖antipodalPairVector y t‖ := by
      have hL := norm_le_pi_norm (antipodalPairVector y t) (Fin.castAdd m j)
      have hR := norm_le_pi_norm (antipodalPairVector y t) (Fin.natAdd m j)
      rw [Real.norm_eq_abs, antipodalPairVector, antipodalPairSign_left, antipodalPairIndex_left, one_mul] at hL
      rw [Real.norm_eq_abs, antipodalPairVector, antipodalPairSign_right, antipodalPairIndex_right, neg_one_mul] at hR
      rw [← antipodal_pair_abs_max]
      exact max_le hL hR
    have ht : |t| ≤ ‖antipodalPairVector y t‖ :=
      (le_add_of_nonneg_left (abs_nonneg (y ⟨0, hm⟩))).trans (hPoint ⟨0, hm⟩)
    have hY : ‖y‖ ≤ ‖antipodalPairVector y t‖ - |t| := by
      apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr ht)).2
      intro j
      rw [Real.norm_eq_abs]
      exact le_sub_iff_add_le.mpr (hPoint j)
    linarith only [hY]

theorem antipodalIndicator_sum {n m : ℕ} (s : Fin n → ActivationRowState m) :
    (∑ i, antipodalIndicator (s i).1) = (activationSampleCount s : ℝ) := by
  simp only [activationSampleCount, Finset.natCast_card_filter, antipodalIndicator]

/-- The raw numerator has the exact deterministic paired-shift form. -/
theorem antipodalOrdinarySum_raw_eq {n m : ℕ} (p : ℝ≥0∞) (a : ℝ)
    (s : Fin n → ActivationRowState m) :
    ordinarySum (antipodalRawSampleRows p a) s =
      antipodalPairVector (antipodalSignSum s)
        ((a / Real.sqrt (n : ℝ)) * ((activationSampleCount s : ℝ) - (n : ℝ) * p.toReal)) := by
  funext j
  simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, antipodalRawSampleRows, antipodalRawRow, antipodalPairVector,
    antipodalSignSum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    antipodalIndicator_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem antipodalSelfNormalizedSum_raw_eq {n m : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (s : Fin n → ActivationRowState m) :
    selfNormalizedSum (antipodalSampleRows p a) s = selfNormalizedSum (antipodalRawSampleRows p a) s := by
  let c := (antipodalRowSigma p a)⁻¹
  have hc : 0 < c := inv_pos.mpr (antipodalRowSigma_pos hp a)
  funext j
  have hW : ordinarySum (antipodalSampleRows p a) s j =
      c * ordinarySum (antipodalRawSampleRows p a) s j := by
    simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, antipodalSampleRows, antipodalNormalizedRow, antipodalRawSampleRows,
      ← Finset.mul_sum, c]
    ring
  have hQ : empiricalSecondMoment (antipodalSampleRows p a) s j =
      c ^ 2 * empiricalSecondMoment (antipodalRawSampleRows p a) s j := by
    simp only [empiricalSecondMoment, antipodalSampleRows, antipodalNormalizedRow, antipodalRawSampleRows,
      Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, c]
    ring
  rw [selfNormalizedSum, selfNormalizedSum, hW, hQ, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  exact mul_div_mul_left _ _ hc.ne'

/-- Every raw squared column stays near one with a deterministic bound in
the realized activation count. -/
theorem antipodalEmpiricalRawSecondMoment_abs_le {n m : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (hp : p ≤ 1) {a : ℝ} (ha : 1 ≤ a) (s : Fin n → ActivationRowState m)
    (j : Fin (m + m)) :
    |empiricalSecondMoment (antipodalRawSampleRows p a) s j - 1| ≤
      (3 * (a ^ 2 / (n : ℝ))) * ((activationSampleCount s : ℝ) + (n : ℝ) * p.toReal) := by
  let B (i : Fin n) := antipodalIndicator (s i).1 - p.toReal
  let e (i : Fin n) := antipodalPairSign j * activationSign ((s i).2 (antipodalPairIndex j).succ)
  let N := (n : ℝ)
  let C := (activationSampleCount s : ℝ) + N * p.toReal
  let A := a ^ 2 / N
  let D := 2 * a / N
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hP : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hP₁ : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ C := by unfold C N; positivity
  have hE (i : Fin n) : e i ^ 2 = 1 := by
    unfold e
    rw [mul_pow, antipodalPairSign_sq, activationSign_sq, one_mul]
  have hEabs (i : Fin n) : |e i| = 1 := by
    have h := Real.sqrt_sq_eq_abs (e i)
    rw [hE i, Real.sqrt_one] at h
    exact h.symm
  have hB (i : Fin n) : |B i| ≤ 1 := by
    have hI : 0 ≤ antipodalIndicator (s i).1 ∧ antipodalIndicator (s i).1 ≤ 1 := by
      cases hs : (s i).1 <;> norm_num [antipodalIndicator, hs]
    unfold B
    exact abs_le.mpr ⟨by linarith only [hI.1, hP₁], by linarith only [hI.2, hP]⟩
  have hBsum : (∑ i, |B i|) ≤ C := by
    calc
      _ ≤ ∑ i, (antipodalIndicator (s i).1 + p.toReal) := Finset.sum_le_sum fun i _ => by
        have hI : 0 ≤ antipodalIndicator (s i).1 := by cases hs : (s i).1 <;> norm_num [antipodalIndicator, hs]
        simpa only [B, sub_eq_add_neg, abs_neg, abs_of_nonneg hI, abs_of_nonneg hP] using
          abs_add_le (antipodalIndicator (s i).1) (-p.toReal)
      _ = _ := by
        simp only [C, N, Finset.sum_add_distrib, antipodalIndicator_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBSq : (∑ i, B i ^ 2) ≤ C := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans hBsum
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB i)
  have hCross : |∑ i, e i * B i| ≤ C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [abs_mul, hEabs, one_mul] using hBsum
  have hSquare (i : Fin n) :
      antipodalRawSampleRows p a i s j ^ 2 = 1 + a ^ 2 * B i ^ 2 + 2 * a * (e i * B i) := by
    change (e i + a * B i) ^ 2 = _
    nlinarith only [hE i]
  have hId : empiricalSecondMoment (antipodalRawSampleRows p a) s j - 1 =
      A * (∑ i, B i ^ 2) + D * (∑ i, e i * B i) := by
    unfold empiricalSecondMoment
    simp only [hSquare, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change 1 / N * (N + a ^ 2 * (∑ i, B i ^ 2) + 2 * a * (∑ i, e i * B i)) - 1 = _
    unfold A D
    field_simp [hN.ne']
    ring
  have hAD : D ≤ 2 * A := by
    unfold D A
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (zero_le_one.trans ha)]) hN.le
  rw [hId]
  calc
    _ ≤ |A * (∑ i, B i ^ 2)| + |D * (∑ i, e i * B i)| := abs_add_le _ _
    _ ≤ A * C + D * C := by
      rw [abs_mul, abs_of_nonneg hA, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        abs_mul, abs_of_nonneg hD]
      exact add_le_add (mul_le_mul_of_nonneg_left hBSq hA) (mul_le_mul_of_nonneg_left hCross hD)
    _ ≤ _ := by
      change A * C + D * C ≤ (3 * A) * C
      nlinarith only [mul_le_mul_of_nonneg_right hAD hC]

private theorem antipodal_sqrt_close_one {Q δ : ℝ} (hQ : 0 ≤ Q) (_hδ : 0 ≤ δ)
    (h : |Q - 1| ≤ δ) : 1 - δ ≤ Real.sqrt Q ∧ Real.sqrt Q ≤ 1 + δ := by
  have hS := Real.sqrt_nonneg Q
  have hId : |Real.sqrt Q - 1| * (Real.sqrt Q + 1) = |Q - 1| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt Q + 1), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt hQ]
  have hAbs : |Real.sqrt Q - 1| ≤ δ :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans (hId.trans_le h)
  exact ⟨by linarith only [(abs_le.mp hAbs).1], by linarith only [(abs_le.mp hAbs).2]⟩

/-- The actual self-normalized maximum is bracketed by the base fair-sign
maximum at the two thresholds given by the common displacement and
the realized squared-column error. -/
theorem antipodalSample_absoluteMaximum_sandwich {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x)
    (s : Fin n → ActivationRowState m) :
    let δ := (3 * (a ^ 2 / (n : ℝ))) * ((activationSampleCount s : ℝ) + (n : ℝ) * p.toReal)
    let t := (a / Real.sqrt (n : ℝ)) * |(activationSampleCount s : ℝ) - (n : ℝ) * p.toReal|
    δ < 1 →
      ((x - t + x * δ < ‖antipodalSignSum s‖ → x < ‖selfNormalizedSum (antipodalSampleRows p a) s‖) ∧
      (x < ‖selfNormalizedSum (antipodalSampleRows p a) s‖ → x - t - x * δ < ‖antipodalSignSum s‖)) := by
  intro δ t hδ₁
  let Y := antipodalRawSampleRows (m := m) (n := n) p a
  let W := ordinarySum Y s
  let U := selfNormalizedSum Y s
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  have hW : ‖W‖ = ‖antipodalSignSum s‖ + t := by
    unfold W Y
    rw [antipodalOrdinarySum_raw_eq, antipodalPairVector_norm hm, abs_mul,
      abs_of_nonneg (div_nonneg ha₀ (Real.sqrt_nonneg _))]
  have hQ (j : Fin (m + m)) : 1 - δ ≤ Real.sqrt (empiricalSecondMoment Y s j) ∧
      Real.sqrt (empiricalSecondMoment Y s j) ≤ 1 + δ := by
    have hQ₀ : 0 ≤ empiricalSecondMoment Y s j := by unfold empiricalSecondMoment; positivity
    exact antipodal_sqrt_close_one hQ₀ hδ₀ (antipodalEmpiricalRawSecondMoment_abs_le hn p hp ha s j)
  have hQPos (j : Fin (m + m)) : 0 < Real.sqrt (empiricalSecondMoment Y s j) :=
    (sub_pos.mpr hδ₁).trans_le (hQ j).1
  rw [antipodalSelfNormalizedSum_raw_eq p hp a s]
  change (_ → x < ‖U‖) ∧ (x < ‖U‖ → _)
  constructor
  · intro hBase
    apply lt_of_not_ge
    intro hU
    have hBound : ‖W‖ ≤ x * (1 + δ) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      have hCol := (norm_le_pi_norm U j).trans hU
      change ‖W j / Real.sqrt (empiricalSecondMoment Y s j)‖ ≤ x at hCol
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hQPos j)] at hCol
      rw [Real.norm_eq_abs]
      exact ((div_le_iff₀ (hQPos j)).1 hCol).trans
        (mul_le_mul_of_nonneg_left (hQ j).2 hx)
    nlinarith only [hW, hBase, hBound]
  · intro hU
    apply lt_of_not_ge
    intro hBase
    have hBound : ‖W‖ ≤ x * (1 - δ) := by nlinarith only [hW, hBase]
    have hUnorm : ‖U‖ ≤ x := by
      apply (pi_norm_le_iff_of_nonneg hx).2
      intro j
      change ‖W j / Real.sqrt (empiricalSecondMoment Y s j)‖ ≤ x
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hQPos j)]
      apply (div_le_iff₀ (hQPos j)).2
      have hCol := (norm_le_pi_norm W j).trans hBound
      rw [Real.norm_eq_abs] at hCol
      exact hCol.trans (mul_le_mul_of_nonneg_left (hQ j).1 hx)
    exact hU.not_le hUnorm

end

end ModerateDeviations
