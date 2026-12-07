import ModerateDeviations.Student

/-! The Student transformation, including samples with zero empirical variance. -/

open scoped BigOperators

noncomputable section

namespace ModerateDeviations

/-- The finite Student transform, extended at the endpoints of the
self-normalized range. -/
def studentTransform (n : ℕ) (z : ℝ) : EReal :=
  if z ^ 2 < (n : ℝ) then
    ((Real.sqrt ((n : ℝ) - 1) * z / Real.sqrt ((n : ℝ) - z ^ 2) : ℝ) : EReal)
  else if z < 0 then ⊥ else ⊤

/-- The Student transform has the same odd symmetry at finite thresholds
and at its two infinite values. -/
theorem studentTransform_neg {n : ℕ} (hn : 0 < n) (z : ℝ) :
    studentTransform n (-z) = -studentTransform n z := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hz : z ^ 2 < (n : ℝ)
  · simp only [studentTransform, neg_sq, if_pos hz, mul_neg, neg_div, EReal.coe_neg]
  · have hNe : z ≠ 0 := fun h => hz (by simpa only [h, zero_pow (by decide : 2 ≠ 0)] using hnR)
    rcases lt_or_gt_of_ne hNe with hNeg | hPos
    · have hNot : ¬ -z < 0 := not_lt_of_ge (neg_nonneg.mpr hNeg.le)
      simp [studentTransform, hz, hNeg, hNot]
    · have hNeg : -z < 0 := neg_neg_of_pos hPos
      simp [studentTransform, hz, hNeg, not_lt_of_ge hPos.le]

theorem studentTransform_sqrt {n : ℕ} (hn : 0 < n) :
    studentTransform n (Real.sqrt (n : ℝ)) = ⊤ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp [studentTransform, Real.sq_sqrt hnR.le, Real.sqrt_nonneg]

/-- Student's statistic with the signed infinite value for a nonzero
numerator at zero empirical variance. -/
def studentStatistic (v w : ℝ) : EReal :=
  if 0 < v then ((w / Real.sqrt v : ℝ) : EReal)
  else if w = 0 then 0 else if w < 0 then ⊥ else ⊤

def columnStudent {n : ℕ} (x : Fin n → ℝ) (m : ℝ) : EReal :=
  studentStatistic (columnSampleVariance x) (Real.sqrt (n : ℝ) * (columnMean x - m))

private theorem studentStatistic_eq_transform_of_squares {n : ℕ} (hn : 1 < n)
    {v Δ Q : ℝ} (hv : 0 ≤ v) (hQ : 0 ≤ Q)
    (hVariance : ((n : ℝ) - 1) * v = Q - (n : ℝ) * Δ ^ 2) :
    studentStatistic v (Real.sqrt (n : ℝ) * Δ) =
      studentTransform n ((n : ℝ) * Δ / Real.sqrt Q) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hnsub : 0 < (n : ℝ) - 1 := sub_pos.mpr hn₁
  have hSqrtN := Real.sqrt_pos.mpr hn₀
  by_cases hQ₀ : Q = 0
  · have hA : 0 ≤ ((n : ℝ) - 1) * v := mul_nonneg hnsub.le hv
    have hB : 0 ≤ (n : ℝ) * Δ ^ 2 := mul_nonneg hn₀.le (sq_nonneg Δ)
    have hA₀ : ((n : ℝ) - 1) * v = 0 := by linarith only [hVariance, hQ₀, hA, hB]
    have hB₀ : (n : ℝ) * Δ ^ 2 = 0 := by linarith only [hVariance, hQ₀, hA, hB]
    have hv₀ : v = 0 := (mul_eq_zero.mp hA₀).resolve_left hnsub.ne'
    have hΔ₀ : Δ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hB₀).resolve_left hn₀.ne')
    simp [studentStatistic, studentTransform, hv₀, hΔ₀, hQ₀, hn₀]
  · have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQ₀)
    have hSqrtQ := Real.sqrt_pos.mpr hQpos
    let z := (n : ℝ) * Δ / Real.sqrt Q
    change studentStatistic v (Real.sqrt (n : ℝ) * Δ) = studentTransform n z
    have hz : z ^ 2 * Q = ((n : ℝ) * Δ) ^ 2 := by
      dsimp only [z]
      rw [div_pow, Real.sq_sqrt hQ, div_mul_cancel₀ _ hQ₀]
    have hId : ((n : ℝ) - z ^ 2) * Q = (n : ℝ) * ((n : ℝ) - 1) * v := by
      rw [sub_mul, hz, mul_assoc, hVariance]
      ring
    by_cases hVpos : 0 < v
    · have hDiff : 0 < (n : ℝ) - z ^ 2 := by
        have hPos : 0 < ((n : ℝ) - z ^ 2) * Q := by rw [hId]; positivity
        exact pos_of_mul_pos_left hPos hQpos.le
      have hRoot : Real.sqrt ((n : ℝ) - z ^ 2) * Real.sqrt Q =
          Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 1) * Real.sqrt v := by
        rw [← Real.sqrt_mul hDiff.le, hId, Real.sqrt_mul (mul_nonneg hn₀.le hnsub.le),
          Real.sqrt_mul hn₀.le]
      simp only [studentStatistic, studentTransform, if_pos hVpos, if_pos (sub_pos.mp hDiff),
        EReal.coe_eq_coe_iff]
      symm
      calc
        _ = Real.sqrt ((n : ℝ) - 1) * ((n : ℝ) * Δ) /
            (Real.sqrt ((n : ℝ) - z ^ 2) * Real.sqrt Q) := by
          change Real.sqrt ((n : ℝ) - 1) * ((n : ℝ) * Δ / Real.sqrt Q) /
            Real.sqrt ((n : ℝ) - z ^ 2) = _
          rw [← mul_div_assoc, div_div, mul_comm (Real.sqrt Q)]
        _ = _ := by
          rw [hRoot]
          apply (div_eq_div_iff (by positivity) (by positivity)).mpr
          have hN : Real.sqrt ((n : ℝ) - 1) * ((n : ℝ) * Δ) =
              Real.sqrt ((n : ℝ) - 1) * ((Real.sqrt (n : ℝ)) ^ 2 * Δ) := by
            rw [Real.sq_sqrt hn₀.le]
          rw [hN]
          ring
    · have hv₀ : v = 0 := le_antisymm (le_of_not_gt hVpos) hv
      have hBound : z ^ 2 = (n : ℝ) := by
        have hh : ((n : ℝ) - z ^ 2) * Q = 0 := by simpa only [hv₀, mul_zero] using hId
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hQ₀)).symm
      have hΔ : Δ ≠ 0 := by
        intro hh
        have hZero : (0 : ℝ) = Q := by simpa [hh, hv₀] using hVariance
        exact hQ₀ hZero.symm
      have hSign {a : ℝ} (ha : 0 < a) : a * Δ < 0 ↔ Δ < 0 :=
        ⟨fun h => neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩
      have hNeg : z < 0 ↔ Real.sqrt (n : ℝ) * Δ < 0 := by
        dsimp only [z]
        rw [div_lt_iff₀ hSqrtQ, zero_mul, hSign hn₀, hSign hSqrtN]
      simp only [studentStatistic, studentTransform, if_neg hVpos,
        if_neg (mul_ne_zero hSqrtN.ne' hΔ), hBound, lt_irrefl, if_false, hNeg]

/-- The exact Student identity for every sample and candidate mean. -/
theorem columnStudent_eq_transform {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (m : ℝ) :
    columnStudent x m = studentTransform n (columnRatioAbout x m) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hNonneg : 0 ≤ columnSampleVariance x := by
    unfold columnSampleVariance
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sub_nonneg.mpr hn₁.le)
  have hQ : 0 ≤ ∑ i, (x i - m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn₀ : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hSum : (∑ i, (x i - m)) = (n : ℝ) * (columnMean x - m) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, columnMean]
    field_simp [hnR]
  unfold columnStudent columnRatioAbout
  rw [hSum]
  exact studentStatistic_eq_transform_of_squares hn hNonneg hQ
    (column_sample_variance_identity hn x m)

/-- The inverse transformation on finite Student thresholds. -/
def studentInverse (n : ℕ) (x : ℝ) : ℝ :=
  x * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1 + x ^ 2))

theorem studentTransform_inverse {n : ℕ} (hn : 1 < n) (x : ℝ) :
    studentTransform n (studentInverse n x) = (x : EReal) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  let D := (n : ℝ) - 1 + x ^ 2
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sub_pos.mpr hn₁) (sq_nonneg x)
  have hRatio := div_pos hn₀ hD
  have ha := Real.sqrt_pos.mpr hRatio
  have hb := Real.sqrt_pos.mpr (sub_pos.mpr hn₁)
  have hSquared : (n : ℝ) - studentInverse n x ^ 2 =
      (Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) / D)) ^ 2 := by
    change (n : ℝ) - (x * Real.sqrt ((n : ℝ) / D)) ^ 2 = _
    simp only [mul_pow, Real.sq_sqrt hRatio.le, Real.sq_sqrt (sub_nonneg.mpr hn₁.le)]
    field_simp [hD.ne']
    dsimp [D]
    ring
  have hz : studentInverse n x ^ 2 < (n : ℝ) := by
    apply sub_pos.mp
    rw [hSquared]
    positivity
  have hRoot : Real.sqrt ((n : ℝ) - studentInverse n x ^ 2) =
      Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) / D) := by
    rw [hSquared, Real.sqrt_sq (mul_nonneg hb.le ha.le)]
  simp only [studentTransform, if_pos hz, EReal.coe_eq_coe_iff, hRoot]
  change Real.sqrt ((n : ℝ) - 1) * (x * Real.sqrt ((n : ℝ) / D)) /
    (Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) / D)) = x
  field_simp [ha.ne', hb.ne'] <;> ring

private theorem studentTransform_finite_lt {n : ℕ} (hn : 1 < n) {x y : ℝ}
    (hx : x ^ 2 < (n : ℝ)) (hy : y ^ 2 < (n : ℝ)) (hxy : x < y) :
    studentTransform n x < studentTransform n y := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  let a := Real.sqrt ((n : ℝ) - 1)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hn₁)
  have hPositive {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hsn : s ^ 2 < (n : ℝ))
      (htn : t ^ 2 < (n : ℝ)) :
      a * s / Real.sqrt ((n : ℝ) - s ^ 2) < a * t / Real.sqrt ((n : ℝ) - t ^ 2) := by
    have hDom : Real.sqrt ((n : ℝ) - t ^ 2) ≤ Real.sqrt ((n : ℝ) - s ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hProd := mul_nonneg (add_nonneg (hs.trans hst.le) hs) (sub_nonneg.mpr hst.le)
      nlinarith only [hProd]
    calc
      _ < a * t / Real.sqrt ((n : ℝ) - s ^ 2) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst ha) (Real.sqrt_pos.mpr (sub_pos.mpr hsn))
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg ha.le (hs.trans hst.le))
        (Real.sqrt_pos.mpr (sub_pos.mpr htn)) hDom
  simp only [studentTransform, if_pos hx, if_pos hy, EReal.coe_lt_coe_iff]
  change a * x / _ < a * y / _
  by_cases hX : 0 ≤ x
  · exact hPositive hX hxy hx hy
  · by_cases hY : y ≤ 0
    · have h := hPositive (neg_nonneg.mpr hY) (neg_lt_neg hxy)
        (by simpa only [neg_sq] using hy) (by simpa only [neg_sq] using hx)
      simpa only [neg_sq, mul_neg, neg_div, neg_lt_neg_iff] using h
    · exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (lt_of_not_ge hX))
        (Real.sqrt_pos.mpr (sub_pos.mpr hx))).trans
        (div_pos (mul_pos ha (lt_of_not_ge hY)) (Real.sqrt_pos.mpr (sub_pos.mpr hy)))

/-- Strict monotonicity holds on the entire self-normalized range, with the
two endpoints mapping to the corresponding signed infinities. -/
theorem studentTransform_strictMonoOn {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (studentTransform n) {z : ℝ | z ^ 2 ≤ (n : ℝ)} := by
  intro x hx y hy hxy
  change x ^ 2 ≤ (n : ℝ) at hx
  change y ^ 2 ≤ (n : ℝ) at hy
  have hxBoundary (h : ¬ x ^ 2 < (n : ℝ)) : x < 0 := by
    by_contra! hX
    nlinarith only [hy, le_of_not_gt h, mul_pos (sub_pos.mpr hxy)
      (add_pos_of_pos_of_nonneg (hX.trans_lt hxy) hX)]
  have hyBoundary (h : ¬ y ^ 2 < (n : ℝ)) : ¬ y < 0 := by
    intro hY
    have hNeg : 0 < -(x + y) := by linarith only [hY, hxy]
    nlinarith only [hx, le_of_not_gt h, mul_pos (sub_pos.mpr hxy) hNeg]
  by_cases hxI : x ^ 2 < (n : ℝ)
  · by_cases hyI : y ^ 2 < (n : ℝ)
    · exact studentTransform_finite_lt hn hxI hyI hxy
    · simp only [studentTransform, if_pos hxI, if_neg hyI, if_neg (hyBoundary hyI)]
      exact EReal.coe_lt_top _
  · by_cases hyI : y ^ 2 < (n : ℝ)
    · simp only [studentTransform, if_neg hxI, if_pos (hxBoundary hxI), if_pos hyI]
      exact EReal.bot_lt_coe _
    · simp only [studentTransform, if_neg hxI, if_pos (hxBoundary hxI), if_neg hyI,
        if_neg (hyBoundary hyI)]
      exact bot_lt_top

/-- Every self-normalized column, including a zero column, lies in the
domain of the extended Student transformation. -/
theorem columnRatioAbout_sq_le {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (m : ℝ) :
    (columnRatioAbout x m) ^ 2 ≤ (n : ℝ) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  let Q := ∑ i, (x i - m) ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hQ₀ : Q = 0
  · change ((∑ i, (x i - m)) / Real.sqrt Q) ^ 2 ≤ (n : ℝ)
    simp [hQ₀, hn₀.le]
  · have hV : 0 ≤ columnSampleVariance x := by
      unfold columnSampleVariance
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sub_nonneg.mpr hn₁.le)
    have h := column_sample_variance_ratio_identity hn x m
    change ((n : ℝ) - 1) * columnSampleVariance x =
      (1 - (columnRatioAbout x m) ^ 2 / (n : ℝ)) * Q at h
    have hProd : 0 ≤ (1 - (columnRatioAbout x m) ^ 2 / (n : ℝ)) * Q := by
      rw [← h]
      exact mul_nonneg (sub_nonneg.mpr hn₁.le) hV
    apply (div_le_one₀ hn₀).mp
    by_contra hNot
    have hLt : 1 < (columnRatioAbout x m) ^ 2 / (n : ℝ) := lt_of_not_ge hNot
    exact (not_le_of_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hLt)
      (lt_of_le_of_ne hQ (Ne.symm hQ₀)))) hProd

/-- The rejection events agree pointwise, so the cutoff may depend on the
same observations. -/
theorem columnStudent_cutoff_lt_iff {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (m c : ℝ)
    (hc : c ^ 2 ≤ (n : ℝ)) :
    studentTransform n c < columnStudent x m ↔ c < columnRatioAbout x m := by
  rw [columnStudent_eq_transform hn]
  have hRatio := columnRatioAbout_sq_le hn x m
  constructor
  · intro h
    by_contra! hle
    exact (not_le_of_gt h) ((studentTransform_strictMonoOn hn).monotoneOn hRatio hc hle)
  · exact studentTransform_strictMonoOn hn hc hRatio

/-- The symmetric pair of Student tests agrees with the absolute
self-normalized test, even at a signed infinite Student statistic. -/
theorem columnStudent_abs_cutoff_lt_iff {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (m c : ℝ)
    (hc : c ^ 2 ≤ (n : ℝ)) :
    (studentTransform n c < columnStudent x m ∨ columnStudent x m < -studentTransform n c) ↔
      c < |columnRatioAbout x m| := by
  have hLower : columnStudent x m < -studentTransform n c ↔ columnRatioAbout x m < -c := by
    rw [← studentTransform_neg (show 0 < n by omega) c, columnStudent_eq_transform hn]
    have hC : (-c) ^ 2 ≤ (n : ℝ) := by simpa only [neg_sq] using hc
    have hX := columnRatioAbout_sq_le hn x m
    constructor
    · intro h
      by_contra! hOpposite
      exact (not_le_of_gt h) ((studentTransform_strictMonoOn hn).monotoneOn hC hX hOpposite)
    · exact studentTransform_strictMonoOn hn hX hC
  rw [columnStudent_cutoff_lt_iff hn x m c hc, hLower]
  constructor
  · rintro (h | h)
    · exact h.trans_le (le_abs_self _)
    · simpa only [neg_neg] using (neg_lt_neg h).trans_le (neg_le_abs (columnRatioAbout x m))
  · intro h
    by_cases hRight : c < columnRatioAbout x m
    · exact Or.inl hRight
    · right
      by_contra hLeft
      exact (not_le_of_gt h) (abs_le.mpr ⟨le_of_not_gt hLeft, le_of_not_gt hRight⟩)

private theorem coe_lt_studentStatistic_iff {v w c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) :
    (c : EReal) < studentStatistic v w ↔ c * Real.sqrt v < w := by
  by_cases hp : 0 < v
  · rw [studentStatistic, if_pos hp, EReal.coe_lt_coe_iff, lt_div_iff₀ (Real.sqrt_pos.mpr hp)]
  · have hv₀ : v = 0 := le_antisymm (le_of_not_gt hp) hv
    subst v
    by_cases hw : w = 0
    · subst w
      simp [studentStatistic, ← EReal.coe_zero, not_lt.mpr hc]
    · by_cases hNeg : w < 0
      · simp [studentStatistic, hw, hNeg, hNeg.le]
      · have hwpos : 0 < w := lt_of_le_of_ne (le_of_not_gt hNeg) (Ne.symm hw)
        simp [studentStatistic, hw, hNeg, hwpos, EReal.coe_lt_top]

/-- A one-sided Student test is exactly the sample-mean threshold test,
including a zero-length interval at zero sample variance. -/
theorem columnStudent_reject_iff {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (m : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    (c : EReal) < columnStudent x m ↔
      m + c * Real.sqrt (columnSampleVariance x) / Real.sqrt (n : ℝ) < columnMean x := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans hn₁)
  have hv : 0 ≤ columnSampleVariance x := by
    unfold columnSampleVariance
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sub_nonneg.mpr hn₁.le)
  rw [columnStudent, coe_lt_studentStatistic_iff hv hc, mul_comm (Real.sqrt (n : ℝ)),
    ← div_lt_iff₀ hN]
  constructor <;> intro h <;> linarith only [h]

/-- An explicit displacement bound when a finite nonnegative critical value
is left on the Student scale. -/
theorem studentInverse_abs_sub_le {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 ≤ x) :
    |studentInverse n x - x| ≤ 2 * (1 + x) ^ 3 / (n : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hn)
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₂]
  let D := (n : ℝ) - 1 + x ^ 2
  have hDen : (n : ℝ) / 2 ≤ D := by dsimp [D]; linarith only [hn₂, sq_nonneg x]
  have hD : 0 < D := (half_pos hn₀).trans_le hDen
  let a := Real.sqrt ((n : ℝ) / D)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hProduct : (a - 1) * (a + 1) = (n : ℝ) / D - 1 := by
    calc
      _ = a ^ 2 - 1 := by ring
      _ = _ := by rw [show a ^ 2 = (n : ℝ) / D from Real.sq_sqrt (div_nonneg hn₀.le hD.le)]
  have hRatio : |a - 1| ≤ |(n : ℝ) / D - 1| := by
    rw [← hProduct, abs_mul, abs_of_nonneg (show 0 ≤ a + 1 by positivity)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [ha])
  have hNum : |1 - x ^ 2| ≤ 1 + x ^ 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [sq_nonneg x]
  have hDiv : |(n : ℝ) / D - 1| ≤ (1 + x ^ 2) / ((n : ℝ) / 2) := by
    rw [div_sub_one hD.ne', show (n : ℝ) - D = 1 - x ^ 2 by dsimp [D]; ring,
      abs_div, abs_of_pos hD]
    exact div_le_div₀ (by positivity) hNum (half_pos hn₀) hDen
  calc
    |studentInverse n x - x| = x * |a - 1| := by
      change |x * a - x| = _
      rw [show x * a - x = x * (a - 1) by ring, abs_mul, abs_of_nonneg hx]
    _ ≤ x * ((1 + x ^ 2) / ((n : ℝ) / 2)) := mul_le_mul_of_nonneg_left (hRatio.trans hDiv) hx
    _ = (2 * x * (1 + x ^ 2)) / (n : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hx, sq_nonneg x]) hn₀.le

end ModerateDeviations
