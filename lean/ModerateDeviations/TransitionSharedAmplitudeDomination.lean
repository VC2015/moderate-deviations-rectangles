import ModerateDeviations.TransitionSharedAmplitudeNoMark

/-! Exponential domination in the mark count for both conditional maxima. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology

noncomputable section

private theorem sharedAmplitude_normalSurvival_ratio_mills_le {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    normalSurvival y / normalSurvival x ≤
      ((x + x⁻¹) / y) * Real.exp ((x ^ 2 - y ^ 2) / 2) := by
  change standardNormalUpperTail y / standardNormalUpperTail x ≤ _
  have hLower := mills_le_standardNormalUpperTail hx
  have hUpper := standardNormalUpperTail_le_mills hy
  have hPDF (v : ℝ) : 0 < standardNormalPDF v := gaussianPDFReal_pos 0 1 v one_ne_zero
  have hLow : 0 < (x / (x ^ 2 + 1)) * standardNormalPDF x := by
    have := hPDF x
    positivity
  calc
    _ ≤ (standardNormalPDF y / y) / ((x / (x ^ 2 + 1)) * standardNormalPDF x) :=
      div_le_div₀ (div_nonneg (hPDF y).le hy.le) hUpper hLow (by simpa only [div_mul_eq_mul_div, mul_comm] using hLower)
    _ = _ := by
      have hPdfRatio : standardNormalPDF y / standardNormalPDF x = Real.exp ((x ^ 2 - y ^ 2) / 2) := by
        unfold standardNormalPDF gaussianPDFReal
        simp only [NNReal.coe_one, mul_one, sub_zero, div_one]
        rw [mul_div_mul_left _ _ (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))), ← Real.exp_sub]
        congr 1
        ring
      rw [← hPdfRatio]
      field_simp [(hPDF x).ne', hx.ne', hy.ne', show x ^ 2 + 1 ≠ 0 by positivity]
      ring

private theorem sharedAmplitude_normalSurvival_inverse_le {x : ℝ} (hx : 1 ≤ x) :
    1 / normalSurvival x ≤ (2 / normalSurvival 1) * Real.exp (x ^ 2) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hRatio := sharedAmplitude_normalSurvival_ratio_mills_le hx₀ (y := 1) zero_lt_one
  have hX : x + x⁻¹ ≤ 2 * Real.exp (x ^ 2 / 2) := by
    have hInv : x⁻¹ ≤ 1 := (inv_le_one₀ hx₀).2 hx
    have hExp := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith only [hInv, hExp, sq_nonneg (x - 1)]
  have hE : Real.exp ((x ^ 2 - 1 ^ 2) / 2) ≤ Real.exp (x ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hProduct := mul_le_mul hX hE (Real.exp_nonneg _) (by positivity : 0 ≤ 2 * Real.exp (x ^ 2 / 2))
  rw [div_one] at hRatio
  have h := hRatio.trans hProduct
  rw [mul_assoc, ← Real.exp_add, add_halves] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (normalSurvival_pos 1)).2
  rw [div_mul_eq_mul_div, one_mul]
  exact h

private theorem sharedAmplitude_normalSurvival_ratio_shift_le {x a K : ℝ}
    (hx : 2 ≤ x) (ha : 0 ≤ a) (hK : 0 ≤ K) (hSmall : 2 * a * K ≤ x ^ 2) :
    normalSurvival (x - a * K / x) / normalSurvival x ≤ 4 * Real.exp (a * K) := by
  let y := x - a * K / x
  have hx₀ : 0 < x := by linarith only [hx]
  have hy₁ : x / 2 ≤ y := by
    dsimp only [y]
    have hh := (div_le_iff₀ hx₀).2 (show a * K ≤ x / 2 * x by nlinarith only [hSmall])
    linarith only [hh]
  have hy₀ : 0 < y := (half_pos hx₀).trans_le hy₁
  have hy₂ : y ≤ x := sub_le_self _ (div_nonneg (mul_nonneg ha hK) hx₀.le)
  have hM := sharedAmplitude_normalSurvival_ratio_mills_le hx₀ hy₀
  apply hM.trans
  apply mul_le_mul
  · apply (div_le_iff₀ hy₀).2
    have hxInv : x⁻¹ ≤ 1 := (inv_le_one₀ hx₀).2 (by linarith only [hx])
    linarith only [hy₁, hxInv, hx]
  · apply Real.exp_le_exp.mpr
    have hEq : x * (x - y) = a * K := by
      dsimp only [y]
      rw [sub_sub_cancel, mul_div_cancel₀ _ hx₀.ne']
    calc
      _ = x * (x - y) - (x - y) ^ 2 / 2 := by ring
      _ ≤ x * (x - y) := sub_le_self _ (by positivity)
      _ = _ := hEq
  · positivity
  · norm_num

private theorem sharedAmplitude_markedSign_abs_le {k : ℕ} (z : Fin k → Bool) :
    |∑ i, activationSign (z i)| ≤ (k : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [show ∀ b : Bool, |activationSign b| = 1 by intro b; cases b <;> norm_num [activationSign]]
  simp

set_option maxHeartbeats 500000 in
private theorem sharedAmplitude_retainedThreshold_lower {n k : ℕ} {x t : ℝ}
    (hx : 0 < x) (hk : k < n) (hn : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ))
    (z : Fin k → Bool) :
    x - (2 * (|t| + 1)) * (k : ℝ) / x ≤ sharedAmplitudeRetainedThreshold n k
      (sharedAmplitudeSpike n t x) x (∑ i, activationSign (z i)) := by
  let m : ℝ := n - k
  let L : ℝ := ∑ i, activationSign (z i)
  let a := sharedAmplitudeSpike n t x
  have hmPos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : (((n - k : ℕ) : ℝ)) = m := Nat.cast_sub hk.le
  rw [hm] at hmPos hn
  have hRoot : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt m := by
    have hn' : (n : ℝ) ≤ (2 * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmPos.le]
      nlinarith only [hn, hmPos]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hn'⟩
  have hL := sharedAmplitude_markedSign_abs_le z
  have hA : a * L ≤ (2 * (|t| + 1)) * (k : ℝ) / x * Real.sqrt m := by
    calc
      _ ≤ |a * L| := le_abs_self _
      _ = (|t| * Real.sqrt (n : ℝ) / x) * |L| := by
        dsimp only [a, sharedAmplitudeSpike]
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hx]
      _ ≤ (|t| * (2 * Real.sqrt m) / x) * (k : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot (abs_nonneg _)) hx.le)
          hL (abs_nonneg _) (by positivity)
      _ = 2 * |t| * (k : ℝ) / x * Real.sqrt m := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  unfold sharedAmplitudeRetainedThreshold
  rw [hm]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hmPos)).2
  have hMain : Real.sqrt m ≤ Real.sqrt (m + (k : ℝ) * a ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul_of_nonneg_left hMain hx.le
  change (x - (2 * (|t| + 1)) * (k : ℝ) / x) * Real.sqrt m ≤
    x * Real.sqrt (m + (k : ℝ) * a ^ 2) - a * L
  linarith only [hA, h, sub_mul x (2 * (|t| + 1) * (k : ℝ) / x) (Real.sqrt m)]


private theorem sharedAmplitude_quartic_bounds_linear {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (h4 : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (1 + x n) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have h := h4.sqrt.const_mul 2
  simp only [Real.sqrt_zero, mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [hx.eventually_ge_atTop 1] with n hn
    positivity
  · filter_upwards [hx.eventually_ge_atTop 1] with n hn
    rw [Real.sqrt_div (by positivity), show x n ^ 4 = (x n ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), ← mul_div_assoc]
    have hX : x n ≤ x n ^ 2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hn (zero_le_one.trans hn)
    exact div_le_div_of_nonneg_right (by linarith only [hn, hX]) (Real.sqrt_nonneg _)

set_option maxHeartbeats 600000 in
private theorem sharedAmplitude_retainedTail_le {n k : ℕ} {x t : ℝ}
    (hx : 2 ≤ x) (hk : k < n) (hHalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ))
    (hSmall : 2 * (2 * (|t| + 1)) * (k : ℝ) ≤ x ^ 2)
    (hLin : moderateTailSmallConstant * (2 * ((1 + x) / Real.sqrt (n : ℝ))) ≤ 1)
    (hErr : moderateTailRemainderConstant *
      (2 * ((1 + x) / Real.sqrt (n : ℝ)) + 2 * (x ^ 4 / (n : ℝ))) ≤ 1) :
    sharedAmplitudeCountExit .oneSided n k (sharedAmplitudeSpike n t x) x ≤
      (4 * Real.exp 1) * Real.exp ((2 * (|t| + 1)) * (k : ℝ)) * normalSurvival x := by
  let a := 2 * (|t| + 1)
  let y := x - a * (k : ℝ) / x
  let m := n - k
  have hmNat : 1 ≤ m := by dsimp only [m]; omega
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hmNat
  have hx₀ : 0 < x := by linarith only [hx]
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hy₁ : x / 2 ≤ y := by
    dsimp only [y]
    have hh := (div_le_iff₀ hx₀).2
      (show a * (k : ℝ) ≤ x / 2 * x by dsimp only [a]; nlinarith only [hSmall])
    linarith only [hh]
  have hy₀ : 0 ≤ y := (half_pos hx₀).le.trans hy₁
  have hy₂ : y ≤ x := sub_le_self _ (div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hx₀.le)
  have hRoot : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hN : (n : ℝ) ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm.le]
      change (n : ℝ) ≤ 2 * (m : ℝ) at hHalf
      linarith only [hHalf, hm]
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hN⟩
  have hTerm : (1 + y) / Real.sqrt (m : ℝ) ≤ 2 * ((1 + x) / Real.sqrt (n : ℝ)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).2
    calc
      (1 + y) * Real.sqrt (n : ℝ) ≤ (1 + x) * (2 * Real.sqrt (m : ℝ)) :=
        mul_le_mul (add_le_add_left hy₂ _) hRoot (by positivity) (by positivity)
      _ = _ := by ring
  have hQuart : y ^ 4 / (m : ℝ) ≤ 2 * (x ^ 4 / (n : ℝ)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hm (Nat.cast_pos.mpr (by omega))).2
    calc
      y ^ 4 * (n : ℝ) ≤ x ^ 4 * (2 * (m : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ hy₀ hy₂ _) hHalf (by positivity) (by positivity)
      _ = _ := by ring
  have hSmall' : moderateTailSmallConstant * ((1 / Real.sqrt m) * (1 + y)) ≤ 1 := by
    rw [one_div_mul_eq_div]
    exact (mul_le_mul_of_nonneg_left hTerm moderateTailSmallConstant_bounds.1.le).trans hLin
  obtain ⟨hRadPos, hRadLog⟩ := familyRademacher_log_tail hmNat hy₀ hSmall'
  have hLog : Real.log (familyRademacherUpperTail m y / normalSurvival y) ≤ 1 :=
    (le_abs_self _).trans (hRadLog.trans ((mul_le_mul_of_nonneg_left (add_le_add hTerm hQuart)
      transitionModerateTailRemainderConstant_pos.le).trans hErr))
  have hRatio : familyRademacherUpperTail m y / normalSurvival y ≤ Real.exp 1 := by
    rw [← Real.exp_log (div_pos hRadPos (normalSurvival_pos y))]
    exact Real.exp_le_exp.mpr hLog
  have hY := sharedAmplitude_normalSurvival_ratio_shift_le hx ha (Nat.cast_nonneg k) hSmall
  have hB : familyRademacherUpperTail m y ≤
      (4 * Real.exp 1) * Real.exp (a * (k : ℝ)) * normalSurvival x := by
    calc
      _ ≤ Real.exp 1 * normalSurvival y := (div_le_iff₀ (normalSurvival_pos y)).1 hRatio
      _ ≤ Real.exp 1 * ((4 * Real.exp (a * (k : ℝ))) * normalSurvival x) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (normalSurvival_pos x)).1 hY) (Real.exp_nonneg _)
      _ = _ := by ring
  rw [sharedAmplitudeCountExit_oneSided_eq_tail_integral hk]
  let F := fun z : Fin k → Bool => familyRademacherUpperTail m
    (sharedAmplitudeRetainedThreshold n k (sharedAmplitudeSpike n t x) x (∑ i, activationSign (z i)))
  have hInt : Integrable F (activationPatternLaw k) :=
    Integrable.of_finite
  have hPoint (z : Fin k → Bool) : F z ≤ familyRademacherUpperTail m y :=
    measureReal_mono (fun _ hv => (sharedAmplitude_retainedThreshold_lower hx₀ hk hHalf z).trans_lt hv)
  have hI := integral_mono hInt (integrable_const _) hPoint
  simpa only [F, integral_const, measureReal_univ_eq_one, one_smul] using hI.trans
    (show (∫ _ : Fin k → Bool, familyRademacherUpperTail m y ∂activationPatternLaw k) ≤ _ by
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hB)


set_option maxHeartbeats 600000 in
/-- Conditional scalar ratios have an eventual exponential envelope in the
mark count. The estimate uses the retained-sign formula at small counts
and the trivial probability bound only past a multiple of the squared level. -/
theorem sharedAmplitudeCountExit_scalar_exponential_bound {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (h4 : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0)) (t : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ k, k ≤ n → ∀ kind,
      sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n) /
        transitionScalarGaussianTail kind (x n) ≤ C * A ^ k := by
  let a := 2 * (|t| + 1)
  let C := max (4 * Real.exp 1) (2 / normalSurvival 1)
  let A := Real.exp (2 * a)
  have ha : 2 ≤ a := by dsimp only [a]; linarith only [abs_nonneg t]
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 2).trans ha
  have hC : 0 ≤ C := (by positivity : 0 ≤ 4 * Real.exp 1).trans (le_max_left _ _)
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  let Lin := fun n => (1 + x n) / Real.sqrt (n : ℝ)
  have hLin : Tendsto Lin atTop (𝓝 0) := sharedAmplitude_quartic_bounds_linear hx h4
  have hS := (hLin.const_mul 2).const_mul moderateTailSmallConstant
  simp only [mul_zero] at hS
  have hE := ((hLin.const_mul 2).add (h4.const_mul 2)).const_mul moderateTailRemainderConstant
  simp only [mul_zero, add_zero] at hE
  refine ⟨C, A, hC, hA, ?_⟩
  filter_upwards [hx.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℕ),
    h4.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hS.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hE.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hx₂ hn hQ hL hR
  intro k hk kind
  have hx₀ : 0 ≤ x n := (by norm_num : (0 : ℝ) ≤ 2).trans hx₂
  have hX₁ : 1 ≤ x n := (by norm_num : (1 : ℝ) ≤ 2).trans hx₂
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hExp : Real.exp ((2 * a) * (k : ℝ)) = A ^ k := by
    rw [mul_comm, Real.exp_nat_mul]
  have hOne : sharedAmplitudeCountExit .oneSided n k
      (sharedAmplitudeSpike n t (x n)) (x n) / normalSurvival (x n) ≤ C * A ^ k := by
    by_cases hSmall : 2 * a * (k : ℝ) ≤ x n ^ 2
    · have hSquare : x n ^ 2 ≤ (n : ℝ) := by
        have hBound := (div_le_iff₀ hN).1 hQ
        have hOne' : (1 : ℝ) ≤ x n ^ 2 := one_le_pow₀ hX₁
        calc
          _ ≤ (x n ^ 2) * (x n ^ 2) := le_mul_of_one_le_right (sq_nonneg _) hOne'
          _ = x n ^ 4 := by ring
          _ ≤ _ := by simpa only [one_mul] using hBound
      have hkHalf : 2 * (k : ℝ) ≤ n := by
        have hA' : (1 : ℝ) ≤ a := (by norm_num : (1 : ℝ) ≤ 2).trans ha
        have hK' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (by norm_num : (0 : ℝ) ≤ 2)) hK
        simpa only [mul_one] using hK'.trans (hSmall.trans hSquare)
      have hkLt : k < n := by
        have : (k : ℝ) < n := by linarith only [hkHalf, hN]
        exact_mod_cast this
      have hHalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk]
        linarith only [hkHalf]
      have hTail := sharedAmplitude_retainedTail_le hx₂ hkLt hHalf hSmall hL hR
      refine ((div_le_iff₀ (normalSurvival_pos _)).2 hTail).trans ?_
      apply mul_le_mul (le_max_left _ _) _ (Real.exp_nonneg _) hC
      rw [← hExp]
      apply Real.exp_le_exp.mpr
      change a * (k : ℝ) ≤ 2 * a * (k : ℝ)
      nlinarith only [mul_nonneg ha₀ hK]
    · have hCast := sharedAmplitude_normalSurvival_inverse_le hX₁
      have hv : sharedAmplitudeCountExit .oneSided n k
          (sharedAmplitudeSpike n t (x n)) (x n) ≤ 1 := measureReal_le_one
      refine (div_le_div_of_nonneg_right hv (normalSurvival_pos _).le).trans (hCast.trans ?_)
      apply mul_le_mul (le_max_right _ _) _ (Real.exp_nonneg _) hC
      rw [← hExp]
      exact Real.exp_le_exp.mpr (lt_of_not_ge hSmall).le
  cases kind
  · exact hOne
  · change sharedAmplitudeCountExit .absolute n k
      (sharedAmplitudeSpike n t (x n)) (x n) / (2 * normalSurvival (x n)) ≤ _
    rw [sharedAmplitudeCountExit_absolute _ hx₀, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hOne

set_option maxHeartbeats 500000 in
/-- Both normalized conditional maximum exits admit a single exponential
envelope, including at vanishing Gaussian significance. -/
theorem sharedAmplitudeCountExit_maximum_exponential_bound {d : ℕ → ℕ} {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (h4 : Tendsto (fun n => x n ^ 4 / (n : ℝ)) atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, 0 < d n) (kind : MaximumKind) (t : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ k, k ≤ n →
      |transitionIndependentExit (d n)
        (sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)) /
          maximumExit kind (standardGaussian (d n)) id (x n)| ≤ C * A ^ k := by
  obtain ⟨C, A, hC, hA, hBound⟩ := sharedAmplitudeCountExit_scalar_exponential_bound hx h4 t
  refine ⟨C + 2, A, by linarith, hA, ?_⟩
  filter_upwards [hD, hx.eventually_ge_atTop 0, hBound] with n hd hX hN
  intro k hk
  let v := sharedAmplitudeCountExit kind n k (sharedAmplitudeSpike n t (x n)) (x n)
  let z := transitionScalarGaussianTail kind (x n)
  let F := transitionIndependentExit (d n)
  have hv₀ : 0 ≤ v := measureReal_nonneg
  have hv₁ : v ≤ 1 := measureReal_le_one
  have hz₀ : 0 < z := transitionScalarGaussianTail_pos kind _
  have hz₁ : z ≤ 1 := by
    rw [show z = (gaussianReal 0 1).real {u | x n < kind.scalarScore u} from
      (transitionScalarGaussianTail_eq kind hX).symm]
    exact measureReal_le_one
  have hF₀ : 0 ≤ F v := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hv₁) (sub_le_self _ hv₀))
  have hFz₀ : 0 ≤ F z := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hz₁) (sub_le_self _ hz₀.le))
  have h := transitionIndependentExit_relative_le hd hv₀ hv₁ hz₀ hz₁
  rw [transitionIndependentExit_gaussian kind (d n) hX]
  change |F v / F z| ≤ (C + 2) * A ^ k
  rw [abs_of_nonneg (div_nonneg hF₀ hFz₀)]
  have hAbs : |v / z - 1| ≤ v / z + 1 := by
    simpa only [abs_one, abs_of_nonneg (div_nonneg hv₀ hz₀.le)] using (abs_sub (v / z) (1 : ℝ))
  have hUpper := (le_abs_self _).trans (h.trans hAbs)
  have hRaw : v / z ≤ C * A ^ k := hN k hk kind
  have hExtra := one_le_pow₀ (n := k) hA
  nlinarith only [hUpper, hRaw, hExtra]

end

end ModerateDeviations
