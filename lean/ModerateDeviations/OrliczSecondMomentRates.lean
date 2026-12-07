import ModerateDeviations.OrliczSecondMoment
import ModerateDeviations.OrliczRates
import ModerateDeviations.OrliczOrdinaryConcentration

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

def orliczEmpiricalSecondMomentConstant (K : ℝ) : ℝ :=
  K ^ 2 * (4 * Real.sqrt (48 * Real.exp 1) + 128 + 8 * (4 + 2 * Real.exp 1) + 20 * Real.exp 1)

def orliczOrdinaryConcentrationConstant (K : ℝ) : ℝ := 4 + (68 + 4 * Real.exp 1) * K

private theorem exp_neg_four_dimensionLog_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(4 * dimensionLog n)) ≤ ((n : ℝ) ^ 4)⁻¹ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp := zero_lt_one.trans_le hnR
  unfold dimensionLog
  rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hnp.le
    (le_mul_of_one_le_left hnp.le (Real.one_le_exp (by norm_num))) 4)

/-- At the printed smallness scale, the two extra linear contributions to the
clipped-square bound are absorbed by `√H / √n`. -/
theorem orliczEmpiricalSecondMomentRadius_le {n : ℕ} (hn : 1 ≤ n) {K γ H u : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hH : dimensionLog n ≤ H) (hu : 0 ≤ u) (huH : u ≤ 4 * H)
    (hSmall : H * Real.sqrt H * (dimensionLog n) ^ (1 / γ) / Real.sqrt (n : ℝ) ≤ 1) :
    orliczEmpiricalSecondMomentRadius n K γ (orliczClipExponent n) u ≤
      orliczEmpiricalSecondMomentConstant K * (Real.sqrt H / Real.sqrt (n : ℝ)) := by
  let ℓ := dimensionLog n
  let q := 1 / γ
  let p := ℓ ^ q
  let z := Real.sqrt H / Real.sqrt (n : ℝ)
  let a := orliczClipExponent n
  let T := orliczClipThreshold K γ a
  let U := orliczClipThreshold K γ u
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp := zero_lt_one.trans_le hnR
  have hns := Real.sqrt_pos.mpr hnp
  have hℓ : 1 ≤ ℓ := log_exp_mul_nat_ge_one hn
  have hH1 : 1 ≤ H := hℓ.trans hH
  have hH0 := zero_le_one.trans hH1
  have hγp := zero_lt_one.trans_le hγ
  have hq0 : 0 ≤ q := div_nonneg zero_le_one hγp.le
  have hq1 : q ≤ 1 := (div_le_iff₀ hγp).2 (by simpa)
  have hp : 1 ≤ p := Real.one_le_rpow hℓ hq0
  have hpH : p ≤ H := ((Real.rpow_le_rpow_of_exponent_le hℓ hq1).trans_eq (Real.rpow_one ℓ)).trans hH
  have hp0 := zero_le_one.trans hp
  have hZ : 0 ≤ z := div_nonneg (Real.sqrt_nonneg _) hns.le
  have hzSquared : z ^ 2 = H / (n : ℝ) := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt hH0, Real.sq_sqrt hnp.le]
  have hSmall' : H * p * z ≤ 1 := by
    apply le_trans _ hSmall
    dsimp [p, q, ℓ, z]
    ring_nf
    exact le_rfl
  have hHpt : 1 ≤ H * p := one_le_mul_of_one_le_of_one_le hH1 hp
  have hz1 : z ≤ 1 := (le_mul_of_one_le_left hZ hHpt).trans hSmall'
  have hpSq : p ^ 2 * (H / (n : ℝ)) ≤ z := by
    rw [← hzSquared]
    have hh : p * p * z ≤ 1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpH hp0) hZ).trans hSmall'
    convert mul_le_mul_of_nonneg_right hh hZ using 1 <;> ring
  have hPow : H ^ q ≤ H := (Real.rpow_le_rpow_of_exponent_le hH1 hq1).trans_eq (Real.rpow_one H)
  have hHPow : H ^ q * (H / (n : ℝ)) ≤ z := by
    rw [← hzSquared]
    have hh : H ^ q * z ≤ 1 := (mul_le_mul_of_nonneg_right
      (hPow.trans (le_mul_of_one_le_right hH0 hp)) hZ).trans hSmall'
    convert mul_le_mul_of_nonneg_right hh hZ using 1 <;> ring
  have hExp : Real.exp (-a) ≤ ((n : ℝ) ^ 4)⁻¹ := exp_neg_four_dimensionLog_le hn
  have hNPow : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hnR (by decide : 1 ≤ 4)
  have hNExp : (n : ℝ) * Real.exp (-a) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hExp hnp.le).trans
      ((mul_inv_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 4)).2 (by simpa using hNPow))
  have hpExp : p * Real.exp (-a) ≤ z := by
    calc
      _ ≤ H * ((n : ℝ) ^ 4)⁻¹ := mul_le_mul hpH hExp (Real.exp_nonneg _) hH0
      _ ≤ H / (n : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hnp hNPow) hH0
      _ = z * z := by rw [← hzSquared, pow_two]
      _ ≤ z := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 hZ
  have hU0 : 0 ≤ U := orliczClipThreshold_nonneg hK hu
  have hT0 : 0 ≤ T := orliczClipThreshold_nonneg hK (mul_nonneg (by norm_num) (zero_le_one.trans hℓ))
  have hT : T ≤ 4 * K * p := orliczClipThreshold_le hn hK hγ
  have hU : U ≤ 4 * K * H ^ q := by
    have h4 : (4 : ℝ) ^ q ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1).trans_eq (Real.rpow_one 4)
    have huPow := Real.rpow_le_rpow hu huH hq0
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hH0] at huPow
    exact (mul_le_mul_of_nonneg_left (huPow.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hH0 _)))
      hK).trans_eq (by ring)
  have hSqrt : Real.sqrt u ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hH0]
    linarith
  have hRoot : Real.sqrt ((n : ℝ) * (48 * Real.exp 1 * K ^ 4)) =
      Real.sqrt (n : ℝ) * (Real.sqrt (48 * Real.exp 1) * K ^ 2) := by
    rw [Real.sqrt_mul hnp.le, Real.sqrt_mul (by positivity : 0 ≤ 48 * Real.exp 1),
      show K ^ 4 = (K ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hVariance : Real.sqrt u * (2 * Real.sqrt ((n : ℝ) * (48 * Real.exp 1 * K ^ 4))) / (n : ℝ) ≤
      (4 * Real.sqrt (48 * Real.exp 1) * K ^ 2) * z := by
    rw [hRoot]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSqrt (by positivity)) hnp.le).trans_eq
    have hInv : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
      field_simp [hns.ne', hnp.ne']
    calc
      _ = (4 * Real.sqrt (48 * Real.exp 1) * K ^ 2) * Real.sqrt H * (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
      _ = _ := by rw [hInv]; dsimp [z]; ring
  have hLinear : u * (2 * T ^ 2) / (n : ℝ) ≤ (128 * K ^ 2) * z := by
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hBound := div_le_div_of_nonneg_right (mul_le_mul huH
      (mul_le_mul_of_nonneg_left hT2 (show (0 : ℝ) ≤ 2 by norm_num)) (by positivity) (by positivity)) hnp.le
    refine hBound.trans ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left hpSq (show (0 : ℝ) ≤ 128 * K ^ 2 by positivity)))
    ring
  have hResidual : 2 * U * (K * (u + (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / (n : ℝ) ≤
      (8 * (4 + 2 * Real.exp 1) * K ^ 2) * z := by
    have hCentre := mul_le_mul_of_nonneg_left hNExp (by positivity : 0 ≤ 2 * Real.exp 1)
    have hCentre' := mul_le_mul_of_nonneg_left hH1 (by positivity : 0 ≤ 2 * Real.exp 1)
    have hSum : u + (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)) ≤ (4 + 2 * Real.exp 1) * H := by linarith
    have hMul := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 2 by norm_num))
        (mul_le_mul_of_nonneg_left hSum hK) (by positivity) (by positivity)) hnp.le
    refine hMul.trans ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left hHPow (show (0 : ℝ) ≤ 8 * (4 + 2 * Real.exp 1) * K ^ 2 by positivity)))
    ring
  have hBias : 2 * T * (K * (2 * Real.exp 1 * Real.exp (-a))) + 4 * Real.exp 1 * K ^ 2 * Real.exp (-a) ≤
      (20 * Real.exp 1 * K ^ 2) * z := by
    have hTail : Real.exp (-a) ≤ p * Real.exp (-a) := le_mul_of_one_le_left (Real.exp_nonneg _) hp
    have hFirst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ 2 by norm_num))
      (by positivity : 0 ≤ K * (2 * Real.exp 1 * Real.exp (-a)))
    have hLast := mul_le_mul_of_nonneg_left hTail (by positivity : 0 ≤ 4 * Real.exp 1 * K ^ 2)
    refine (add_le_add hFirst hLast).trans ((le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left hpExp (show (0 : ℝ) ≤ 20 * Real.exp 1 * K ^ 2 by positivity)))
    ring
  change (Real.sqrt u * (2 * Real.sqrt ((n : ℝ) * (48 * Real.exp 1 * K ^ 4))) + u * (2 * T ^ 2)) / (n : ℝ) +
    2 * U * (K * (u + (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / (n : ℝ) + _ ≤ _
  rw [add_div]
  exact (add_le_add (add_le_add (add_le_add hVariance hLinear) hResidual) hBias).trans_eq (by
    unfold orliczEmpiricalSecondMomentConstant
    ring)

theorem orliczOrdinaryConcentrationRadius_le {n : ℕ} (hn : 1 ≤ n) {K γ H u : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hH : dimensionLog n ≤ H) (huH : u ≤ 4 * H)
    (hSmall : H * Real.sqrt H * (dimensionLog n) ^ (1 / γ) / Real.sqrt (n : ℝ) ≤ 1) :
    orliczOrdinaryConcentrationRadius n K γ (orliczClipExponent n) u ≤
      orliczOrdinaryConcentrationConstant K * Real.sqrt H := by
  let p : ℝ := (dimensionLog n) ^ (1 / γ)
  let a := orliczClipExponent n
  let T := orliczClipThreshold K γ a
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp := zero_lt_one.trans_le hnR
  have hns := Real.sqrt_pos.mpr hnp
  have hℓ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  have hH1 : 1 ≤ H := hℓ.trans hH
  have hH0 := zero_le_one.trans hH1
  have hHs : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr hH1
  have hp : 1 ≤ p := Real.one_le_rpow hℓ (div_nonneg zero_le_one (zero_le_one.trans hγ))
  have hSimple : H * p / Real.sqrt (n : ℝ) ≤ Real.sqrt H := by
    apply le_trans _ (hSmall.trans hHs)
    apply div_le_div_of_nonneg_right _ hns.le
    exact (le_mul_of_one_le_right (mul_nonneg hH0 (zero_le_one.trans hp)) hHs).trans_eq (by ring)
  have hSimpler : H / Real.sqrt (n : ℝ) ≤ Real.sqrt H :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hH0 hp) hns.le).trans hSimple
  have hT0 : 0 ≤ T := orliczClipThreshold_nonneg hK (mul_nonneg (by norm_num) (zero_le_one.trans hℓ))
  have hT : T ≤ 4 * K * p := orliczClipThreshold_le hn hK hγ
  have hSqrt : Real.sqrt u ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hH0]
    linarith
  have hExp : Real.exp (-a) ≤ ((n : ℝ) ^ 4)⁻¹ := exp_neg_four_dimensionLog_le hn
  have hNPow : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hnR (by decide : 1 ≤ 4)
  have hNExp : (n : ℝ) * Real.exp (-a) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hExp hnp.le).trans
      ((mul_inv_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 4)).2 (by simpa using hNPow))
  have hSum : u + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))) ≤ (4 + 4 * Real.exp 1) * H := by
    have hb := mul_le_mul_of_nonneg_left hNExp (by positivity : 0 ≤ 4 * Real.exp 1)
    have hc := mul_le_mul_of_nonneg_left hH1 (by positivity : 0 ≤ 4 * Real.exp 1)
    linarith
  have hFirst : Real.sqrt u * (2 * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) ≤ 4 * Real.sqrt H := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ hns.ne']
    linarith
  have hSecond : u * (2 * (2 * T)) / Real.sqrt (n : ℝ) ≤ 64 * K * Real.sqrt H := by
    have hTerm := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 4)
    have hOne : u * (2 * (2 * T)) ≤ 4 * H * (4 * (4 * K * p)) := by
      rw [show 2 * (2 * T) = 4 * T by ring]
      exact mul_le_mul huH hTerm (by positivity) (by positivity)
    calc
      _ ≤ 4 * H * (4 * (4 * K * p)) / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hOne hns.le
      _ = (64 * K) * (H * p / Real.sqrt (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSimple (by positivity)
  have hThird : K * (u + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ) ≤
      K * (4 + 4 * Real.exp 1) * Real.sqrt H := by
    calc
      _ ≤ K * ((4 + 4 * Real.exp 1) * H) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hK) hns.le
      _ = K * (4 + 4 * Real.exp 1) * (H / Real.sqrt (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSimpler (by positivity)
  change (Real.sqrt u * (2 * Real.sqrt (n : ℝ)) + u * (2 * (2 * T))) / Real.sqrt (n : ℝ) + _ ≤ _
  rw [add_div]
  exact (add_le_add (add_le_add hFirst hSecond) hThird).trans_eq (by unfold orliczOrdinaryConcentrationConstant; ring)

theorem orliczSampleDimensionLog_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    dimensionLog n ≤ dimensionLog (n * d) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold dimensionLog
  rw [Nat.cast_mul]
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hnR.le hdR) (Real.exp_nonneg _))

/-- The joint good event supplies both factors in the self-normalization
displacement, with a failure probability of order `n⁻²` in the actual array. -/
theorem orlicz_joint_concentration
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K γ H : ℝ} (hK : 0 < K) (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (hH : dimensionLog (n * d) ≤ H)
    (hSmall : H * Real.sqrt H * (dimensionLog n) ^ (1 / γ) / Real.sqrt (n : ℝ) ≤ 1) :
    μ.real ({ω | orliczOrdinaryConcentrationConstant K * Real.sqrt H < ‖ordinarySum X ω‖} ∪
      {ω | ∃ j, orliczEmpiricalSecondMomentConstant K * (Real.sqrt H / Real.sqrt (n : ℝ)) <
        |empiricalSecondMoment X ω j - 1|}) ≤ 8 * ((n : ℝ) ^ 2)⁻¹ := by
  let u := 4 * dimensionLog (n * d)
  let a := orliczClipExponent n
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hd : 1 ≤ d := h.dimension
  have hℓ := log_exp_mul_nat_ge_one hn
  have hDim := log_exp_mul_nat_ge_one (Nat.mul_pos hn hd)
  have hu : 0 < u := mul_pos (by norm_num) (zero_lt_one.trans_le hDim)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (zero_le_one.trans hℓ)
  have huH : u ≤ 4 * H := mul_le_mul_of_nonneg_left hH (by norm_num)
  have hHn := (orliczSampleDimensionLog_le hn hd).trans hH
  have hOrd := orliczOrdinaryConcentrationRadius_le hn hK.le hγ hHn huH hSmall
  have hV := orliczEmpiricalSecondMomentRadius_le hn hK.le hγ hHn hu.le huH hSmall
  have hOrdset : {ω | orliczOrdinaryConcentrationConstant K * Real.sqrt H < ‖ordinarySum X ω‖} ⊆
      {ω | orliczOrdinaryConcentrationRadius n K γ a u < ‖ordinarySum X ω‖} := by
    intro ω hω
    exact lt_of_le_of_lt hOrd hω
  have hVset : {ω | ∃ j, orliczEmpiricalSecondMomentConstant K * (Real.sqrt H / Real.sqrt (n : ℝ)) <
        |empiricalSecondMoment X ω j - 1|} ⊆
      {ω | ∃ j, orliczEmpiricalSecondMomentRadius n K γ a u < |empiricalSecondMoment X ω j - 1|} := by
    rintro ω ⟨j, hj⟩
    exact ⟨j, lt_of_le_of_lt hV hj⟩
  have hTailW := (measureReal_mono (μ := μ) hOrdset).trans (orliczOrdinarySum_norm_tail h hK hMom hγ ha hu)
  have hTailV := (measureReal_mono (μ := μ) hVset).trans (orliczEmpiricalSecondMoment_tail h hK hMom hγ ha hu)
  apply (measureReal_union_le _ _).trans ((add_le_add hTailW hTailV).trans _)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnp := zero_lt_one.trans_le hnR
  have hdp := zero_lt_one.trans_le hdR
  have hExp := exp_neg_four_dimensionLog_le (Nat.mul_pos hn hd)
  change Real.exp (-u) ≤ ((↑(n * d) : ℝ) ^ 4)⁻¹ at hExp
  rw [Nat.cast_mul] at hExp
  calc
    _ = (d : ℝ) * (6 + 2 * (n : ℝ)) * Real.exp (-u) := by ring
    _ ≤ (8 * ((n : ℝ) * (d : ℝ))) * (((n : ℝ) * (d : ℝ)) ^ 4)⁻¹ := by
      apply mul_le_mul _ hExp (Real.exp_nonneg _) (by positivity)
      have hh := mul_le_mul_of_nonneg_left (show 6 + 2 * (n : ℝ) ≤ 8 * (n : ℝ) by linarith) hdp.le
      exact hh.trans_eq (by ring)
    _ = 8 / ((n : ℝ) ^ 3 * (d : ℝ) ^ 3) := by field_simp [hnp.ne', hdp.ne']; ring
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact (pow_le_pow_right₀ hnR (by decide : 2 ≤ 3)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hdR))

end

end ModerateDeviations
