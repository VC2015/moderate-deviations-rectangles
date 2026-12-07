import ModerateDeviations.IntrinsicMixedChaining
import ModerateDeviations.MixtureTransfer
import RectangleCLTArxivV1.BernsteinMixedTail

/-! Bernstein and Gaussian chaining for an iid sample of a bounded feature family. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLTArxivV1 GenericChaining
open scoped NNReal ENNReal BigOperators

noncomputable section

private theorem finCard_log2_le_log_div {T : Type*} [Fintype T]
    (hT : 2 ≤ Fintype.card T) :
    ((Fintype.card T).log2 : ℝ) ≤ Real.log (Fintype.card T : ℝ) / Real.log 2 := by
  have hCard : Fintype.card T ≠ 0 := by omega
  have hPow : (2 : ℝ) ^ (Fintype.card T).log2 ≤ Fintype.card T := by
    exact_mod_cast Nat.log2_self_le hCard
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hPow

/-- A bounded iid feature family with a Euclidean upper bound on its
second-moment increments satisfies a width-sensitive Bernstein inequality.
The Gaussian width is for the same coefficient family used to bound those increments. -/
theorem copyMeasure_centeredFeatureAverage_tail_of_gaussianWidth :
    ∃ C : ℝ, 0 < C ∧ ∀ {T E : Type*} [Fintype T] [Nonempty T] [MeasurableSpace E]
      (P : Measure E) [IsProbabilityMeasure P] {n r : ℕ}, 0 < n →
      2 ≤ Fintype.card T → ∀ (F : T → E → ℝ) (f : T → EuclideanSpace ℝ (Fin r)),
      (∀ t, Measurable (F t)) → ∀ t₀ : T, (∀ z, F t₀ z = 0) → f t₀ = 0 →
      (∀ t, ‖f t‖ ≤ 1) → ∀ {L u : ℝ}, 1 ≤ L → 1 ≤ u →
      (∀ᵐ z ∂P, ∀ t, |F t z| ≤ L ^ 2) →
      (∀ t c, (∫ z, (F t z - F c z) ^ 2 ∂P) ≤ (2 * L * ‖f t - f c‖) ^ 2) →
      (copyMeasure n P).real {y | ∃ t, C *
        (L * (gaussianWidth f + Real.sqrt u) / Real.sqrt (n : ℝ) +
          L ^ 2 * (Real.log (Fintype.card T : ℝ) + u) / (n : ℝ)) <
        |(n : ℝ)⁻¹ * (∑ i, F t (y i)) - ∫ z, F t z ∂P|} ≤ Real.exp (-u) := by
  let C := 1000 * (1 + gaussianMajorizingConstant + (Real.log 2)⁻¹)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG := gaussianMajorizingConstant_pos
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T E _ _ _ P _ n r hn hT F f hF t₀ h₀ hf₀ hf L u hL hu hBound hVar
  classical
  let ν := copyMeasure n P
  let avg (t : T) := ∫ z, F t z ∂P
  let S (t : T) (y : Fin n → E) := ∑ i, (F t (y i) - avg t)
  let W (t c : T) (z : E) := F t z - F c z
  let wAvg (t c : T) := ∫ z, W t c z ∂P
  let Z (t c : T) (i : Fin n) (y : Fin n → E) := W t c (y i) - wAvg t c
  let b (t c : T) : ℝ≥0 := if t = c then 0 else ⟨4 * L ^ 2, by positivity⟩
  let q : ℝ≥0 := ⟨2 * L * Real.sqrt (n : ℝ), by positivity⟩
  let s₂ (t c : T) := q * canonicalDist f t c
  let d₁ (t c : T) := 2 * b t c
  let d₂ (t c : T) := 2 * s₂ t c
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSqN := Real.sq_sqrt hnR.le
  have hInt (t : T) : Integrable (F t) P :=
    (integrable_and_sq_of_ae_bound (F t) (hF t) _ (by positivity)
      (hBound.mono fun _ h => h t)).1
  have hWMeas (t c : T) : Measurable (W t c) := (hF t).sub (hF c)
  have hWBound (t c : T) : ∀ᵐ z ∂P, |W t c z| ≤ 2 * L ^ 2 :=
    hBound.mono fun z hz => (abs_sub _ _).trans ((add_le_add (hz t) (hz c)).trans_eq (by ring))
  have hwAvg (t c : T) : wAvg t c = avg t - avg c := integral_sub (hInt t) (hInt c)
  have hZMeas (t c : T) (i : Fin n) : Measurable (Z t c i) :=
    ((hWMeas t c).comp (measurable_pi_apply i)).sub_const _
  have hZInd (t c : T) : iIndepFun (Z t c) ν :=
    (iIndepFun_copy_eval n P).comp (fun _ z => W t c z - wAvg t c)
      (fun _ => (hWMeas t c).sub_const _)
  have hZMean (t c : T) (i : Fin n) : (∫ y, Z t c i y ∂ν) = 0 := by
    rw [show (∫ y, Z t c i y ∂ν) = ∫ z, W t c z - wAvg t c ∂P from
      integral_copy_eval n P i ((hWMeas t c).sub_const _)]
    have hi : Integrable (W t c) P := (hInt t).sub (hInt c)
    rw [integral_sub hi (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul]
    exact sub_self _
  have hZBound (t c : T) (i : Fin n) : ∀ᵐ y ∂ν, |Z t c i y| ≤ (b t c : ℝ) := by
    by_cases htc : t = c
    · subst c
      simp [Z, W, wAvg, b]
    have hA : |wAvg t c| ≤ 2 * L ^ 2 := by
      simpa only [wAvg, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
        norm_integral_le_of_norm_le_const
          (by simpa only [Real.norm_eq_abs] using hWBound t c :
            ∀ᵐ z ∂P, ‖W t c z‖ ≤ 2 * L ^ 2)
    have hSet : MeasurableSet {z | |W t c z| ≤ 2 * L ^ 2} :=
      measurableSet_le (hWMeas t c).abs measurable_const
    have h := ae_map_iff (μ := ν) (measurable_pi_apply i).aemeasurable hSet
    rw [show ν.map (fun y : Fin n → E => y i) = P from map_copy_eval n P i] at h
    filter_upwards [h.mp (hWBound t c)] with y hy
    change |W t c (y i)| ≤ _ at hy
    simpa only [Z, b, if_neg htc, NNReal.coe_mk] using
      (abs_sub _ _).trans ((add_le_add hy hA).trans_eq (by ring : _ = 4 * L ^ 2))
  have hZVar (t c : T) : (∑ i, ∫ y, Z t c i y ^ 2 ∂ν) ≤ (s₂ t c : ℝ) ^ 2 := by
    have hOne (i : Fin n) : (∫ y, Z t c i y ^ 2 ∂ν) ≤ (2 * L * ‖f t - f c‖) ^ 2 := by
      rw [show (∫ y, Z t c i y ^ 2 ∂ν) = ∫ z, (W t c z - wAvg t c) ^ 2 ∂P from
        integral_copy_eval n P i (((hWMeas t c).sub_const _).pow_const 2),
        ← variance_eq_integral (hWMeas t c).aemeasurable]
      exact (variance_le_expectation_sq (hWMeas t c).aestronglyMeasurable).trans (hVar t c)
    refine (Finset.sum_le_sum (fun i _ => hOne i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      s₂, q, canonicalDist, NNReal.coe_mul, NNReal.coe_mk, coe_nnnorm, mul_pow, hSqN]
    ring
  have hInc (t c : T) (y : Fin n → E) : S t y - S c y = ∑ i, Z t c i y := by
    simp only [S, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Z, hwAvg, W]
    ring
  have hMixed : HasMixedTail ν S d₁ d₂ :=
    hasMixedTail_of_bounded_contrasts S Z b s₂ hInc hZMeas hZInd hZMean hZBound hZVar
  let R₁ : ℝ≥0 := ⟨8 * L ^ 2, by positivity⟩
  have hD₁ (t c : T) : d₁ t c = if t = c then 0 else R₁ := by
    by_cases htc : t = c
    · simp [d₁, b, htc]
    · simp only [d₁, b, if_neg htc]
      ext
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_mk, R₁]
      ring
  have hDiag₁ (t : T) : d₁ t t = 0 := by rw [hD₁, if_pos rfl]
  have hSymm₁ (t c : T) : d₁ t c = d₁ c t := by simp [hD₁, eq_comm]
  have hTri₁ (t c k : T) : d₁ t c ≤ d₁ t k + d₁ c k := by
    by_cases htc : t = c
    · rw [hD₁, if_pos htc]
      exact zero_le _
    · by_cases htk : t = k
      · have hck : c ≠ k := fun h => htc (htk.trans h.symm)
        rw [hD₁ t c, hD₁ t k, hD₁ c k, if_neg htc, if_pos htk, if_neg hck, zero_add]
      · rw [hD₁ t c, if_neg htc, hD₁ t k, if_neg htk]
        exact le_add_of_nonneg_right (zero_le _)
  have hD₂ (t c : T) : d₂ t c = (2 * q) * canonicalDist f t c := by simp only [d₂, s₂, mul_assoc]
  have hDiag₂ (t : T) : d₂ t t = 0 := by simp [hD₂]
  have hSymm₂ (t c : T) : d₂ t c = d₂ c t := by rw [hD₂, hD₂, canonicalDist_symm]
  have hTri₂ (t c k : T) : d₂ t c ≤ d₂ t k + d₂ c k := by
    simp only [hD₂, ← mul_add]
    exact mul_le_mul_of_nonneg_left (canonicalDist_triangle f t c k) (zero_le _)
  have hRad₁ (t : T) : (d₁ t t₀ : ℝ) ≤ (R₁ : ℝ) := by rw [hD₁]; split <;> simp
  have hRad₂ (t : T) : (d₂ t t₀ : ℝ) ≤ (2 * q : ℝ≥0) := by
    rw [hD₂, NNReal.coe_mul]
    refine mul_le_of_le_one_right (NNReal.coe_nonneg _) ?_
    simpa only [canonicalDist, coe_nnnorm, hf₀, sub_zero] using hf t
  let ε := L * Real.sqrt (n : ℝ)
  have hε : 0 < ε := mul_pos (zero_lt_one.trans_le hL) (Real.sqrt_pos.mpr hnR)
  have hTail := mixed_anchoredOscillation_tail_of_gamma S d₁ d₂ t₀ hε hu
    hDiag₁ hDiag₂ hSymm₁ hSymm₂ hTri₁ hTri₂ hRad₁ hRad₂ hMixed
  have hγ₁ : (gamma1 (fun t c => (d₁ t c : ℝ≥0∞))).toReal ≤
      2 * (Fintype.card T).log2 * (R₁ : ℝ) := by
    have hEq : (fun t c => (d₁ t c : ℝ≥0∞)) = discreteDist (T := T) (R₁ : ℝ≥0∞) := by
      funext t c
      rw [hD₁, discreteDist]
      split <;> simp
    rw [hEq]
    have hFin : ((2 * (Fintype.card T).log2 : ℕ) : ℝ≥0∞) * (R₁ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
    have h := ENNReal.toReal_mono hFin (gamma1_discrete_le_log2 (R₁ : ℝ≥0∞) hT)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.coe_toReal] using h
  have hγ₂ : (gamma2 (fun t c => (d₂ t c : ℝ≥0∞))).toReal ≤
      (2 * q : ℝ≥0) * (gaussianMajorizingConstant * gaussianWidth f) := by
    simp_rw [hD₂, gamma2_toReal_mul_nnreal]
    exact mul_le_mul_of_nonneg_left (gamma2_le_gaussianWidth f) (NNReal.coe_nonneg _)
  have hLogCard := finCard_log2_le_log_div hT
  have hWidth := gaussianWidth_nonneg f
  have hSqrtU : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
  have hNumerator :
      54 * ((gamma1 (fun t c => (d₁ t c : ℝ≥0∞))).toReal +
        (gamma2 (fun t c => (d₂ t c : ℝ≥0∞))).toReal + 2 * ε) +
        14 * u * (R₁ : ℝ) + 4 * Real.sqrt u * (2 * q : ℝ≥0) ≤
      C * (L * Real.sqrt (n : ℝ) * (gaussianWidth f + Real.sqrt u) +
        L ^ 2 * (Real.log (Fintype.card T : ℝ) + u)) := by
    have hLogCard₀ : 0 ≤ Real.log (Fintype.card T : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card T by omega))
    have hγ₁' := hγ₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLogCard (by norm_num : (0 : ℝ) ≤ 2)) (NNReal.coe_nonneg _))
    have hC₁ : 864 * (Real.log 2)⁻¹ ≤ C := by
      have h := inv_nonneg.mpr hLog.le
      dsimp [C]
      linarith
    have hC₂ : 216 * gaussianMajorizingConstant ≤ C := by
      have h := inv_nonneg.mpr hLog.le
      dsimp [C]
      linarith
    have hC₃ : 124 ≤ C := by
      have h := inv_nonneg.mpr hLog.le
      dsimp [C]
      linarith
    have hC₄ : 112 ≤ C := by linarith
    have hArith₁ := mul_le_mul_of_nonneg_right hC₁
      (show 0 ≤ L ^ 2 * Real.log (Fintype.card T : ℝ) by positivity)
    have hArith₂ := mul_le_mul_of_nonneg_right hC₂
      (show 0 ≤ L * Real.sqrt (n : ℝ) * gaussianWidth f by positivity)
    have hArith₃ := mul_le_mul_of_nonneg_right hC₃
      (show 0 ≤ L * Real.sqrt (n : ℝ) * Real.sqrt u by positivity)
    have hArith₄ := mul_le_mul_of_nonneg_right hC₄
      (show 0 ≤ L ^ 2 * u by positivity)
    have hεU := mul_le_mul_of_nonneg_left hSqrtU hε.le
    simp only [R₁, q, ε, NNReal.coe_mk, NNReal.coe_mul, NNReal.coe_ofNat, div_eq_mul_inv] at *
    nlinarith only [hγ₁', hγ₂, hArith₁, hArith₂, hArith₃, hArith₄, hεU]
  have hNormalize (t : T) (y : Fin n → E) :
      (n : ℝ)⁻¹ * (∑ i, F t (y i)) - avg t = S t y / (n : ℝ) := by
    simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hnR.ne']
  apply (measureReal_mono ?_ (measure_ne_top _ _)).trans hTail
  intro y hy
  obtain ⟨t, ht⟩ := hy
  rw [show (∫ z, F t z ∂P) = avg t from rfl, hNormalize, abs_div, abs_of_pos hnR] at ht
  have hNumerator' := (lt_div_iff₀ hnR).mp ht
  have hEq :
      (L * (gaussianWidth f + Real.sqrt u) / Real.sqrt (n : ℝ) +
        L ^ 2 * (Real.log (Fintype.card T : ℝ) + u) / (n : ℝ)) * (n : ℝ) =
      L * Real.sqrt (n : ℝ) * (gaussianWidth f + Real.sqrt u) +
        L ^ 2 * (Real.log (Fintype.card T : ℝ) + u) := by
    have hRoot : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
      (div_eq_iff (Real.sqrt_pos.mpr hnR).ne').mpr (by nlinarith only [hSqN])
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc, hRoot, div_mul_cancel₀ _ hnR.ne']
    ring
  rw [mul_assoc, hEq] at hNumerator'
  have hBase : S t₀ y = 0 := by simp [S, avg, h₀]
  exact hNumerator.trans_lt (hNumerator'.trans_le (by
    simpa only [hBase, sub_zero] using increment_le_maximum S t₀ t y))

end

end ModerateDeviations
