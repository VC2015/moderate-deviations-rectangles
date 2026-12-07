import Mathlib.Analysis.MeanInequalities
import ModerateDeviations.HeterogeneousManyGroupSmoothMaximum

/-! Mixed second-order bounds for the product of beta distribution functions. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Filter Set RectangleCLT
open scoped BigOperators ENNReal Topology

/-- The finite `ℓ₃` norm used for mixed derivatives of smooth maxima. -/
def manyGroupL3 {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  (∑ i, |u i| ^ (3 : ℝ)) ^ (1 / 3 : ℝ)

private theorem manyGroupL3_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ manyGroupL3 u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

private theorem product_cdf_undifferentiated_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) (I : Finset ι) :
    (∏ i ∈ Finset.univ \ I, r i) ≤ Real.exp ((I.card : ℝ) - ∑ i, (1 - r i)) := by
  let J := Finset.univ \ I
  have hAll : I ⊆ Finset.univ := Finset.subset_univ _
  have hSplit : (∑ i ∈ J, (1 - r i)) + ∑ i ∈ I, (1 - r i) = ∑ i, (1 - r i) :=
    Finset.sum_sdiff hAll
  have hBound : (∑ i ∈ I, (1 - r i)) ≤ (I.card : ℝ) := calc
    _ ≤ ∑ i ∈ I, (1 : ℝ) := Finset.sum_le_sum fun i _ => sub_le_self _ (hr i).1
    _ = _ := by simp
  calc
    _ ≤ ∏ i ∈ J, Real.exp (-(1 - r i)) := Finset.prod_le_prod (fun i _ => (hr i).1) (fun i _ => by
      linarith only [Real.add_one_le_exp (-(1 - r i))])
    _ = Real.exp (-(∑ i ∈ J, (1 - r i))) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hSplit, hBound])

private theorem exp_neg_mul_rpow_le_two {S a : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a) (ha₂ : a ≤ 2) :
    Real.exp (-S) * S ^ a ≤ 2 := by
  rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  by_cases hSmall : S ≤ 1
  · have h := Real.rpow_le_one hS hSmall ha
    have hExp := Real.add_one_le_exp S
    linarith only [h, hExp, hS]
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hSmall) ha₂
    have h2 : S ^ (2 : ℝ) = S ^ (2 : ℕ) := Real.rpow_natCast S 2
    rw [h2] at h
    linarith only [h, Real.quadratic_le_exp_of_nonneg hS, hS]

private theorem manyGroupL3_weighted_single {ι : Type*} [Fintype ι] (u s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i, s i ^ (2 / 3 : ℝ) * |u i|) ≤ (∑ i, s i) ^ (2 / 3 : ℝ) * manyGroupL3 u := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => s i ^ (2 / 3 : ℝ)) (g := fun i => |u i|) hpq
    (fun i _ => Real.rpow_nonneg (hs i) _) (fun i _ => abs_nonneg _)
  have hPow (i : ι) : (s i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = s i := by
    rw [← Real.rpow_mul (hs i), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  simpa only [hPow, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num, manyGroupL3] using h

private theorem manyGroupL3_cauchy_aux {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, (|u i| * |v i|) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤ manyGroupL3 u * manyGroupL3 v := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => |u i| ^ (3 / 2 : ℝ)) (g := fun i => |v i| ^ (3 / 2 : ℝ)) hpq
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hPow {y : ℝ} (hy : 0 ≤ y) : (y ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = y ^ (3 : ℝ) := by
    rw [← Real.rpow_mul hy, show (3 / 2 : ℝ) * 2 = 3 by norm_num]
  simp only [hPow (abs_nonneg _), ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at h
  have hRaise := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _) h (by norm_num : 0 ≤ (2 / 3 : ℝ))
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)] at hRaise
  have hRewrite {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) = y ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul hy, show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num]
  simpa only [hRewrite (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _), manyGroupL3] using hRaise

private theorem manyGroupL3_weighted_diagonal {ι : Type*} [Fintype ι] (u v s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (∑ i, s i ^ (1 / 3 : ℝ) * (|u i| * |v i|)) ≤
      (∑ i, s i) ^ (1 / 3 : ℝ) * (manyGroupL3 u * manyGroupL3 v) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => s i ^ (1 / 3 : ℝ)) (g := fun i => |u i| * |v i|) hpq
    (fun i _ => Real.rpow_nonneg (hs i) _) (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hPow (i : ι) : (s i ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = s i := by
    rw [← Real.rpow_mul (hs i), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  simp only [hPow, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (manyGroupL3_cauchy_aux u v)
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hs i) _))

/-- The absolute diagonal and off-diagonal contributions to the mixed
second derivative of a product of cdfs. -/
def cdfProductHessianMajorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r d₁ d₂ u v : ι → ℝ) : ℝ :=
  (∑ i, (∏ j ∈ Finset.univ \ {i}, r j) * (|d₂ i| * (|u i| * |v i|))) +
    ∑ i, ∑ j ∈ Finset.univ \ {i}, (∏ l ∈ Finset.univ \ {i, j}, r l) *
      ((|d₁ i| * |u i|) * (|d₁ j| * |v j|))

/-- A CDF product has a dimension-free mixed `ℓ₃` Hessian majorant.
The two powers of the survival probability come from removing one or
two factors in the product rule. -/
theorem cdfProductHessianMajorant_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r d₁ d₂ u v : ι → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h₁ : ∀ i, |d₁ i| ≤ D₁ * (1 - r i) ^ (2 / 3 : ℝ))
    (h₂ : ∀ i, |d₂ i| ≤ D₂ * (1 - r i) ^ (1 / 3 : ℝ)) :
    cdfProductHessianMajorant r d₁ d₂ u v ≤
      (2 * Real.exp 1 * D₂ + 2 * Real.exp 2 * D₁ ^ 2) * (manyGroupL3 u * manyGroupL3 v) := by
  let s (i : ι) := 1 - r i
  let S := ∑ i, s i
  let N := manyGroupL3 u * manyGroupL3 v
  have hs (i : ι) : 0 ≤ s i := sub_nonneg.mpr (hr i).2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hs i
  have hN : 0 ≤ N := mul_nonneg (manyGroupL3_nonneg u) (manyGroupL3_nonneg v)
  have hDiag : (∑ i, (∏ j ∈ Finset.univ \ {i}, r j) * (|d₂ i| * (|u i| * |v i|))) ≤
      (2 * Real.exp 1 * D₂) * N := calc
    _ ≤ ∑ i, (Real.exp (1 - S) * D₂) * (s i ^ (1 / 3 : ℝ) * (|u i| * |v i|)) := by
      apply Finset.sum_le_sum
      intro i _
      have hProd := product_cdf_undifferentiated_le r hr ({i} : Finset ι)
      rw [Finset.card_singleton, Nat.cast_one] at hProd
      have h := mul_le_mul hProd (h₂ i) (abs_nonneg _) (by positivity)
      have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg _) (abs_nonneg _)
        : 0 ≤ |u i| * |v i|)
      simpa only [S, s, mul_assoc] using h'
    _ = (Real.exp (1 - S) * D₂) * (∑ i, s i ^ (1 / 3 : ℝ) * (|u i| * |v i|)) := by rw [Finset.mul_sum]
    _ ≤ (Real.exp (1 - S) * D₂) * (S ^ (1 / 3 : ℝ) * N) :=
      mul_le_mul_of_nonneg_left (manyGroupL3_weighted_diagonal u v s hs) (by positivity)
    _ ≤ _ := by
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      have h := mul_le_mul_of_nonneg_right (exp_neg_mul_rpow_le_two hS (by norm_num : 0 ≤ (1 / 3 : ℝ))
        (by norm_num)) (show 0 ≤ Real.exp 1 * D₂ * N by positivity)
      convert h using 1 <;> ring
  let a (i : ι) := s i ^ (2 / 3 : ℝ) * |u i|
  let b (i : ι) := s i ^ (2 / 3 : ℝ) * |v i|
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (Real.rpow_nonneg (hs i) _) (abs_nonneg _)
  have hb (i : ι) : 0 ≤ b i := mul_nonneg (Real.rpow_nonneg (hs i) _) (abs_nonneg _)
  have hOff : (∑ i, ∑ j ∈ Finset.univ \ {i}, (∏ l ∈ Finset.univ \ {i, j}, r l) *
      ((|d₁ i| * |u i|) * (|d₁ j| * |v j|))) ≤ (2 * Real.exp 2 * D₁ ^ 2) * N := calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ \ {i}, (Real.exp (2 - S) * D₁ ^ 2) * (a i * b j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j hj
      have hNe : i ≠ j := by
        intro hij
        exact (Finset.mem_sdiff.mp hj).2 (by simp [hij])
      have hProd := product_cdf_undifferentiated_le r hr ({i, j} : Finset ι)
      have hCard : ({i, j} : Finset ι).card = 2 := by simp [hNe]
      rw [hCard, Nat.cast_ofNat] at hProd
      have hAi : |d₁ i| * |u i| ≤ D₁ * a i := by
        simpa only [a, s, mul_assoc] using mul_le_mul_of_nonneg_right (h₁ i) (abs_nonneg (u i))
      have hBj : |d₁ j| * |v j| ≤ D₁ * b j := by
        simpa only [b, s, mul_assoc] using mul_le_mul_of_nonneg_right (h₁ j) (abs_nonneg (v j))
      have h := mul_le_mul hProd (mul_le_mul hAi hBj
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hD₁ (ha i)))
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (Real.exp_nonneg _)
      convert h using 1
      change _ = Real.exp (2 - S) * (D₁ * a i * (D₁ * b j))
      ring
    _ ≤ ∑ i, ∑ j, (Real.exp (2 - S) * D₁ ^ 2) * (a i * b j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (by positivity) (mul_nonneg (ha i) (hb j)))
    _ = (Real.exp (2 - S) * D₁ ^ 2) * ((∑ i, a i) * ∑ j, b j) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ (Real.exp (2 - S) * D₁ ^ 2) *
        ((S ^ (2 / 3 : ℝ) * manyGroupL3 u) * (S ^ (2 / 3 : ℝ) * manyGroupL3 v)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (manyGroupL3_weighted_single u s hs) (manyGroupL3_weighted_single v s hs)
        (Finset.sum_nonneg fun i _ => hb i) (mul_nonneg (Real.rpow_nonneg hS _) (manyGroupL3_nonneg _))
    _ ≤ _ := by
      have hPow : S ^ (2 / 3 : ℝ) * S ^ (2 / 3 : ℝ) = S ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hS (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num : 0 ≤ (2 / 3 : ℝ)),
          show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num]
      rw [show (S ^ (2 / 3 : ℝ) * manyGroupL3 u) * (S ^ (2 / 3 : ℝ) * manyGroupL3 v) =
        (S ^ (2 / 3 : ℝ) * S ^ (2 / 3 : ℝ)) * N by dsimp [N]; ring, hPow,
        Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      have h := mul_le_mul_of_nonneg_right (exp_neg_mul_rpow_le_two hS
        (by norm_num : 0 ≤ (4 / 3 : ℝ)) (by norm_num)) (show 0 ≤ Real.exp 2 * D₁ ^ 2 * N by positivity)
      convert h using 1 <;> ring
  calc
    cdfProductHessianMajorant r d₁ d₂ u v ≤ (2 * Real.exp 1 * D₂) * N +
        (2 * Real.exp 2 * D₁ ^ 2) * N := add_le_add hDiag hOff
    _ = _ := by rw [add_mul]

/-- The polynomial used by the Beta(4,4) CDF on the unit interval. -/
def smoothMaximumBetaCDFPolynomial (t : ℝ) : ℝ :=
  35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7

/-- The cumulative distribution function of the actual beta noise law. -/
def smoothMaximumBetaCDF (t : ℝ) : ℝ := (smoothMaximumBeta (Set.Iic t)).toReal

private theorem smoothMaximumBetaCDFPolynomial_hasDerivAt (t : ℝ) :
    HasDerivAt smoothMaximumBetaCDFPolynomial (smoothMaximumBetaDensity t) t := by
  have h := ((((hasDerivAt_id t).pow 4).const_mul 35).sub
    (((hasDerivAt_id t).pow 5).const_mul 84)).add (((hasDerivAt_id t).pow 6).const_mul 70)
  have h' := h.sub (((hasDerivAt_id t).pow 7).const_mul 20)
  convert h' using 1
  simp only [smoothMaximumBetaDensity, id_eq, Nat.cast_ofNat, mul_one]
  ring

theorem smoothMaximumBetaCDF_eq_polynomial {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    smoothMaximumBetaCDF t = smoothMaximumBetaCDFPolynomial t := by
  have hSet : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
    ext u
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  have hCont : Continuous smoothMaximumBetaDensity := by unfold smoothMaximumBetaDensity; fun_prop
  have hInt : IntegrableOn smoothMaximumBetaDensity (Set.Icc (0 : ℝ) t) volume :=
    hCont.continuousOn.integrableOn_compact isCompact_Icc
  have hNonneg : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) t), 0 ≤ smoothMaximumBetaDensity u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.1 _))
      (pow_nonneg (sub_nonneg.mpr (hu.2.trans ht.2)) _)
  unfold smoothMaximumBetaCDF smoothMaximumBeta
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hSet,
    ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => smoothMaximumBetaCDFPolynomial_hasDerivAt x)
      (hCont.intervalIntegrable _ _)]
  simp [smoothMaximumBetaCDFPolynomial]

theorem smoothMaximumBetaCDF_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothMaximumBetaCDF t = 0 := by
  rcases lt_or_eq_of_le ht with hl | rfl
  · have hSet : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hu => (not_le_of_gt hl) (hu.2.1.trans hu.1)
    simp only [smoothMaximumBetaCDF, smoothMaximumBeta, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hSet, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.toReal_zero]
  · rw [smoothMaximumBetaCDF_eq_polynomial (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)]
    norm_num [smoothMaximumBetaCDFPolynomial]

theorem smoothMaximumBetaCDF_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothMaximumBetaCDF t = 1 := by
  have h : ∀ᵐ u ∂smoothMaximumBeta, u ∈ Set.Iic t :=
    smoothMaximumBeta_ae_mem.mono fun _ hu => hu.2.trans ht
  rw [smoothMaximumBetaCDF, measure_of_measure_compl_eq_zero (ae_iff.mp h), measure_univ, ENNReal.toReal_one]

theorem smoothMaximumBetaCDF_mem_Icc (t : ℝ) : smoothMaximumBetaCDF t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa only [smoothMaximumBetaCDF, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := smoothMaximumBeta) (s := Set.Iic t))⟩

private theorem smoothMaximumBeta_survival_lower {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) ^ 4 ≤ 1 - smoothMaximumBetaCDF t := by
  rw [smoothMaximumBetaCDF_eq_polynomial ht, show 1 - smoothMaximumBetaCDFPolynomial t =
    (1 - t) ^ 4 * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3) by unfold smoothMaximumBetaCDFPolynomial; ring]
  apply le_mul_of_one_le_right (by positivity)
  have hA : 0 ≤ 4 * t := mul_nonneg (by norm_num) ht.1
  have hB : 0 ≤ 10 * t ^ 2 := by positivity
  have hC : 0 ≤ 20 * t ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht.1 _)
  linarith only [hA, hB, hC]

/-- The density used when differentiating the beta CDF, extended by zero
off the unit interval. -/
def smoothMaximumBetaCDFFirst (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then smoothMaximumBetaDensity t else 0

/-- The derivative of the beta density, extended by zero off the unit
interval. -/
def smoothMaximumBetaCDFSecond (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) else 0

/-- The first beta CDF derivative uses survival exponent `2/3` in a
mixed `ℓ₃` product estimate. -/
theorem smoothMaximumBetaCDFFirst_survival_le (t : ℝ) :
    |smoothMaximumBetaCDFFirst t| ≤ 140 * (1 - smoothMaximumBetaCDF t) ^ (2 / 3 : ℝ) := by
  have hR := sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc t).2
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have ht₀ := ht.1
    have ht₁ := ht.2
    have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    have h₁ : 1 - t ≤ 1 := sub_le_self _ ht₀
    have hSurv := smoothMaximumBeta_survival_lower ht
    have hPow : (1 - t) ^ (3 : ℕ) ≤ ((1 - t) ^ (4 : ℕ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h₀]
      exact Real.rpow_le_rpow_of_exponent_ge' h₀ h₁ (by norm_num) (by norm_num)
    rw [smoothMaximumBetaCDFFirst, if_pos ht, smoothMaximumBetaDensity, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 140 * (1 - t) ^ 3 := by
        have h := pow_le_pow_left₀ ht₀ ht₁ 3
        norm_num at h
        nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg h₀ 3)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow.trans (Real.rpow_le_rpow (by positivity) hSurv (by norm_num)))
        (by norm_num)
  · rw [smoothMaximumBetaCDFFirst, if_neg ht, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hR _)

/-- The second beta CDF derivative uses survival exponent `1/3` in a
mixed `ℓ₃` product estimate. -/
theorem smoothMaximumBetaCDFSecond_survival_le (t : ℝ) :
    |smoothMaximumBetaCDFSecond t| ≤ 420 * (1 - smoothMaximumBetaCDF t) ^ (1 / 3 : ℝ) := by
  have hR := sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc t).2
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have ht₀ := ht.1
    have ht₁ := ht.2
    have h₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    have h₁ : 1 - t ≤ 1 := sub_le_self _ ht₀
    have hSurv := smoothMaximumBeta_survival_lower ht
    have hAbs : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht₁], by linarith only [ht₀]⟩
    have hPow : (1 - t) ^ (2 : ℕ) ≤ ((1 - t) ^ (4 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h₀]
      exact Real.rpow_le_rpow_of_exponent_ge' h₀ h₁ (by norm_num) (by norm_num)
    rw [smoothMaximumBetaCDFSecond, if_pos ht, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 420 * t ^ 2 * (1 - t) ^ 2 := mul_le_of_le_one_right (by positivity) hAbs
      _ ≤ 420 * (1 - t) ^ 2 := by
        have h : t ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht₀ ht₁ 2
        have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_nonneg h₀ 2))
          (show (0 : ℝ) ≤ 420 by norm_num)
        simpa only [one_mul, mul_assoc] using h'
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow.trans (Real.rpow_le_rpow (by positivity) hSurv (by norm_num)))
        (by norm_num)
  · rw [smoothMaximumBetaCDFSecond, if_neg ht, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hR _)

/-- The Hessian of the beta CDF product has a dimension-independent
majorant at every choice of thresholds. -/
theorem betaCDFProductHessianMajorant_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v : ι → ℝ) :
    cdfProductHessianMajorant (fun i => smoothMaximumBetaCDF (t i))
      (fun i => smoothMaximumBetaCDFFirst (t i)) (fun i => smoothMaximumBetaCDFSecond (t i)) u v ≤
      (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) * (manyGroupL3 u * manyGroupL3 v) :=
  cdfProductHessianMajorant_le _ _ _ u v (fun i => smoothMaximumBetaCDF_mem_Icc (t i))
    (by norm_num) (by norm_num) (fun i => smoothMaximumBetaCDFFirst_survival_le (t i))
    (fun i => smoothMaximumBetaCDFSecond_survival_le (t i))

private theorem hasDerivAt_constant_extension {f f' g : ℝ → ℝ} {l r : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Set.EqOn g f (Set.Icc 0 1))
    (hl : Set.EqOn g (fun _ => l) (Set.Iic 0)) (hr : Set.EqOn g (fun _ => r) (Set.Ici 1))
    (h₀ : f' 0 = 0) (h₁ : f' 1 = 0) (t : ℝ) :
    HasDerivAt g (if t ∈ Set.Icc (0 : ℝ) 1 then f' t else 0) t := by
  by_cases ht₀ : t < 0
  · rw [if_neg (fun h => (not_le_of_gt ht₀) h.1)]
    have h : ∀ᶠ x in 𝓝 t, x ∈ Iio 0 := Iio_mem_nhds ht₀
    exact (hasDerivAt_const t l).congr_of_eventuallyEq
      (h.mono fun x hx => hl (show x ∈ Iic 0 from Set.mem_Iic.mpr (le_of_lt hx)))
  by_cases ht₁ : 1 < t
  · rw [if_neg (fun h => (not_le_of_gt ht₁) h.2)]
    have h : ∀ᶠ x in 𝓝 t, x ∈ Ioi 1 := Ioi_mem_nhds ht₁
    exact (hasDerivAt_const t r).congr_of_eventuallyEq
      (h.mono fun x hx => hr (show x ∈ Ici 1 from Set.mem_Ici.mpr (le_of_lt hx)))
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩
  rw [if_pos ht]
  rcases lt_or_eq_of_le ht.1 with hp | rfl
  · rcases lt_or_eq_of_le ht.2 with hq | rfl
    · have h : ∀ᶠ x in 𝓝 t, x ∈ Icc 0 1 := Icc_mem_nhds hp hq
      exact (hf t).congr_of_eventuallyEq (h.mono fun _ hx => hm hx)
    · have hL : HasDerivWithinAt g 0 (Icc 0 1) 1 := by
        have h : HasDerivWithinAt f (f' 1) (Icc 0 1) 1 := (hf 1).hasDerivWithinAt
        simpa only [h₁] using h.congr_of_mem hm (by norm_num)
      have hR : HasDerivWithinAt g 0 (Ici 1) 1 :=
        (hasDerivAt_const 1 r).hasDerivWithinAt.congr_of_mem hr (Set.mem_Ici.mpr le_rfl)
      rw [h₁]
      refine (hL.union hR).hasDerivAt (mem_of_superset (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)) ?_)
      intro x hx
      by_cases h : x ≤ 1
      · exact Or.inl ⟨hx.le, h⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge h))
  · have hL : HasDerivWithinAt g 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 l).hasDerivWithinAt.congr_of_mem hl (Set.mem_Iic.mpr le_rfl)
    have hR : HasDerivWithinAt g 0 (Icc 0 1) 0 := by
      have h : HasDerivWithinAt f (f' 0) (Icc 0 1) 0 := (hf 0).hasDerivWithinAt
      simpa only [h₀] using h.congr_of_mem hm (by norm_num)
    rw [h₀]
    refine (hL.union hR).hasDerivAt (mem_of_superset (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) ?_)
    intro x hx
    by_cases h : x ≤ 0
    · exact Or.inl h
    · exact Or.inr ⟨(le_of_lt (lt_of_not_ge h)), hx.le⟩

/-- The first derivative of the actual Beta(4,4) CDF, including at both
ends of its support. -/
theorem smoothMaximumBetaCDF_hasDerivAt (t : ℝ) :
    HasDerivAt smoothMaximumBetaCDF (smoothMaximumBetaCDFFirst t) t :=
  hasDerivAt_constant_extension smoothMaximumBetaCDFPolynomial_hasDerivAt
    (fun _ => smoothMaximumBetaCDF_eq_polynomial) (fun _ => smoothMaximumBetaCDF_eq_zero_of_nonpos)
    (fun _ => smoothMaximumBetaCDF_eq_one_of_one_le) (by norm_num [smoothMaximumBetaDensity])
    (by norm_num [smoothMaximumBetaDensity]) t

private theorem smoothMaximumBetaDensity_hasDerivAt (t : ℝ) :
    HasDerivAt smoothMaximumBetaDensity (420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)) t := by
  have h := (((hasDerivAt_id t).pow 3).const_mul 140).mul
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3)
  convert h using 1
  simp only [id_eq, Nat.cast_ofNat, mul_one, zero_sub]
  ring

/-- The second derivative of the actual Beta(4,4) CDF. -/
theorem smoothMaximumBetaCDFFirst_hasDerivAt (t : ℝ) :
    HasDerivAt smoothMaximumBetaCDFFirst (smoothMaximumBetaCDFSecond t) t := by
  apply hasDerivAt_constant_extension (l := 0) (r := 0) smoothMaximumBetaDensity_hasDerivAt
  · intro x hx
    simp only [smoothMaximumBetaCDFFirst, if_pos hx]
  · intro x hx
    by_cases hm : x ∈ Set.Icc (0 : ℝ) 1
    · obtain rfl : x = 0 := le_antisymm hx hm.1
      norm_num [smoothMaximumBetaCDFFirst, smoothMaximumBetaDensity]
    · simp only [smoothMaximumBetaCDFFirst, if_neg hm]
  · intro x hx
    by_cases hm : x ∈ Set.Icc (0 : ℝ) 1
    · obtain rfl : x = 1 := le_antisymm hm.2 hx
      norm_num [smoothMaximumBetaCDFFirst, smoothMaximumBetaDensity]
    · simp only [smoothMaximumBetaCDFFirst, if_neg hm]
  · norm_num
  · norm_num

/-- The distribution function of the actual independently beta-jittered
maximum is the product of the one-dimensional beta CDFs. -/
theorem betaJitteredMaximum_cdf_eq_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ((smoothMaximumBetaProduct ι) {u | Finset.univ.sup' Finset.univ_nonempty
        (fun i => z i + s * u i) ≤ x}).toReal =
      ∏ i, smoothMaximumBetaCDF ((x - z i) / s) := by
  have hSet : {u : ι → ℝ | Finset.univ.sup' Finset.univ_nonempty (fun i => z i + s * u i) ≤ x} =
      Set.univ.pi (fun i => Set.Iic ((x - z i) / s)) := by
    ext u
    simp only [Set.mem_setOf_eq, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
      Set.mem_pi, Set.mem_univ, Set.mem_Iic]
    apply forall_congr'
    intro i
    rw [le_div_iff₀ hs]
    constructor <;> intro h <;> linarith only [h]
  rw [hSet, smoothMaximumBetaProduct, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem betaCDF_line_hasDerivAt (t u a : ℝ) :
    HasDerivAt (fun α => smoothMaximumBetaCDF (t + α * u)) (smoothMaximumBetaCDFFirst (t + a * u) * u) a := by
  have h : HasDerivAt (fun α => t + α * u) u a := by
    simpa only [one_mul] using ((hasDerivAt_id a).mul_const u).const_add t
  exact (smoothMaximumBetaCDF_hasDerivAt (t + a * u)).comp a h

private theorem betaCDFFirst_line_hasDerivAt (t u a : ℝ) :
    HasDerivAt (fun α => smoothMaximumBetaCDFFirst (t + α * u)) (smoothMaximumBetaCDFSecond (t + a * u) * u) a := by
  have h : HasDerivAt (fun α => t + α * u) u a := by
    simpa only [one_mul] using ((hasDerivAt_id a).mul_const u).const_add t
  exact (smoothMaximumBetaCDFFirst_hasDerivAt (t + a * u)).comp a h

/-- The mixed directional derivative of the beta CDF product, expressed
using the diagonal and off-diagonal terms of the product rule. -/
def betaCDFProductMixedSecond {ι : Type*} [Fintype ι] [DecidableEq ι] (t u v : ι → ℝ) : ℝ :=
  ∑ i, ((∏ j ∈ Finset.univ.erase i, smoothMaximumBetaCDF (t j)) *
      ((smoothMaximumBetaCDFSecond (t i) * v i) * u i) +
    ∑ j ∈ Finset.univ.erase i, (∏ l ∈ (Finset.univ.erase i).erase j, smoothMaximumBetaCDF (t l)) *
      ((smoothMaximumBetaCDFFirst (t j) * v j) * (smoothMaximumBetaCDFFirst (t i) * u i)))

theorem betaCDFProduct_mixedSecond_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v : ι → ℝ) :
    HasDerivAt (fun α => deriv (fun β => ∏ i, smoothMaximumBetaCDF (t i + α * v i + β * u i)) 0)
      (betaCDFProductMixedSecond t u v) 0 := by
  have hInner (a : ℝ) : (deriv (fun β => ∏ i, smoothMaximumBetaCDF (t i + a * v i + β * u i)) 0) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, smoothMaximumBetaCDF (t j + a * v j)) *
        (smoothMaximumBetaCDFFirst (t i + a * v i) * u i) := by
    have h := HasDerivAt.finset_prod (u := (Finset.univ : Finset ι))
      (fun i _ => betaCDF_line_hasDerivAt (t i + a * v i) (u i) 0)
    simpa only [zero_mul, add_zero, smul_eq_mul] using h.deriv
  simp_rw [hInner]
  unfold betaCDFProductMixedSecond
  apply HasDerivAt.sum
  intro i _
  have hP := HasDerivAt.finset_prod (u := Finset.univ.erase i) (fun j _ => betaCDF_line_hasDerivAt (t j) (v j) 0)
  have hF := (betaCDFFirst_line_hasDerivAt (t i) (v i) 0).mul_const (u i)
  have h := hP.mul hF
  convert h using 1
  simp only [zero_mul, add_zero, smul_eq_mul, Finset.sum_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The mixed directional derivative of the beta CDF product satisfies a
dimension-independent `ℓ₃` bound. -/
theorem betaCDFProduct_mixedSecond_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v : ι → ℝ) :
    |betaCDFProductMixedSecond t u v| ≤
      (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) * (manyGroupL3 u * manyGroupL3 v) := by
  apply le_trans _ (betaCDFProductHessianMajorant_le t u v)
  let r (i : ι) := smoothMaximumBetaCDF (t i)
  let d₁ (i : ι) := smoothMaximumBetaCDFFirst (t i)
  let d₂ (i : ι) := smoothMaximumBetaCDFSecond (t i)
  have hProd (s : Finset ι) : 0 ≤ ∏ i ∈ s, r i :=
    Finset.prod_nonneg fun i _ => (smoothMaximumBetaCDF_mem_Icc (t i)).1
  have hErase (i : ι) : (Finset.univ : Finset ι).erase i = Finset.univ \ {i} :=
    (Finset.sdiff_singleton_eq_erase i _).symm
  have hErase₂ (i j : ι) : (Finset.univ.erase i).erase j = Finset.univ \ {i, j} := by
    ext x
    simp [and_comm]
  unfold cdfProductHessianMajorant
  rw [← Finset.sum_add_distrib]
  unfold betaCDFProductMixedSecond
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hErase]
    change |(∏ j ∈ Finset.univ \ {i}, r j) * ((d₂ i * v i) * u i)| ≤ _
    simp only [abs_mul, abs_of_nonneg (hProd _)]
    dsimp only [r, d₂]
    apply le_of_eq
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hErase i]
    apply Finset.sum_le_sum
    intro j _
    rw [← hErase i, hErase₂]
    change |(∏ l ∈ Finset.univ \ {i, j}, r l) * ((d₁ j * v j) * (d₁ i * u i))| ≤ _
    simp only [abs_mul, abs_of_nonneg (hProd _)]
    dsimp only [r, d₁]
    rw [mul_comm (|smoothMaximumBetaCDFFirst (t j)| * |v j|)]

end ModerateDeviations
