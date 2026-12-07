import ModerateDeviations.HeterogeneousBetaHessian

/-! The mixed third derivative of the beta CDF product. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

private def smoothMaximumBetaCDFSecondPolynomial (t : ℝ) : ℝ :=
  420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)

private def smoothMaximumBetaCDFThirdPolynomial (t : ℝ) : ℝ :=
  840 * t * (1 - t) * ((1 - 2 * t) ^ 2 - t * (1 - t))

/-- The third beta CDF derivative on the support and zero outside it. -/
def smoothMaximumBetaCDFThird (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then smoothMaximumBetaCDFThirdPolynomial t else 0

private theorem smoothMaximumBetaCDFSecondPolynomial_hasDerivAt (t : ℝ) :
    HasDerivAt smoothMaximumBetaCDFSecondPolynomial (smoothMaximumBetaCDFThirdPolynomial t) t := by
  have hL := (((hasDerivAt_id t).pow 2).const_mul 420).mul
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2)
  have hR := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
  convert hL.mul hR using 1
  simp only [smoothMaximumBetaCDFThirdPolynomial, id_eq, Nat.cast_ofNat, mul_one, zero_sub]
  ring

private theorem smoothMaximumBetaCDFSecond_zero_of_nonpos {t : ℝ} (h : t ≤ 0) :
    smoothMaximumBetaCDFSecond t = 0 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · obtain rfl : t = 0 := le_antisymm h ht.1
    norm_num [smoothMaximumBetaCDFSecond]
  · simp only [smoothMaximumBetaCDFSecond, if_neg ht]

private theorem smoothMaximumBetaCDFSecond_zero_of_one_le {t : ℝ} (h : 1 ≤ t) :
    smoothMaximumBetaCDFSecond t = 0 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · obtain rfl : t = 1 := le_antisymm ht.2 h
    norm_num [smoothMaximumBetaCDFSecond]
  · simp only [smoothMaximumBetaCDFSecond, if_neg ht]

/-- The third derivative exists on the whole real line, including at the
two endpoints where the beta density joins its zero extension. -/
theorem smoothMaximumBetaCDFSecond_hasDerivAt (t : ℝ) :
    HasDerivAt smoothMaximumBetaCDFSecond (smoothMaximumBetaCDFThird t) t := by
  have hm : Set.EqOn smoothMaximumBetaCDFSecond smoothMaximumBetaCDFSecondPolynomial (Icc 0 1) :=
    fun _ ht => by simp only [smoothMaximumBetaCDFSecond, if_pos ht, smoothMaximumBetaCDFSecondPolynomial]
  have hl : Set.EqOn smoothMaximumBetaCDFSecond (fun _ => (0 : ℝ)) (Iic 0) :=
    fun _ => smoothMaximumBetaCDFSecond_zero_of_nonpos
  have hr : Set.EqOn smoothMaximumBetaCDFSecond (fun _ => (0 : ℝ)) (Ici 1) :=
    fun _ => smoothMaximumBetaCDFSecond_zero_of_one_le
  by_cases ht₀ : t < 0
  · rw [smoothMaximumBetaCDFThird, if_neg (fun h => (not_le_of_gt ht₀) h.1)]
    have h : ∀ᶠ x in 𝓝 t, x ∈ Iio 0 := Iio_mem_nhds ht₀
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (h.mono fun x hx => hl (show x ∈ Iic 0 from Set.mem_Iic.mpr (le_of_lt hx)))
  by_cases ht₁ : 1 < t
  · rw [smoothMaximumBetaCDFThird, if_neg (fun h => (not_le_of_gt ht₁) h.2)]
    have h : ∀ᶠ x in 𝓝 t, x ∈ Ioi 1 := Ioi_mem_nhds ht₁
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (h.mono fun x hx => hr (show x ∈ Ici 1 from Set.mem_Ici.mpr (le_of_lt hx)))
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩
  rw [smoothMaximumBetaCDFThird, if_pos ht]
  rcases lt_or_eq_of_le ht.1 with hp | rfl
  · rcases lt_or_eq_of_le ht.2 with hq | rfl
    · have h : ∀ᶠ x in 𝓝 t, x ∈ Icc 0 1 := Icc_mem_nhds hp hq
      exact (smoothMaximumBetaCDFSecondPolynomial_hasDerivAt t).congr_of_eventuallyEq
        (h.mono fun _ hx => hm hx)
    · have hL : HasDerivWithinAt smoothMaximumBetaCDFSecond 0 (Icc 0 1) 1 := by
        have h := (smoothMaximumBetaCDFSecondPolynomial_hasDerivAt 1).hasDerivWithinAt
          (s := Icc 0 1)
        simpa only [smoothMaximumBetaCDFThirdPolynomial, sub_self, mul_zero, zero_mul] using
          h.congr_of_mem hm (by norm_num)
      have hR : HasDerivWithinAt smoothMaximumBetaCDFSecond 0 (Ici 1) 1 :=
        (hasDerivAt_const 1 (0 : ℝ)).hasDerivWithinAt.congr_of_mem hr (Set.mem_Ici.mpr le_rfl)
      rw [show smoothMaximumBetaCDFThirdPolynomial 1 = 0 by norm_num [smoothMaximumBetaCDFThirdPolynomial]]
      refine (hL.union hR).hasDerivAt (mem_of_superset (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)) ?_)
      intro x hx
      by_cases h : x ≤ 1
      · exact Or.inl ⟨hx.le, h⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge h))
  · have hL : HasDerivWithinAt smoothMaximumBetaCDFSecond 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem hl (Set.mem_Iic.mpr le_rfl)
    have hR : HasDerivWithinAt smoothMaximumBetaCDFSecond 0 (Icc 0 1) 0 := by
      have h := (smoothMaximumBetaCDFSecondPolynomial_hasDerivAt 0).hasDerivWithinAt
        (s := Icc 0 1)
      simpa only [smoothMaximumBetaCDFThirdPolynomial, mul_zero, zero_mul] using
        h.congr_of_mem hm (by norm_num)
    rw [show smoothMaximumBetaCDFThirdPolynomial 0 = 0 by norm_num [smoothMaximumBetaCDFThirdPolynomial]]
    refine (hL.union hR).hasDerivAt (mem_of_superset (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) ?_)
    intro x hx
    by_cases h : x ≤ 0
    · exact Or.inl h
    · exact Or.inr ⟨(le_of_lt (lt_of_not_ge h)), hx.le⟩

/-- The third derivative is uniformly bounded. The all-repeated-index
term of a mixed `ℓ₃` product estimate needs no survival weight. -/
theorem smoothMaximumBetaCDFThird_abs_le (t : ℝ) : |smoothMaximumBetaCDFThird t| ≤ 1680 := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hT : 0 ≤ t := ht.1
    have hT₁ : t ≤ 1 := ht.2
    have hU : 0 ≤ 1 - t := sub_nonneg.mpr hT₁
    have hU₁ : 1 - t ≤ 1 := sub_le_self _ hT
    have hA : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith only [hT₁], by linarith only [hT]⟩
    have hA₂ : (1 - 2 * t) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hA 2
    have hProd : t * (1 - t) ≤ 1 := mul_le_one₀ hT₁ hU hU₁
    have hProd₀ : 0 ≤ t * (1 - t) := mul_nonneg hT hU
    have hI : |(1 - 2 * t) ^ 2 - t * (1 - t)| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [hProd, sq_nonneg (1 - 2 * t)], by linarith only [hA₂, hProd₀]⟩
    rw [smoothMaximumBetaCDFThird, if_pos ht, smoothMaximumBetaCDFThirdPolynomial,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 840 * t * (1 - t))]
    have hA : 840 * t * (1 - t) ≤ 840 := by
      nlinarith only [mul_le_mul_of_nonneg_left hProd (show (0 : ℝ) ≤ 840 by norm_num)]
    exact (mul_le_mul hA hI (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · rw [smoothMaximumBetaCDFThird, if_neg ht, abs_zero]
    norm_num

private def betaCDFPartialProduct {ι : Type*} (S : Finset ι) (t : ι → ℝ) : ℝ :=
  ∏ j ∈ S, smoothMaximumBetaCDF (t j)

private def betaCDFPartialProductFirst {ι : Type*} [DecidableEq ι] (S : Finset ι) (t w : ι → ℝ) : ℝ :=
  ∑ j ∈ S, betaCDFPartialProduct (S.erase j) t * (smoothMaximumBetaCDFFirst (t j) * w j)

/-- The mixed third derivative of the beta CDF product, obtained by
differentiating the two sums in the Hessian formula. -/
def betaCDFProductMixedThird {ι : Type*} [Fintype ι] [DecidableEq ι] (t u v w : ι → ℝ) : ℝ :=
  ∑ i, (betaCDFPartialProductFirst (Finset.univ.erase i) t w *
      ((smoothMaximumBetaCDFSecond (t i) * v i) * u i) +
    betaCDFPartialProduct (Finset.univ.erase i) t * (((smoothMaximumBetaCDFThird (t i) * w i) * v i) * u i) +
    ∑ j ∈ Finset.univ.erase i,
      (betaCDFPartialProductFirst ((Finset.univ.erase i).erase j) t w *
        ((smoothMaximumBetaCDFFirst (t j) * v j) * (smoothMaximumBetaCDFFirst (t i) * u i)) +
      betaCDFPartialProduct ((Finset.univ.erase i).erase j) t *
        (((smoothMaximumBetaCDFSecond (t j) * w j) * v j) * (smoothMaximumBetaCDFFirst (t i) * u i) +
          (smoothMaximumBetaCDFFirst (t j) * v j) * ((smoothMaximumBetaCDFSecond (t i) * w i) * u i))))

/-- The derivative of the actual mixed second derivative in a third
direction is the corresponding third-order product expansion. -/
theorem betaCDFProductMixedSecond_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v w : ι → ℝ) (a : ℝ) :
    HasDerivAt (fun α => betaCDFProductMixedSecond (fun i => t i + α * w i) u v)
      (betaCDFProductMixedThird (fun i => t i + a * w i) u v w) a := by
  let L (α : ℝ) (i : ι) := t i + α * w i
  have hL (i : ι) : HasDerivAt (fun α => L α i) (w i) a := by
    simpa only [L, one_mul] using ((hasDerivAt_id a).mul_const (w i)).const_add (t i)
  have hP (S : Finset ι) : HasDerivAt (fun α => betaCDFPartialProduct S (L α))
      (betaCDFPartialProductFirst S (L a) w) a := by
    simpa only [betaCDFPartialProductFirst, betaCDFPartialProduct, smul_eq_mul] using
      HasDerivAt.finset_prod (u := S) (fun i _ => (smoothMaximumBetaCDF_hasDerivAt (L a i)).comp a (hL i))
  have hF (i : ι) : HasDerivAt (fun α => smoothMaximumBetaCDFFirst (L α i))
      (smoothMaximumBetaCDFSecond (L a i) * w i) a := by
    simpa only [Function.comp_def] using (smoothMaximumBetaCDFFirst_hasDerivAt (L a i)).comp a (hL i)
  have hS (i : ι) : HasDerivAt (fun α => smoothMaximumBetaCDFSecond (L α i))
      (smoothMaximumBetaCDFThird (L a i) * w i) a := by
    simpa only [Function.comp_def] using (smoothMaximumBetaCDFSecond_hasDerivAt (L a i)).comp a (hL i)
  change HasDerivAt (fun α => betaCDFProductMixedSecond (L α) u v) _ a
  unfold betaCDFProductMixedSecond betaCDFProductMixedThird
  apply HasDerivAt.sum
  intro i _
  apply HasDerivAt.add
  · exact (hP _).mul (((hS i).mul_const (v i)).mul_const (u i))
  · apply HasDerivAt.sum
    intro j _
    exact (hP _).mul (((hF j).mul_const (v j)).mul ((hF i).mul_const (u i)))

private theorem betaCDFPartialProduct_nonneg {ι : Type*} (S : Finset ι) (t : ι → ℝ) :
    0 ≤ betaCDFPartialProduct S t :=
  Finset.prod_nonneg fun i _ => (smoothMaximumBetaCDF_mem_Icc (t i)).1

private theorem betaCDFPartialProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (t : ι → ℝ) {k : ℝ} (hk : ((Finset.univ \ S).card : ℝ) ≤ k) :
    betaCDFPartialProduct S t ≤ Real.exp (k - ∑ i, (1 - smoothMaximumBetaCDF (t i))) := by
  let q (i : ι) := 1 - smoothMaximumBetaCDF (t i)
  have hSplit : (∑ i ∈ Finset.univ \ S, q i) + ∑ i ∈ S, q i = ∑ i, q i :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hBound : (∑ i ∈ Finset.univ \ S, q i) ≤ k := calc
    _ ≤ ∑ _i ∈ Finset.univ \ S, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      sub_le_self _ (smoothMaximumBetaCDF_mem_Icc (t i)).1
    _ ≤ k := by simpa using hk
  calc
    _ ≤ ∏ i ∈ S, Real.exp (-(q i)) := Finset.prod_le_prod
      (fun i _ => (smoothMaximumBetaCDF_mem_Icc (t i)).1) (fun i _ => by
        have h := Real.add_one_le_exp (-(q i))
        dsimp only [q] at h
        linarith only [h])
    _ = Real.exp (-(∑ i ∈ S, q i)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (by change _ ≤ k - ∑ i, q i; linarith only [hSplit, hBound])

private theorem complement_erase_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (i : ι) : (Finset.univ \ S.erase i).card ≤ (Finset.univ \ S).card + 1 := by
  have h : Finset.univ \ S.erase i = insert i (Finset.univ \ S) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [h]
  exact Finset.card_insert_le _ _

private theorem betaCDFPartialProductFirst_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (t w : ι → ℝ) {k : ℝ} (hk : ((Finset.univ \ S).card : ℝ) ≤ k) :
    |betaCDFPartialProductFirst S t w| ≤ Real.exp (k + 1 - ∑ i, (1 - smoothMaximumBetaCDF (t i))) *
      140 * ∑ i, (1 - smoothMaximumBetaCDF (t i)) ^ (2 / 3 : ℝ) * |w i| := by
  let q (i : ι) := 1 - smoothMaximumBetaCDF (t i)
  let C := Real.exp (k + 1 - ∑ i, q i) * 140
  have h₀ (i : ι) : 0 ≤ q i ^ (2 / 3 : ℝ) * |w i| :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc _).2) _) (abs_nonneg _)
  change |betaCDFPartialProductFirst S t w| ≤ C * ∑ i, q i ^ (2 / 3 : ℝ) * |w i|
  unfold betaCDFPartialProductFirst
  calc
    _ ≤ ∑ j ∈ S, |betaCDFPartialProduct (S.erase j) t * (smoothMaximumBetaCDFFirst (t j) * w j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, C * (q j ^ (2 / 3 : ℝ) * |w j|) := by
      apply Finset.sum_le_sum
      intro j _
      have hjCard : ((Finset.univ \ S.erase j).card : ℝ) ≤ k + 1 :=
        (by exact_mod_cast complement_erase_card_le S j :
          ((Finset.univ \ S.erase j).card : ℝ) ≤ ((Finset.univ \ S).card : ℝ) + 1).trans (add_le_add_right hk 1)
      have hP := betaCDFPartialProduct_le (S.erase j) t hjCard
      rw [abs_mul, abs_of_nonneg (betaCDFPartialProduct_nonneg _ _), abs_mul]
      have h := mul_le_mul hP (smoothMaximumBetaCDFFirst_survival_le (t j))
        (abs_nonneg _) (Real.exp_nonneg _)
      have h' := mul_le_mul_of_nonneg_right h (abs_nonneg (w j))
      simpa only [C, q, mul_assoc] using h'
    _ ≤ ∑ i, C * (q i ^ (2 / 3 : ℝ) * |w i|) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (by positivity) (h₀ i))
    _ = _ := by rw [Finset.mul_sum]

private theorem l3_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ manyGroupL3 u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

private theorem weightedSingle_le {ι : Type*} [Fintype ι] (q u : ι → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, q i ^ (2 / 3 : ℝ) * |u i|) ≤ (∑ i, q i) ^ (2 / 3 : ℝ) * manyGroupL3 u := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => q i ^ (2 / 3 : ℝ)) (g := fun i => |u i|) hpq
    (fun i _ => Real.rpow_nonneg (hq i) _) (fun i _ => abs_nonneg _)
  have hPow (i : ι) : (q i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = q i := by
    rw [← Real.rpow_mul (hq i), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  simpa only [hPow, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num, manyGroupL3] using h

private theorem l3_cauchy_aux {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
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

private theorem weightedPair_le {ι : Type*} [Fintype ι] (q u v : ι → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, q i ^ (1 / 3 : ℝ) * (|u i| * |v i|)) ≤
      (∑ i, q i) ^ (1 / 3 : ℝ) * (manyGroupL3 u * manyGroupL3 v) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => q i ^ (1 / 3 : ℝ)) (g := fun i => |u i| * |v i|) hpq
    (fun i _ => Real.rpow_nonneg (hq i) _) (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hPow (i : ι) : (q i ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = q i := by
    rw [← Real.rpow_mul (hq i), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  simp only [hPow, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (l3_cauchy_aux u v)
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hq i) _))

private theorem unweightedTriple_le {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    (∑ i, |w i| * (|u i| * |v i|)) ≤ manyGroupL3 w * (manyGroupL3 u * manyGroupL3 v) := by
  have h := weightedPair_le (fun i => |w i| ^ (3 : ℝ)) u v (fun i => Real.rpow_nonneg (abs_nonneg _) _)
  have hPow (i : ι) : (|w i| ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = |w i| := by
    rw [← Real.rpow_mul (abs_nonneg _), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
  simpa only [hPow, manyGroupL3] using h

set_option maxHeartbeats 500000 in
private theorem betaCDFProductMixedThird_weighted_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v w : ι → ℝ) :
    let q := fun i => 1 - smoothMaximumBetaCDF (t i)
    let S := ∑ i, q i
    let A := fun (x : ι → ℝ) i => q i ^ (2 / 3 : ℝ) * |x i|
    let B := fun (x y : ι → ℝ) i => q i ^ (1 / 3 : ℝ) * (|x i| * |y i|)
    |betaCDFProductMixedThird t u v w| ≤
      (Real.exp (1 - S) * 1680) * (∑ i, |w i| * (|u i| * |v i|)) +
      (Real.exp (2 - S) * (140 * 420)) *
        (((∑ i, A w i) * ∑ i, B u v i) + ((∑ i, A u i) * ∑ j, B v w j) + ((∑ i, B u w i) * ∑ j, A v j)) +
      (Real.exp (3 - S) * 140 ^ 3) * ((∑ k, A w k) * (∑ i, A u i) * ∑ j, A v j) := by
  intro q S A B
  let X := fun (x : ι → ℝ) => ∑ i, A x i
  let E := fun (k : ℝ) => Real.exp (k - S)
  let C₁ := E 1 * 1680
  let C₂ := E 2 * (140 * 420)
  let C₃ := E 3 * 140 ^ 3
  let Z (i : ι) := |w i| * (|u i| * |v i|)
  let D (i : ι) := C₂ * (X w * B u v i) + C₁ * Z i
  let O (i j : ι) := C₃ * (X w * (A u i * A v j)) +
    C₂ * (A u i * B v w j + B u w i * A v j)
  have hA (x : ι → ℝ) (i : ι) : 0 ≤ A x i :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc _).2) _) (abs_nonneg _)
  have hB (x y : ι → ℝ) (i : ι) : 0 ≤ B x y i :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc _).2) _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hX (x : ι → ℝ) : 0 ≤ X x := Finset.sum_nonneg fun i _ => hA x i
  have hE (k : ℝ) : 0 ≤ E k := Real.exp_nonneg _
  have hC₁ (i : ι) : (Finset.univ \ (Finset.univ.erase i)).card ≤ 1 := by
    simpa only [Finset.sdiff_self, Finset.card_empty, zero_add] using complement_erase_card_le Finset.univ i
  have hC₂ (i j : ι) : (Finset.univ \ ((Finset.univ.erase i).erase j)).card ≤ 2 :=
    (complement_erase_card_le (Finset.univ.erase i) j).trans (Nat.add_le_add_right (hC₁ i) 1)
  have hP₁ (i : ι) : betaCDFPartialProduct (Finset.univ.erase i) t ≤ E 1 :=
    betaCDFPartialProduct_le _ _ (by exact_mod_cast hC₁ i)
  have hP₂ (i j : ι) : betaCDFPartialProduct ((Finset.univ.erase i).erase j) t ≤ E 2 :=
    betaCDFPartialProduct_le _ _ (by exact_mod_cast hC₂ i j)
  have hD₁ (i : ι) : |betaCDFPartialProductFirst (Finset.univ.erase i) t w| ≤ E 2 * 140 * X w := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      betaCDFPartialProductFirst_abs_le _ t w (show ((Finset.univ \ Finset.univ.erase i).card : ℝ) ≤ 1 by
        exact_mod_cast hC₁ i)
  have hD₂ (i j : ι) : |betaCDFPartialProductFirst ((Finset.univ.erase i).erase j) t w| ≤ E 3 * 140 * X w := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
      betaCDFPartialProductFirst_abs_le _ t w (show ((Finset.univ \ (Finset.univ.erase i).erase j).card : ℝ) ≤ 2 by
        exact_mod_cast hC₂ i j)
  have hFirst (x : ι → ℝ) (i : ι) : |smoothMaximumBetaCDFFirst (t i) * x i| ≤ 140 * A x i := by
    rw [abs_mul]
    simpa only [A, q, mul_assoc] using
      mul_le_mul_of_nonneg_right (smoothMaximumBetaCDFFirst_survival_le (t i)) (abs_nonneg (x i))
  have hSecond (x y : ι → ℝ) (i : ι) :
      |(smoothMaximumBetaCDFSecond (t i) * x i) * y i| ≤ 420 * B x y i := by
    simp only [abs_mul, mul_assoc]
    simpa only [B, q, mul_assoc] using
      mul_le_mul_of_nonneg_right (smoothMaximumBetaCDFSecond_survival_le (t i))
        (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (y i)))
  have hOffNonneg (i j : ι) : 0 ≤ O i j := by
    unfold O C₂ C₃
    exact add_nonneg (mul_nonneg (mul_nonneg (hE _) (by norm_num))
      (mul_nonneg (hX _) (mul_nonneg (hA _ _) (hA _ _))))
      (mul_nonneg (mul_nonneg (hE _) (by norm_num))
        (add_nonneg (mul_nonneg (hA _ _) (hB _ _ _)) (mul_nonneg (hB _ _ _) (hA _ _))))
  have hMain : |betaCDFProductMixedThird t u v w| ≤ ∑ i, (D i + ∑ j, O i j) := by
    unfold betaCDFProductMixedThird
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have h := mul_le_mul (hD₁ i) (hSecond v u i) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hE _) (by norm_num)) (hX _))
        convert h using 1
        dsimp only [C₂, B]
        ring
      · simp only [abs_mul, abs_of_nonneg (betaCDFPartialProduct_nonneg _ _)]
        have h := mul_le_mul (hP₁ i) (mul_le_mul_of_nonneg_right (smoothMaximumBetaCDFThird_abs_le (t i))
          (show 0 ≤ |w i| * |v i| * |u i| by positivity)) (by positivity) (hE 1)
        convert h using 1 <;> dsimp only [C₁, Z] <;> ring
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hOffNonneg i j))
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul]
        have h := mul_le_mul (hD₂ i j) (mul_le_mul (hFirst v j) (hFirst u i)
          (abs_nonneg _) (mul_nonneg (by norm_num) (hA v j))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (mul_nonneg (hE _) (by norm_num)) (hX _))
        convert h using 1
        dsimp only [C₃]
        ring
      · rw [abs_mul, abs_of_nonneg (betaCDFPartialProduct_nonneg _ _)]
        have hLeft := mul_le_mul (hSecond w v j) (hFirst u i) (abs_nonneg _)
          (mul_nonneg (by norm_num) (hB _ _ _))
        have hRight := mul_le_mul (hFirst v j) (hSecond w u i) (abs_nonneg _)
          (mul_nonneg (by norm_num) (hA _ _))
        rw [← abs_mul] at hLeft hRight
        have hSum := (abs_add_le _ _).trans (add_le_add hLeft hRight)
        have h := mul_le_mul (hP₂ i j) hSum (abs_nonneg _) (hE _)
        convert h using 1
        dsimp only [C₂, B]
        ring
  refine hMain.trans_eq ?_
  change (∑ i, (D i + ∑ j, O i j)) = C₁ * (∑ i, Z i) + C₂ *
    (X w * (∑ i, B u v i) + X u * (∑ j, B v w j) + (∑ i, B u w i) * X v) +
    C₃ * (X w * X u * X v)
  have hInner (i : ι) : (∑ j, O i j) =
      (C₃ * (X w * A u i)) * X v + (C₂ * A u i) * (∑ j, B v w j) + (C₂ * B u w i) * X v := by
    unfold O
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = _ * (∑ j, A v j) + _ * (∑ j, B v w j) + _ * (∑ j, A v j)
    ring
  simp_rw [hInner, D, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  change _ = C₁ * (∑ i, Z i) + C₂ * (X w * (∑ i, B u v i) + (∑ i, A u i) * (∑ j, B v w j) +
    (∑ i, B u w i) * X v) + C₃ * (X w * (∑ i, A u i) * X v)
  ring

/-- A numerical constant for the dimension-independent mixed `ℓ₃`
third-derivative bound on the beta CDF product. -/
def betaCDFProductThirdConstant : ℝ :=
  Real.exp 1 * 1680 + (3 * Real.exp 2) * (140 * 420) + (2 * Real.exp 3) * 140 ^ 3

set_option maxHeartbeats 400000 in
/-- All multiplicity patterns in the mixed third derivative of the beta
CDF product admit a common dimension-independent `ℓ₃` bound. -/
theorem betaCDFProduct_mixedThird_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v w : ι → ℝ) :
    |betaCDFProductMixedThird t u v w| ≤ betaCDFProductThirdConstant *
      (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w) := by
  let q (i : ι) := 1 - smoothMaximumBetaCDF (t i)
  let S := ∑ i, q i
  let X (x : ι → ℝ) := ∑ i, q i ^ (2 / 3 : ℝ) * |x i|
  let Y (x y : ι → ℝ) := ∑ i, q i ^ (1 / 3 : ℝ) * (|x i| * |y i|)
  let N := manyGroupL3 u * manyGroupL3 v * manyGroupL3 w
  have hq (i : ι) : 0 ≤ q i := sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc _).2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hq i
  have hX (x : ι → ℝ) : 0 ≤ X x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hq i) _) (abs_nonneg _)
  have hY (x y : ι → ℝ) : 0 ≤ Y x y := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hq i) _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (l3_nonneg _) (l3_nonneg _)) (l3_nonneg _)
  have hSingle (x : ι → ℝ) : X x ≤ S ^ (2 / 3 : ℝ) * manyGroupL3 x := weightedSingle_le q x hq
  have hPair (x y : ι → ℝ) : Y x y ≤ S ^ (1 / 3 : ℝ) * (manyGroupL3 x * manyGroupL3 y) :=
    weightedPair_le q x y hq
  have hRepeated (x y z : ι → ℝ) : X z * Y x y ≤
      S * (manyGroupL3 x * manyGroupL3 y * manyGroupL3 z) := by
    have h := mul_le_mul (hSingle z) (hPair x y) (hY _ _)
      (mul_nonneg (Real.rpow_nonneg hS _) (l3_nonneg _))
    have hPow : S ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ) = S := by
      rw [← Real.rpow_add_of_nonneg hS (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num : 0 ≤ (1 / 3 : ℝ)),
        show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
    convert h using 1
    rw [show (S ^ (2 / 3 : ℝ) * manyGroupL3 z) * (S ^ (1 / 3 : ℝ) * (manyGroupL3 x * manyGroupL3 y)) =
      (S ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) * (manyGroupL3 x * manyGroupL3 y * manyGroupL3 z) by ring, hPow]
  have hDistinct : X w * X u * X v ≤ S ^ 2 * N := by
    have hOne (x : ι → ℝ) : 0 ≤ S ^ (2 / 3 : ℝ) * manyGroupL3 x :=
      mul_nonneg (Real.rpow_nonneg hS _) (l3_nonneg _)
    have h := mul_le_mul (mul_le_mul (hSingle w) (hSingle u) (hX u) (hOne w)) (hSingle v)
      (hX v) (mul_nonneg (hOne w) (hOne u))
    have hPow : (S ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = S ^ (2 : ℕ) := by
      calc
        _ = S ^ ((2 / 3 : ℝ) * (3 : ℕ)) := (Real.rpow_mul_natCast hS _ _).symm
        _ = S ^ (2 : ℝ) := by norm_num
        _ = S ^ (2 : ℕ) := Real.rpow_natCast S 2
    convert h using 1
    rw [show (S ^ (2 / 3 : ℝ) * manyGroupL3 w) * (S ^ (2 / 3 : ℝ) * manyGroupL3 u) *
        (S ^ (2 / 3 : ℝ) * manyGroupL3 v) = (S ^ (2 / 3 : ℝ)) ^ (3 : ℕ) * N by dsimp only [N]; ring,
      hPow]
  have hT₁ : (∑ i, |w i| * (|u i| * |v i|)) ≤ N := by
    simpa only [N, mul_comm (manyGroupL3 w)] using unweightedTriple_le u v w
  have hT₂ : X w * Y u v + X u * Y v w + Y u w * X v ≤ 3 * (S * N) := by
    have h₁ : X w * Y u v ≤ S * N := hRepeated u v w
    have h₂ := hRepeated v w u
    have h₃ := hRepeated u w v
    rw [mul_comm (Y u w)]
    have hReorder : manyGroupL3 v * manyGroupL3 w * manyGroupL3 u = N := by dsimp only [N]; ring
    have hReorder' : manyGroupL3 u * manyGroupL3 w * manyGroupL3 v = N := by dsimp only [N]; ring
    rw [hReorder] at h₂
    rw [hReorder'] at h₃
    linarith only [h₁, h₂, h₃]
  have hExp₁ : Real.exp (-S) ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hS)
  have hExp₂ : Real.exp (-S) * S ≤ 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), one_mul]
    linarith only [Real.add_one_le_exp S]
  have hExp₃ : Real.exp (-S) * S ^ 2 ≤ 2 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.quadratic_le_exp_of_nonneg hS, hS]
  have h := betaCDFProductMixedThird_weighted_le t u v w
  change |betaCDFProductMixedThird t u v w| ≤ (Real.exp (1 - S) * 1680) * (∑ i, |w i| * (|u i| * |v i|)) +
      (Real.exp (2 - S) * (140 * 420)) * (X w * Y u v + X u * Y v w + Y u w * X v) +
      (Real.exp (3 - S) * 140 ^ 3) * (X w * X u * X v) at h
  have h₁ : (Real.exp (1 - S) * 1680) * (∑ i, |w i| * (|u i| * |v i|)) ≤ Real.exp 1 * 1680 * N := by
    refine (mul_le_mul_of_nonneg_left hT₁ (by positivity)).trans ?_
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    have h := mul_le_mul_of_nonneg_right hExp₁ (show 0 ≤ Real.exp 1 * 1680 * N by positivity)
    convert h using 1 <;> ring
  have h₂ : (Real.exp (2 - S) * (140 * 420)) * (X w * Y u v + X u * Y v w + Y u w * X v) ≤
      (3 * Real.exp 2) * (140 * 420) * N := by
    refine (mul_le_mul_of_nonneg_left hT₂ (by positivity)).trans ?_
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    have h := mul_le_mul_of_nonneg_right hExp₂ (show 0 ≤ (3 * Real.exp 2) * (140 * 420) * N by positivity)
    convert h using 1 <;> ring
  have h₃ : (Real.exp (3 - S) * 140 ^ 3) * (X w * X u * X v) ≤ (2 * Real.exp 3) * 140 ^ 3 * N := by
    refine (mul_le_mul_of_nonneg_left hDistinct (by positivity)).trans ?_
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    have h := mul_le_mul_of_nonneg_right hExp₃ (show 0 ≤ Real.exp 3 * 140 ^ 3 * N by positivity)
    convert h using 1 <;> ring
  refine h.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_)
  unfold betaCDFProductThirdConstant
  change _ = _ * N
  ring

theorem measurable_betaCDFProductMixedThird {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ → ι → ℝ) (ht : ∀ i, Measurable (fun x => t x i)) (u v w : ι → ℝ) :
    Measurable (fun x => betaCDFProductMixedThird (t x) u v w) := by
  have hr : Measurable smoothMaximumBetaCDF :=
    (continuous_iff_continuousAt.mpr fun x => (smoothMaximumBetaCDF_hasDerivAt x).continuousAt).measurable
  have hd₁ : Measurable smoothMaximumBetaCDFFirst :=
    (continuous_iff_continuousAt.mpr fun x => (smoothMaximumBetaCDFFirst_hasDerivAt x).continuousAt).measurable
  have hd₂ : Measurable smoothMaximumBetaCDFSecond :=
    (continuous_iff_continuousAt.mpr fun x => (smoothMaximumBetaCDFSecond_hasDerivAt x).continuousAt).measurable
  have hp₃ : Measurable smoothMaximumBetaCDFThirdPolynomial := by
    unfold smoothMaximumBetaCDFThirdPolynomial
    fun_prop
  have hd₃ : Measurable smoothMaximumBetaCDFThird := hp₃.ite measurableSet_Icc measurable_const
  have hProd (S : Finset ι) : Measurable (fun x => betaCDFPartialProduct S (t x)) :=
    Finset.measurable_prod _ fun j _ => hr.comp (ht j)
  have hDProd (S : Finset ι) : Measurable (fun x => betaCDFPartialProductFirst S (t x) w) :=
    Finset.measurable_sum _ fun j _ => (hProd _).mul ((hd₁.comp (ht j)).mul measurable_const)
  unfold betaCDFProductMixedThird
  apply Finset.measurable_sum
  intro i _
  apply Measurable.add
  · exact ((hDProd _).mul (((hd₂.comp (ht i)).mul measurable_const).mul measurable_const)).add
      ((hProd _).mul ((((hd₃.comp (ht i)).mul measurable_const).mul measurable_const).mul measurable_const))
  · apply Finset.measurable_sum
    intro j _
    have hFi := (hd₁.comp (ht i)).mul (measurable_const : Measurable (fun _ : ℝ => u i))
    have hFj := (hd₁.comp (ht j)).mul (measurable_const : Measurable (fun _ : ℝ => v j))
    have hDi := ((hd₂.comp (ht i)).mul (measurable_const : Measurable (fun _ : ℝ => w i))).mul
      (measurable_const : Measurable (fun _ : ℝ => u i))
    have hDj := ((hd₂.comp (ht j)).mul (measurable_const : Measurable (fun _ : ℝ => w j))).mul
      (measurable_const : Measurable (fun _ : ℝ => v j))
    exact ((hDProd _).mul (hFj.mul hFi)).add ((hProd _).mul ((hDj.mul hFi).add (hFj.mul hDi)))

end ModerateDeviations
