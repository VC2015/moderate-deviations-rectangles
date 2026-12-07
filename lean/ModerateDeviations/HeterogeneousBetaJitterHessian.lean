import Mathlib.Analysis.Calculus.ParametricIntegral
import ModerateDeviations.HeterogeneousBetaHessian

/-! Integrating the beta CDF product to obtain the jittered maximum. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Filter Set RectangleCLT
open scoped BigOperators Topology

def betaJitteredMaximumValue {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (s : ℝ) (u : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => z i + s * u i)

/-- The expectation of the exact maximum after adding independent beta
noise of scale `s`. -/
def betaJitteredMaximum {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (s : ℝ) : ℝ :=
  ∫ u, betaJitteredMaximumValue z s u ∂smoothMaximumBetaProduct ι

private theorem measurable_betaJitteredMaximumValue {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (s : ℝ) : Measurable (betaJitteredMaximumValue z s) := by
  have hf (i : ι) : Measurable (fun u : ι → ℝ => z i + s * u i) :=
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have h := Finset.measurable_sup' Finset.univ_nonempty (fun (i : ι) _ => hf i)
  convert h using 1
  funext x
  simp only [betaJitteredMaximumValue, Finset.sup'_apply]

private theorem betaJitteredMaximumValue_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (z u : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (hu : ∀ i, u i ∈ Set.Icc 0 1) :
    let m := Finset.univ.sup' Finset.univ_nonempty z
    m ≤ betaJitteredMaximumValue z s u ∧ betaJitteredMaximumValue z s u ≤ m + s := by
  intro m
  constructor
  · apply Finset.sup'_le Finset.univ_nonempty
    intro i hi
    exact (le_add_of_nonneg_right (mul_nonneg hs (hu i).1)).trans
      (Finset.le_sup' (fun j => z j + s * u j) hi)
  · apply Finset.sup'_le Finset.univ_nonempty
    intro i hi
    have h : s * u i ≤ s := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu i).2 hs
    exact add_le_add (Finset.le_sup' z hi) h

theorem integrable_betaJitteredMaximumValue {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) : Integrable (betaJitteredMaximumValue z s) (smoothMaximumBetaProduct ι) := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  refine (integrable_const (|m| + s)).mono' (measurable_betaJitteredMaximumValue z s).aestronglyMeasurable ?_
  filter_upwards [smoothMaximumBetaProduct_ae_mem ι] with u hu
  obtain ⟨hl, hu⟩ := betaJitteredMaximumValue_bounds z u hs hu
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨by linarith only [hl, neg_abs_le m, hs], by linarith only [hu, le_abs_self m]⟩

/-- On any interval containing the possible jittered maxima, their
expectation equals the upper endpoint minus the integral of their CDF. -/
theorem betaJitteredMaximum_eq_sub_integral_cdf {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) {s a b : ℝ} (hs : 0 < s)
    (ha : a ≤ Finset.univ.sup' Finset.univ_nonempty z)
    (hb : Finset.univ.sup' Finset.univ_nonempty z + s ≤ b) :
    betaJitteredMaximum z s = b - ∫ x in Set.Icc a b, ∏ i, smoothMaximumBetaCDF ((x - z i) / s) := by
  let μ := smoothMaximumBetaProduct ι
  let ν := volume.restrict (Set.Icc a b)
  let m := betaJitteredMaximumValue z s
  let E := {p : (ι → ℝ) × ℝ | m p.1 ≤ p.2}
  let F : (ι → ℝ) × ℝ → ℝ := E.indicator 1
  have hm : Measurable m := measurable_betaJitteredMaximumValue z s
  have hE : MeasurableSet E := measurableSet_le (hm.comp measurable_fst) measurable_snd
  have hF : Integrable F (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hE
  have hL : ∀ᵐ u ∂μ, (∫ x, F (u, x) ∂ν) = b - m u := by
    filter_upwards [smoothMaximumBetaProduct_ae_mem ι] with u hu
    obtain ⟨hl, hr⟩ := betaJitteredMaximumValue_bounds z u hs.le hu
    have huL : a ≤ m u := ha.trans hl
    have huR : m u ≤ b := hr.trans hb
    have hEq : (fun x => F (u, x)) = (Set.Ici (m u)).indicator (1 : ℝ → ℝ) := rfl
    have hSet : Set.Ici (m u) ∩ Set.Icc a b = Set.Icc (m u) b := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, huL.trans h.1, h.2⟩⟩
    rw [hEq, integral_indicator_one measurableSet_Ici, measureReal_def,
      Measure.restrict_apply measurableSet_Ici, hSet, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huR)]
  have hR (x : ℝ) : (∫ u, F (u, x) ∂μ) = ∏ i, smoothMaximumBetaCDF ((x - z i) / s) := by
    have hEq : (fun u => F (u, x)) = {u | m u ≤ x}.indicator (1 : (ι → ℝ) → ℝ) := rfl
    rw [hEq, integral_indicator_one (measurableSet_le hm measurable_const), measureReal_def]
    exact betaJitteredMaximum_cdf_eq_product z hs x
  have h := (integral_prod F hF).symm.trans (integral_prod_symm F hF)
  simp_rw [hR] at h
  rw [integral_congr_ae hL, integral_sub (integrable_const b) (integrable_betaJitteredMaximumValue z hs.le),
    integral_const, measureReal_univ_eq_one, one_smul] at h
  change (∫ u, m u ∂μ) = _
  linarith only [h]

theorem measurable_betaCDF : Measurable smoothMaximumBetaCDF :=
  (continuous_iff_continuousAt.mpr fun x => (smoothMaximumBetaCDF_hasDerivAt x).continuousAt).measurable

private theorem measurable_betaCDFFirst : Measurable smoothMaximumBetaCDFFirst :=
  (continuous_iff_continuousAt.mpr fun x => (smoothMaximumBetaCDFFirst_hasDerivAt x).continuousAt).measurable

private theorem measurable_betaCDFSecond : Measurable smoothMaximumBetaCDFSecond := by
  have h : Continuous (fun t : ℝ => 420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)) := by fun_prop
  exact h.measurable.ite measurableSet_Icc measurable_const

def betaCDFProductFirst {ι : Type*} [Fintype ι] [DecidableEq ι] (t u : ι → ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, smoothMaximumBetaCDF (t j)) *
    (smoothMaximumBetaCDFFirst (t i) * u i)

theorem betaCDFProduct_line_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u : ι → ℝ) (b : ℝ) : HasDerivAt
      (fun β => ∏ i, smoothMaximumBetaCDF (t i + β * u i))
      (betaCDFProductFirst (fun i => t i + b * u i) u) b := by
  have h (i : ι) : HasDerivAt (fun β => t i + β * u i) (u i) b := by
    simpa only [one_mul] using ((hasDerivAt_id b).mul_const (u i)).const_add (t i)
  simpa only [betaCDFProductFirst, smul_eq_mul] using
    HasDerivAt.finset_prod (u := (Finset.univ : Finset ι)) (fun i _ =>
      (smoothMaximumBetaCDF_hasDerivAt (t i + b * u i)).comp b (h i))

theorem betaCDFProductFirst_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u : ι → ℝ) : |betaCDFProductFirst t u| ≤ 140 * ∑ i, |u i| := by
  have hf (i : ι) : |smoothMaximumBetaCDFFirst (t i)| ≤ 140 :=
    (smoothMaximumBetaCDFFirst_survival_le (t i)).trans (mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one (sub_nonneg.mpr (smoothMaximumBetaCDF_mem_Icc _).2)
      (sub_le_self _ (smoothMaximumBetaCDF_mem_Icc _).1) (by norm_num)))
  unfold betaCDFProductFirst
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, smoothMaximumBetaCDF (t j) :=
    Finset.prod_nonneg fun j _ => (smoothMaximumBetaCDF_mem_Icc _).1
  have hP₁ : (∏ j ∈ Finset.univ.erase i, smoothMaximumBetaCDF (t j)) ≤ 1 :=
    Finset.prod_le_one (fun j _ => (smoothMaximumBetaCDF_mem_Icc _).1) (fun j _ => (smoothMaximumBetaCDF_mem_Icc _).2)
  rw [abs_mul, abs_mul, abs_of_nonneg hP]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hP₁).trans
    (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _))

private theorem betaCDFProductFirst_line_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v : ι → ℝ) (a : ℝ) : HasDerivAt (fun α => betaCDFProductFirst (fun i => t i + α * v i) u)
      (betaCDFProductMixedSecond (fun i => t i + a * v i) u v) a := by
  have hShift : HasDerivAt (fun α : ℝ => α - a) 1 a := (hasDerivAt_id a).sub_const a
  have hB := betaCDFProduct_mixedSecond_hasDerivAt (fun i => t i + a * v i) u v
  have hComp := hB.comp_of_eq a hShift (sub_self a).symm
  have hEq (α : ℝ) : (deriv (fun β => ∏ i, smoothMaximumBetaCDF
      (t i + a * v i + (α - a) * v i + β * u i)) 0) =
      betaCDFProductFirst (fun i => t i + α * v i) u := by
    have hh : (fun β => ∏ i, smoothMaximumBetaCDF (t i + a * v i + (α - a) * v i + β * u i)) =
        fun β => ∏ i, smoothMaximumBetaCDF (t i + α * v i + β * u i) := by
      funext β
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    rw [hh, (betaCDFProduct_line_hasDerivAt (fun i => t i + α * v i) u 0).deriv]
    simp only [zero_mul, add_zero]
  change HasDerivAt (fun α => deriv (fun β => ∏ i, smoothMaximumBetaCDF
    (t i + a * v i + (α - a) * v i + β * u i)) 0)
      (betaCDFProductMixedSecond (fun i => t i + a * v i) u v * 1) a at hComp
  simpa only [mul_one, hEq] using hComp

theorem measurable_betaCDFProductFirst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ → ι → ℝ) (ht : ∀ i, Measurable (fun x => t x i)) (u : ι → ℝ) :
    Measurable (fun x => betaCDFProductFirst (t x) u) :=
  Finset.measurable_sum _ fun i _ => (Finset.measurable_prod _ fun j _ => measurable_betaCDF.comp (ht j)).mul
    ((measurable_betaCDFFirst.comp (ht i)).mul measurable_const)

theorem measurable_betaCDFProductMixedSecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ → ι → ℝ) (ht : ∀ i, Measurable (fun x => t x i)) (u v : ι → ℝ) :
    Measurable (fun x => betaCDFProductMixedSecond (t x) u v) := by
  unfold betaCDFProductMixedSecond
  have hProd (S : Finset ι) : Measurable (fun x => ∏ j ∈ S, smoothMaximumBetaCDF (t x j)) :=
    Finset.measurable_prod _ fun j _ => measurable_betaCDF.comp (ht j)
  apply Finset.measurable_sum
  intro i _
  refine ((hProd _).mul (((measurable_betaCDFSecond.comp (ht i)).mul measurable_const).mul measurable_const)).add ?_
  apply Finset.measurable_sum
  intro j _
  exact (hProd _).mul (((measurable_betaCDFFirst.comp (ht j)).mul measurable_const).mul
    ((measurable_betaCDFFirst.comp (ht i)).mul measurable_const))

/-- The mixed derivative of the beta CDF product may be integrated over
a finite interval. The derivative of the integral is the integral of the
exact mixed product derivative. -/
theorem betaCDFProduct_interval_integral_mixedSecond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ → ι → ℝ) (ht : ∀ i, Measurable (fun x => t x i)) (u v : ι → ℝ) (a b : ℝ) :
    HasDerivAt (fun α => deriv (fun β => ∫ x in Set.Icc a b,
        ∏ i, smoothMaximumBetaCDF (t x i + α * v i + β * u i)) 0)
      (∫ x in Set.Icc a b, betaCDFProductMixedSecond (t x) u v) 0 := by
  let ν := volume.restrict (Set.Icc a b)
  let G (α β x : ℝ) := ∏ i, smoothMaximumBetaCDF (t x i + α * v i + β * u i)
  let D (α β x : ℝ) := betaCDFProductFirst (fun i => t x i + α * v i + β * u i) u
  let H (α x : ℝ) := betaCDFProductMixedSecond (fun i => t x i + α * v i) u v
  have hG (α β : ℝ) : Measurable (G α β) :=
    Finset.measurable_prod _ fun i _ => measurable_betaCDF.comp ((ht i).add_const _ |>.add_const _)
  have hD (α β : ℝ) : Measurable (D α β) := measurable_betaCDFProductFirst _
    (fun i => (ht i).add_const _ |>.add_const _) u
  have hH (α : ℝ) : Measurable (H α) := measurable_betaCDFProductMixedSecond _ (fun i => (ht i).add_const _) u v
  have hIG (α β : ℝ) : Integrable (G α β) ν := (integrable_const (1 : ℝ)).mono'
    (hG α β).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (smoothMaximumBetaCDF_mem_Icc _).1)]
      exact Finset.prod_le_one (fun i _ => (smoothMaximumBetaCDF_mem_Icc _).1)
        (fun i _ => (smoothMaximumBetaCDF_mem_Icc _).2))
  have hDNorm (α β x : ℝ) : ‖D α β x‖ ≤ 140 * ∑ i, |u i| := by
    rw [Real.norm_eq_abs]
    exact betaCDFProductFirst_abs_le _ _
  have hID (α β : ℝ) : Integrable (D α β) ν := (integrable_const _).mono'
    (hD α β).aestronglyMeasurable (ae_of_all _ (hDNorm α β))
  have hGD (α β x : ℝ) : HasDerivAt (fun β => G α β x) (D α β x) β :=
    betaCDFProduct_line_hasDerivAt (fun i => t x i + α * v i) u β
  have hDH (α x : ℝ) : HasDerivAt (fun α => D α 0 x) (H α x) α := by
    simpa only [D, H, zero_mul, add_zero] using betaCDFProductFirst_line_hasDerivAt (t x) u v α
  have hInner (α : ℝ) : (deriv (fun β => ∫ x, G α β x ∂ν) 0) = ∫ x, D α 0 x ∂ν := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (ε := 1)
      (bound := fun _ => 140 * ∑ i, |u i|) (by norm_num) (Eventually.of_forall fun β => (hG α β).aestronglyMeasurable)
      (hIG α 0) (hD α 0).aestronglyMeasurable
      (ae_of_all _ fun x β _ => hDNorm α β x) (integrable_const _)
      (ae_of_all _ fun x β _ => hGD α β x)).2.deriv
  change HasDerivAt (fun α => deriv (fun β => ∫ x, G α β x ∂ν) 0) _ 0
  simp_rw [hInner]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (ε := 1)
    (bound := fun _ => (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) * (manyGroupL3 u * manyGroupL3 v))
    (by norm_num) (Eventually.of_forall fun α => (hD α 0).aestronglyMeasurable)
    (hID 0 0) (hH 0).aestronglyMeasurable
    (ae_of_all _ fun x α _ => by rw [Real.norm_eq_abs]; exact betaCDFProduct_mixedSecond_abs_le _ _ _)
    (integrable_const _) (ae_of_all _ fun x α _ => hDH α x)).2
  simpa only [H, zero_mul, add_zero] using h

private theorem betaCDF_derivatives_eq_zero_of_nonpos {t : ℝ} (h : t ≤ 0) :
    smoothMaximumBetaCDFFirst t = 0 ∧ smoothMaximumBetaCDFSecond t = 0 := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · obtain rfl : t = 0 := le_antisymm h ht.1
    norm_num [smoothMaximumBetaCDFFirst, smoothMaximumBetaCDFSecond, smoothMaximumBetaDensity]
  · simp only [smoothMaximumBetaCDFFirst, smoothMaximumBetaCDFSecond, if_neg ht, and_self]

private theorem betaCDF_derivatives_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) :
    smoothMaximumBetaCDFFirst t = 0 ∧ smoothMaximumBetaCDFSecond t = 0 := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · obtain rfl : t = 1 := le_antisymm ht.2 h
    norm_num [smoothMaximumBetaCDFFirst, smoothMaximumBetaCDFSecond, smoothMaximumBetaDensity]
  · simp only [smoothMaximumBetaCDFFirst, smoothMaximumBetaCDFSecond, if_neg ht, and_self]

theorem betaCDFProductMixedSecond_eq_zero_of_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v : ι → ℝ) (i : ι) (hi : t i ≤ 0) : betaCDFProductMixedSecond t u v = 0 := by
  have hr := smoothMaximumBetaCDF_eq_zero_of_nonpos hi
  have ⟨hd₁, hd₂⟩ := betaCDF_derivatives_eq_zero_of_nonpos hi
  unfold betaCDFProductMixedSecond
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [hd₁, hd₂, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · have hP : (∏ l ∈ Finset.univ.erase j, smoothMaximumBetaCDF (t l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ i⟩) hr
    rw [hP, zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp only [hd₁, zero_mul, mul_zero]
    · have hP' : (∏ l ∈ (Finset.univ.erase j).erase k, smoothMaximumBetaCDF (t l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk,
          Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ i⟩⟩) hr
      simp only [hP', zero_mul]

theorem betaCDFProductMixedSecond_eq_zero_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u v : ι → ℝ) (h : ∀ i, 1 ≤ t i) : betaCDFProductMixedSecond t u v = 0 := by
  have hd₁ (i : ι) := (betaCDF_derivatives_eq_zero_of_one_le (h i)).1
  have hd₂ (i : ι) := (betaCDF_derivatives_eq_zero_of_one_le (h i)).2
  simp only [betaCDFProductMixedSecond, hd₁, hd₂, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

theorem manyGroupL3_const_mul {ι : Type*} [Fintype ι] (k : ℝ) (u : ι → ℝ) :
    manyGroupL3 (fun i => k * u i) = |k| * manyGroupL3 u := by
  unfold manyGroupL3
  simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg k),
    show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]

private theorem betaCDFProductMixedSecond_level_eq_zero_off_interval {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (z u v : ι → ℝ) {s x : ℝ} (hs : 0 < s)
    (hx : x ∉ Set.Icc (Finset.univ.sup' Finset.univ_nonempty z)
      (Finset.univ.sup' Finset.univ_nonempty z + s)) :
    betaCDFProductMixedSecond (fun i => (x - z i) / s) u v = 0 := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  by_cases hLow : x < m
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
    rw [show m = z i from hi] at hLow
    exact betaCDFProductMixedSecond_eq_zero_of_nonpos _ u v i (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hLow.le) hs.le)
  · have hHigh : m + s < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt hLow, h⟩)
    apply betaCDFProductMixedSecond_eq_zero_of_one_le
    intro i
    apply (le_div_iff₀ hs).mpr
    have h : z i ≤ m := Finset.le_sup' z (Finset.mem_univ i)
    linarith only [h, hHigh]

set_option maxHeartbeats 600000 in
/-- Integrating the mixed CDF derivative over any interval containing the
support of the jittered maximum costs only the jitter width. -/
theorem betaCDFProduct_integralHessian_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (z u v : ι → ℝ) {s a b : ℝ} (hs : 0 < s)
    (ha : a ≤ Finset.univ.sup' Finset.univ_nonempty z)
    (hb : Finset.univ.sup' Finset.univ_nonempty z + s ≤ b) :
    |∫ x in Set.Icc a b, betaCDFProductMixedSecond (fun i => (x - z i) / s)
        (fun i => -u i / s) (fun i => -v i / s)| ≤
      (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / s * (manyGroupL3 u * manyGroupL3 v) := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  let U := fun i => -u i / s
  let V := fun i => -v i / s
  let C := 2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2
  let f (x : ℝ) := betaCDFProductMixedSecond (fun i => (x - z i) / s) U V
  have hRestr : Set.Icc m (m + s) ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hEq : (∫ x in Set.Icc a b, f x) = ∫ x in Set.Icc m (m + s), f x :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc hRestr fun x hx =>
      betaCDFProductMixedSecond_level_eq_zero_off_interval z U V hs hx.2
  have hf : Measurable f := measurable_betaCDFProductMixedSecond _
    (fun i => (measurable_id.sub_const (z i)).div_const s) U V
  have hFBound (x : ℝ) : |f x| ≤ C * (manyGroupL3 U * manyGroupL3 V) :=
    betaCDFProduct_mixedSecond_abs_le (fun i => (x - z i) / s) U V
  have hInt : IntegrableOn (fun x => |f x|) (Set.Icc m (m + s)) volume :=
    (integrable_const (C * (manyGroupL3 U * manyGroupL3 V))).mono'
      hf.abs.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hFBound x)
  have hScale (w : ι → ℝ) : manyGroupL3 (fun i => -w i / s) = manyGroupL3 w / s := by
    have hEq : (fun i => -w i / s) = fun i => (-s⁻¹) * w i := by funext i; ring
    rw [hEq, manyGroupL3_const_mul, abs_neg, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
  change |∫ x in Set.Icc a b, f x| ≤ C / s * (manyGroupL3 u * manyGroupL3 v)
  rw [hEq]
  calc
    _ ≤ ∫ x in Set.Icc m (m + s), |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Icc m (m + s), C * (manyGroupL3 U * manyGroupL3 V) :=
      integral_mono hInt (integrable_const _) hFBound
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hs.le), add_sub_cancel_left,
        smul_eq_mul]
      dsimp only [U, V]
      rw [hScale, hScale]
      field_simp
      ring

set_option maxHeartbeats 600000 in
/-- The expected beta-jittered exact maximum has the dimension-independent
mixed second directional bound in (5.19). -/
theorem betaJitteredMaximum_mixedSecond_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (z u v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ L : ℝ, HasDerivAt (fun α => deriv (fun β =>
      betaJitteredMaximum (fun i => z i + α * v i + β * u i) s) 0) L 0 ∧
      |L| ≤ (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / s *
        (manyGroupL3 u * manyGroupL3 v) := by
  let m := Finset.univ.sup' Finset.univ_nonempty z
  let R := ‖u‖ + ‖v‖
  let a := m - R
  let b := m + s + R
  let T (x : ℝ) (i : ι) := (x - z i) / s
  let U (i : ι) := -u i / s
  let V (i : ι) := -v i / s
  let W (α β : ℝ) (i : ι) := z i + α * v i + β * u i
  let G (α β : ℝ) := ∫ x in Set.Icc a b, ∏ i, smoothMaximumBetaCDF (T x i + α * V i + β * U i)
  let L := -(∫ x in Set.Icc a b, betaCDFProductMixedSecond (T x) U V)
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha : a ≤ m := sub_le_self _ hR
  have hb : m + s ≤ b := le_add_of_nonneg_right hR
  have ht (i : ι) : Measurable (fun x => T x i) := (measurable_id.sub_const _).div_const _
  have hLocal (α β : ℝ) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
      betaJitteredMaximum (W α β) s = b - G α β := by
    have hCoord (i : ι) : |W α β i - z i| ≤ R := by
      rw [show W α β i - z i = α * v i + β * u i by dsimp [W]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
      have hu : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
      have hV : |α| * |v i| ≤ ‖v‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) hα).trans hv
      have hU : |β| * |u i| ≤ ‖u‖ :=
        (mul_le_of_le_one_left (abs_nonneg _) hβ).trans hu
      change _ ≤ ‖u‖ + ‖v‖
      linarith only [hV, hU]
    let n := Finset.univ.sup' Finset.univ_nonempty (W α β)
    have hLower : a ≤ n := by
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
      have hN : W α β i ≤ n := Finset.le_sup' (W α β) hi
      change m - R ≤ n
      rw [show m = z i from he]
      linarith only [hN, (abs_le.mp (hCoord i)).1]
    have hUpper : n + s ≤ b := by
      have hN : n ≤ m + R := Finset.sup'_le Finset.univ_nonempty (W α β) (fun i hi => by
        have hZ : z i ≤ m := Finset.le_sup' z hi
        linarith only [hZ, (abs_le.mp (hCoord i)).2])
      change n + s ≤ m + s + R
      linarith only [hN]
    rw [betaJitteredMaximum_eq_sub_integral_cdf (W α β) hs hLower hUpper]
    unfold G
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => Finset.prod_congr rfl fun i _ => by
      congr 1
      dsimp [T, U, V, W]
      ring
  have hSmall : ∀ᶠ a : ℝ in 𝓝 0, |a| ≤ 1 := by
    have h : ∀ᶠ a : ℝ in 𝓝 0, a ∈ Set.Ioo (-1) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
    exact h.mono fun _ ha => abs_le.mpr ⟨ha.1.le, ha.2.le⟩
  have hEq : (fun α => deriv (fun β => betaJitteredMaximum (W α β) s) 0) =ᶠ[𝓝 0]
      (fun α => -deriv (G α) 0) := by
    filter_upwards [hSmall] with α hα
    have hInner : (fun β => betaJitteredMaximum (W α β) s) =ᶠ[𝓝 0] fun β => b - G α β :=
      hSmall.mono fun β hβ => hLocal α β hα hβ
    exact hInner.deriv_eq.trans (deriv_const_sub b)
  have hDeriv : HasDerivAt (fun α => deriv (G α) 0)
      (∫ x in Set.Icc a b, betaCDFProductMixedSecond (T x) U V) 0 :=
    betaCDFProduct_interval_integral_mixedSecond T ht U V a b
  refine ⟨L, hDeriv.neg.congr_of_eventuallyEq hEq, ?_⟩
  dsimp only [L]
  rw [abs_neg]
  exact betaCDFProduct_integralHessian_abs_le z u v hs ha hb

end ModerateDeviations
