import ModerateDeviations.MixtureTransfer
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Occupancy estimates for the equal-weight mixture comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

/-- An iid sample visits a measurable set with the exact Bernoulli occupancy probability. -/
theorem copyMeasure_real_hit {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (n : ℕ) {A : Set E} (hA : MeasurableSet A) :
    (copyMeasure n P).real {y | ∃ i, y i ∈ A} = 1 - (1 - P.real A) ^ n := by
  let H : Set (Fin n → E) := {y | ∃ i, y i ∈ A}
  have hH : MeasurableSet H := by
    simpa only [H, Set.setOf_exists] using MeasurableSet.iUnion
      (fun i : Fin n => (measurable_pi_apply i) hA)
  have hHcompl : Hᶜ = {y | ∀ i, y i ∈ Aᶜ} := by
    ext y
    simp [H]
  have hSurvival := copy_survival_probability n P measurable_id hA.compl
  simp only [id_eq, Set.preimage_id, compl_compl] at hSurvival
  rw [← hHcompl, measureReal_compl hH, measureReal_univ_eq_one] at hSurvival
  change (copyMeasure n P).real H = _
  linarith only [hSurvival]

/-- If the probability of a hit is at most a half, its expected count is
at most twice that probability. This is the occupancy inequality in MSP (13). -/
theorem bernoulli_expectedCount_le_twice_hit {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ)
    (hSmall : 1 - (1 - p) ^ n ≤ 1 / 2) : (n : ℝ) * p ≤ 2 * (1 - (1 - p) ^ n) := by
  let a := 1 - p
  have ha : 0 ≤ a := sub_nonneg.mpr hp₁
  have ha₁ : a ≤ 1 := by unfold a; linarith only [hp]
  have hLower (k : ℕ) : ((k : ℝ) * p) * a ^ k ≤ 1 - a ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hNext : a ^ (k + 1) ≤ a ^ k := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg ha _) ha₁
      calc
        ((k.succ : ℝ) * p) * a ^ (k + 1) ≤ ((k.succ : ℝ) * p) * a ^ k :=
          mul_le_mul_of_nonneg_left hNext (mul_nonneg (Nat.cast_nonneg _) hp)
        _ = ((k : ℝ) * p) * a ^ k + p * a ^ k := by rw [Nat.cast_succ]; ring
        _ ≤ 1 - a ^ k + p * a ^ k := add_le_add_right ih _
        _ = 1 - a ^ (k + 1) := by rw [pow_succ]; unfold a; ring
  have hSurv : (1 / 2 : ℝ) ≤ a ^ n := by
    change 1 - a ^ n ≤ 1 / 2 at hSmall
    linarith only [hSmall]
  have h := (mul_le_mul_of_nonneg_left hSurv (mul_nonneg (Nat.cast_nonneg _) hp)).trans (hLower n)
  change (n : ℝ) * p * (1 / 2) ≤ 1 - (1 - p) ^ n at h
  linarith only [h]

/-- The average of the real probabilities of a mixture event is its
probability under the mixture. -/
theorem equalWeightMixture_real_apply {E : Type*} [MeasurableSpace E] {n : ℕ}
    (P : Fin n → Measure E) [∀ i, IsProbabilityMeasure (P i)] (A : Set E) :
    (equalWeightMixture P).real A = (n : ℝ)⁻¹ * ∑ i, (P i).real A := by
  simp only [measureReal_def, equalWeightMixture_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top (P i) A)]

/-- A rare truncation event for the iid mixture controls the probability
of discarding any original observation. Independence of the original
observations is unnecessary for this part. -/
theorem measureReal_any_mem_le_twice_mixture_real_hit {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i))
    {A : Set E} (hA : MeasurableSet A) :
    let P := equalWeightMixture (fun i => μ.map (X i))
    let b := (copyMeasure n P).real {y | ∃ i, y i ∈ A}
    b ≤ 1 / 2 → μ.real {ω | ∃ i, X i ω ∈ A} ≤ 2 * b := by
  letI : ∀ i : Fin n, IsProbabilityMeasure (μ.map (X i)) :=
    fun i => isProbabilityMeasure_map (hX i).aemeasurable
  let P := equalWeightMixture (fun i => μ.map (X i))
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  let b := (copyMeasure n P).real {y | ∃ i, y i ∈ A}
  dsimp only
  intro hSmall
  have hb : b = 1 - (1 - P.real A) ^ n := copyMeasure_real_hit P n hA
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hSum : (∑ i, μ.real (X i ⁻¹' A)) = (n : ℝ) * P.real A := by
    unfold P
    rw [equalWeightMixture_real_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    exact Finset.sum_congr rfl (fun i _ => (map_measureReal_apply (hX i) hA).symm)
  have hEvent : {ω | ∃ i, X i ω ∈ A} = ⋃ i, X i ⁻¹' A := by
    ext ω
    simp
  change b ≤ (1 / 2 : ℝ) at hSmall
  rw [hEvent]
  calc
    _ ≤ ∑ i, μ.real (X i ⁻¹' A) := measureReal_iUnion_fintype_le _
    _ = _ := hSum
    _ ≤ 2 * b := by
      rw [hb]
      exact bernoulli_expectedCount_le_twice_hit measureReal_nonneg measureReal_le_one n (hb ▸ hSmall)

private def unvisitedLabelCount {n : ℕ} (y : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun j => ∀ i, y i ≠ j)).card

private theorem unvisitedLabelCount_add_image_card {n : ℕ} (y : Fin n → Fin n) :
    unvisitedLabelCount y + (Finset.univ.image y).card = n := by
  have h : (Finset.univ.filter (fun j => ∀ i, y i ≠ j)) = (Finset.univ.image y)ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_image]
    simp
  rw [unvisitedLabelCount, h, Finset.card_compl, Fintype.card_fin]
  exact Nat.sub_add_cancel (by simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.image y))

/-- A uniform sequence visits strictly more than half its labels with fixed
positive probability. This supplies the occupancy input in Pruss, Lemma 3. -/
theorem uniform_label_occupancy {n : ℕ} [NeZero n] :
    let μ : Measure (Fin n) := uniformOn Set.univ
    1 - 2 * Real.exp (-1) ≤ (copyMeasure n μ).real
      {y | (n : ℝ) / 2 < ((Finset.univ.image y).card : ℝ)} := by
  classical
  let μ : Measure (Fin n) := uniformOn Set.univ
  letI : IsProbabilityMeasure μ := uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  let ν := copyMeasure n μ
  let F : (Fin n → Fin n) → ℝ := fun y => unvisitedLabelCount y
  let A (j : Fin n) : Set (Fin n → Fin n) := {y | ∀ i, y i ≠ j}
  let f (j : Fin n) := (A j).indicator (fun _ => (1 : ℝ))
  have hSingleton (j : Fin n) : μ.real {j} = 1 / (n : ℝ) := by
    unfold μ
    simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have hSurvive (j : Fin n) : ν.real (A j) = (1 - 1 / (n : ℝ)) ^ n := by
    have h := copy_survival_probability n μ measurable_id (measurableSet_singleton j).compl
    simpa only [ν, A, id_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Set.preimage_id,
      compl_compl, hSingleton j] using h
  have hA (j : Fin n) : MeasurableSet (A j) := MeasurableSet.of_discrete
  have hInt (j : Fin n) : Integrable (f j) ν := (integrable_const _).indicator (hA j)
  have hF (y : Fin n → Fin n) : F y = ∑ j, f j y := by
    simp only [F, f, A, Set.indicator_apply, Set.mem_setOf_eq, unvisitedLabelCount]
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hIntF : Integrable F ν := by
    rw [show F = fun y => ∑ j, f j y from funext hF]
    exact integrable_finset_sum _ (fun j _ => hInt j)
  have hMean : (∫ y, F y ∂ν) = (n : ℝ) * ((1 - 1 / (n : ℝ)) ^ n) := by
    simp_rw [hF]
    rw [integral_finset_sum _ (fun j _ => hInt j)]
    have hOne (j : Fin n) : (∫ y, f j y ∂ν) = ν.real (A j) := by
      simp [f, integral_indicator (hA j), setIntegral_const, smul_eq_mul]
    simp_rw [hOne, hSurvive]
    simp [nsmul_eq_mul]
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hp : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
    have hp₀ : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa using hn₁))
    have hp₁ : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      simpa only [neg_add_eq_sub, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (n : ℝ)))
    calc
      _ ≤ (Real.exp (-(1 / (n : ℝ)))) ^ n := pow_le_pow_left₀ hp₀ hp₁ _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hn.ne']
  have hMark := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (ae_of_all _ (fun y => show 0 ≤ F y from Nat.cast_nonneg _)) hIntF ((n : ℝ) / 2)
  have hBad : ν.real {y | (n : ℝ) / 2 ≤ F y} ≤ 2 * Real.exp (-1) := by
    have hh := hMark.trans (hMean.le.trans (mul_le_mul_of_nonneg_left hp hn.le))
    calc
      _ ≤ ((n : ℝ) * Real.exp (-1)) / ((n : ℝ) / 2) :=
        (le_div_iff₀ (half_pos hn)).mpr (by rwa [mul_comm])
      _ = _ := by field_simp [hn.ne']; ring
  have hMeas : MeasurableSet {y | (n : ℝ) / 2 ≤ F y} := MeasurableSet.of_discrete
  have hGood : ({y | (n : ℝ) / 2 ≤ F y} : Set (Fin n → Fin n))ᶜ ⊆
      {y | (n : ℝ) / 2 < ((Finset.univ.image y).card : ℝ)} := by
    intro y hy
    have hLt : F y < (n : ℝ) / 2 := lt_of_not_ge hy
    have hCard : F y + ((Finset.univ.image y).card : ℝ) = n := by
      unfold F
      exact_mod_cast unvisitedLabelCount_add_image_card y
    change (n : ℝ) / 2 < ((Finset.univ.image y).card : ℝ)
    linarith only [hLt, hCard]
  change 1 - 2 * Real.exp (-1) ≤ ν.real _
  refine le_trans ?_ (measureReal_mono hGood)
  rw [measureReal_compl hMeas, measureReal_univ_eq_one]
  exact sub_le_sub_left hBad _

theorem uniform_label_occupancy_constant_pos : 0 < 1 - 2 * Real.exp (-1) := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply sub_pos.mpr
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  simpa only [one_mul, one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)

end

end ModerateDeviations
