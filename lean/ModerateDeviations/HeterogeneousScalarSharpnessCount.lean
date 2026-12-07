import ModerateDeviations.HeterogeneousScalarSharpnessModel
import ModerateDeviations.SharpnessActivationRademacher
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Activation counts and fair-sign tails in the scalar Bernoulli-shock sample

The activation count and the reflected fair-sign sum are independent. In
particular, the joint tail event factors into an exact binomial mass and a
Rademacher tail, including when the activation count has zero probability.
-/

namespace ModerateDeviations

open MeasureTheory Filter ProbabilityTheory RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology

noncomputable section

private theorem scalarShock_fairBit_map_not :
    (PMF.uniformOfFintype Bool).toMeasure.map Bool.not =
      (PMF.uniformOfFintype Bool).toMeasure := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hPreimage : Bool.not ⁻¹' ({b} : Set Bool) = {!b} := by
    ext a
    cases a <;> cases b <;> simp
  rw [hPreimage,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [PMF.uniformOfFintype_apply]

private theorem scalarShock_reflectedBit_map (n : ℕ) :
    (copyMeasure n (activationPatternLaw 2)).map
      (fun z : Fin n → Fin 2 → Bool => fun i => !(z i 0)) = activationPatternLaw n := by
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  have hRow : MeasurePreserving (fun z : Fin 2 → Bool => !(z 0))
      (activationPatternLaw 2) μ := by
    refine ⟨measurable_of_finite _, ?_⟩
    change (copyMeasure 2 μ).map (Bool.not ∘ fun z : Fin 2 → Bool => z 0) = μ
    rw [← Measure.map_map (measurable_of_finite Bool.not) (measurable_pi_apply 0),
      map_copy_eval 2 μ 0, scalarShock_fairBit_map_not]
  exact (measurePreserving_pi (fun _ : Fin n => activationPatternLaw 2) (fun _ => μ)
    (fun _ => hRow)).map_eq

/-- The count mass multiplies the reflected Rademacher upper tail. -/
theorem scalarShock_reflectedSign_tail_at_count {n : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (k : ℕ) (x : ℝ) :
    (activationSampleLaw n 1 p hp).real
      {s | activationSampleCount s = k ∧
        x < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)} =
      ((n.choose k : ℕ) : ℝ) * p.toReal ^ k * (1 - p.toReal) ^ (n - k) *
        familyRademacherUpperTail n x := by
  let ν := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let η := copyMeasure n (activationPatternLaw 2)
  let split := fun s : Fin n → ActivationRowState 1 =>
    (fun i => (s i).1, fun i => (s i).2)
  let read := fun z : Fin n → Fin 2 → Bool => fun i => !(z i 0)
  let A : Set (Fin n → Bool) := {b | (Finset.univ.filter fun i => b i = true).card = k}
  let E : Set (Fin n → Bool) :=
    {z | x < (1 / Real.sqrt n) * ∑ i, activationSign (z i)}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hMap : (activationSampleLaw n 1 p hp).map split = ν.prod η :=
    (measurePreserving_arrowProdEquivProdArrow Bool (Fin 2 → Bool) (Fin n)
      (fun _ => (PMF.bernoulli p hp).toMeasure) (fun _ => activationPatternLaw 2)).map_eq
  have hSign (b : Bool) : -activationSign b = activationSign (!b) := by
    cases b <;> norm_num [activationSign]
  simp_rw [hSign]
  change (activationSampleLaw n 1 p hp).real (split ⁻¹' (A ×ˢ (read ⁻¹' E))) = _
  rw [← map_measureReal_apply (measurable_of_finite split)
    ((Set.toFinite A).measurableSet.prod (hE.preimage (measurable_of_finite read))),
    hMap, measureReal_prod_prod, ← map_measureReal_apply (measurable_of_finite read) hE,
    show η.map read = activationPatternLaw n from scalarShock_reflectedBit_map n]
  have hCount : ν.real A = ((n.choose k : ℕ) : ℝ) * p.toReal ^ k *
      (1 - p.toReal) ^ (n - k) := by
    have h := activationSampleCount_probability (n := n) (d := 1) p hp k
    change (activationSampleLaw n 1 p hp).real ((fun s i => (s i).1) ⁻¹' A) = _ at h
    rw [← map_measureReal_apply (measurable_of_finite _) (Set.toFinite A).measurableSet,
      activationSampleLaw_map_indicators] at h
    exact h
  have hTail : (activationPatternLaw n).real E = familyRademacherUpperTail n x := by
    simpa [E, one_div] using activationPatternLaw_inactiveUpperTail (fun _ : Fin n => false) x
  rw [hCount, hTail]

/-- The mass of no activation converges to the zero-count Poisson mass. -/
theorem tendsto_scalarShock_countMass_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ =>
      (activationSampleLaw n 1 (scalarShockProbability κ n)
        (scalarShockProbability_le_one κ n)).real {s | activationSampleCount s = 0})
      atTop (𝓝 (Real.exp (-κ))) := by
  refine (tendsto_one_plus_div_pow_exp (-κ)).congr' ?_
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop κ] with n hn
  rw [activationSampleCount_probability, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    one_mul, one_mul, Nat.sub_zero, scalarShockProbability_toReal hκ hn, neg_div, sub_eq_add_neg]

/-- The mass of one activation converges to the one-count Poisson mass. -/
theorem tendsto_scalarShock_countMass_one {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ =>
      (activationSampleLaw n 1 (scalarShockProbability κ n)
        (scalarShockProbability_le_one κ n)).real {s | activationSampleCount s = 1})
      atTop (𝓝 (κ * Real.exp (-κ))) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hBase : Tendsto (fun n : ℕ => 1 + -κ / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      ((hN.inv_tendsto_atTop.const_mul (-κ)).const_add 1)
  have hMass := ((tendsto_one_plus_div_pow_exp (-κ)).div hBase one_ne_zero).const_mul κ
  rw [div_one] at hMass
  refine hMass.congr' ?_
  filter_upwards [hN.eventually_gt_atTop (max κ 0)] with n hn
  have hNpos : 0 < (n : ℝ) := (le_max_right κ 0).trans_lt hn
  have hκn : κ < (n : ℝ) := (le_max_left κ 0).trans_lt hn
  have hn₁ : 1 ≤ n := by
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h
      simp [h] at hNpos)
  have hBase₀ : 0 < 1 - κ / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hNpos).mpr hκn)
  have hMul : (n : ℝ) * (κ / (n : ℝ)) = κ := mul_div_cancel₀ _ hNpos.ne'
  have hPow (a : ℝ) : a ^ n = a ^ (n - 1) * a := by
    nth_rw 1 [← Nat.sub_add_cancel hn₁]
    exact pow_succ _ _
  rw [activationSampleCount_probability, Nat.choose_one_right,
    scalarShockProbability_toReal hκ hκn.le, pow_one, hMul]
  change κ * ((1 + -κ / (n : ℝ)) ^ n / (1 + -κ / (n : ℝ))) =
    κ * (1 - κ / (n : ℝ)) ^ (n - 1)
  rw [neg_div, ← sub_eq_add_neg, hPow, mul_div_cancel_right₀ _ hBase₀.ne']

/-- The count-zero and count-one events have disjoint masses. If both signed
tail events imply a target event, their combined probability lower bounds it. -/
theorem scalarShock_two_count_tail_le {n : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    {x₀ x₁ : ℝ} {E : Set (Fin n → ActivationRowState 1)}
    (h₀ : {s | activationSampleCount s = 0 ∧
        x₀ < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)} ⊆ E)
    (h₁ : {s | activationSampleCount s = 1 ∧
        x₁ < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)} ⊆ E) :
    let μ := activationSampleLaw n 1 p hp
    μ.real {s | activationSampleCount s = 0} * familyRademacherUpperTail n x₀ +
      μ.real {s | activationSampleCount s = 1} * familyRademacherUpperTail n x₁ ≤
      μ.real E := by
  let A : Set (Fin n → ActivationRowState 1) := {s | activationSampleCount s = 0 ∧
    x₀ < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)}
  let B : Set (Fin n → ActivationRowState 1) := {s | activationSampleCount s = 1 ∧
    x₁ < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)}
  have hDisj : Disjoint A B := Set.disjoint_left.mpr (by
    intro s hs ht
    exact Nat.zero_ne_one (hs.1.symm.trans ht.1))
  have hA := scalarShock_reflectedSign_tail_at_count (n := n) p hp 0 x₀
  have hB := scalarShock_reflectedSign_tail_at_count (n := n) p hp 1 x₁
  rw [← activationSampleCount_probability (d := 1) p hp 0] at hA
  rw [← activationSampleCount_probability (d := 1) p hp 1] at hB
  dsimp only
  rw [← hA, ← hB, ← measureReal_union hDisj (Set.toFinite B).measurableSet]
  exact measureReal_mono (Set.union_subset h₀ h₁)

/-- Combining two fixed-count tail comparisons requires no control of the
large-count part of the activation law. -/
theorem eventually_scalarShock_tail_ratio_gt_of_count_inclusions {κ c₀ c₁ r : ℝ}
    (hκ : 0 ≤ κ) (E : (n : ℕ) → Set (Fin n → ActivationRowState 1))
    (y₀ y₁ a : ℕ → ℝ)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (h₀ : ∀ᶠ n in atTop, {s | activationSampleCount s = 0 ∧
        y₀ n < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)} ⊆ E n)
    (h₁ : ∀ᶠ n in atTop, {s | activationSampleCount s = 1 ∧
        y₁ n < (1 / Real.sqrt n) * ∑ i, -activationSign ((s i).2 0)} ⊆ E n)
    (hc₀ : Tendsto (fun n => familyRademacherUpperTail n (y₀ n) / a n) atTop (𝓝 c₀))
    (hc₁ : Tendsto (fun n => familyRademacherUpperTail n (y₁ n) / a n) atTop (𝓝 c₁))
    (hr : r < Real.exp (-κ) * c₀ + κ * Real.exp (-κ) * c₁) :
    ∀ᶠ n in atTop, r < (activationSampleLaw n 1 (scalarShockProbability κ n)
      (scalarShockProbability_le_one κ n)).real (E n) / a n := by
  have hSum := ((tendsto_scalarShock_countMass_zero hκ).mul hc₀).add
    ((tendsto_scalarShock_countMass_one hκ).mul hc₁)
  filter_upwards [hSum.eventually_const_lt hr, ha, h₀, h₁] with n hLim hAn hn₀ hn₁
  have hBound := scalarShock_two_count_tail_le (scalarShockProbability κ n)
    (scalarShockProbability_le_one κ n) hn₀ hn₁
  have hDiv := div_le_div_of_nonneg_right hBound hAn.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at hDiv
  exact hLim.trans_le hDiv

theorem scalarShock_two_count_limit_eq (κ : ℝ) :
    Real.exp (-κ) * Real.exp κ + κ * Real.exp (-κ) * Real.exp (κ - 3 / 2) =
      1 + κ * Real.exp (-(3 / 2 : ℝ)) := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_assoc, ← Real.exp_add]
  congr 3
  ring

/-- The first two activation masses already yield a lower ratio separated
from the two-sided Gaussian benchmark. -/
theorem scalarShock_two_count_limit_eight :
    2 < 1 + 8 * Real.exp (-(3 / 2 : ℝ)) := by
  have hExpOne : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hExpTwo : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [mul_pos (Real.exp_pos 1) (sub_pos.mpr hExpOne)]
  have hExp : Real.exp (3 / 2) < 8 :=
    (Real.exp_lt_exp.mpr (by norm_num : (3 / 2 : ℝ) < 2)).trans hExpTwo
  rw [Real.exp_neg]
  have hRat : (1 : ℝ) < 8 / Real.exp (3 / 2) :=
    (lt_div_iff₀ (Real.exp_pos _)).mpr (by simpa using hExp)
  rw [← div_eq_mul_inv]
  linarith

end
end ModerateDeviations
