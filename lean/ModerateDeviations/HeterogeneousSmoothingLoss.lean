import ModerateDeviations.HeterogeneousCutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Gaussian losses of the grouped smoothing tests

The lower test misses a strip and one overshoot event. The upper test can
admit points in a strip or in a geometric sequence of overshoot events.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory Set
open scoped ENNReal

private theorem integrable_of_measurable_unit_interval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ x)] using h₁ x)

private theorem integral_sub_le_measure_bad
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₁ : ∀ x, f x ≤ 1) (hg₀ : ∀ x, 0 ≤ g x)
    {bad : Set Ω} (hb : MeasurableSet bad) (hgood : ∀ x ∉ bad, f x ≤ g x) :
    (∫ x, f x ∂μ) - (∫ x, g x ∂μ) ≤ μ.real bad := by
  rw [← integral_sub hf hg, ← integral_indicator_one hb]
  apply integral_mono (hf.sub hg) ((integrable_const (1 : ℝ)).indicator hb)
  intro x
  by_cases hx : x ∈ bad
  · rw [indicator_of_mem hx]
    exact (sub_le_self _ (hg₀ x)).trans (hf₁ x)
  · rw [indicator_of_not_mem hx]
    exact sub_nonpos.mpr (hgood x hx)

/-- The strip and softmax-overshoot bounds control the Gaussian expectation
losses of the two grouped cutoff tests. The smooth group maxima are denoted
by `Atilde` and `Btilde`; their exact counterparts are `Astar` and `Bstar`. -/
theorem heterogeneous_gaussian_cutoff_losses
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y Astar Bstar Atilde Btilde : Ω → ℝ)
    (hY : Measurable Y) (hAstar : Measurable Astar) (hAtilde : Measurable Atilde)
    (hBtilde : Measurable Btilde) {τ temp C M : ℝ}
    (hτ : 0 < τ) (hTemp : 0 < temp) (hM : 0 ≤ M)
    (hAs : ∀ x, Atilde x ≤ Astar x + τ)
    (hBs : ∀ x, Bstar x ≤ Btilde x) (hYB : ∀ x, Y x ≤ Bstar x)
    (hStrip : ∀ a b : ℝ, a ≤ b → μ.real {x | a < Y x ∧ Y x ≤ b} ≤ C * (b - a))
    (hOver : ∀ s u : ℝ, 0 < u →
      μ.real {x | Y x ≤ s ∧ s + u < Astar x} ≤ M / (temp * u)) :
    (let lower := fun x => heterogeneousCutoff (1 + Atilde x / τ)
     μ.real {x | Y x ≤ 0} - (∫ x, lower x ∂μ) ≤ 3 * C * τ + M / (temp * τ)) ∧
    (let upper := fun x => heterogeneousCutoff (-2 + (2 * Btilde x - Atilde x) / τ)
     (∫ x, upper x ∂μ) - μ.real {x | Y x ≤ 0} ≤ 5 * C * τ + 6 * M / (temp * τ)) := by
  let lower : Ω → ℝ := fun x => heterogeneousCutoff (1 + Atilde x / τ)
  let upper : Ω → ℝ := fun x => heterogeneousCutoff (-2 + (2 * Btilde x - Atilde x) / τ)
  let inside : Set Ω := {x | Y x ≤ 0}
  let f : Ω → ℝ := inside.indicator 1
  have hInside : MeasurableSet inside := measurableSet_le hY measurable_const
  have hF : Integrable f μ := (integrable_const (1 : ℝ)).indicator hInside
  have hF₀ (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hF₁ (x) : f x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) x
  have hFmean : (∫ x, f x ∂μ) = μ.real inside := integral_indicator_one hInside
  have hLower : Integrable lower μ := by
    apply integrable_of_measurable_unit_interval μ _
      (fun _ => heterogeneousCutoff_nonneg _) (fun _ => heterogeneousCutoff_le_one _)
    exact heterogeneousCutoff_contDiff.continuous.measurable.comp
      ((hAtilde.div_const τ).const_add 1)
  have hUpper : Integrable upper μ := by
    apply integrable_of_measurable_unit_interval μ _
      (fun _ => heterogeneousCutoff_nonneg _) (fun _ => heterogeneousCutoff_le_one _)
    exact heterogeneousCutoff_contDiff.continuous.measurable.comp
      ((((measurable_const.mul hBtilde).sub hAtilde).div_const τ).const_add (-2))
  change μ.real inside - (∫ x, lower x ∂μ) ≤ _ ∧ (∫ x, upper x ∂μ) - μ.real inside ≤ _
  rw [← hFmean]
  constructor
  · let strip : Set Ω := {x | -3 * τ < Y x ∧ Y x ≤ 0}
    let over : Set Ω := {x | Y x ≤ -3 * τ ∧ -3 * τ + τ < Astar x}
    have hStripMeas : MeasurableSet strip :=
      (measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const)
    have hOverMeas : MeasurableSet over :=
      (measurableSet_le hY measurable_const).inter (measurableSet_lt measurable_const hAstar)
    refine (integral_sub_le_measure_bad μ hF hLower hF₁
      (fun _ => heterogeneousCutoff_nonneg _) (hStripMeas.union hOverMeas) ?_).trans ?_
    · intro x hx
      by_cases hy : Y x ≤ 0
      · rw [show f x = 1 from indicator_of_mem (show x ∈ inside from hy) _]
        have hYlo : Y x ≤ -3 * τ := le_of_not_gt (fun h => hx (Or.inl ⟨h, hy⟩))
        have hAlo : Astar x ≤ -3 * τ + τ := le_of_not_gt (fun h => hx (Or.inr ⟨hYlo, h⟩))
        have ha : Atilde x / τ ≤ -1 := (div_le_iff₀ hτ).mpr (by
          linarith only [hAlo, hAs x])
        rw [show lower x = 1 from heterogeneousCutoff_one_of_nonpos (by linarith only [ha])]
      · rw [show f x = 0 from indicator_of_not_mem (show x ∉ inside from hy) _]
        exact heterogeneousCutoff_nonneg _
    · have hs := hStrip (-3 * τ) 0 (by linarith only [hτ])
      have ho := hOver (-3 * τ) τ hτ
      exact (measureReal_union_le strip over).trans (by
        change μ.real strip ≤ _ at hs
        change μ.real over ≤ _ at ho
        calc
          _ ≤ C * (0 - -3 * τ) + M / (temp * τ) := add_le_add hs ho
          _ = _ := by ring)
  · let strip : Set Ω := {x | 0 < Y x ∧ Y x ≤ 5 * τ}
    let radius : ℕ → ℝ := fun k => τ * (3 / 2 : ℝ) ^ k
    let level : ℕ → ℝ := fun k => 4 * τ + (3 / 2 : ℝ) * radius k
    let over : ℕ → Set Ω := fun k => {x | Y x ≤ level k ∧ level k + radius k / 2 < Astar x}
    have hStripMeas : MeasurableSet strip :=
      (measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const)
    have hOverMeas (k : ℕ) : MeasurableSet (over k) :=
      (measurableSet_le hY measurable_const).inter (measurableSet_lt measurable_const hAstar)
    have hRadius (k : ℕ) : 0 < radius k := by dsimp [radius]; positivity
    have hOverMass : μ.real (⋃ k, over k) ≤ 6 * M / (temp * τ) := by
      let weight : ℕ → ℝ := fun k => (2 * M / (temp * τ)) * (2 / 3 : ℝ) ^ k
      have hWeight₀ (k : ℕ) : 0 ≤ weight k := by dsimp [weight]; positivity
      have hWeightSummable : Summable weight :=
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_left _
      have hWeightFormula (k : ℕ) : M / (temp * (radius k / 2)) = weight k := by
        dsimp only [weight]
        rw [show (2 / 3 : ℝ) ^ k = ((3 / 2 : ℝ) ^ k)⁻¹ by rw [← inv_pow]; norm_num]
        dsimp only [radius]
        field_simp [hTemp.ne', hτ.ne', pow_ne_zero k (by norm_num : (3 / 2 : ℝ) ≠ 0)]; ring
      have hMass (k : ℕ) : μ (over k) ≤ ENNReal.ofReal (weight k) := by
        have h := hOver (level k) (radius k / 2) (half_pos (hRadius k))
        change μ.real (over k) ≤ _ at h
        rw [hWeightFormula] at h
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ (over k))]
        exact ENNReal.ofReal_le_ofReal h
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      calc
        _ ≤ ∑' k, μ (over k) := measure_iUnion_le over
        _ ≤ ∑' k, ENNReal.ofReal (weight k) := ENNReal.tsum_le_tsum hMass
        _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hWeight₀ hWeightSummable]
          congr 1
          rw [show (∑' k, weight k) = (2 * M / (temp * τ)) * (1 - (2 / 3 : ℝ))⁻¹ by
            exact (tsum_mul_left).trans (congrArg _ (tsum_geometric_of_lt_one (by norm_num) (by norm_num)))]
          norm_num
          ring
    refine (integral_sub_le_measure_bad μ hUpper hF (fun _ => heterogeneousCutoff_le_one _)
      hF₀ (hStripMeas.union (MeasurableSet.iUnion hOverMeas)) ?_).trans ?_
    · intro x hx
      by_cases hy : Y x ≤ 0
      · rw [show f x = 1 from indicator_of_mem (show x ∈ inside from hy) _]
        exact heterogeneousCutoff_le_one _
      · rw [show f x = 0 from indicator_of_not_mem (show x ∉ inside from hy) _]
        by_contra! hPos
        have hypos : 0 < Y x := lt_of_not_ge hy
        have hYhi : 5 * τ < Y x := lt_of_not_ge (fun h => hx (Or.inl ⟨hypos, h⟩))
        have hArg : -2 + (2 * Btilde x - Atilde x) / τ < 1 := by
          refine lt_of_not_ge fun h => ?_
          rw [show upper x = 0 from heterogeneousCutoff_zero_of_one_le h] at hPos
          exact (lt_irrefl 0) hPos
        have hExpr : 2 * Btilde x - Atilde x < 3 * τ :=
          (div_lt_iff₀ hτ).mp (by linarith only [hArg])
        have hStar : 2 * Bstar x - Astar x < 4 * τ :=
          by linarith only [hExpr, hBs x, hAs x]
        have hR : 1 ≤ (Bstar x - 4 * τ) / τ := (le_div_iff₀ hτ).mpr (by
          linarith only [hYhi, hYB x])
        obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near hR (by norm_num : 1 < (3 / 2 : ℝ))
        have hR₁ : radius k ≤ Bstar x - 4 * τ := by
          simpa only [radius, mul_comm] using (le_div_iff₀ hτ).mp hk₁
        have hR₂ : Bstar x - 4 * τ < (3 / 2 : ℝ) * radius k := by
          rw [pow_succ] at hk₂
          have h := (div_lt_iff₀ hτ).mp hk₂
          dsimp only [radius]
          linarith only [h]
        have hxOver : x ∈ over k := by
          change Y x ≤ level k ∧ level k + radius k / 2 < Astar x
          dsimp only [level]
          constructor
          · linarith only [hR₂, hYB x]
          · linarith only [hR₁, hStar]
        exact hx (Or.inr (mem_iUnion.mpr ⟨k, hxOver⟩))
    · have hs := hStrip 0 (5 * τ) (by linarith only [hτ])
      change μ.real strip ≤ _ at hs
      exact (measureReal_union_le strip (⋃ k, over k)).trans (by
        calc
          _ ≤ C * (5 * τ - 0) + 6 * M / (temp * τ) := add_le_add hs hOverMass
          _ = _ := by ring)

end ModerateDeviations
