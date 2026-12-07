import ModerateDeviations.TransitionSharedAmplitudeProbability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The conditional marked-sign calculation and its strict limiting deficit. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The coefficient contributed by a single marked row in the high-threshold limit. -/
def sharedAmplitudeLimitingRatio (t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2 / 2)) * Real.cosh t

theorem sharedAmplitudeLimitingRatio_pos (t : ℝ) : 0 < sharedAmplitudeLimitingRatio t :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

/-- A nonzero marked amplitude produces a strictly smaller tail. -/
theorem sharedAmplitudeLimitingRatio_lt_one {t : ℝ} (ht : t ≠ 0) :
    sharedAmplitudeLimitingRatio t < 1 := by
  let f := fun n : ℕ => t ^ (2 * n) / ((2 * n).factorial : ℝ)
  let g := fun n : ℕ => (t ^ 2 / 2) ^ n / (n.factorial : ℝ)
  have hf n : 0 ≤ f n := by
    dsimp only [f]
    rw [pow_mul]
    positivity
  have hfg : ∀ n, f n ≤ g n := by
    intro n
    dsimp only [f, g]
    rw [div_pow, pow_mul, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast Nat.two_pow_mul_factorial_le_factorial_two_mul n
  have hStrict : f 2 < g 2 := by
    dsimp only [f, g]
    norm_num [Nat.factorial]
    have hp : 0 < t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero ht) 2
    nlinarith only [hp]
  have hSum := Summable.tsum_lt_tsum_of_nonneg hf hfg hStrict (NormedSpace.expSeries_div_hasSum_exp ℝ (t ^ 2 / 2)).summable
  have hCosh : Real.cosh t < Real.exp (t ^ 2 / 2) := by
    rw [Real.cosh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact hSum
  calc
    _ < Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) :=
      mul_lt_mul_of_pos_left hCosh (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The exact retained-column threshold conditional on a marked sign sum. -/
def sharedAmplitudeRetainedThreshold (n k : ℕ) (a x L : ℝ) : ℝ :=
  (x * Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2) - a * L) /
    Real.sqrt ((n - k : ℕ) : ℝ)

/-- Condition on the actual marked signs. The remaining signs have the
pinned scalar Rademacher tail at the exact shifted threshold. -/
theorem sharedAmplitudeCountExit_oneSided_eq_tail_integral {n k : ℕ} (hk : k < n) (a x : ℝ) :
    sharedAmplitudeCountExit .oneSided n k a x =
      ∫ z, familyRademacherUpperTail (n - k)
        (sharedAmplitudeRetainedThreshold n k a x (∑ i, activationSign (z i)))
        ∂activationPatternLaw k := by
  let μ := activationPatternLaw (n - k)
  let ν := activationPatternLaw k
  let E := {z : (Fin (n - k) → Bool) × (Fin k → Bool) |
    x < sharedAmplitudeSplitStatistic n k a z}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  let m := ((n - k : ℕ) : ℝ)
  let q := (n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hn : (n : ℝ) - (k : ℝ) = m := (Nat.cast_sub hk.le).symm
  have hq : 0 < q := by dsimp only [q]; rw [hn]; positivity
  change (μ.prod ν).real E = _
  rw [Measure.real, Measure.prod_apply_symm hE]
  have hSec : AEMeasurable (fun z : Fin k → Bool => μ ((fun y => (y, z)) ⁻¹' E)) ν :=
    (measurable_of_finite _).aemeasurable
  rw [← integral_toReal hSec (ae_of_all _ (fun _ => measure_lt_top _ _))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hSet : (fun y : Fin (n - k) → Bool => (y, z)) ⁻¹' E =
      {y | sharedAmplitudeRetainedThreshold n k a x (∑ i, activationSign (z i)) <
        familyRademacherScalarSum y} := by
    ext y
    change x < ((∑ i, activationSign (y i)) + a * ∑ i, activationSign (z i)) / Real.sqrt q ↔
      (x * Real.sqrt q - a * ∑ i, activationSign (z i)) / Real.sqrt m <
        (1 / Real.sqrt m) * ∑ i, familySign (y i)
    rw [one_div_mul_eq_div, div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hm),
      lt_div_iff₀ (Real.sqrt_pos.mpr hq), sub_lt_iff_lt_add]
    rfl
  change μ.real ((fun y : Fin (n - k) → Bool => (y, z)) ⁻¹' E) = _
  rw [hSet, show μ = familySignLaw (n - k) from activationPatternLaw_eq_familySignLaw _]
  rfl

/-- The count-zero comparison is the unweighted scalar sign tail. -/
theorem sharedAmplitudeCountExit_zero {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    sharedAmplitudeCountExit .oneSided n 0 a x = familyRademacherUpperTail n x := by
  rw [sharedAmplitudeCountExit_oneSided_eq_tail_integral hn]
  have hx : sharedAmplitudeRetainedThreshold n 0 a x 0 = x := by
    simp only [sharedAmplitudeRetainedThreshold, Nat.cast_zero, sub_zero, zero_mul, mul_zero, add_zero,
      Nat.sub_zero]
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hx, Nat.sub_zero, integral_const,
    measureReal_univ_eq_one, one_smul]

private theorem sharedAmplitude_fairBit_map_not :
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

private theorem sharedAmplitude_fairSigns_flip (n : ℕ) :
    MeasurePreserving (fun z : Fin n → Bool => fun i => !(z i))
      (activationPatternLaw n) (activationPatternLaw n) :=
  measurePreserving_pi (fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure)
    (fun _ => (PMF.uniformOfFintype Bool).toMeasure)
    (fun _ => ⟨measurable_of_finite _, sharedAmplitude_fairBit_map_not⟩)

private theorem activationSign_flip (b : Bool) :
    activationSign (!b) = -activationSign b := by cases b <;> simp [activationSign]

/-- The actual standardized row law is centrally symmetric. -/
theorem sharedAmplitudeNormalizedRow_centralSymmetry {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) :
    ((activationRowLaw d p hp).map (sharedAmplitudeNormalizedRow p a)).map Neg.neg =
      (activationRowLaw d p hp).map (sharedAmplitudeNormalizedRow p a) := by
  let P := (PMF.bernoulli p hp).toMeasure
  let μ := activationPatternLaw (d + 1)
  let flip := fun z : Fin (d + 1) → Bool => fun i => !(z i)
  let transform : ActivationRowState d → ActivationRowState d := Prod.map id flip
  let Y := sharedAmplitudeNormalizedRow (d := d) p a
  have hFlip := sharedAmplitude_fairSigns_flip (d + 1)
  have hMap : (P.prod μ).map transform = P.prod μ := by
    change (P.prod μ).map (Prod.map id flip) = _
    rw [← Measure.map_prod_map _ _ measurable_id hFlip.measurable, Measure.map_id, hFlip.map_eq]
  have hNeg : Neg.neg ∘ Y = Y ∘ transform := by
    funext z
    ext j
    cases hz : z.1 <;>
      simp [Y, transform, flip, sharedAmplitudeNormalizedRow, sharedAmplitudeRow, activatedCoordinate,
        hz, activationSign_flip]
  change ((P.prod μ).map Y).map Neg.neg = _
  rw [Measure.map_map measurable_neg (measurable_of_finite _), hNeg,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hMap]
  rfl

/-- On every count, symmetry doubles the scalar one-sided tail at
nonnegative thresholds. It does not double the maximum tail after lifting. -/
theorem sharedAmplitudeCountExit_absolute {n k : ℕ} (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    sharedAmplitudeCountExit .absolute n k a x = 2 * sharedAmplitudeCountExit .oneSided n k a x := by
  let μ := activationPatternLaw (n - k)
  let ν := activationPatternLaw k
  let T := sharedAmplitudeSplitStatistic n k a
  let P := {z | x < T z}
  let M := {z | T z < -x}
  let flip₁ := fun z : Fin (n - k) → Bool => fun i => !(z i)
  let flip₂ := fun z : Fin k → Bool => fun i => !(z i)
  let flip := Prod.map flip₁ flip₂
  have hμ := sharedAmplitude_fairSigns_flip (n - k)
  have hν := sharedAmplitude_fairSigns_flip k
  have hMap : (μ.prod ν).map flip = μ.prod ν := by
    change (μ.prod ν).map (Prod.map flip₁ flip₂) = _
    rw [← Measure.map_prod_map _ _ hμ.measurable hν.measurable, hμ.map_eq, hν.map_eq]
  have hFlip (z) : T (flip z) = -T z := by
    have hA : ∑ i, activationSign (!(z.1 i)) = -∑ i, activationSign (z.1 i) := by
      simp only [activationSign_flip, Finset.sum_neg_distrib]
    have hB : ∑ i, activationSign (!(z.2 i)) = -∑ i, activationSign (z.2 i) := by
      simp only [activationSign_flip, Finset.sum_neg_distrib]
    dsimp only [T, sharedAmplitudeSplitStatistic, flip, Prod.map, flip₁, flip₂]
    rw [hA, hB, mul_neg, ← neg_add, neg_div]
  have hP : MeasurableSet P := (Set.toFinite P).measurableSet
  have hM : MeasurableSet M := (Set.toFinite M).measurableSet
  have hPre : flip ⁻¹' P = M := by
    ext z
    simp [P, M, hFlip, lt_neg]
  have hPM : (μ.prod ν).real M = (μ.prod ν).real P := by
    rw [← hPre, ← map_measureReal_apply (measurable_of_finite flip) hP, hMap]
  have hDisj : Disjoint P M := by
    refine Set.disjoint_left.mpr (fun z hPz hMz => ?_)
    change x < T z at hPz
    change T z < -x at hMz
    linarith only [hx, hPz, hMz]
  have hUnion : {z | x < |T z|} = P ∪ M := by
    ext z
    simp [P, M, lt_abs, lt_neg]
  change (μ.prod ν).real {z | x < |T z|} = 2 * (μ.prod ν).real P
  rw [hUnion, measureReal_union hDisj hM, hPM]
  ring

end

end ModerateDeviations
