import ModerateDeviations.Additive
import ModerateDeviations.GaussianCopyLaw
import ModerateDeviations.RelativeExit

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

universe u

noncomputable section

def rectangleLogScale (n d : ℕ) (α : ℝ) : ℝ :=
  Real.log (Real.exp 1 * (n : ℝ) * (d : ℝ) / α)

def tailAdjustedWidth (g α : ℝ) : ℝ :=
  g + Real.sqrt (2 * Real.log (1 / α))

def boundedRelativeRate (n d : ℕ) (B g α : ℝ) : ℝ :=
  B * tailAdjustedWidth g α * rectangleLogScale n d α / Real.sqrt (n : ℝ)

theorem copied_dimensionLog_le {n d k : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hk : 0 < k) (hα : 0 < α) (hK : (k : ℝ) ≤ 1 / α) :
    dimensionLog (k * d) ≤ rectangleLogScale n d α := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold dimensionLog rectangleLogScale
  push_cast
  apply Real.log_le_log (by positivity)
  calc
    Real.exp 1 * ((k : ℝ) * (d : ℝ)) = (Real.exp 1 * (d : ℝ)) * (k : ℝ) := by ring
    _ ≤ (Real.exp 1 * (d : ℝ)) * (1 / α) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (Real.exp 1 * (d : ℝ) / α) * 1 := by ring
    _ ≤ (Real.exp 1 * (d : ℝ) / α) * (n : ℝ) := mul_le_mul_of_nonneg_left hnR (by positivity)
    _ = Real.exp 1 * (n : ℝ) * (d : ℝ) / α := by ring

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {d n : ℕ} {X : Fin n → Ω → Vector d}

/-- The ordinary-sum replication only needs the logarithm of the copied
dimension. The normalization still uses the actual sample size. -/
theorem boundedOrdinary_relative_from_additive_at_logScale (h : Observations μ X)
    {nLog : ℕ} (hnLog : 1 ≤ nLog)
    {B C factor α : ℝ} (hC : 0 ≤ C) (hFactor : 0 ≤ factor)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : C * (B * tailAdjustedWidth h.gaussianWidth α * rectangleLogScale nLog d α /
      Real.sqrt (n : ℝ) * factor) ≤ 1 / 8)
    (hAdditive : ∀ (k : ℕ) (hk : 0 < k),
      let hkObs := observations_copyArray (k := k) h hk
      |exitProbability (copyMeasure k μ) (ordinarySum (copyArray (k := k) X))
          (copyRectangle (k := k) A) -
        gaussianExitProbability hkObs.gaussianTarget (copyRectangle (k := k) A)| ≤
        C * ((B * hkObs.gaussianWidth * dimensionLog (k * d) / Real.sqrt (n : ℝ)) * factor)) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * (B * tailAdjustedWidth h.gaussianWidth α * rectangleLogScale nLog d α /
        Real.sqrt (n : ℝ) * factor)) := by
  let p := gaussianExitProbability h.gaussianTarget A
  let s := exitProbability μ (ordinarySum X) A
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hs₁ : s ≤ 1 := by
    simpa only [s, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := μ) (Set.subset_univ (ordinarySum X ⁻¹' A.carrier)ᶜ))
  let k := replicationCount p
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hK : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hKReal : (0 : ℝ) < k := by exact_mod_cast hk
  let hRep := observations_copyArray (k := k) h hk
  have hLog := copied_dimensionLog_le hnLog h.dimension hk hα hK
  have hWidth : hRep.gaussianWidth ≤ tailAdjustedWidth h.gaussianWidth α := by
    refine (gaussianWidth_copyArray_le h hk).trans ?_
    exact add_le_add_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log hKReal hK) (by norm_num))) _
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hMul : B * hRep.gaussianWidth * dimensionLog (k * d) ≤
      B * tailAdjustedWidth h.gaussianWidth α * rectangleLogScale nLog d α :=
    mul_le_mul (mul_le_mul_of_nonneg_left hWidth hB) hLog
      (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hk h.dimension)))
      (mul_nonneg hB ((gaussianMaximumMean_nonneg hRep.gaussianFactor).trans hWidth))
  have hRate :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hMul (Real.sqrt_nonneg (n : ℝ))) hFactor) hC
  have hNoExit := (hAdditive k hk).trans hRate
  rw [exitProbability_eq_one_sub _ _ hRep.measurable_ordinarySum,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id,
    Set.preimage_id, ordinarySum_copyArray_survival (k := k) h,
    gaussianTarget_copyArray_survival (k := k) h hk, sub_sub_sub_cancel_left,
    abs_sub_comm] at hNoExit
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hNoExit

theorem boundedOrdinary_relative_from_additive (h : Observations μ X)
    {B C factor α : ℝ} (hC : 0 ≤ C) (hFactor : 0 ≤ factor)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : C * (boundedRelativeRate n d B h.gaussianWidth α * factor) ≤ 1 / 8)
    (hAdditive : ∀ (k : ℕ) (hk : 0 < k),
      let hkObs := observations_copyArray (k := k) h hk
      |exitProbability (copyMeasure k μ) (ordinarySum (copyArray (k := k) X))
          (copyRectangle (k := k) A) -
        gaussianExitProbability hkObs.gaussianTarget (copyRectangle (k := k) A)| ≤
        C * ((B * hkObs.gaussianWidth * dimensionLog (k * d) / Real.sqrt (n : ℝ)) * factor)) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * (boundedRelativeRate n d B h.gaussianWidth α * factor)) :=
  boundedOrdinary_relative_from_additive_at_logScale h ((by decide : 1 ≤ 2).trans h.sampleSize)
    hC hFactor hEnvelope A hα hTail hSmall hAdditive

/-- The unrestricted-covariance branch of Theorem 2.2. -/
theorem boundedOrdinary_relative (h : Observations μ X)
    {B α : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : intrinsicUniversalConstant *
      (boundedRelativeRate n d B h.gaussianWidth α * Real.sqrt (dimensionLog n)) ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (intrinsicUniversalConstant *
        (boundedRelativeRate n d B h.gaussianWidth α * Real.sqrt (dimensionLog n))) := by
  apply boundedOrdinary_relative_from_additive h intrinsicUniversalConstant_pos.le
    (Real.sqrt_nonneg _) hEnvelope A hα hTail hSmall
  intro k hk
  exact boundedOrdinary_additive (observations_copyArray (k := k) h hk)
    (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope))
      hEnvelope) (copyRectangle (k := k) A)

/-- Independent blocks retain the original upper bound on off-diagonal correlations. -/
theorem correlation_copyArray_offDiagonal_le (h : Observations μ X) {k : ℕ} {c₀ : ℝ}
    (hc₀ : c₀ ≤ 1) (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c₀)
    (j l : Fin (k * d)) (hjl : j ≠ l) :
    correlation (copyMeasure k μ) (copyArray (k := k) X) j l ≤ 1 - c₀ := by
  let e : (Fin k × Fin d) ≃ Fin (k * d) := finProdFinEquiv
  let a := e.symm j
  let b := e.symm l
  have hentry : correlation (copyMeasure k μ) (copyArray (k := k) X) j l =
      blockDiagonal k (correlation μ X) a b := by
    have he1 : finProdFinEquiv a = j := e.apply_symm_apply j
    have he2 : finProdFinEquiv b = l := e.apply_symm_apply l
    simpa only [he1, he2] using correlation_copyArray (k := k) h a b
  rw [hentry]
  by_cases hab : a.1 = b.1
  · simp only [blockDiagonal, if_pos hab]
    apply hGap
    intro hCoords
    exact hjl (e.symm.injective (Prod.ext hab hCoords))
  · simpa only [blockDiagonal, if_neg hab] using sub_nonneg.mpr hc₀

/-- The missing fixed one-sided additive rectangle CLT input, as a proposition.
The published two-sided-gap theorem does not prove this proposition. -/
def FixedGapAdditiveInput (c₀ C : ℝ) : Prop :=
  ∀ {Ω' : Type u} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {n' d' : ℕ} {Y : Fin n' → Ω' → Vector d'} (h : Observations μ' Y) {B : ℝ},
    (∀ i, ∀ᵐ ω ∂μ', ‖Y i ω‖ ≤ B) →
    (∀ j l, j ≠ l → correlation μ' Y j l ≤ 1 - c₀) →
    ∀ A : ClosedRectangle d',
      |exitProbability μ' (ordinarySum Y) A - gaussianExitProbability h.gaussianTarget A| ≤
        C * (B * h.gaussianWidth * dimensionLog d' / Real.sqrt (n' : ℝ))

/-- The fixed one-sided branch of Theorem 2.2, conditional on the exact
fixed-gap additive input. -/
theorem boundedOrdinary_relative_of_fixedGapAdditive (h : Observations μ X)
    {B α c₀ C : ℝ} (hc₀ : c₀ ≤ 1) (hC : 0 ≤ C)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c₀)
    (hInput : FixedGapAdditiveInput.{u} c₀ C)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (A : ClosedRectangle d)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : C * boundedRelativeRate n d B h.gaussianWidth α ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * boundedRelativeRate n d B h.gaussianWidth α) := by
  have hRel := boundedOrdinary_relative_from_additive h hC zero_le_one hEnvelope A
    hα hTail (show C * (boundedRelativeRate n d B h.gaussianWidth α * 1) ≤ 1 / 8 by
      simpa only [mul_one] using hSmall)
  have hAdd (k : ℕ) (hk : 0 < k) :=
    hInput (observations_copyArray (k := k) h hk)
      (ae_norm_copyArray_le (k := k) (zero_le_one.trans (boundedEnvelope_one_le h hEnvelope))
        hEnvelope)
  have hResult := hRel (fun k hk => by
    simpa only [mul_one] using hAdd k hk (correlation_copyArray_offDiagonal_le h hc₀ hGap) (copyRectangle (k := k) A))
  simpa only [mul_one] using hResult

end

end ModerateDeviations
