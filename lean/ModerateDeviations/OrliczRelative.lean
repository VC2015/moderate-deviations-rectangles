import ModerateDeviations.OrliczRates
import ModerateDeviations.BoundedRelative

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}

private theorem OrliczMomentBound.copy_eval {f : Ω → ℝ} {K γ : ℝ}
    (h : OrliczMomentBound μ f K γ) (hγ : 0 ≤ γ) {k : ℕ} (r : Fin k) :
    OrliczMomentBound (copyMeasure k μ) (fun ω : Fin k → Ω => f (ω r)) K γ := by
  let F := fun ω => Real.exp (weibullEnergy K γ (f ω))
  have hF : Measurable F :=
    ((Real.continuous_rpow_const hγ).measurable.comp ((continuous_abs.measurable.comp h.measurable).div_const K)).exp
  have hProjection : Measurable (fun ω : Fin k → Ω => ω r) := measurable_pi_apply r
  have hInt := integrable_map_measure (μ := copyMeasure k μ)
    hF.aestronglyMeasurable hProjection.aemeasurable
  rw [map_copy_eval k μ r] at hInt
  refine ⟨h.measurable.comp hProjection, h.scale_pos, hInt.mp h.integrable_exp, ?_⟩
  change (∫ ω, F (ω r) ∂copyMeasure k μ) ≤ 2
  rw [integral_copy_eval k μ r hF]
  exact h.integral_exp_le

/-- A replicated observation has the same marginal Orlicz moment bound. -/
theorem orliczMoment_copyArray {k : ℕ} {K γ : ℝ} (hγ : 0 ≤ γ)
    (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ) (i : Fin n) (j : Fin (k * d)) :
    OrliczMomentBound (copyMeasure k μ) (fun ω => copyArray (k := k) X i ω j) K γ := by
  obtain ⟨⟨r, a⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective j
  simpa only [copyArray_apply] using (hMom i a).copy_eval hγ r

theorem copied_sampleDimensionLog_le {n d k : ℕ} {α : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) (hK : (k : ℝ) ≤ 1 / α) :
    dimensionLog (n * (k * d)) ≤ rectangleLogScale n d α := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold dimensionLog rectangleLogScale
  push_cast
  apply Real.log_le_log (by positivity)
  calc
    Real.exp 1 * ((n : ℝ) * ((k : ℝ) * (d : ℝ))) = (Real.exp 1 * (n : ℝ) * (d : ℝ)) * (k : ℝ) := by ring
    _ ≤ (Real.exp 1 * (n : ℝ) * (d : ℝ)) * (1 / α) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

private theorem orliczOrdinary_relative_of_additive (h : Observations μ X)
    {α ε : ℝ} (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : ε ≤ 1 / 8)
    (hAdd : ∀ (k : ℕ) (hk : 0 < k), (k : ℝ) ≤ 1 / α →
      rectangleError (copyMeasure k μ) (ordinarySum (copyArray (k := k) X))
        (observations_copyArray (k := k) h hk).gaussianFactor (copyRectangle (k := k) A).toRect ≤ ε) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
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
  let hRep := observations_copyArray (k := k) h hk
  have hAdd' := hAdd k hk hK
  change |(copyMeasure k μ).real (ordinarySum (copyArray (k := k) X) ⁻¹'
      (copyRectangle (k := k) A).carrier) - hRep.gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤ ε at hAdd'
  rw [ordinarySum_copyArray_survival (k := k) h, gaussianTarget_copyArray_survival (k := k) h hk] at hAdd'
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hAdd'

/-- The ordinary-sum rate in Theorem 2.5 for general `γ ≥ 1`. -/
theorem orliczOrdinary_relative (h : Observations μ X) {K γ α : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hNorm : ∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : orliczComparisonConstant (K + 1) intrinsicUniversalConstant 1 *
      orliczOrdinaryRate n γ (rectangleLogScale n d α) (Real.sqrt (dimensionLog n)) ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (orliczComparisonConstant (K + 1) intrinsicUniversalConstant 1 *
        orliczOrdinaryRate n γ (rectangleLogScale n d α) (Real.sqrt (dimensionLog n))) := by
  apply orliczOrdinary_relative_of_additive h A hα hTail hSmall
  intro k hk hKbound
  let hRep := observations_copyArray (k := k) h hk
  let H := rectangleLogScale n d α
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hScale : 0 < K + 1 := by positivity
  have hC := intrinsicUniversalConstant_pos.le
  have hMom (i : Fin n) (j : Fin d) : OrliczMomentBound μ (fun ω => X i ω j) (K + 1) γ :=
    OrliczMomentBound.of_orliczNorm_le ((measurable_pi_apply j).comp (h.measurable i)) hK
      (lt_add_of_pos_right K zero_lt_one) (zero_le_one.trans hγ) (hNorm i j)
  have hH := copied_sampleDimensionLog_le hn h.dimension hk hKbound
  have hH0 : 0 ≤ H := (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hn hRep.dimension))).trans hH
  have hτ : 4 * orliczResidualDeviation (K + 1) (orliczClipExponent n) ≤ 1 / 2 :=
    orliczResidualDeviation_small_of_rate hn hScale.le hC hH0 (Real.sqrt_nonneg _) zero_lt_one hSmall
  have hτ' : orliczResidualDeviation (K + 1) (orliczClipExponent n) ≤ 1 / 2 := by linarith
  have ha : 0 ≤ orliczClipExponent n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hExtra : 1 ≤ Real.sqrt (dimensionLog n) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (log_exp_mul_nat_ge_one hn)
  exact (orliczOrdinary_additive hRep hScale (orliczMoment_copyArray (zero_le_one.trans hγ) hMom)
    hγ ha (orliczCouplingTailExponent_nonneg hn hRep.dimension) hτ' (copyRectangle (k := k) A).toRect).trans
      (orliczAdditiveRate_le hn hRep.dimension hScale.le hγ hH hExtra hC zero_lt_one)

/-- The ordinary-sum rectangle bound in Corollary 2.6 under a one-sided gap. -/
theorem orliczOrdinary_relative_oneSidedGap (h : Observations μ X) {K γ c₀ α : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hNorm : ∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hGap : ∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c₀)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c₀ / 2)) c₀ *
      orliczOrdinaryRate n γ (rectangleLogScale n d α) 1 ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (orliczComparisonConstant (K + 1) (oneSidedAdditiveConstant (c₀ / 2)) c₀ *
        orliczOrdinaryRate n γ (rectangleLogScale n d α) 1) := by
  apply orliczOrdinary_relative_of_additive h A hα hTail hSmall
  intro k hk hKbound
  let hRep := observations_copyArray (k := k) h hk
  let H := rectangleLogScale n d α
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hScale : 0 < K + 1 := by positivity
  have hC := (oneSidedAdditiveConstant_pos (c₀ / 2)).le
  have hMom (i : Fin n) (j : Fin d) : OrliczMomentBound μ (fun ω => X i ω j) (K + 1) γ :=
    OrliczMomentBound.of_orliczNorm_le ((measurable_pi_apply j).comp (h.measurable i)) hK
      (lt_add_of_pos_right K zero_lt_one) (zero_le_one.trans hγ) (hNorm i j)
  have hH := copied_sampleDimensionLog_le hn h.dimension hk hKbound
  have hH0 : 0 ≤ H := (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hn hRep.dimension))).trans hH
  have hτ := orliczResidualDeviation_small_of_rate hn hScale.le hC hH0 zero_le_one hc₀ hSmall
  have ha : 0 ≤ orliczClipExponent n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hAdd := orliczOrdinary_additive_oneSidedGap hRep hScale (orliczMoment_copyArray (zero_le_one.trans hγ) hMom)
    hγ ha (orliczCouplingTailExponent_nonneg hn hRep.dimension) hc₀ hc₁ hτ
    (correlation_copyArray_offDiagonal_le h hc₁ hGap) (copyRectangle (k := k) A).toRect
  exact hAdd.trans (by simpa only [mul_one] using
    orliczAdditiveRate_le hn hRep.dimension hScale.le hγ hH (le_refl (1 : ℝ)) hC hc₀)

end

end ModerateDeviations
