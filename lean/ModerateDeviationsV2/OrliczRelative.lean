import ModerateDeviations.OrliczRelative
import ModerateDeviationsV2.OrliczAdditive

namespace ModerateDeviations.V2

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}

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
    (hSmall : orliczComparisonConstant (K + 1) cltConstant 1 *
      orliczOrdinaryRate n γ (rectangleLogScale n d α) (1) ≤ 1 / 8) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (orliczComparisonConstant (K + 1) cltConstant 1 *
        orliczOrdinaryRate n γ (rectangleLogScale n d α) (1)) := by
  apply orliczOrdinary_relative_of_additive h A hα hTail hSmall
  intro k hk hKbound
  let hRep := observations_copyArray (k := k) h hk
  let H := rectangleLogScale n d α
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hScale : 0 < K + 1 := by positivity
  have hC := cltConstant_pos.le
  have hMom (i : Fin n) (j : Fin d) : OrliczMomentBound μ (fun ω => X i ω j) (K + 1) γ :=
    OrliczMomentBound.of_orliczNorm_le ((measurable_pi_apply j).comp (h.measurable i)) hK
      (lt_add_of_pos_right K zero_lt_one) (zero_le_one.trans hγ) (hNorm i j)
  have hH := copied_sampleDimensionLog_le hn h.dimension hk hKbound
  have hH0 : 0 ≤ H := (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hn hRep.dimension))).trans hH
  have hτ : 4 * orliczResidualDeviation (K + 1) (orliczClipExponent n) ≤ 1 / 2 :=
    orliczResidualDeviation_small_of_rate hn hScale.le hC hH0 zero_le_one zero_lt_one hSmall
  have hτ' : orliczResidualDeviation (K + 1) (orliczClipExponent n) ≤ 1 / 2 := by linarith
  have ha : 0 ≤ orliczClipExponent n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hExtra : (1 : ℝ) ≤ 1 := by
    exact le_rfl
  exact (orliczOrdinary_additive hRep hScale (orliczMoment_copyArray (zero_le_one.trans hγ) hMom)
    hγ ha (orliczCouplingTailExponent_nonneg hn hRep.dimension) hτ' (copyRectangle (k := k) A).toRect).trans
      (orliczAdditiveRate_le hn hRep.dimension hScale.le hγ hH hExtra hC zero_lt_one)

end
end ModerateDeviations.V2
