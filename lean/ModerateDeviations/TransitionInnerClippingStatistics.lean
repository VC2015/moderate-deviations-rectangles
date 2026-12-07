import ModerateDeviations.TransitionInnerClippingConcentration
import ModerateDeviations.TransitionInnerClippingRetained

/-! The mask-based comparison uses the same statistics as the corridor. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- Computing the conditional shift, squares, and covariance from the
observed mask and discarded values gives the original rowwise statistics. -/
theorem transitionInner_observed_mask_statistics {n d : ℕ} (P : Fin n → Measure (Vector d))
    (h : ℝ) (x : Fin n → Vector d) (j k : Fin d) :
    let mask := transitionInnerObservedMask P h x
    let bad := maskedExceptionalArray mask x
    (transitionInnerMaskShift P h mask bad j = ∑ i, transitionInnerD (P i) h (x i) j) ∧
    (transitionInnerConditionalSquareSum P h mask bad j = ∑ i, transitionInnerV (P i) h (x i) j) ∧
    (transitionInnerMaskCovariance P h mask j k = ∑ i, transitionInnerQ (P i) h (x i) j k) := by
  let mask := transitionInnerObservedMask P h x
  let bad := maskedExceptionalArray mask x
  refine ⟨?_, ?_, ?_⟩
  · simp only [transitionInnerMaskShift, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : x i ∈ transitionInnerRetainedSet (P i) h
    · simp [transitionInnerObservedMask, hy, transitionInnerD, transitionInnerConditional,
        conditionalGoodMean]
    · simp [transitionInnerObservedMask, hy, transitionInnerD, transitionInnerConditional,
        maskedExceptionalArray]
  · simp only [transitionInnerConditionalSquareSum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : x i ∈ transitionInnerRetainedSet (P i) h <;>
      simp [transitionInnerObservedMask, hy, transitionInnerV, transitionInnerConditional,
        maskedExceptionalArray]
  · simp only [transitionInnerMaskCovariance]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : x i ∈ transitionInnerRetainedSet (P i) h <;>
      simp [transitionInnerObservedMask, hy, transitionInnerQ]

end

end ModerateDeviations
