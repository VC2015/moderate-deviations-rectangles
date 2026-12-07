import ModerateDeviations.TransitionModel
import RectangleCLT.GaussianComparisonCovariance
import RectangleCLTCompanion.SplitV4.ConditionalMatrixFluctuation

/-! The clipped relative estimate and the fixed-diagonal covariance estimate. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4

universe u

noncomputable section

/-- The aggregate uncentered second moment of the array. -/
def transitionRawSecondMoment {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Y : Fin n → Ω → Vector d) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∑ i, ∫ ω, Y i ω j * Y i ω k ∂μ

theorem transitionRawSecondMoment_posSemidef {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Y : Fin n → Ω → Vector d)
    (hY : ∀ i j k, Integrable (fun ω => Y i ω j * Y i ω k) μ) :
    (transitionRawSecondMoment μ Y).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k
    change (∑ i, ∫ ω, Y i ω k * Y i ω j ∂μ) = ∑ i, ∫ ω, Y i ω j * Y i ω k ∂μ
    simp_rw [mul_comm (Y _ _ k) (Y _ _ j)]
  · intro v
    have hExpand (i : Fin n) :
        (∫ ω, (∑ j, v j * Y i ω j) ^ 2 ∂μ) =
          ∑ j, ∑ k, (v j * v k) * ∫ ω, Y i ω j * Y i ω k ∂μ := by
      have hRow (j k : Fin d) := (hY i j k).const_mul (v j * v k)
      have hTerm (ω : Ω) : (∑ j, v j * Y i ω j) ^ 2 =
          ∑ j, ∑ k, (v j * v k) * (Y i ω j * Y i ω k) := by
        rw [pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      simp_rw [hTerm]
      rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hRow j k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum _ (fun k _ => hRow j k)]
      simp_rw [integral_const_mul]
    have hNonneg : 0 ≤ ∑ i, ∫ ω, (∑ j, v j * Y i ω j) ^ 2 ∂μ :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, transitionRawSecondMoment]
    simp_rw [hExpand] at hNonneg
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc
      0 ≤ ∑ i, ∑ j, ∑ k, (v j * v k) * ∫ ω, Y i ω j * Y i ω k ∂μ := hNonneg
      _ = ∑ j, ∑ i, ∑ k, (v j * v k) * ∫ ω, Y i ω j * Y i ω k ∂μ := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, (v j * v k) * ∫ ω, Y i ω j * Y i ω k ∂μ :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Appendix D.3, Eq. (D.7), on actual independent clipped rows. The
mean constraint here is the one needed for the standardized retained array. -/
def TransitionClippedComparisonInput (a c ε m C θ₀ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {Y : Fin n → Ω → Vector d},
    0 < n → 0 < d → (∀ i, Measurable (Y i)) → iIndepFun Y μ →
    ∀ {x H β : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 →
    1 ≤ H → transitionLogScale n d x ≤ H →
    let z := 1 + x
    let v := ε * z / H
    (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v) →
    (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ β →
    (∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖) ≤ β / v ^ 2 →
    β * (H / z) ^ 3 ≤ θ₀ →
    ∀ (F : Matrix (Fin d) (Fin d) ℝ),
    F * F.transpose = transitionRawSecondMoment μ Y →
    (∀ j, (F * F.transpose) j j = 1) → transitionTwoSidedGap (F * F.transpose) c →
    ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f - x| ≤ (c / 192) * x) →
    let Q := transitionRectangle I b
    let p := gaussianExitProbability (gaussianLaw F) Q
    |exitProbability μ (selfNormalizedSum Y) Q / p - 1| ≤
      C * (β * (H / z) ^ 3 + Real.exp (-(m * H)) / p)

/-- The unit-diagonal instance of Eq. (D.4) used in restoring discarded rows. -/
def TransitionBandCovarianceInput (a c C : ℝ) : Prop :=
  ∀ {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ),
    (∀ j, (F * F.transpose) j j = 1) → (∀ j, (G * G.transpose) j j = 1) →
    transitionTwoSidedGap (F * F.transpose) c → transitionTwoSidedGap (G * G.transpose) c →
    ∀ {x : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 →
    ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f - x| ≤ (c / 12) * x) →
    let Q := transitionRectangle I b
    let pF := gaussianExitProbability (gaussianLaw F) Q
    let pG := gaussianExitProbability (gaussianLaw G) Q
    |Real.log (pG / pF)| ≤ C * (1 + x) ^ 2 * matrixMaxEntryNorm (G * G.transpose - F * F.transpose)

end

end ModerateDeviations
