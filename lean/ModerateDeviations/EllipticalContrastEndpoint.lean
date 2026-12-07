import ModerateDeviations.EllipticalGaussianRawContrast
import ModerateDeviations.EllipticalRelativeConsistency

/-! The fourth-moment elliptical example in Section 3.1. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

universe u

noncomputable section

/-- The iid elliptical fourth-moment expectation bound with a universal constant. -/
theorem iidEllipticalRawContrastInput_proved : IidEllipticalRawContrastInput 17 := by
  rw [show (17 : ℝ) = 1 + 16 by norm_num]
  exact @iidEllipticalRawContrastInput_of_weightedGaussian 16 gaussianWeightedRawContrastInput_proved

/-- The actual independent elliptical observations have the stated expected
raw contrast error. The same rate times the tail-adjusted squared width
controls the probability of a large raw multiplier relative exit error. -/
theorem elliptical_rawContrast_expectation_and_relative_tail :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n m d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X), 0 < m →
        ∀ (A : Matrix (Fin d) (Fin m) ℝ) (P : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)],
        (∀ i, μ.map (X i) = ((P i).prod (ellipticalUnitSphereLaw m)).map (ellipticalRow A)) →
        (∀ i, ∀ᵐ r ∂P i, 0 ≤ r) →
        ((n : ℝ)⁻¹ * (∑ i, ∫ r : ℝ, r ^ 2 ∂P i) = (m : ℝ)) →
        (∀ i, Integrable (fun r : ℝ => r ^ 4) (P i)) →
        let κ := (∑ i, ∫ r : ℝ, r ^ 4 ∂P i) / ((n : ℝ) * (m : ℝ)^2)
        let s := standardizedSignedContrastWidth A
        let r := (1 + s)^2 * Real.sqrt (κ / (n : ℝ))
        let Δ (ω : Ω) := sInf {δ : ℝ | 0 ≤ δ ∧ SignedContrastError
          (rawSampleSecondMomentMatrix (fun i => X i ω)) (correlation μ X) δ}
        (∫ ω, Δ ω ∂μ) ≤ C * r ∧
          ∀ {α ε : ℝ}, 0 < α → 0 < ε → ε ≤ 2 →
            μ.real {ω | ¬ ∀ R : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget R →
              |gaussianExitProbability (multiplierLaw false false (fun i => X i ω)) R /
                gaussianExitProbability h.gaussianTarget R - 1| ≤ ε} ≤
              C * gaussianTailSquaredWidth h.gaussianFactor α * r / ε := by
  obtain ⟨E, hE, hExpect⟩ := elliptical_rawContrast_expectation_of_iid.{u}
    (by norm_num : (0 : ℝ) < 17) iidEllipticalRawContrastInput_proved
  let C := E * (1 + 16 * signedContrastGaussianConstant)
  have hG := signedContrastGaussianConstant_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ n m d X h hm A P _ hRows hNonneg hNorm hFourth κ s r Δ
  let Q := ellipticalUnitSphereLaw m
  letI : IsProbabilityMeasure Q := ellipticalUnitSphereLaw_isProbability hm
  have hSecond (i : Fin n) : Integrable (fun x : ℝ => x ^ 2) (P i) := by
    apply ((hFourth i).add (integrable_const 1)).mono' (measurable_id.pow_const 2).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change x ^ 2 ≤ x ^ 4 + 1
    nlinarith only [sq_nonneg (x ^ 2 - 1 / 2)]
  have he : (∫ ω, Δ ω ∂μ) ≤ E * r := by
    have hb := hExpect h hm A P Q hRows rfl hNonneg hSecond hNorm hFourth
      (fun j k => (ellipticalUnitSphereLaw_coordinate_moment hm j k).1)
      (fun j k => (ellipticalUnitSphereLaw_coordinate_moment hm j k).2)
    simpa only [Δ, r, s, κ, mul_assoc] using hb
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hGE : 16 * signedContrastGaussianConstant * E ≤ C := by
    dsimp [C]
    linarith only [hE]
  constructor
  · have hEC : E ≤ C := by
      dsimp [C]
      nlinarith only [mul_nonneg hE.le hG]
    exact he.trans (mul_le_mul_of_nonneg_right hEC hr)
  · intro α ε hα hε hε₂
    let Γ := gaussianTailSquaredWidth h.gaussianFactor α
    have hΓ : 0 ≤ Γ := sq_nonneg _
    refine (h.rawMultiplier_relative_failure_le_expectation hα hε hε₂).trans ?_
    apply div_le_div_of_nonneg_right _ hε.le
    calc
      _ ≤ 16 * signedContrastGaussianConstant * Γ * (E * r) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = (16 * signedContrastGaussianConstant * E) * Γ * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGE hΓ) hr

end

end ModerateDeviations
