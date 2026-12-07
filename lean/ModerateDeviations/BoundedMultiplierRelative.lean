import ModerateDeviations.CorrectedMultiplierEvent
import ModerateDeviations.CorrectedMultiplierRelative
import ModerateDeviations.RangeRates
import ModerateDeviations.SignedContrastPairGapComparison
import ModerateDeviations.ThirdMomentCancellationWidth
import ModerateDeviations.Radius

/-! The fixed one-sided gap multiplier comparison in Proposition B.1. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

/-- The rate in Proposition B.1. -/
def multiplierOneSidedRate (n d : ℕ) (g α u : ℝ) : ℝ :=
  tailAdjustedWidth g α *
    Real.sqrt (rectangleLogScale n d α * signedContrastLogScale d u / (n : ℝ)) +
    1 / (n : ℝ) ^ 2

/-- A rate constant depending only on the envelope, one-sided gap, and
constant of the signed-contrast Gaussian comparison. -/
def multiplierOneSidedConstant (B c C : ℝ) : ℝ :=
  let T := 6 * (2 * (8 * B + 304 * B ^ 2) + 1)
  (224 * C / c + 8 * Real.sqrt 10) * T + T + 1

private theorem multiplier_coupling_log_le {n d k : ℕ} {α : ℝ}
    (hn : 2 ≤ n) (hd : 0 < d) (hk : 0 < k) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hkBound : (k : ℝ) ≤ 1 / α) :
    Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2) ≤ 5 * rectangleLogScale n d α := by
  obtain ⟨hH, _, hConf⟩ := replicated_log_confidence_bounds hn hd hk hα hα₁ hkBound
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hn)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hArg : 0 < ((k * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hd)
  have hLogEight : Real.log 8 ≤ 3 := by
    have hTwo : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith only [Real.add_one_le_exp (1 : ℝ)])
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  rw [show 8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2 =
    8 * (((k * d : ℕ) : ℝ) * (n : ℝ) ^ 2) by push_cast; ring]
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity),
    Real.log_mul hArg.ne' (pow_ne_zero 2 hnR.ne'), Real.log_pow]
  norm_num
  rw [Nat.cast_mul] at hConf
  linarith only [hH, hConf, hLogEight]

/-- The Proposition B.1 event needs a signed Gaussian comparison only for
unit-diagonal covariances with a fixed population gap. -/
theorem Observations.boundedMultiplier_relative_of_fixedGapSignedContrastComparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B c u C : ℝ} (hC : 0 ≤ C) (hInput : FixedGapSignedContrastGaussianInput c C)
    (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X)) (hu : 1 ≤ u)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    let Λ := multiplierOneSidedConstant B c C
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (α : ℝ), 0 < α → α ≤ 1 →
        Λ * multiplierOneSidedRate n d h.gaussianWidth α u ≤ 1 / 8 →
        ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤
            16 * Λ * multiplierOneSidedRate n d h.gaussianWidth α u := by
  let L := signedContrastLogScale d u
  let δ := Real.sqrt (L / (n : ℝ))
  let K := 8 * B + 304 * B ^ 2
  let T := 6 * (2 * K + 1)
  let ε := 6 * ((2 * K + 1) * δ)
  let M := (224 * C / c + 8 * Real.sqrt 10) * T
  let Λ := multiplierOneSidedConstant B c C
  let rate (α : ℝ) := multiplierOneSidedRate n d h.gaussianWidth α u
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  obtain ⟨hc₁, hPair⟩ := (le_oneSidedGap_iff (correlation μ X) c).mp hGap
  have hL₀ : 0 ≤ L := by
    change 0 ≤ dimensionLog d + u
    have hdLog : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one h.dimension
    linarith only [hdLog, hu]
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hε : 0 ≤ ε := by dsimp only [ε, K]; positivity
  have hεEq : ε = T * δ := by dsimp only [ε, T]; ring
  have hT : 0 ≤ T := by dsimp only [T, K]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hΛEq : Λ = M + T + 1 := rfl
  have hΛ : 1 ≤ Λ := by linarith only [hΛEq, hM, hT]
  have hTΛ : T ≤ Λ := by linarith only [hΛEq, hM]
  have hMΛ : M ≤ Λ := by linarith only [hΛEq, hT]
  have hLog (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) : 1 ≤ rectangleLogScale n d α := by
    have hOne : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hα₁)
    exact (replicated_log_confidence_bounds (k := 1) h.sampleSize h.dimension Nat.one_pos hα hα₁
      (by simpa only [Nat.cast_one] using hOne)).1
  have hRootEq (α : ℝ) (hH : 0 ≤ rectangleLogScale n d α) :
      Real.sqrt (rectangleLogScale n d α * L / (n : ℝ)) = Real.sqrt (rectangleLogScale n d α) * δ := by
    rw [mul_div_assoc, Real.sqrt_mul hH]
  by_cases hSome : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ Λ * rate α ≤ 1 / 8
  · obtain ⟨α₀, hα₀, hα₀₁, hSmall₀⟩ := hSome
    have hH₀ := hLog α₀ hα₀ hα₀₁
    have hRoot₀ : 1 ≤ Real.sqrt (rectangleLogScale n d α₀) := Real.one_le_sqrt.mpr hH₀
    have hRate₀ : δ / 2 ≤ rate α₀ := by
      unfold rate multiplierOneSidedRate
      rw [hRootEq α₀ (zero_le_one.trans hH₀)]
      have hWidth₀ := h.one_half_le_tailAdjustedWidth α₀
      calc
        _ = (1 / 2 : ℝ) * (1 * δ) := by ring
        _ ≤ tailAdjustedWidth h.gaussianWidth α₀ * (Real.sqrt (rectangleLogScale n d α₀) * δ) :=
          mul_le_mul hWidth₀ (mul_le_mul_of_nonneg_right hRoot₀ hδ) (by positivity)
            ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hWidth₀)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    have hδΛ := mul_le_mul_of_nonneg_left hRate₀ (zero_le_one.trans hΛ)
    have hδ₁ : δ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hΛ hδ
      linarith only [hδΛ, hSmall₀, h]
    have hεSmall : ε ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_right hTΛ hδ
      rw [hεEq]
      linarith only [hδΛ, hSmall₀, h]
    have hLn : L ≤ (n : ℝ) := by
      have hSq := (sq_le_sq₀ hδ zero_le_one).mpr hδ₁
      change Real.sqrt (L / (n : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 at hSq
      rw [Real.sq_sqrt (div_nonneg hL₀ hnR.le), one_pow] at hSq
      exact ((div_le_iff₀ hnR).mp hSq).trans_eq (one_mul _)
    obtain ⟨E, hE, hProb, hOn⟩ := h.corrected_multiplier_factor_event_bounded
      hB hc hc₁ hu hLn hEnvelope hPair hεSmall
    refine ⟨E, hE, hProb, ?_⟩
    intro ω hω centered standardized α hα hα₁ hSmall A hEligible
    obtain ⟨corrected, hUnit, hRows, hContrast⟩ := hOn ω hω
    let H := rectangleLogScale n d α
    let g := tailAdjustedWidth h.gaussianWidth α
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let t := 4 * ε * Real.sqrt (2 * Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2))
    have hp₁ : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
    have hk : 0 < k := replicationCount_pos (hα.trans_le hEligible) hp₁
    have hkBound : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hEligible hp₁
    have hH : 0 ≤ H := zero_le_one.trans (hLog α hα hα₁)
    have hg : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (h.one_half_le_tailAdjustedWidth α)
    have hCap : g ≤ 4 * Real.sqrt H := tailAdjustedWidth_le_width_cap hn h.dimension hα hα₁
      h.gaussianWidth_le_dimension_cap
    have htCap : t ≤ 4 * ε * Real.sqrt (10 * H) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_sqrt
      linarith only [multiplier_coupling_log_le h.sampleSize h.dimension hk hα hα₁ hkBound]
    have hAdd : C * g ^ 2 * (56 * ε / c) ≤ (224 * C / c) * ε * g * Real.sqrt H := by
      have hSq : g ^ 2 ≤ 4 * Real.sqrt H * g := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hCap hg
      calc
        _ ≤ C * (4 * Real.sqrt H * g) * (56 * ε / c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hC) (by positivity)
        _ = _ := by ring
    have hShell : 2 * t * g ≤ 8 * Real.sqrt 10 * ε * g * Real.sqrt H := by
      calc
        _ ≤ 2 * (4 * ε * Real.sqrt (10 * H)) * g := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htCap (by norm_num)) hg
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]; ring
    have hTolerance : C * g ^ 2 * (56 * ε / c) + 2 * t * g + 1 / (n : ℝ) ^ 2 ≤ Λ * rate α := by
      let r := g * Real.sqrt (H * L / (n : ℝ))
      change _ ≤ Λ * (r + 1 / (n : ℝ) ^ 2)
      calc
        _ ≤ (224 * C / c) * ε * g * Real.sqrt H +
            8 * Real.sqrt 10 * ε * g * Real.sqrt H + 1 / (n : ℝ) ^ 2 :=
          add_le_add_right (add_le_add hAdd hShell) _
        _ = M * r + 1 / (n : ℝ) ^ 2 := by
          dsimp only [M, r]
          rw [hεEq, hRootEq α hH]
          ring
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hMΛ (by dsimp only [r]; positivity))
            (by simpa only [one_mul] using
              (mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2)))
    have hRes := h.multiplier_relative_of_corrected_factors_fixedGap hC hInput hGap (fun i => X i ω) corrected
      (by positivity : 0 ≤ 4 * ε) (by positivity : 0 ≤ 56 * ε / c) hα hRows hUnit hContrast A hEligible
      (hTolerance.trans hSmall) centered standardized
    apply hRes.trans
    change 16 * (C * g ^ 2 * (56 * ε / c) + 2 * t * g + 1 / (n : ℝ) ^ 2) ≤
      16 * Λ * rate α
    rw [mul_assoc (16 : ℝ) Λ (rate α)]
    exact mul_le_mul_of_nonneg_left hTolerance (by norm_num)
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
    · rw [measureReal_univ_eq_one]
      linarith only [Real.exp_nonneg (-u)]
    · intro _ _ _ _ α hα hα₁ hSmall
      exact (hSome ⟨α, hα, hα₁, hSmall⟩).elim

/-- The original Proposition B.1 reduction with a general signed comparison. -/
theorem Observations.boundedMultiplier_relative_of_signedContrastComparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B c u C : ℝ} (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C)
    (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X)) (hu : 1 ≤ u)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    let Λ := multiplierOneSidedConstant B c C
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (α : ℝ), 0 < α → α ≤ 1 →
        Λ * multiplierOneSidedRate n d h.gaussianWidth α u ≤ 1 / 8 →
        ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤
            16 * Λ * multiplierOneSidedRate n d h.gaussianWidth α u := by
  exact h.boundedMultiplier_relative_of_fixedGapSignedContrastComparison hC (hInput.fixedGap c)
    hc hGap hu hEnvelope

/-- Gaussian comparison constant on the corrected factors for a fixed
one-sided gap. -/
def fixedGapSignedContrastGaussianConstant (c : ℝ) : ℝ :=
  if hc : 0 < c then
    signedContrastPairComparisonConstant * (Classical.choose (gaussianMaximumMean_fixedGap_width_floor hc))^2
  else 0

theorem fixedGapSignedContrastGaussianConstant_nonneg (c : ℝ) :
    0 ≤ fixedGapSignedContrastGaussianConstant c := by
  unfold fixedGapSignedContrastGaussianConstant signedContrastPairComparisonConstant
  split_ifs <;> positivity

/-- The verified linear signed-contrast comparison applies to corrected
unit-diagonal factors at the width-squared rate on a fixed one-sided gap. -/
theorem fixedGapSignedContrastGaussianComparison {c : ℝ} (hc : 0 < c) :
    FixedGapSignedContrastGaussianInput c (fixedGapSignedContrastGaussianConstant c) := by
  intro d hd A B δ hδ hA hB hGap hContrast
  let Q := Classical.choose (gaussianMaximumMean_fixedGap_width_floor hc)
  have hFloor := (Classical.choose_spec (gaussianMaximumMean_fixedGap_width_floor hc)).2 hd A hA hGap
  change Real.sqrt (dimensionLog d) ≤ Q * gaussianMaximumMean A at hFloor
  have hSquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hFloor 2
  have hLog : 0 ≤ dimensionLog d := zero_le_one.trans (log_exp_mul_nat_ge_one hd)
  rw [Real.sq_sqrt hLog, mul_pow] at hSquare
  have hConstant : 0 ≤ signedContrastPairComparisonConstant := by
    unfold signedContrastPairComparisonConstant
    positivity
  calc
    _ ≤ signedContrastPairComparisonConstant * dimensionLog d * δ :=
      signedContrast_gaussianComparison_unit hd A B hContrast hA hB hδ
    _ ≤ signedContrastPairComparisonConstant * (Q^2 * (gaussianMaximumMean A)^2) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare hConstant) hδ
    _ = _ := by
      rw [fixedGapSignedContrastGaussianConstant, dif_pos hc]
      change _ = (signedContrastPairComparisonConstant * Q ^ 2) * (gaussianMaximumMean A) ^ 2 * δ
      ring

/-- Proposition B.1. One event for the actual sample controls all four
multiplier variants over every eligible rectangle at the printed rate. -/
theorem Observations.boundedMultiplier_relative_oneSidedGap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B c u : ℝ}
    (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X)) (hu : 1 ≤ u)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    let Λ := multiplierOneSidedConstant B c (fixedGapSignedContrastGaussianConstant c)
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 * Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (α : ℝ), 0 < α → α ≤ 1 →
        Λ * multiplierOneSidedRate n d h.gaussianWidth α u ≤ 1 / 8 →
        ∀ A : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget A →
          |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤
            16 * Λ * multiplierOneSidedRate n d h.gaussianWidth α u := by
  exact h.boundedMultiplier_relative_of_fixedGapSignedContrastComparison
    (fixedGapSignedContrastGaussianConstant_nonneg c) (fixedGapSignedContrastGaussianComparison hc)
    hc hGap hu hEnvelope

end

end ModerateDeviations
