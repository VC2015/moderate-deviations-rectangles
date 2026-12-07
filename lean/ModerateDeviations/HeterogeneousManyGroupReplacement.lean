import ModerateDeviations.HeterogeneousManyGroupTaylorRemainder
import ModerateDeviations.HeterogeneousGroupedScores

/-! Row replacement for the actual beta-smoothed test on prescribed groups. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

namespace RetainedReplacementStep

private theorem measurable_manyGroupUpdatedTest {C C' ι : Type*}
    [Fintype C] [Fintype C'] [Fintype ι] [Nonempty C] [Nonempty C']
    (R : RetainedReplacementStep C C' ι) (hχ : Measurable R.parameters.cutoff) :
    Measurable R.manyGroupUpdatedTest := by
  have hs : Continuous (manyGroupSmoothMaximum (C := C) R.parameters.scale) :=
    (manyGroupSmoothMaximum_contDiff (n := 0) _).continuous
  have hs' : Continuous (manyGroupSmoothMaximum (C := C') R.parameters.scale) :=
    (manyGroupSmoothMaximum_contDiff (n := 0) _).continuous
  unfold manyGroupUpdatedTest manyGroupOuterTestValue
    ReplacementScoreFamily.updated ReplacementScoreFamily.withIncomingRow
    ReplacementScoreFamily.factor replacementExponential scaledReplacementScore replacementScore
    addObservationRatio
  dsimp only
  fun_prop

/-- At a fixed retained state, the actual beta-smoothed test has a
weighted incoming-moment bound after the common quadratic polynomial cancels. -/
theorem integral_manyGroupUpdatedTest_sub_rowGaussian_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    {C C' : Type*} [Fintype C] [Fintype C'] [Nonempty C] [Nonempty C']
    (R : RetainedReplacementStep C C' (Fin d)) (hF : R.first.Valid) (hG : R.second.Valid)
    {q K₁ K₂ K₃ : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hT : 0 ≤ R.temperature)
    (hτ : 0 < R.parameters.scale) (hτ₁ : R.parameters.scale ≤ 1)
    (ha : |R.parameters.firstCoefficient| ≤ 1) (hb : |R.parameters.secondCoefficient| ≤ 2)
    (hgain : ∀ c, 0 ≤ R.parameters.firstGain c ∧ R.parameters.firstGain c ≤ 1)
    (hgain' : ∀ c, 0 ≤ R.parameters.secondGain c ∧ R.parameters.secondGain c ≤ 1)
    (hχ : ContDiff ℝ 3 R.parameters.cutoff) (hχ₀ : ∀ y, |R.parameters.cutoff y| ≤ 1)
    (hχ₁ : ∀ y, |deriv R.parameters.cutoff y| ≤ K₁)
    (hχ₂ : ∀ y, |iteratedDeriv 2 R.parameters.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 R.parameters.cutoff y| ≤ K₃)
    (hXq : ∀ j, Integrable (fun ω => |X i ω j| ^ q) μ) :
    |(∫ ω, R.manyGroupUpdatedTest (X i ω) ∂μ) - ∫ z, R.manyGroupUpdatedTest z ∂gaussianLaw A| ≤
      (20480 * manyGroupOuterTaylorConstant R.parameters.scale K₁ K₂ K₃ *
        replacementScalarEnvelope R.temperature ^ 3) *
      ((∫ ω, R.weightedMoment q (X i ω) ∂μ) + ∫ z, R.weightedMoment q z ∂gaussianLaw A) := by
  have hOuter : ContDiffAt ℝ 2 (manyGroupOuterTestValue R.parameters) (1, 1) :=
    manyGroupOuterTestValue_contDiffAt R.parameters (m := 2) (hχ.of_le (by decide))
      (fun _ => one_ne_zero) (fun _ => one_ne_zero)
  exact R.integral_outerUpdate_sub_rowGaussian_le hX i A hA (manyGroupOuterTestValue R.parameters)
    (by linarith only [hq₂]) hOuter (measurable_manyGroupUpdatedTest R hχ.continuous.measurable)
    (fun _ => hχ₀ _) hXq
    (R.manyGroup_pointwise_remainder_le hF hG hq₂ hq₃ hT hτ hτ₁ ha hb hgain hgain' hχ hχ₀ hχ₁ hχ₂ hχ₃)

end RetainedReplacementStep

namespace Observations

set_option maxHeartbeats 1200000 in
/-- Replacement estimate for the actual signed rectangle score tests. The
constants in the good term come from the cutoff derivatives, and the bad
term is the probability cost of the retained denominator floor. -/
theorem integral_manyGroupScoreTest_sub_matchedGaussianProduct_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    {C : Type*} [Fintype C] [Nonempty C] (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    {τ lam offset first second : ℝ} {χ : ℝ → ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlam : 1 ≤ lam) (hfirst : |first| ≤ 1) (hsecond : |second| ≤ 2)
    {K₁ K₂ K₃ : ℝ} (hχ : ContDiff ℝ 3 χ) (hχ₀ : ∀ y, |χ y| ≤ 1)
    (hχ₁ : ∀ y, |deriv χ y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 χ y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 χ y| ≤ K₃)
    {q K B : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hB : 0 < B)
    (hXq : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    let N := (n : ℝ) + 1
    let test := manyGroupScoreTest group sign bound τ lam offset first second χ ∘
      selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k)
    let M := 20480 * manyGroupOuterTaylorConstant τ K₁ K₂ K₃ * replacementScalarEnvelope lam ^ 3
    let D := M * (4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * N ^ (-(q / 2)))
    let L := ∑ c, 2000 * (Real.log (Real.exp 1 * ((group c).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
        ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤
      N * (D * (L + L) + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) := by
  intro N test M D L
  let J (c : C) := ↥(group c)
  letI (c : C) : Nonempty (J c) := (hgroup c).to_subtype
  let groupIdx (c : C) (j : J c) : Fin d := j.val
  have hTest : Measurable test :=
    (measurable_manyGroupScoreTest group sign bound τ lam offset first second hχ.continuous.measurable).comp
      measurable_selfNormalizedArray
  have hBound (a : Fin (n + 1) → Vector d) : |test a| ≤ 1 := hχ₀ _
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans (hχ₁ 0)
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans (hχ₂ 0)
  have hK₃ : 0 ≤ K₃ := (abs_nonneg _).trans (hχ₃ 0)
  let R : Fin (n + 1) → (Fin n → Vector d) → RetainedReplacementStep C C (Fin d) :=
    fun _ a => groupedScoreReplacementStep group sign bound τ lam offset first second χ a
  have hN : 0 < N / 2 := by dsimp [N]; positivity
  have hM : 0 ≤ M := by
    have hD := zero_le_one.trans (manyGroupOuterTaylorConstant_ge_one hτ hK₁ hK₂ hK₃)
    have hU : 0 ≤ replacementScalarEnvelope lam := by
      have hl : 0 ≤ lam := by linarith
      unfold replacementScalarEnvelope
      positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hD) (pow_nonneg hU 3)
  have hSmooth (a : Fin n → Vector d) :=
    groupedScoreReplacementStep_smoothBounds group hgroup sign bound hsign (offset := offset) a
      hτ hτ₁ hlam hfirst hsecond hχ hχ₁ hχ₂ hχ₃
  have hComp := h.integral_sub_matchedGaussianProduct_le_grouped_of_rowErrors
    groupIdx groupIdx test hTest hBound R hq₂ hq₃ hK hB hM hXq hMom hRemoved hLoss
    (fun _ a _ => (hSmooth a).validFirst) (fun _ a _ => (hSmooth a).validSecond)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ a ha c j => groupedRetainedIncomingScale_abs_le group sign hsign a hN ha c j)
    (fun _ a ha c j => groupedRetainedIncomingScale_abs_le group sign hsign a hN ha c j)
  have hRow (i : Fin (n + 1)) (a : Fin n → Vector d) (ha : ∀ j, N / 2 ≤ ∑ l, a l j ^ 2) :
      |(∫ ω, test (i.insertNth (X i ω) a) ∂μ) -
        ∫ z, test (i.insertNth z a) ∂gaussianLaw (h.matchedRowGaussianFactor i)| ≤
        M * ((∫ ω, (R i a).weightedMoment q (X i ω) ∂μ) +
          ∫ z, (R i a).weightedMoment q z ∂gaussianLaw (h.matchedRowGaussianFactor i)) := by
    have hInsert (y : Vector d) : test (i.insertNth y a) = (R i a).manyGroupUpdatedTest y :=
      manyGroupScoreTest_insertNth_eq group hgroup sign bound hsign τ lam offset first second χ
        i a y (fun j => hN.trans_le (ha j))
    have hFibre : (∫ ω, test (i.insertNth (X i ω) a) ∂μ) =
        ∫ ω, (R i a).manyGroupUpdatedTest (X i ω) ∂μ :=
      integral_congr_ae (ae_of_all μ fun ω => hInsert (X i ω))
    have hGFibre : (∫ z, test (i.insertNth z a) ∂gaussianLaw (h.matchedRowGaussianFactor i)) =
        ∫ z, (R i a).manyGroupUpdatedTest z ∂gaussianLaw (h.matchedRowGaussianFactor i) :=
      integral_congr_ae (ae_of_all _ hInsert)
    rw [hFibre, hGFibre]
    exact (R i a).integral_manyGroupUpdatedTest_sub_rowGaussian_le h i (h.matchedRowGaussianFactor i)
      (h.matchedRowGaussianFactor_covariance i) (hSmooth a).validFirst (hSmooth a).validSecond
      hq₂ hq₃ (hSmooth a).temperature_nonneg hτ hτ₁ hfirst hsecond
      (hSmooth a).firstGain_range (hSmooth a).secondGain_range hχ hχ₀ hχ₁ hχ₂ hχ₃ (hXq i)
  simpa only [J, Fintype.card_coe] using hComp hRow

end Observations

end ModerateDeviations
