import ModerateDeviations.HeterogeneousGaussianBandCountProof
import ModerateDeviations.HeterogeneousSingleGap

/-!
# The single-gap relative rectangle and maximum comparisons

The Gaussian near-face count applies to the two finite face groups of
a rectangle. The upper and lower groups each retain the population gap
because all the signs in a group agree.
-/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped Topology

universe u

noncomputable section

/-- The population one-sided gap supplies the Gaussian band count on
each finite face group, with a constant depending only on the gap. -/
theorem heterogeneousSingleGapBandCountInput_proved {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    HeterogeneousSingleGapBandCountInput c (2 * gaussianFaceCountingConstant / c) := by
  intro d F A _ hUnit hGap _ _
  apply heterogeneousGaussianBandCount_of_withinGroupGap F
    (fun s : ↥A.finiteScoreGroups => A.finiteScoreGroup s) A.finiteScoreGroup_nonempty
    A.finiteScoreSign A.finiteScoreBound hUnit
    (fun s j _ => A.abs_finiteScoreSign s j) hc hc₁
  intro s j _ l _ hjl
  cases hs : (s : Bool) <;>
    simpa [ClosedRectangle.finiteScoreSign, hs] using hGap j l hjl

/-- The quantitative additive comparison of Appendix C.3 under the
single population gap and the marginal moment bound. -/
theorem heterogeneousSingleGapAdditiveInput_proved {q K c : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, HeterogeneousSingleGapAdditiveInput.{u} q K c C := by
  have hCounter : 0 < gaussianFaceCountingConstant := zero_lt_one.trans_le gaussianFaceCountingConstant_ge_one
  exact heterogeneousSingleGapAdditiveInput_of_band_count hq hq₃
    ⟨_, div_pos (mul_pos (by norm_num) hCounter) hc,
      heterogeneousSingleGapBandCountInput_proved hc hc₁⟩

private theorem heterogeneousRelativeModulus_nonneg (r : ℝ) : 0 ≤ heterogeneousRelativeModulus r := by
  unfold heterogeneousRelativeModulus
  split
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · exact le_rfl

/-- The finite rectangle and maximum conclusions of Theorem 2.8 hold
with the same positive cutoff and comparison constant. Both constants
are uniform over the sample, dimension, and rectangle or threshold. -/
theorem heterogeneousSingleGap_relative {q K c : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ δ > 0, ∃ C > 0,
      (∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (A : ClosedRectangle d) {α : ℝ}, 0 < α → α ≤ gaussianExitProbability h.gaussianTarget A →
        heterogeneousMomentRate n q (rectangleLogScale n d α) ≤ δ →
        |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
          C * heterogeneousRelativeModulus (heterogeneousMomentRate n q (rectangleLogScale n d α))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) {b x : ℝ}, 0 ≤ b → 0 ≤ x → x ≤ b →
        heterogeneousMomentRate n q (maximaLogScale n b) ≤ δ →
        |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
          C * heterogeneousRelativeModulus (heterogeneousMomentRate n q (maximaLogScale n b))) := by
  obtain ⟨D, hD, hAdd⟩ := heterogeneousSingleGapAdditiveInput_proved.{u} (K := K) hq hq₃ hc hc₁
  obtain ⟨δR, hδR, hRectangle⟩ := heterogeneousRectangle_relative_of_additive
    (show 0 ≤ q by linarith only [hq]) hc₁ hD.le hAdd
  obtain ⟨δM, hδM, hMaximum⟩ := heterogeneousMaximum_relative_of_additive
    hq.le hq₃ hc hc₁ hD.le hAdd
  let CR := heterogeneousRectangleRelativeConstant q D
  let CM := heterogeneousMaximumRelativeConstant q c D
  have hCR : 0 < CR := by
    unfold CR heterogeneousRectangleRelativeConstant
    have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hq₀ : 0 ≤ q := by linarith only [hq]
    positivity
  refine ⟨min δR δM, lt_min hδR hδM, max CR CM, hCR.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro Ω _ μ _ n d X h hGap hInt hMom A α hα hTail hSmall
    exact (hRectangle h hGap hInt hMom A hα hTail (hSmall.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left CR CM) (heterogeneousRelativeModulus_nonneg _))
  · intro Ω _ μ _ n d X h hGap hInt hMom kind b x hb _ hx hSmall
    exact (hMaximum h hGap hInt hMom kind hb hx (hSmall.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right CR CM) (heterogeneousRelativeModulus_nonneg _))

/-- The single-gap rectangle error tends to zero uniformly throughout the
printed little-o range for the dimension and nominal tail probability. -/
theorem eventually_heterogeneousSingleGap_rectangle_relative {d : ℕ → ℕ} {α : ℕ → ℝ}
    {q K c ε : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hd : ∀ n, 0 < d n) (hα : ∀ n, 0 < α n) (hα₁ : ∀ n, α n ≤ 1)
    (hGrowth : (fun n => Real.log (Real.exp 1 * (d n : ℝ) / α n)) =o[atTop]
      fun n => (n : ℝ) ^ ((q - 2) / q)) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
          |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  obtain ⟨D, hD, hAdd⟩ := heterogeneousSingleGapAdditiveInput_proved.{u} (K := K) hq hq₃ hc hc₁
  exact eventually_heterogeneousRectangle_relative_of_additive hq hc₁ hD.le hε hAdd hd hα hα₁ hGrowth

/-- Both single-gap maximum errors tend to zero uniformly in dimension
throughout the printed threshold range. -/
theorem eventually_heterogeneousSingleGap_maximum_relative {b : ℕ → ℝ}
    {q K c ε : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) (x : ℝ), x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  obtain ⟨D, hD, hAdd⟩ := heterogeneousSingleGapAdditiveInput_proved.{u} (K := K) hq hq₃ hc hc₁
  exact eventually_heterogeneousMaximum_relative_of_additive hq hq₃ hc hc₁ hD.le hε hAdd hb₀ hb

/-- Higher marginal moments imply the `o(n^(1/6))` single-gap maximum
range by supplying a third moment bound. -/
theorem eventually_heterogeneousSingleGap_maximum_relative_of_higher_moment {b : ℕ → ℝ}
    {q K c ε : ℝ} (hq : 3 ≤ q) (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ)) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) (x : ℝ), x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  obtain ⟨D, hD, hAdd⟩ := heterogeneousSingleGapAdditiveInput_proved.{u} (K := 1 + K)
    (show (2 : ℝ) < 3 by norm_num) le_rfl hc hc₁
  exact eventually_heterogeneousMaximum_relative_of_higher_moment hq hc hc₁ hD.le hε hAdd hb₀ hb

end

end ModerateDeviations
