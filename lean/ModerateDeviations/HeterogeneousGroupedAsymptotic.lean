import ModerateDeviations.HeterogeneousGroupedRelative
import ModerateDeviations.HeterogeneousRelative

/-!
# The prescribed-group relative rectangle reduction

A uniform additive comparison at small grouped moment rate implies uniform
relative comparison for the original rectangles after independent copying.
-/

noncomputable section

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped Topology

universe u

/-- The grouped additive input required in Appendix C.3. The same tolerance
for the grouped moment rate works for all partitions and observation arrays. -/
def HeterogeneousGroupedAdditiveInput (q K c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n d groups : ℕ) (Ω : Type u) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector d) (h : Observations μ X)
      (group : Fin d → Fin groups), Function.Surjective group →
      (∀ j l, j ≠ l → group j = group l → correlation μ X j l ≤ 1 - c) →
      (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
      (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
      groupedMomentRate n q 1 group ≤ δ →
      ∀ A : ClosedRectangle d,
        |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤ ε

/-- The printed little-o condition is the vanishing of the normalized
grouped moment rate. -/
theorem groupedMomentRate_tendsto_zero_of_isLittleO
    {d groups : ℕ → ℕ} (group : ∀ n, Fin (d n) → Fin (groups n))
    {α : ℕ → ℝ} {q : ℝ}
    (hScale : (fun n => groupedMomentLogSum q (α n) (group n)) =o[atTop]
      fun n => (n : ℝ) ^ ((q - 2) / 2)) :
    Tendsto (fun n => groupedMomentRate n q (α n) (group n)) atTop (𝓝 0) := by
  have hDenom : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((q - 2) / 2) = 0 →
      groupedMomentLogSum q (α n) (group n) = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact fun hz => ((Real.rpow_pos_of_pos hn₀ _).ne' hz).elim
  refine ((isLittleO_iff_tendsto' hDenom).mp hScale).congr'
    (Eventually.of_forall fun n => ?_)
  change groupedMomentLogSum q (α n) (group n) / (n : ℝ) ^ ((q - 2) / 2) =
    (n : ℝ) ^ (1 - q / 2) * groupedMomentLogSum q (α n) (group n)
  rw [show 1 - q / 2 = -((q - 2) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  exact (div_eq_mul_inv _ _).trans (mul_comm _ _)

/-- Under the grouped additive input, the prescribed-group relative error
vanishes uniformly over the observations and all eligible rectangles. -/
theorem eventually_heterogeneousGrouped_rectangle_relative_of_additive
    {d groups : ℕ → ℕ} (group : ∀ n, Fin (d n) → Fin (groups n))
    (hGroup : ∀ n, Function.Surjective (group n))
    {α : ℕ → ℝ} {q K c : ℝ} (hq : 0 ≤ q) (hc : c ≤ 1)
    (hAdd : HeterogeneousGroupedAdditiveInput.{u} q K c)
    (hα : ∀ᶠ n in atTop, 0 < α n)
    (hScale : (fun n => groupedMomentLogSum q (α n) (group n)) =o[atTop]
      fun n => (n : ℝ) ^ ((q - 2) / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ j l, j ≠ l → group n j = group n l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
          |exitProbability μ (selfNormalizedSum X) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  let η := min (ε / 16) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₈ : η ≤ 1 / 8 := min_le_right _ _
  have hηε : 16 * η ≤ ε := by
    have hb : η ≤ ε / 16 := min_le_left _ _
    linarith only [hb]
  obtain ⟨δ, hδ, hBound⟩ := hAdd η hη
  have hRate := groupedMomentRate_tendsto_zero_of_isLittleO group hScale
  filter_upwards [hα, hRate.eventually_le_const hδ] with n hαn hRaten
  intro Ω _ μ _ X h hGap hInt hMom A hTail
  refine (relative_selfNormalized_of_copyArray_additive h A hαn hTail hη₈ ?_).trans hηε
  intro k hk hkα
  let hRep := observations_copyArray (k := k) h hk
  have hRepMom := heterogeneous_absMoment_copyArray (k := k) h hq hInt hMom
  have hRepRate := (groupedMomentRate_copy_le (n := n) (hGroup n) hk hq hαn hkα).trans hRaten
  exact hBound n (k * d n) (groups n) (Fin k → Ω) (copyMeasure k μ)
    (copyArray (k := k) X) hRep (copyGroupMap (k := k) (group n))
    (copyGroupMap_surjective (hGroup n) hk)
    (correlation_copyArray_withinGroup_le h (group n) hc hGap)
    (fun i j => (hRepMom i j).1) (fun i j => (hRepMom i j).2) hRepRate
    (copyRectangle (k := k) A)

end ModerateDeviations
