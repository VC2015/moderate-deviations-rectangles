import ModerateDeviations.TransitionSharedAmplitudeFirstOrder
import ModerateDeviations.TransitionSharedAmplitudeEnvelope

/-! The matching lower examples with their specified marking probabilities. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped ENNReal Topology

noncomputable section

/-- For the actual marking probabilities in the paper, the normalized
first-order sampling error converges to a strictly negative coefficient. -/
theorem sharedAmplitude_constructed_firstOrder
    {d : ℕ → ℕ} {B x : ℕ → ℝ} {q lam t : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hLam : 0 ≤ lam) (ht : t ≠ 0)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hx : Tendsto x atTop atTop)
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 0))
    (kind : MaximumKind)
    (hCount : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam)) :
    let p := fun n => sharedAmplitudeMarkProbability n (B n) q (x n)
    let hp := fun n => sharedAmplitudeMarkProbability_lt_one n (B n) q (x n)
    let r := transitionIndependentExitLimit lam (sharedAmplitudeLimitingRatio t) - 1
    r < 0 ∧ Tendsto (fun n =>
      (maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n) - 1) /
          sharedAmplitudeRate n (B n) q (x n))
      atTop (𝓝 r) := by
  dsimp only
  exact ⟨sub_neg.mpr (transitionIndependentExitLimit_lt_one hLam
    (sharedAmplitudeLimitingRatio_lt_one ht)),
    sharedAmplitudeSample_maximumExit_firstOrder_printed
      (fun n => sharedAmplitudeMarkProbability_lt_one n (B n) q (x n)) hq hq₃ hLam
      hB hD hx hRate (sharedAmplitudeMarkProbability_mean_eq hB hx hRate) kind t hCount⟩

/-- For the same actual marking probabilities at a positive boundary mean,
the sampling ratio converges to the strict Poisson deficit. -/
theorem sharedAmplitude_constructed_boundary
    {d : ℕ → ℕ} {B x : ℕ → ℝ} {q lam s t : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hLam : 0 ≤ lam) (hs : 0 < s) (ht : t ≠ 0)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hD : ∀ᶠ n in atTop, 0 < d n)
    (hx : Tendsto x atTop atTop)
    (hRate : Tendsto (fun n => sharedAmplitudeRate n (B n) q (x n)) atTop (𝓝 s))
    (kind : MaximumKind)
    (hCount : Tendsto (fun n => (d n : ℝ) * transitionScalarGaussianTail kind (x n)) atTop (𝓝 lam)) :
    let p := fun n => sharedAmplitudeMarkProbability n (B n) q (x n)
    let hp := fun n => sharedAmplitudeMarkProbability_lt_one n (B n) q (x n)
    let r := sharedAmplitudeBoundaryLimit s lam t
    r < 1 ∧ Tendsto (fun n =>
      maximumExit kind (activationSampleLaw n (d n) (p n) (hp n).le)
        (selfNormalizedSum (sharedAmplitudeSampleRows (p n) (sharedAmplitudeSpike n t (x n))))
        (x n) / maximumExit kind (standardGaussian (d n)) id (x n))
      atTop (𝓝 r) := by
  dsimp only
  exact ⟨sharedAmplitudeBoundaryLimit_lt_one hs hLam ht,
    sharedAmplitudeSample_maximumExit_boundary_printed
      (fun n => sharedAmplitudeMarkProbability_lt_one n (B n) q (x n)) hLam hq hq₃
      kind t hx hB hD hCount (sharedAmplitudeMarkProbability_mean_eq hB hx hRate) hRate⟩

end

end ModerateDeviations
