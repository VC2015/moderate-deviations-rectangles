import ModerateDeviations.StudentGroupPValue
import ModerateDeviations.InferenceBounds

/-! Relative calibration of the actual group multiplier p-value, including ties. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- At two deterministic levels, the actual same-sample rejection bounds
give relative accuracy for the weak group p-value event. The exceptional
probability includes samples where the entire group has zero variances. -/
theorem studentGroupPValue_relative_of_same_sample_brackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n d : ℕ} (Y : Ω → Fin n → Vector d)
    (m : Vector d) (bad : Set Ω) {u ε r β : ℝ}
    (hu : 0 < u) (hε : 0 < ε) (hUpperLevel : (1 + ε) * u < 1) (hr : 0 ≤ r)
    (hBad : μ.real bad ≤ β)
    (hGroup : ∀ ω ∉ bad, ¬ ∀ j, columnSampleVariance (fun i => Y ω i j) = 0) :
    let reject (v : ℝ) := {ω |
      sInf {x | centeredAbsoluteMultiplierTail (Y ω) x ≤ v} < studentGroupRatio (Y ω) m}
    |μ.real (reject u) / u - 1| ≤ r →
    |μ.real (reject ((1 + ε) * u)) / ((1 + ε) * u) - 1| ≤ r →
    |μ.real {ω | studentGroupPValue (Y ω) m ≤ u} / u - 1| ≤ r + ε * (1 + r) + β / u := by
  intro reject hLower hUpper
  have hu' : u < 1 := (show u < (1 + ε) * u by nlinarith only [mul_pos hε hu]).trans hUpperLevel
  refine pvalue_le_relative_error_of_strict_brackets μ (fun ω => studentGroupPValue (Y ω) m)
    reject bad hu hε hr hBad ?_ hLower hUpper
  intro ω hω
  exact ⟨(studentGroupPValue_strict_iff_quantile_exceedance (Y ω) m (hGroup ω hω) hu hu').symm,
    (studentGroupPValue_strict_iff_quantile_exceedance (Y ω) m (hGroup ω hω)
      (mul_pos (by positivity) hu) hUpperLevel).symm⟩

end

end ModerateDeviations
