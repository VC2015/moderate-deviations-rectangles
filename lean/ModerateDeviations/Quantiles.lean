import Mathlib

namespace ModerateDeviations

/-- Arithmetic in (3.3) after the event inclusions for the two fixed thresholds.
The two probability inequalities for `Q` already include the sample failure probability `β`. -/
theorem same_sample_size_bound
    {α δ r β Q sMinus sPlus : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hδsmall : δ < 1 / 4) (hr : 0 ≤ r)
    (hLower : sPlus - β ≤ Q) (hUpper : Q ≤ sMinus + β)
    (hSamplingLower : (1 - r) * α / (1 + δ) ≤ sPlus)
    (hSamplingUpper : sMinus ≤ (1 + r) * α / (1 - δ)) :
    |Q / α - 1| ≤ (4 / 3) * (r + δ) + β / α := by
  have hPlus : 0 < 1 + δ := by linarith
  have hMinus : 0 < 1 - δ := by linarith
  have hRate : 0 ≤ (4 / 3 : ℝ) * (r + δ) := by positivity
  have hLowerRate : (r + δ) / (1 + δ) ≤ (4 / 3) * (r + δ) := by
    apply (div_le_iff₀ hPlus).2
    calc
      r + δ ≤ (4 / 3 : ℝ) * (r + δ) := by linarith
      _ = (4 / 3 : ℝ) * (r + δ) * 1 := by ring
      _ ≤ (4 / 3 : ℝ) * (r + δ) * (1 + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) hRate
  have hUpperRate : (r + δ) / (1 - δ) ≤ (4 / 3) * (r + δ) := by
    apply (div_le_iff₀ hMinus).2
    calc
      r + δ = (4 / 3 : ℝ) * (r + δ) * (3 / 4) := by ring
      _ ≤ (4 / 3 : ℝ) * (r + δ) * (1 - δ) :=
        mul_le_mul_of_nonneg_left (by linarith) hRate
  have hQLower : (1 - r) / (1 + δ) - β / α ≤ Q / α := by
    calc
      (1 - r) / (1 + δ) - β / α = ((1 - r) * α / (1 + δ) - β) / α := by
        field_simp [ne_of_gt hα, ne_of_gt hPlus] <;> ring
      _ ≤ Q / α := (div_le_div_iff_of_pos_right hα).2 (by linarith)
  have hQUpper : Q / α ≤ (1 + r) / (1 - δ) + β / α := by
    calc
      Q / α ≤ ((1 + r) * α / (1 - δ) + β) / α :=
        (div_le_div_iff_of_pos_right hα).2 (by linarith)
      _ = (1 + r) / (1 - δ) + β / α := by
        field_simp [ne_of_gt hα, ne_of_gt hMinus] <;> ring
  have hLowerIdentity : 1 - (1 - r) / (1 + δ) = (r + δ) / (1 + δ) := by
    field_simp [ne_of_gt hPlus] <;> ring
  have hUpperIdentity : (1 + r) / (1 - δ) - 1 = (r + δ) / (1 - δ) := by
    field_simp [ne_of_gt hMinus] <;> ring
  apply abs_le.mpr
  constructor
  · linarith only [hQLower, hLowerIdentity, hLowerRate]
  · linarith only [hQUpper, hUpperIdentity, hUpperRate]

/-- An exceptional probability equal to the nominal level contributes one to the
relative bound, even when that level tends to zero. -/
theorem relative_exception_at_vanishing_level {α : ℕ → ℝ}
    (hα : ∀ n, 0 < α n) (_hLimit : Filter.Tendsto α Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ α n / α n) Filter.atTop (nhds 1) := by
  have hConstant : (fun n ↦ α n / α n) = fun _ : ℕ ↦ (1 : ℝ) := by
    funext n
    exact div_self (ne_of_gt (hα n))
  rw [hConstant]
  exact tendsto_const_nhds

/-- Quantile bracketing for a positive population cutoff. Strict conditional
decrease at positive thresholds makes the lower inequality valid at equality. -/
theorem quantile_bracket_of_strict_tail {tail : ℝ → ℝ} {α qMinus qPlus : ℝ}
    (hMonotone : Antitone tail) (hStrict : StrictAntiOn tail (Set.Ioi (0 : ℝ)))
    (hPositive : 0 < qMinus) (hLower : α ≤ tail qMinus) (hUpper : tail qPlus ≤ α) :
    qMinus ≤ sInf {t | tail t ≤ α} ∧ sInf {t | tail t ≤ α} ≤ qPlus := by
  let S : Set ℝ := {t | tail t ≤ α}
  have hqPlus : qPlus ∈ S := hUpper
  have hLowerBound : qMinus ∈ lowerBounds S := by
    intro t ht
    change tail t ≤ α at ht
    by_contra! htq
    have hExcess : α < tail t := by
      by_cases htPos : 0 < t
      · exact hLower.trans_lt (hStrict htPos hPositive htq)
      · have hHalf : 0 < qMinus / 2 := by linarith
        have hHalfLt : qMinus / 2 < qMinus := by linarith
        have htHalf : t ≤ qMinus / 2 := (le_of_not_gt htPos).trans hHalf.le
        exact (hLower.trans_lt (hStrict hHalf hPositive hHalfLt)).trans_le
          (hMonotone htHalf)
    exact (not_lt_of_ge ht) hExcess
  exact ⟨le_csInf ⟨qPlus, hqPlus⟩ hLowerBound, csInf_le ⟨qMinus, hLowerBound⟩ hqPlus⟩

/-- Strict excess at the lower bracket suffices for a general nested family,
including conditional tails that have plateaus. -/
theorem quantile_bracket_of_strict_lower {tail : ℝ → ℝ} {α qMinus qPlus : ℝ}
    (hMonotone : Antitone tail) (hLower : α < tail qMinus) (hUpper : tail qPlus ≤ α) :
    qMinus ≤ sInf {t | tail t ≤ α} ∧ sInf {t | tail t ≤ α} ≤ qPlus := by
  let S : Set ℝ := {t | tail t ≤ α}
  have hqPlus : qPlus ∈ S := hUpper
  have hLowerBound : qMinus ∈ lowerBounds S := by
    intro t ht
    change tail t ≤ α at ht
    by_contra! htq
    exact (not_lt_of_ge ht) (hLower.trans_le (hMonotone htq.le))
  exact ⟨le_csInf ⟨qPlus, hqPlus⟩ hLowerBound, csInf_le ⟨qMinus, hLowerBound⟩ hqPlus⟩

/-- Choosing the population brackets with slack gives strict conditional excess
at the lower bracket for the positive parameter domain of a nested family. -/
theorem positive_quantile_bracket_of_relative_errors_with_slack
    {tail : ℝ → ℝ} {α δ ε xMinus xPlus : ℝ}
    (hMonotone : AntitoneOn tail (Set.Ioi (0 : ℝ)))
    (hα : 0 < α) (hδ : 0 ≤ δ) (hSlack : δ < ε) (hε : ε < 1 / 4)
    (hxMinus : 0 < xMinus) (hxPlus : 0 < xPlus)
    (hMinus : |tail xMinus / (α / (1 - ε)) - 1| ≤ δ)
    (hPlus : |tail xPlus / (α / (1 + ε)) - 1| ≤ δ) :
    xMinus ≤ sInf {t | 0 < t ∧ tail t ≤ α} ∧
      sInf {t | 0 < t ∧ tail t ≤ α} ≤ xPlus := by
  have hDenMinus : 0 < 1 - ε := by linarith
  have hDenPlus : 0 < 1 + ε := by linarith
  have hGap : 0 < α * (ε - δ) := mul_pos hα (sub_pos.mpr hSlack)
  have hLower : α < tail xMinus := by
    calc
      α < (1 - δ) * (α / (1 - ε)) := by
        rw [← mul_div_assoc]
        exact (lt_div_iff₀ hDenMinus).mpr (by nlinarith only [hGap])
      _ ≤ tail xMinus := (le_div_iff₀ (div_pos hα hDenMinus)).mp
        (by linarith only [(abs_le.mp hMinus).1])
  have hUpper : tail xPlus < α := by
    calc
      tail xPlus ≤ (1 + δ) * (α / (1 + ε)) :=
        (div_le_iff₀ (div_pos hα hDenPlus)).mp (by linarith only [(abs_le.mp hPlus).2])
      _ < α := by
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ hDenPlus).mpr (by nlinarith only [hGap])
  let S : Set ℝ := {t | 0 < t ∧ tail t ≤ α}
  have hMem : xPlus ∈ S := ⟨hxPlus, hUpper.le⟩
  have hLB : xMinus ∈ lowerBounds S := by
    intro t ht
    obtain ⟨htPos, htProb⟩ := ht
    by_contra hNot
    exact (not_lt_of_ge htProb)
      (hLower.trans_le (hMonotone htPos hxMinus (le_of_lt (lt_of_not_ge hNot))))
  exact ⟨le_csInf ⟨xPlus, hMem⟩ hLB, csInf_le ⟨xMinus, hLB⟩ hMem⟩

open MeasureTheory in
/-- The two event inclusions for same-sample calibration do not require
independence of the random quantile and the statistic. -/
theorem same_sample_event_probability_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {bad plus minus reject : Set Ω}
    (hLower : plus \ bad ⊆ reject) (hUpper : reject ⊆ minus ∪ bad) :
    μ.real plus - μ.real bad ≤ μ.real reject ∧
      μ.real reject ≤ μ.real minus + μ.real bad := by
  have hPlus : plus ⊆ reject ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    · exact Or.inl (hLower ⟨hx, hb⟩)
  constructor
  · have h := (measureReal_mono (μ := μ) hPlus).trans (measureReal_union_le _ _)
    linarith
  · exact (measureReal_mono (μ := μ) hUpper).trans (measureReal_union_le _ _)

end ModerateDeviations
