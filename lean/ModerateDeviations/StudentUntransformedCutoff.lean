import ModerateDeviations.StudentTransform
import ModerateDeviations.MaximumReduction
import ModerateDeviations.Quantiles

/-! Same-sample Student calibration at an untransformed cutoff. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

theorem studentInverse_sq_lt {n : ℕ} (hn : 1 < n) (x : ℝ) :
    studentInverse n x ^ 2 < (n : ℝ) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans hnR
  have hD : 0 < (n : ℝ) - 1 + x ^ 2 := add_pos_of_pos_of_nonneg (sub_pos.mpr hnR) (sq_nonneg _)
  rw [studentInverse, mul_pow, Real.sq_sqrt (div_nonneg hnPos.le hD.le), ← mul_div_assoc]
  apply (div_lt_iff₀ hD).mpr
  nlinarith only [mul_pos hnPos (sub_pos.mpr hnR)]

theorem studentInverse_monotone {n : ℕ} (hn : 1 < n) : Monotone (studentInverse n) := by
  intro x y hxy
  by_contra! h
  have hInc := studentTransform_strictMonoOn hn (studentInverse_sq_lt hn y).le
    (studentInverse_sq_lt hn x).le h
  rw [studentTransform_inverse hn, studentTransform_inverse hn, EReal.coe_lt_coe_iff] at hInc
  exact (not_le_of_gt hInc) hxy

/-- The event of exceeding a finite Student cutoff is the corresponding
one-sided or absolute self-normalized event at the inverse cutoff. -/
theorem student_maximum_untransformed_exceedance_iff {n d : ℕ}
    (hn : 1 < n) (hd : 0 < d) (kind : MaximumKind) (Y : Fin n → Vector d) (m : Vector d)
    {x : ℝ} (hx : 0 ≤ x) :
    (∃ j, (x : EReal) < columnStudent (fun i => Y i j) (m j) ∨
      (kind = .absolute ∧ columnStudent (fun i => Y i j) (m j) < -(x : EReal))) ↔
      studentInverse n x < kind.value hd (fun j => columnRatioAbout (fun i => Y i j) (m j)) := by
  let r := studentInverse n x
  have hr : 0 ≤ r := by unfold r studentInverse; positivity
  have hDomain : r ^ 2 ≤ (n : ℝ) := (studentInverse_sq_lt hn x).le
  cases kind
  · have hPoint (j : Fin d) := columnStudent_cutoff_lt_iff hn (fun i => Y i j) (m j) r hDomain
    simp only [r, studentTransform_inverse hn] at hPoint
    simp only [reduceCtorEq, false_and, or_false, hPoint, MaximumKind.value, oneSidedMaximum]
    rw [Finset.lt_sup'_iff]
    simp
  · have hPoint (j : Fin d) := columnStudent_abs_cutoff_lt_iff hn (fun i => Y i j) (m j) r hDomain
    simp only [r, studentTransform_inverse hn] at hPoint
    simp only [true_and, hPoint, MaximumKind.value, absoluteMaximum]
    rw [← not_le, pi_norm_le_iff_of_nonneg hr]
    simp only [Real.norm_eq_abs, not_forall, not_le, r]

/-- An untransformed same-sample cutoff uses only the two deterministic
sampling bounds at the inverses of its bracketing thresholds. -/
theorem student_untransformed_same_sample_relative_of_brackets {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (kind : MaximumKind) (Y : Ω → Fin n → Vector d) (m : Vector d)
    (q : Ω → ℝ) (bad : Set Ω) {α δ r β qMinus qPlus : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hδSmall : δ < 1 / 4) (hr : 0 ≤ r)
    (hq : ∀ ω ∉ bad, 0 ≤ q ω ∧ qMinus ≤ q ω ∧ q ω ≤ qPlus)
    (hBad : μ.real bad ≤ β)
    (hLower : (1 - r) * α / (1 + δ) ≤ μ.real {ω | studentInverse n qPlus <
      kind.value hd (fun j => columnRatioAbout (fun i => Y ω i j) (m j))})
    (hUpper : μ.real {ω | studentInverse n qMinus <
      kind.value hd (fun j => columnRatioAbout (fun i => Y ω i j) (m j))} ≤
      (1 + r) * α / (1 - δ)) :
    |μ.real {ω | ∃ j, (q ω : EReal) < columnStudent (fun i => Y ω i j) (m j) ∨
      (kind = .absolute ∧ columnStudent (fun i => Y ω i j) (m j) < -(q ω : EReal))} / α - 1| ≤
      (4 / 3) * (r + δ) + β / α := by
  let T (ω : Ω) := kind.value hd (fun j => columnRatioAbout (fun i => Y ω i j) (m j))
  let plus := {ω | studentInverse n qPlus < T ω}
  let minus := {ω | studentInverse n qMinus < T ω}
  let reject := {ω | ∃ j, (q ω : EReal) < columnStudent (fun i => Y ω i j) (m j) ∨
    (kind = .absolute ∧ columnStudent (fun i => Y ω i j) (m j) < -(q ω : EReal))}
  have hLeft : plus \ bad ⊆ reject := by
    rintro ω ⟨hω, hωBad⟩
    obtain ⟨hq₀, -, hqPlus⟩ := hq ω hωBad
    exact (student_maximum_untransformed_exceedance_iff hn hd kind (Y ω) m hq₀).2
      ((studentInverse_monotone hn hqPlus).trans_lt hω)
  have hRight : reject ⊆ minus ∪ bad := by
    intro ω hω
    by_cases hωBad : ω ∈ bad
    · exact Or.inr hωBad
    · obtain ⟨hq₀, hqMinus, -⟩ := hq ω hωBad
      refine Or.inl ((studentInverse_monotone hn hqMinus).trans_lt ?_)
      exact (student_maximum_untransformed_exceedance_iff hn hd kind (Y ω) m hq₀).1 hω
  obtain ⟨hL, hU⟩ := same_sample_event_probability_bounds μ hLeft hRight
  exact same_sample_size_bound hα hδ hδSmall hr (by linarith only [hL, hBad])
    (by linarith only [hU, hBad]) hLower hUpper

end

end ModerateDeviations
