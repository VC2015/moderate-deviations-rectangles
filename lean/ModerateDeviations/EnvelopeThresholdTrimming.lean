import ModerateDeviations.Model

/-! Lifting a comparison on trimmed signed thresholds to arbitrary rectangles. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- An exit through at least one signed face, including absent faces. -/
def signedThresholdExit {Ω : Type*} {m : ℕ} (Y : Ω → Vector m) (b : Fin m → EReal) : Set Ω :=
  {ω | ∃ j, b j < (Y ω j : EReal)}

private theorem clipped_signedThresholdExit_bounds {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Vector m) (b : Fin m → EReal) (v η : ℝ)
    (hUpper : μ.real (⋃ j, {ω | v < Y ω j}) ≤ η) :
    let b' := fun j => min (b j) (v : EReal)
    0 ≤ μ.real (signedThresholdExit Y b') - μ.real (signedThresholdExit Y b) ∧
      μ.real (signedThresholdExit Y b') - μ.real (signedThresholdExit Y b) ≤ η := by
  let b' := fun j => min (b j) (v : EReal)
  have hMono : signedThresholdExit Y b ⊆ signedThresholdExit Y b' := by
    rintro ω ⟨j, hj⟩
    exact ⟨j, (min_le_left _ _).trans_lt hj⟩
  have hCover : signedThresholdExit Y b' ⊆
      signedThresholdExit Y b ∪ ⋃ j, {ω | v < Y ω j} := by
    rintro ω ⟨j, hj⟩
    by_cases hAt : b j ≤ (v : EReal)
    · exact Or.inl ⟨j, by simpa only [b', min_eq_left hAt] using hj⟩
    · have hLarge : (v : EReal) < (Y ω j : EReal) := by
        simpa only [b', min_eq_right (le_of_not_ge hAt)] using hj
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, EReal.coe_lt_coe_iff.mp hLarge⟩)
  have hUp := (measureReal_mono (μ := μ) hCover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  exact ⟨sub_nonneg.mpr (measureReal_mono hMono (measure_ne_top _ _)), by linarith⟩

private theorem signedThresholdExit_mass_near_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Vector m) (b : Fin m → EReal)
    {v η : ℝ} {j : Fin m} (hj : b j < ((-v : ℝ) : EReal))
    (hLower : μ.real {ω | Y ω j < -v} ≤ η) :
    1 - η ≤ μ.real (signedThresholdExit Y b) := by
  have hIncl : (signedThresholdExit Y b)ᶜ ⊆ {ω | Y ω j < -v} := by
    intro ω hω
    have hLe : (Y ω j : EReal) ≤ b j :=
      le_of_not_gt (fun hLt => hω ⟨j, hLt⟩)
    exact EReal.coe_lt_coe_iff.mp (hLe.trans_lt hj)
  have hTail := (measureReal_mono (μ := μ) hIncl (measure_ne_top _ _)).trans hLower
  have hCover := measureReal_union_le (μ := μ)
    (signedThresholdExit Y b) (signedThresholdExit Y b)ᶜ
  rw [Set.union_compl_self, measureReal_univ_eq_one] at hCover
  linarith

/-- Uniform scalar tail bounds at the trimming threshold and a comparison
on the finite trimmed thresholds imply the comparison on arbitrary signed
thresholds. The tail budget is paid relative to the nominal level. -/
theorem signedThreshold_relative_of_trimmed
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : Measure E) [IsProbabilityMeasure γ]
    (Y : Ω → Vector m) (Z : E → Vector m)
    {v α η δ : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hYU : μ.real (⋃ j, {ω | v < Y ω j}) ≤ η)
    (hZU : γ.real (⋃ j, {ω | v < Z ω j}) ≤ η)
    (hYL : ∀ j, μ.real {ω | Y ω j < -v} ≤ η)
    (hZL : ∀ j, γ.real {ω | Z ω j < -v} ≤ η)
    (hTrim : ∀ t : Vector m, (∀ j, |t j| ≤ v) →
      α ≤ γ.real (signedThresholdExit Z (fun j => (t j : EReal))) →
      |μ.real (signedThresholdExit Y (fun j => (t j : EReal))) /
        γ.real (signedThresholdExit Z (fun j => (t j : EReal))) - 1| ≤ δ)
    (b : Fin m → EReal) (hLevel : α ≤ γ.real (signedThresholdExit Z b)) :
    |μ.real (signedThresholdExit Y b) / γ.real (signedThresholdExit Z b) - 1| ≤
        δ * (1 + η / α) + η / α := by
  let p := γ.real (signedThresholdExit Z b)
  let s := μ.real (signedThresholdExit Y b)
  have hp : 0 < p := hα.trans_le hLevel
  have hDiv : η / p ≤ η / α := div_le_div_of_nonneg_left hη hα hLevel
  change |s / p - 1| ≤ _
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp]
  by_cases hBelow : ∃ j, b j < ((-v : ℝ) : EReal)
  · obtain ⟨j, hj⟩ := hBelow
    have hs : 1 - η ≤ s := signedThresholdExit_mass_near_one μ Y b hj (hYL j)
    have hp' : 1 - η ≤ p := signedThresholdExit_mass_near_one γ Z b hj (hZL j)
    have hAbs : |s - p| ≤ η := by
      have hs₁ : s ≤ 1 := measureReal_le_one
      have hp₁ : p ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ((div_le_div_of_nonneg_right hAbs hp.le).trans hDiv).trans
      (le_add_of_nonneg_left (mul_nonneg hδ (by positivity)))
  · have hLower (j) : ((-v : ℝ) : EReal) ≤ b j := le_of_not_gt (fun hj => hBelow ⟨j, hj⟩)
    let b' : Fin m → EReal := fun j => min (b j) (v : EReal)
    let t : Vector m := fun j => (b' j).toReal
    have hbL (j) : ((-v : ℝ) : EReal) ≤ b' j :=
      le_min (hLower j) (EReal.coe_le_coe_iff.mpr (by linarith))
    have hbU (j) : b' j ≤ (v : EReal) := min_le_right _ _
    have ht (j) : (t j : EReal) = b' j :=
      EReal.coe_toReal ((hbU j).trans_lt (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe _).trans_le (hbL j)).ne'
    have hLocal (j) : |t j| ≤ v := by
      apply abs_le.mpr
      constructor
      · exact EReal.coe_le_coe_iff.mp (by rw [ht]; exact hbL j)
      · exact EReal.coe_le_coe_iff.mp (by rw [ht]; exact hbU j)
    have hY := clipped_signedThresholdExit_bounds μ Y b v η hYU
    have hZ := clipped_signedThresholdExit_bounds γ Z b v η hZU
    let p' := γ.real (signedThresholdExit Z b')
    let s' := μ.real (signedThresholdExit Y b')
    have hpDiff : 0 ≤ p' - p ∧ p' - p ≤ η := hZ
    have hsDiff : 0 ≤ s' - s ∧ s' - s ≤ η := hY
    have hLevel' : α ≤ p' := hLevel.trans (sub_nonneg.mp hpDiff.1)
    specialize hTrim t hLocal (by simpa only [ht] using hLevel')
    have hTrim' : |s' / p' - 1| ≤ δ := by simpa only [ht] using hTrim
    have hpPos : 0 < p' := hα.trans_le hLevel'
    rw [div_sub_one hpPos.ne', abs_div, abs_of_pos hpPos] at hTrim'
    have hAbs : |s' - p'| ≤ δ * p' := (div_le_iff₀ hpPos).mp hTrim'
    have hChange : |(p' - p) - (s' - s)| ≤ η :=
      abs_le.mpr ⟨by linarith [hpDiff.1, hsDiff.2], by linarith [hpDiff.2, hsDiff.1]⟩
    have hTogether : |s - p| ≤ δ * p + δ * η + η := calc
      _ ≤ |s' - p'| + |(p' - p) - (s' - s)| := by
        convert abs_add_le (s' - p') ((p' - p) - (s' - s)) using 1
        congr 1
        ring
      _ ≤ δ * (p + η) + η :=
        add_le_add (hAbs.trans (mul_le_mul_of_nonneg_left (by linarith [hpDiff.2]) hδ)) hChange
      _ = _ := by ring
    calc
      _ ≤ (δ * p + δ * η + η) / p := div_le_div_of_nonneg_right hTogether hp.le
      _ = δ * (1 + η / p) + η / p := by field_simp; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hDiv _) hδ) hDiv

private theorem union_strictFace_eq_signedThresholdExit {T : Type*} {m : ℕ}
    (W : T → Vector m) (v : ℝ) :
    (⋃ j, {ω | v < W ω j}) = signedThresholdExit W (fun _ => (v : EReal)) := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, signedThresholdExit, EReal.coe_lt_coe_iff]

private theorem strictLowerFace_subset_signedThresholdExit {T : Type*} {m : ℕ}
    (W : T → Vector m) (v : ℝ) (hOpp : ∀ j, ∃ k, ∀ ω, W ω k = -W ω j)
    (j : Fin m) : {ω | W ω j < -v} ⊆ signedThresholdExit W (fun _ => (v : EReal)) := by
  obtain ⟨k, hk⟩ := hOpp j
  intro ω hω
  exact ⟨k, EReal.coe_lt_coe_iff.mpr (by rw [hk]; exact lt_neg.mpr hω)⟩

/-- A comparison on the symmetric trimming box supplies the tail budget for
all faces when the signed coordinates include their opposites. -/
theorem signedThreshold_relative_of_trimmed_with_box
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : Measure E) [IsProbabilityMeasure γ]
    (Y : Ω → Vector m) (Z : E → Vector m)
    (hYOpp : ∀ j, ∃ k, ∀ ω, Y ω k = -Y ω j)
    (hZOpp : ∀ j, ∃ k, ∀ z, Z z k = -Z z j)
    {v α η δ δBox : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hδ : 0 ≤ δ) (hδBox : 0 ≤ δBox)
    (hBoxPos : 0 < γ.real (signedThresholdExit Z (fun _ => (v : EReal))))
    (hBoxBudget : (1 + δBox) * γ.real (signedThresholdExit Z (fun _ => (v : EReal))) ≤ η)
    (hBox : |μ.real (signedThresholdExit Y (fun _ => (v : EReal))) /
      γ.real (signedThresholdExit Z (fun _ => (v : EReal))) - 1| ≤ δBox)
    (hTrim : ∀ t : Vector m, (∀ j, |t j| ≤ v) →
      α ≤ γ.real (signedThresholdExit Z (fun j => (t j : EReal))) →
      |μ.real (signedThresholdExit Y (fun j => (t j : EReal))) /
        γ.real (signedThresholdExit Z (fun j => (t j : EReal))) - 1| ≤ δ)
    (b : Fin m → EReal) (hLevel : α ≤ γ.real (signedThresholdExit Z b)) :
    |μ.real (signedThresholdExit Y b) / γ.real (signedThresholdExit Z b) - 1| ≤
        δ * (1 + η / α) + η / α := by
  have hη : 0 ≤ η := (mul_nonneg (by linarith) hBoxPos.le).trans hBoxBudget
  have hYBox : μ.real (signedThresholdExit Y (fun _ => (v : EReal))) ≤ η := by
    have hUpper := (abs_le.mp hBox).2
    have hAdd : μ.real (signedThresholdExit Y (fun _ => (v : EReal))) /
        γ.real (signedThresholdExit Z (fun _ => (v : EReal))) ≤ 1 + δBox := by linarith
    exact ((div_le_iff₀ hBoxPos).mp hAdd).trans hBoxBudget
  have hZBox : γ.real (signedThresholdExit Z (fun _ => (v : EReal))) ≤ η :=
    (le_mul_of_one_le_left hBoxPos.le (by linarith)).trans hBoxBudget
  exact signedThreshold_relative_of_trimmed μ γ Y Z hv hα hη hδ
    (by rw [union_strictFace_eq_signedThresholdExit]; exact hYBox)
    (by rw [union_strictFace_eq_signedThresholdExit]; exact hZBox)
    (fun j => (measureReal_mono (strictLowerFace_subset_signedThresholdExit Y v hYOpp j)
      (measure_ne_top μ _)).trans hYBox)
    (fun j => (measureReal_mono (strictLowerFace_subset_signedThresholdExit Z v hZOpp j)
      (measure_ne_top γ _)).trans hZBox) hTrim b hLevel

end

end ModerateDeviations
