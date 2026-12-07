import ModerateDeviations.TransitionInnerClippingConcentration
import ModerateDeviations.TransitionInnerClippingRetained
import ModerateDeviations.TransitionClippedDenominator

/-! The conditional ordinary-sum sandwich on a positive inner mask. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set

noncomputable section

/-- For a fixed discarded array, the conditional denominator tail and
signed threshold sandwich hold on the same good product law as the
ordinary-sum comparison. -/
theorem transitionInner_conditional_denominator_sandwich {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    {h v H m t x : ℝ} (hh : 0 ≤ h) (hH : 0 < H) (hm : 0 ≤ m) (hDim : Real.log (d : ℝ) ≤ H)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 4) (hx : 0 ≤ x)
    (hBound : ∀ i, ∀ᵐ y ∂P i, ‖y‖ ≤ v)
    (hSecond : ∀ j, (∑ i, ∫ y, y j ^ 2 ∂P i) = 1)
    (mask : Fin n → Bool) (hw : transitionInnerMaskWeight P h mask ≠ 0)
    (bad : Fin n → Vector d) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (hb : ∀ f ∈ I, 0 ≤ b f ∧ b f ≤ 2 * x) :
    let ν := conditionalGoodProductLaw P h
    let Y := fun i g => selectConditionalArrays mask (bad, g) i
    let V := transitionInnerConditionalSquareSum P h mask bad
    let u := (m + 1) * H
    (∀ j, 1 / 2 ≤ V j) → 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u ≤ t →
    let bUpper (f : TransitionFace d) := b f * Real.sqrt (V f.1) + 4 * x * t
    let bLower (f : TransitionFace d) := b f * Real.sqrt (V f.1) - 4 * x * t
    let p := exitProbability ν (selfNormalizedSum Y) (transitionRectangle I b)
    exitProbability ν (sumVector Y) (transitionRectangle I bUpper) - 2 * Real.exp (-(m * H)) ≤ p ∧
      p ≤ exitProbability ν (sumVector Y) (transitionRectangle I bLower) + 2 * Real.exp (-(m * H)) := by
  intro ν Y V u hV hRadius bUpper bLower p
  let gLaw := transitionInnerSelectedProduct P h (fun _ => false)
  let s (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g)
  have hs : Measurable s := (measurable_selectConditionalArrays mask).comp measurable_prodMk_left
  have hEq : gLaw.map s = ν.map s := transitionInner_fixed_bad_map_eq P h mask hw bad
  let E (j : Fin d) := {y : Fin n → Vector d | t < |(∑ i, y i j ^ 2) - V j|}
  have hE (j : Fin d) : MeasurableSet (E j) := by
    apply measurableSet_lt measurable_const
    apply Measurable.abs
    apply Measurable.sub _ measurable_const
    exact Finset.measurable_sum _ (fun i _ =>
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const _)
  have hu : 0 < u := mul_pos (by linarith) hH
  have hEach (j : Fin d) : ν.real (s ⁻¹' E j) ≤ 2 * Real.exp (-u) := by
    have hForce := transitionInner_conditional_denominator_coordinate_tail P hh hu hBound hSecond mask hw bad j
    have hSub : s ⁻¹' E j ⊆ {g | 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u <
        |(∑ i, (selectConditionalArrays mask (bad, g)) i j ^ 2) - V j|} :=
      fun g hg => hRadius.trans_lt (show t < |(∑ i, s g i j ^ 2) - V j| from hg)
    calc
      _ = (ν.map s).real (E j) := (map_measureReal_apply hs (hE j)).symm
      _ = (gLaw.map s).real (E j) := by rw [hEq]
      _ = gLaw.real (s ⁻¹' E j) := map_measureReal_apply hs (hE j)
      _ ≤ _ := (measureReal_mono hSub).trans hForce
  have hAll : ν.real {g | ∃ j, t < |(∑ i, Y i g j ^ 2) - V j|} ≤ 2 * Real.exp (-(m * H)) := by
    have hUnion : {g | ∃ j, t < |(∑ i, Y i g j ^ 2) - V j|} = ⋃ j, s ⁻¹' E j := by
      ext g
      simp [Y, s, E]
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdH : (d : ℝ) ≤ Real.exp H := by rw [← Real.exp_log hd']; exact Real.exp_le_exp.mpr hDim
    rw [hUnion]
    calc
      _ ≤ ∑ j, ν.real (s ⁻¹' E j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin d, 2 * Real.exp (-u) := Finset.sum_le_sum fun j _ => hEach j
      _ = (d : ℝ) * (2 * Real.exp (-u)) := by simp
      _ ≤ Real.exp H * (2 * Real.exp (-u)) := mul_le_mul_of_nonneg_right hdH (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [u]; ring
  obtain ⟨hLower, hUpper⟩ := transition_clipped_denominator_sandwich ν hn Y I b V ht ht₁ hx hV hb
  exact ⟨(sub_le_sub_left hAll _).trans hLower, hUpper.trans (add_le_add_left hAll _)⟩

end

end ModerateDeviations
