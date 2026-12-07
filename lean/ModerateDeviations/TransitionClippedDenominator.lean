import ModerateDeviations.TransitionModel
import ModerateDeviations.EnvelopeRestorationRare

/-! The signed threshold sandwich for the clipped conditional denominator. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT Set

noncomputable section

private theorem transition_sqrt_deviation {q v t : ℝ} (ht₁ : t ≤ 1 / 4)
    (hv : 1 / 2 ≤ v) (hqv : |q - v| ≤ t) :
    0 < q ∧ |Real.sqrt q - Real.sqrt v| ≤ 2 * t := by
  have hq : 0 < q := by linarith only [(abs_le.mp hqv).1, hv, ht₁]
  have hv₀ : 0 ≤ v := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hv
  have hvSq : (1 / 2 : ℝ) ≤ Real.sqrt v := by
    apply (Real.le_sqrt (by norm_num) hv₀).mpr
    linarith only [hv]
  have hProd : (Real.sqrt q - Real.sqrt v) * (Real.sqrt q + Real.sqrt v) = q - v := by
    nlinarith only [Real.sq_sqrt hq.le, Real.sq_sqrt hv₀]
  have hSum : 1 / 2 ≤ Real.sqrt q + Real.sqrt v := hvSq.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hFac := mul_le_mul_of_nonneg_left hSum (abs_nonneg (Real.sqrt q - Real.sqrt v))
  have hProd' : |Real.sqrt q - Real.sqrt v| * (Real.sqrt q + Real.sqrt v) = |q - v| := by
    rw [← hProd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt q + Real.sqrt v)]
  rw [hProd'] at hFac
  exact ⟨hq, by linarith only [hFac, hqv]⟩

/-- Comparing the empirical square sums to their retained conditional
means gives two ordinary-sum thresholds for the original signed exit. -/
theorem transition_clipped_denominator_sandwich
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d : ℕ} (hn : 0 < n) (Y : Fin n → Ω → Vector d)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (V : Vector d)
    {t x : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 4) (hx : 0 ≤ x)
    (hV : ∀ j, 1 / 2 ≤ V j) (hb : ∀ f ∈ I, 0 ≤ b f ∧ b f ≤ 2 * x) :
    let E := {ω | ∃ j, t < |(∑ i, (Y i ω j) ^ 2) - V j|}
    let uUpper (f : TransitionFace d) := b f * Real.sqrt (V f.1) + 4 * x * t
    let uLower (f : TransitionFace d) := b f * Real.sqrt (V f.1) - 4 * x * t
    let p := exitProbability μ (selfNormalizedSum Y) (transitionRectangle I b)
    exitProbability μ (sumVector Y) (transitionRectangle I uUpper) - μ.real E ≤ p ∧
      p ≤ exitProbability μ (sumVector Y) (transitionRectangle I uLower) + μ.real E := by
  intro E uUpper uLower p
  have hLocal (ω : Ω) (hω : ω ∉ E) (f : TransitionFace d) (hf : f ∈ I) :
      (uUpper f < transitionSignedValue f (sumVector Y ω) → b f < transitionSignedValue f (selfNormalizedSum Y ω)) ∧
      (b f < transitionSignedValue f (selfNormalizedSum Y ω) → uLower f < transitionSignedValue f (sumVector Y ω)) := by
    let Q := ∑ i, (Y i ω f.1) ^ 2
    let S := transitionSignedValue f (sumVector Y ω)
    have hQ : |Q - V f.1| ≤ t := le_of_not_gt fun hj => hω ⟨f.1, hj⟩
    obtain ⟨hQ₀, hDeviation⟩ := transition_sqrt_deviation ht₁ (hV f.1) hQ
    have hS : transitionSignedValue f (selfNormalizedSum Y ω) = S / Real.sqrt Q := by
      rw [transitionSignedValue_eq_sign_mul, signed_selfNormalizedSum_eq hn]
      dsimp only [S, Q]
      rw [transitionSignedValue_eq_sign_mul]
      simp only [sumVector, Finset.sum_apply, Finset.mul_sum]
    have hMove := mul_le_mul (hb f hf).2 hDeviation (abs_nonneg _) (by positivity : 0 ≤ 2 * x)
    have hB := (hb f hf).1
    have hMove' : |b f * Real.sqrt Q - b f * Real.sqrt (V f.1)| ≤ 4 * x * t := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hB]
      exact hMove.trans_eq (by ring)
    have hUpper : b f * Real.sqrt Q ≤ uUpper f := by
      dsimp [uUpper]
      linarith only [(abs_le.mp hMove').2]
    have hLower : uLower f ≤ b f * Real.sqrt Q := by
      dsimp [uLower]
      linarith only [(abs_le.mp hMove').1]
    rw [hS]
    exact ⟨fun h => (lt_div_iff₀ (Real.sqrt_pos.mpr hQ₀)).mpr (hUpper.trans_lt h),
      fun h => hLower.trans_lt ((lt_div_iff₀ (Real.sqrt_pos.mpr hQ₀)).mp h)⟩
  let upper := (sumVector Y ⁻¹' (transitionRectangle I uUpper).carrier)ᶜ
  let lower := (sumVector Y ⁻¹' (transitionRectangle I uLower).carrier)ᶜ
  let target := (selfNormalizedSum Y ⁻¹' (transitionRectangle I b).carrier)ᶜ
  have hU : upper ⊆ target ∪ E := by
    intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inr he
    · left
      change ω ∈ (sumVector Y ⁻¹' (transitionRectangle I uUpper).carrier)ᶜ at hω
      change ω ∈ (selfNormalizedSum Y ⁻¹' (transitionRectangle I b).carrier)ᶜ
      rw [preimage_compl_transitionRectangle] at hω ⊢
      obtain ⟨f, hf, hExit⟩ := hω
      exact ⟨f, hf, (hLocal ω he f hf).1 hExit⟩
  have hL : target ⊆ lower ∪ E := by
    intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inr he
    · left
      change ω ∈ (selfNormalizedSum Y ⁻¹' (transitionRectangle I b).carrier)ᶜ at hω
      change ω ∈ (sumVector Y ⁻¹' (transitionRectangle I uLower).carrier)ᶜ
      rw [preimage_compl_transitionRectangle] at hω ⊢
      obtain ⟨f, hf, hExit⟩ := hω
      exact ⟨f, hf, (hLocal ω he f hf).2 hExit⟩
  change μ.real upper - μ.real E ≤ μ.real target ∧ μ.real target ≤ μ.real lower + μ.real E
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono hU).trans (measureReal_union_le _ _)),
    (measureReal_mono hL).trans (measureReal_union_le _ _)⟩

end

end ModerateDeviations
