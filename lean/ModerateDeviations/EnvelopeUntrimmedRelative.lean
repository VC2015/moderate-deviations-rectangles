import ModerateDeviations.EnvelopeTrimmingGaussian

/-! Extend the finite-envelope comparison beyond the trimming window. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

noncomputable section

/-- A bound on the finite trimmed rectangles and on the symmetric trimming
box extends to arbitrary rectangles for the actual self-normalized statistic. -/
theorem finiteEnvelope_relative_of_trimmed
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {α δ δBox : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hδ : 0 ≤ δ) (hδBox : 0 ≤ δBox)
    (hTrim : ∀ b : Vector (d + d), (∀ j, |b j| ≤ Real.sqrt (8 * rectangleLogScale n d α)) →
      α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) →
      |exitProbability μ (selfNormalizedSum X) (envelopeSignedRectangle b) /
        gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) - 1| ≤ δ)
    (hBox : let v := Real.sqrt (8 * rectangleLogScale n d α)
      let Q := envelopeSignedRectangle (fun _ => v)
      |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤ δBox)
    (A : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      δ * (1 + (2 * (1 + δBox)) / (n : ℝ) ^ 2) + (2 * (1 + δBox)) / (n : ℝ) ^ 2 := by
  let Y := selfNormalizedSum X
  let G := h.gaussianTarget
  let Ysigned := fun ω => envelopeSignedCoordinates (Y ω)
  let v := Real.sqrt (8 * rectangleLogScale n d α)
  let η := (2 * (1 + δBox)) * (α / (n : ℝ) ^ 2)
  let pBox := G.real (signedThresholdExit envelopeSignedCoordinates (fun _ => (v : EReal)))
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hGaussianBox := envelopeTrimming_gaussian_box_level hn h.dimension hα hα₁ h.gaussianFactor hUnit
  have hBoxPos : 0 < pBox := hGaussianBox.1
  have hBoxBudget : (1 + δBox) * pBox ≤ η := by
    calc
      _ ≤ (1 + δBox) * (2 * (α / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hGaussianBox.2.2.2 (by positivity)
      _ = _ := by dsimp only [η]; ring
  have hData (b : Vector (d + d)) : μ.real (signedThresholdExit Ysigned (fun j => (b j : EReal))) =
      exitProbability μ Y (envelopeSignedRectangle b) := by
    exact congrArg μ.real (signedThresholdExit_envelopeSignedRectangle Y b)
  have hTarget (b : Vector (d + d)) :
      G.real (signedThresholdExit envelopeSignedCoordinates (fun j => (b j : EReal))) =
        gaussianExitProbability G (envelopeSignedRectangle b) := by
    exact congrArg G.real (signedThresholdExit_envelopeSignedRectangle (id : Vector d → Vector d) b)
  have hBox' : |μ.real (signedThresholdExit Ysigned (fun _ => (v : EReal))) / pBox - 1| ≤ δBox := by
    change |μ.real (signedThresholdExit Ysigned (fun _ => (v : EReal))) /
      G.real (signedThresholdExit envelopeSignedCoordinates (fun _ => (v : EReal))) - 1| ≤ δBox
    rw [hData (fun _ => v), hTarget (fun _ => v)]
    exact hBox
  have hTrim' (b : Vector (d + d)) (hb : ∀ j, |b j| ≤ v)
      (hLevel : α ≤ G.real (signedThresholdExit envelopeSignedCoordinates (fun j => (b j : EReal)))) :
      |μ.real (signedThresholdExit Ysigned (fun j => (b j : EReal))) /
        G.real (signedThresholdExit envelopeSignedCoordinates (fun j => (b j : EReal))) - 1| ≤ δ := by
    rw [hData b, hTarget b]
    rw [hTarget b] at hLevel
    exact hTrim b hb hLevel
  have hArbitraryY : μ.real (signedThresholdExit Ysigned (envelopeRectangleThresholds A)) =
      exitProbability μ Y A :=
    congrArg μ.real (signedThresholdExit_envelopeRectangleThresholds Y A)
  have hArbitraryG : G.real (signedThresholdExit envelopeSignedCoordinates (envelopeRectangleThresholds A)) =
      gaussianExitProbability G A :=
    congrArg G.real (signedThresholdExit_envelopeRectangleThresholds (id : Vector d → Vector d) A)
  have hLevel : α ≤ G.real (signedThresholdExit envelopeSignedCoordinates (envelopeRectangleThresholds A)) :=
    hArbitraryG.symm ▸ hTail
  have hh := signedThreshold_relative_of_trimmed_with_box μ G Ysigned envelopeSignedCoordinates
    (envelopeSignedCoordinates_exists_opposite Y)
    (envelopeSignedCoordinates_exists_opposite (id : Vector d → Vector d))
    (Real.sqrt_nonneg _) hα hδ hδBox hBoxPos hBoxBudget hBox' hTrim'
    (envelopeRectangleThresholds A) hLevel
  rw [hArbitraryY, hArbitraryG] at hh
  have hRatio : η / α = (2 * (1 + δBox)) / (n : ℝ) ^ 2 := by
    dsimp [η]
    field_simp [hn₀.ne', hα.ne'] <;> ring
  simpa only [hRatio] using hh

end

end ModerateDeviations
