import ModerateDeviations.TransitionLocalFaceThirdBounds
import ModerateDeviations.TransitionTripleSigned

/-! The three relative bounds for the actual Gaussian threshold derivatives. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The three local relative derivative bounds at the manuscript's
positive threshold band, for any selected signed coordinate faces. -/
theorem localFace_relative_first_second_third
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Fin m → ℝ)
      (b : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j - x| ≤ (c / 12) * x) →
      let u := fun j => s j • U (i j)
      (∑ j, |gaussianThresholdFirst u b j|) ≤ C * gaussianFaceExit u b * (1 + x) ∧
      (∑ j, ∑ l, |gaussianThresholdMixed u b j l|) ≤
        C * gaussianFaceExit u b * (1 + x) ^ 2 ∧
      (∑ j, ∑ l, ∑ k, |localFaceThirdDerivative u b j l k|) ≤
        C * gaussianFaceExit u b * (1 + x) ^ 3 := by
  obtain ⟨C₁, hC₁, hFirstSecond⟩ := localFace_relative_first_second hc hc₁
  obtain ⟨C₃, hC₃, hTriple⟩ := transitionTriple_signedDensity_sum_le_exit ha hc hc₁
  let K := (3 + 32 / c ^ 2) * C₁ + 2 * (1 + 4 / c) * C₃
  have hK : C₁ ≤ K := by
    have h₁ : 0 ≤ (32 / c ^ 2) * C₁ := by positivity
    have h₂ : 0 ≤ 2 * (1 + 4 / c) * C₃ := by positivity
    dsimp only [K]
    nlinarith only [h₁, h₂, hC₁]
  refine ⟨K, hC₁.trans_le hK, ?_⟩
  intro d m n U i s b x honto hU hs hi hGap hx hScale hBand u
  let p := gaussianFaceExit u b
  let z := 1 + x
  have hp : 0 ≤ p := measureReal_nonneg
  have hz : 1 ≤ z := le_add_of_nonneg_right hx.le
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  obtain ⟨hFirst, hSecond⟩ := hFirstSecond U i s b x honto hU hs hi hGap hx hBand
  have hb (j : Fin m) : 0 < b j ∧ b j ≤ 2 * x := by
    have h := abs_le.mp (hBand j)
    have hcx : c * x ≤ x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ hx.le
    constructor <;> linarith only [h.1, h.2, hcx, hx]
  have hAbs (j : Fin m) : |b j| ≤ 2 * x := by rw [abs_of_pos (hb j).1]; exact (hb j).2
  have hB : 0 ≤ 2 * x := by positivity
  obtain ⟨hu, hPairGap⟩ := localFace_signed_unit_gap U i s hU hs hi hGap
  obtain ⟨hInterior, hWitness⟩ := localFace_coordinate_witnesses U i s b honto hs hi (fun j => (hb j).1)
  have hReg := actualFacet_residualThresholdRegularity u b hInterior hWitness
  have hLocal := localFace_thresholdRegularity_of_residual hReg
  have hPair := localFace_signed_pairResidualRegularity U i s b honto hU hs hi (fun j => (hb j).1)
  have hD : (∑ j, ∑ l, hardFacetResidualDensity u b j l) ≤ C₁ * p * z ^ 2 := by
    refine (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => ?_))).trans hSecond
    rw [gaussianThresholdMixed_eq_localFaceHessianEntry u b j l (hu j) hLocal (hReg j)]
    by_cases h : j = l
    · subst l
      unfold hardFacetResidualDensity
      rw [gaussianFiniteThresholdFirst_outside _ _ _ _ (by simp), mul_zero]
      exact abs_nonneg _
    · simp [localFaceHessianEntry, h, abs_of_nonneg (hardFacetResidualDensity_nonneg u b j l (hReg j))]
  have hT := hTriple U i s b x honto hU hs hi hGap hx hScale hBand
  have hR :
      (∑ j, ∑ l, ∑ k, |localFaceResidualDensitySlope u b (Pi.single k 1) j l|) ≤
        (8 * (2 * x) / c ^ 2) * (C₁ * p * z ^ 2) +
          (1 + 4 / c) * (C₃ * p * z ^ 3) := by
    calc
      _ ≤ ∑ j, ∑ l, ((8 * (2 * x) / c ^ 2) * hardFacetResidualDensity u b j l +
            (1 + 4 / c) * (∑ k, localFaceTripleDensity u b j l k)) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ =>
          localFace_sum_abs_ridgeSlope_le u b j l hu hReg hPair hB hAbs hc hc₁ hPairGap))
      _ = (8 * (2 * x) / c ^ 2) * (∑ j, ∑ l, hardFacetResidualDensity u b j l) +
            (1 + 4 / c) * (∑ j, ∑ l, ∑ k, localFaceTripleDensity u b j l k) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hD (by positivity))
        (mul_le_mul_of_nonneg_left hT (by positivity))
  refine ⟨hFirst.trans ?_, hSecond.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hp) hz₀
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hp) (sq_nonneg z)
  · refine (localFace_sum_abs_third_le u b hu hReg hPair hAbs).trans ?_
    refine (add_le_add (add_le_add hFirst (mul_le_mul_of_nonneg_left hSecond hB))
      (mul_le_mul_of_nonneg_left hR (by norm_num))).trans ?_
    change C₁ * p * z + 2 * x * (C₁ * p * z ^ 2) +
      2 * ((8 * (2 * x) / c ^ 2) * (C₁ * p * z ^ 2) +
        (1 + 4 / c) * (C₃ * p * z ^ 3)) ≤ K * p * z ^ 3
    have hZ : z ≤ z ^ 3 := by
      calc
        z = z * 1 := by ring
        _ ≤ z * z ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hz) hz₀
        _ = _ := by ring
    have hXZ : x ≤ z := by dsimp only [z]; linarith
    have hF := mul_le_mul_of_nonneg_left hZ (show 0 ≤ C₁ * p by positivity)
    have hS := mul_le_mul_of_nonneg_right hXZ (show 0 ≤ 2 * (C₁ * p * z ^ 2) by positivity)
    have hP := mul_le_mul_of_nonneg_right hXZ
      (show 0 ≤ (32 / c ^ 2) * (C₁ * p * z ^ 2) by positivity)
    dsimp only [K]
    linear_combination hF + hS + hP

end

end ModerateDeviations
