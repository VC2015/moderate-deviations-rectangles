import ModerateDeviations.TransitionLocalFaceDerivatives
import ModerateDeviations.TransitionLocalFaceFirst
import ModerateDeviations.TransitionLocalFacePair

/-! The first two relative derivative bounds for the signed Gaussian CDF. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface RectangleCLTArxivV1
open scoped BigOperators InnerProductSpace

noncomputable section

/-- Absolute Hessian entries are controlled by the first derivative
and twice the sum of the ordered ridge densities. -/
theorem localFace_sum_abs_second_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hreg : ∀ j, ResidualThresholdRegularity u b j)
    {B : ℝ} (hb : ∀ j, |b j| ≤ B) :
    (∑ j, ∑ l, |gaussianThresholdMixed u b j l|) ≤
      B * (∑ j, |gaussianThresholdFirst u b j|) +
        2 * (∑ j, ∑ l, hardFacetResidualDensity u b j l) := by
  have hLocal := localFace_thresholdRegularity_of_residual hreg
  let D := hardFacetResidualDensity u b
  have hD (j l : Fin m) : 0 ≤ D j l := hardFacetResidualDensity_nonneg u b j l (hreg j)
  have hρ (j l : Fin m) : |faceDot (u l) (u j)| ≤ 1 := by
    refine (abs_faceDot_le_euclidean_norm _ _).trans ?_
    rw [thresholdEuclideanNormal_unit _ (hu l), thresholdEuclideanNormal_unit _ (hu j), mul_one]
  have hRow (j : Fin m) :
      (∑ l, |gaussianThresholdMixed u b j l|) ≤
        B * |gaussianThresholdFirst u b j| + 2 * (∑ l, D j l) := by
    calc
      _ ≤ ∑ l, (D j l + (if l = j then
          B * |gaussianThresholdFirst u b j| + ∑ k, D j k else 0)) := by
        apply Finset.sum_le_sum
        intro l _
        rw [gaussianThresholdMixed_eq_localFaceHessianEntry u b j l (hu j) hLocal (hreg j)]
        by_cases h : l = j
        · subst l
          simp only [localFaceHessianEntry, if_pos rfl]
          refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans (le_add_of_nonneg_left (hD j j)))
          · rw [abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul, abs_of_nonneg (hD j k)]
            exact mul_le_of_le_one_left (hD j k) (hρ j k)
        · simp [localFaceHessianEntry, h, Ne.symm h, D, abs_of_nonneg (hD j l)]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
  calc
    _ ≤ ∑ j, (B * |gaussianThresholdFirst u b j| + 2 * (∑ l, D j l)) :=
      Finset.sum_le_sum (fun j _ => hRow j)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Passing from the unsigned coordinate normals to any subset of signed
faces preserves unit norms and the gap, with opposite faces exempted. -/
theorem localFace_signed_unit_gap {d m r : ℕ}
    (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ)
    (hu : ∀ j, vectorNormSq (U j) = 1)
    (hs : ∀ j, |s j| = 1) (hi : Function.Injective (fun j => (i j, s j)))
    {c : ℝ} (hGap : ∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) :
    let u := fun j => s j • U (i j)
    (∀ j, vectorNormSq (u j) = 1) ∧ LocalFacePairGap u c := by
  intro u
  constructor
  · intro j
    change vectorNormSq (s j • U (i j)) = 1
    simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change s j ^ 2 * vectorNormSq (U (i j)) = 1
    rw [hu, ← sq_abs, hs, one_pow, mul_one]
  · intro j l hjl
    by_cases h : i j = i l
    · left
      have hs' : s l = -s j := by
        rcases abs_eq_abs.mp ((hs l).trans (hs j).symm) with h' | h'
        · exact False.elim (hjl (hi (Prod.ext h h'.symm)))
        · exact h'
      change s l • U (i l) = -(s j • U (i j))
      rw [hs', ← h, neg_smul]
    · right
      change |faceDot (s j • U (i j)) (s l • U (i l))| ≤ 1 - c
      rw [threshold_faceDot_smul_left, threshold_faceDot_smul_right, abs_mul, abs_mul, hs, hs,
        one_mul, one_mul]
      exact hGap _ _ h

/-- The constants for the gradient and Hessian of the signed Gaussian CDF
are uniform over dimensions and thresholds in the printed band. -/
theorem localFace_relative_first_second
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Fin m → ℝ) (b : Vector m)
      (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x → (∀ j, |b j - x| ≤ (c / 12) * x) →
      let u := fun j => s j • U (i j)
      (∑ j, |gaussianThresholdFirst u b j|) ≤ C * gaussianFaceExit u b * (1 + x) ∧
      (∑ j, ∑ l, |gaussianThresholdMixed u b j l|) ≤
        C * gaussianFaceExit u b * (1 + x) ^ 2 := by
  let E := Real.exp (3 / 2)
  let P := 1024 * Real.pi * E / (Real.arccos (1 - c) * c)
  let L := (1 + 8 / c) ^ 2
  let C := 4 * E + 2 * P * L
  have hE : 0 < E := Real.exp_pos _
  have hP : 0 ≤ P := by
    dsimp [P]
    exact div_nonneg (by positivity) (mul_nonneg (Real.arccos_nonneg _) hc.le)
  have hL : 0 ≤ L := sq_nonneg _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b x honto hu hs hi hGap hx hband u
  have hb (j : Fin m) : 0 < b j ∧ b j ≤ 2 * x := by
    have h := abs_le.mp (hband j)
    have hcx : c * x ≤ x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ hx.le
    constructor <;> linarith only [h.1, h.2, hcx, hx]
  obtain ⟨hu', hGap'⟩ := localFace_signed_unit_gap U i s hu hs hi hGap
  obtain ⟨hInterior, hWitness⟩ := localFace_coordinate_witnesses U i s b honto hs hi (fun j => (hb j).1)
  have hReg := actualFacet_residualThresholdRegularity u b hInterior hWitness
  have hAbs (j : Fin m) : |b j| ≤ 2 * x := by rw [abs_of_pos (hb j).1]; exact (hb j).2
  have hp : 0 ≤ gaussianFaceExit u b := measureReal_nonneg
  have hG := localFace_sum_abs_first_le u b hu' (localFace_thresholdRegularity_of_residual hReg)
    (show 0 ≤ 2 * x by positivity) (fun j => ⟨(hb j).1.le, (hb j).2⟩)
  have hG' : (∑ j, |gaussianThresholdFirst u b j|) ≤ 2 * E * (1 + x) * gaussianFaceExit u b := by
    refine hG.trans (mul_le_mul_of_nonneg_right ?_ hp)
    change E * (1 + 2 * x) ≤ 2 * E * (1 + x)
    nlinarith only [hE]
  have hPair := localFace_residualDensity_sum_le u b hu' hReg (show 0 ≤ 2 * x by positivity)
    hAbs hc hc₁ hGap'
  have hRadius : 1 + 4 * (2 * x) / c ≤ (1 + 8 / c) * (1 + x) := by
    have h : 0 ≤ 8 / c := by positivity
    rw [show 1 + 4 * (2 * x) / c = 1 + (8 / c) * x by ring]
    nlinarith only [h, hx]
  have hPair' : (∑ j, ∑ l, hardFacetResidualDensity u b j l) ≤
      P * L * (1 + x) ^ 2 * gaussianFaceExit u b := by
    refine hPair.trans (mul_le_mul_of_nonneg_right ?_ hp)
    calc
      _ ≤ P * ((1 + 8 / c) * (1 + x)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hRadius 2) hP
      _ = _ := by dsimp [L]; ring
  have hH := localFace_sum_abs_second_le u b hu' hReg hAbs
  constructor
  · refine hG'.trans ?_
    have hCoef : 2 * E ≤ C := by dsimp only [C]; nlinarith only [hE, mul_nonneg hP hL]
    calc
      _ ≤ C * (1 + x) * gaussianFaceExit u b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCoef (by positivity)) hp
      _ = _ := by ring
  · refine hH.trans ((add_le_add (mul_le_mul_of_nonneg_left hG' (by positivity))
      (mul_le_mul_of_nonneg_left hPair' (by norm_num))).trans ?_)
    have hFirstNonneg : 0 ≤ 4 * E * (1 + x) * gaussianFaceExit u b := by positivity
    have hX := mul_le_mul_of_nonneg_right (show x ≤ 1 + x by linarith) hFirstNonneg
    dsimp only [C]
    linear_combination hX

end

end ModerateDeviations
