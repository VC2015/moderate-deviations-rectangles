import ModerateDeviations.HazardMaxima
import RectangleCLTArxivV1.SupplementalHFourthTransportData

/-! The local first derivative bound also allows opposite signed faces. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface
open RectangleCLTArxivV1
open scoped BigOperators Function Topology

noncomputable section

/-- An outward normal extension of a boundary section lies in its strict winner event. -/
theorem localFace_survival_mul_section_le_winner {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b : Vector m) (j : Fin m) (hreg : LocalThresholdRegularity u b) :
    normalSurvival (b j) *
        gaussianThresholdSectionProbability (Finset.univ.erase j) u b (u j) (b j) ≤
      (standardGaussian (n + 1)).real (strictWinner u b j) := by
  let boundarySection : Set (Vector (n + 1)) := {g | ∀ l, l ≠ j →
    faceDot (u l) (gaussianSectionPoint (u j) (b j) g) < b l}
  let product := (gaussianReal 0 1).prod (standardGaussian (n + 1))
  let map := gaussianNormalSectionMap (u j)
  have hMap : MeasurePreserving map product (standardGaussian (n + 1)) :=
    gaussianNormalSectionMap_measurePreserving (u j) (hu j)
  have hSubset : Ioi (b j) ×ˢ boundarySection ⊆ map ⁻¹' strictWinner u b j := by
    rintro ⟨t, g⟩ h
    have ht : b j < t := h.1
    have hg : g ∈ boundarySection := h.2
    change gaussianSectionPoint (u j) t g ∈ strictWinner u b j
    have hDiag := gaussianSectionPoint_on_hyperplane (u j) t (hu j)
    refine ⟨by rwa [hDiag], ?_⟩
    intro l hlj
    have hCorr : faceDot (u l) (u j) ≤ 1 := by
      calc
        _ ≤ |faceDot (u l) (u j)| := le_abs_self _
        _ ≤ ‖projectionEuclideanVector (u l)‖ * ‖projectionEuclideanVector (u j)‖ :=
          abs_faceDot_le_euclidean_norm _ _
        _ = 1 := by rw [thresholdEuclideanNormal_unit _ (hu l),
          thresholdEuclideanNormal_unit _ (hu j), mul_one]
    have hSlope := mul_le_mul_of_nonneg_left hCorr (sub_nonneg.mpr ht.le)
    rw [mul_one, sub_mul] at hSlope
    have hAtBoundary := hg l hlj
    rw [gaussianSectionPoint_faceDot] at hAtBoundary
    rw [hDiag, gaussianSectionPoint_faceDot]
    linarith
  rw [gaussianThresholdSectionProbability_eq_strict_of_slack u b j (b j)
    (fun l hl => hreg j l (Finset.mem_erase.mp hl).1)]
  calc
    _ = product.real (Ioi (b j) ×ˢ boundarySection) :=
      (measureReal_prod_prod (μ := gaussianReal 0 1) (ν := standardGaussian (n + 1))
        (Ioi (b j)) boundarySection).symm
    _ ≤ product.real (map ⁻¹' strictWinner u b j) :=
      measureReal_mono hSubset (measure_ne_top _ _)
    _ = _ := hMap.measureReal_preimage (measurableSet_strictWinner u b j).nullMeasurableSet

/-- Each boundary section can be extended along its normal to a disjoint
strict-winning event, so the sum gives a lower bound on the exit probability. -/
theorem localFace_exitFaceSum_le_exit {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b : Vector m) (hreg : LocalThresholdRegularity u b) :
    gaussianExitFaceSum u b ≤ gaussianFaceExit u b := by
  have hDisj : Pairwise (Disjoint on (strictWinner u b)) := by
    intro j l hjl
    apply Set.disjoint_left.mpr
    intro g hj hl
    exact lt_asymm (hj.2 l hjl.symm) (hl.2 j hjl)
  unfold gaussianExitFaceSum
  calc
    _ ≤ ∑ j, (standardGaussian (n + 1)).real (strictWinner u b j) :=
      Finset.sum_le_sum (fun j _ => localFace_survival_mul_section_le_winner u hu b j hreg)
    _ = (standardGaussian (n + 1)).real (⋃ j, strictWinner u b j) :=
      (measureReal_iUnion_fintype hDisj (measurableSet_strictWinner u b)).symm
    _ ≤ gaussianFaceExit u b := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro g hg
      obtain ⟨j, hj⟩ := mem_iUnion.mp hg
      exact ⟨j, hj.1⟩

/-- The sum of the absolute first derivatives is controlled by the
normal hazard at an upper bound on the positive thresholds. -/
theorem localFace_sum_abs_first_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hreg : LocalThresholdRegularity u b)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ B) :
    (∑ j, |gaussianThresholdFirst u b j|) ≤
      (Real.exp (3 / 2) * (1 + B)) * gaussianFaceExit u b := by
  let C := Real.exp (3 / 2) * (1 + B)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∑ j, C * (normalSurvival (b j) *
        gaussianThresholdSectionProbability (Finset.univ.erase j) u b (u j) (b j)) := by
      apply Finset.sum_le_sum
      intro j _
      have hS := gaussianThresholdSectionProbability_nonneg (Finset.univ.erase j) u b (u j) (b j)
      have h := (normal_hazard_le_linear (b j) (hb j).1).trans
        (mul_le_mul_of_nonneg_left (by linarith only [(hb j).2]) (Real.exp_pos _).le : _ ≤ C)
      have hP := (div_le_iff₀ (normalSurvival_pos (b j))).mp h
      rw [gaussianThresholdFirst_eq_section_of_slack u b j (hu j) (hreg j),
        abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) hS), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hP hS
    _ = C * gaussianExitFaceSum u b := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (localFace_exitFaceSum_le_exit u hu b hreg) hC

end

end ModerateDeviations
