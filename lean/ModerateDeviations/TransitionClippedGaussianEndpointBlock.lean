import ModerateDeviations.TransitionLocalFaceSingularFactor
import RectangleCLT.GaussianComparisonCovariance
import RectangleCLTCompanion.SplitV4.ConditionalMatrixFluctuation
import Mathlib.Data.Real.StarOrdered

/-! The Gaussian factor after removal of the second-moment block. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set
open scoped BigOperators Matrix

noncomputable section

/-- Retain the Gaussian mean factor in the first block and zero the
second-moment block. -/
def transitionClippedGaussianMeanFactor {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d+d)) (Fin (d+d)) ℝ :=
  Fin.append (fun j => Fin.append (D j) (0 : Vector d)) (fun _ => 0)

private theorem transitionClippedGaussianMeanFactor_mulVec_append {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) (g h : Vector d) :
    (transitionClippedGaussianMeanFactor D).mulVec (Fin.append g h) = Fin.append (D.mulVec g) (0 : Vector d) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [transitionClippedGaussianMeanFactor, Matrix.mulVec, dotProduct, Fin.append_left,
      Fin.sum_univ_add, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [transitionClippedGaussianMeanFactor, Matrix.mulVec, dotProduct,
      Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- The retained block has exactly the original mean covariance, and all
covariance entries involving the removed block vanish. -/
theorem transitionClippedGaussianMeanFactor_gram {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) :
    let B := transitionClippedGaussianMeanFactor D
    (B * B.transpose) (Fin.castAdd d j) (Fin.castAdd d k) = (D * D.transpose) j k ∧
    (B * B.transpose) (Fin.castAdd d j) (Fin.natAdd d k) = 0 ∧
    (B * B.transpose) (Fin.natAdd d j) (Fin.castAdd d k) = 0 ∧
    (B * B.transpose) (Fin.natAdd d j) (Fin.natAdd d k) = 0 := by
  simp only [transitionClippedGaussianMeanFactor, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.append_left, Fin.append_right, Fin.sum_univ_add, Pi.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, and_self]

/-- The leading covariance block of the original joint Gaussian can be
represented by a square mean factor, including singular covariances. -/
theorem exists_transitionClippedGaussianMeanFactor_of_joint {d : ℕ}
    (J : Matrix (Fin (d+d)) (Fin (d+d)) ℝ) :
    ∃ D : Matrix (Fin d) (Fin d) ℝ, ∀ j k,
      (D * D.transpose) j k = (J * J.transpose) (Fin.castAdd d j) (Fin.castAdd d k) := by
  have hJ : (J * J.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose J
  have hS := hJ.submatrix (Fin.castAdd d : Fin d → Fin (d+d))
  obtain ⟨D,hD⟩ := gaussianComparison_factor_exists hS
  exact ⟨D, fun j k => congrFun (congrFun hD j) k⟩

/-- The maximum entry covariance cost of removing the second block is
bounded by the largest cross-block or second-block entry. -/
theorem transitionClippedGaussianMeanFactor_discrepancy_le {d : ℕ}
    (J : Matrix (Fin (d+d)) (Fin (d+d)) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (hD : ∀ j k, (D * D.transpose) j k = (J * J.transpose) (Fin.castAdd d j) (Fin.castAdd d k))
    {L R : ℝ} (hL : 0 ≤ L)
    (hCross : ∀ j k, |(J * J.transpose) (Fin.castAdd d j) (Fin.natAdd d k)| ≤ L)
    (hSecond : ∀ j k, |(J * J.transpose) (Fin.natAdd d j) (Fin.natAdd d k)| ≤ R) :
    let B := transitionClippedGaussianMeanFactor D
    matrixMaxEntryNorm (B * B.transpose - J * J.transpose) ≤ max L R := by
  let B := transitionClippedGaussianMeanFactor D
  have hM : 0 ≤ max L R := le_max_of_le_left hL
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro k
  change |(B * B.transpose) j k - (J * J.transpose) j k| ≤ _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [(transitionClippedGaussianMeanFactor_gram D j k).1, hD, sub_self, abs_zero]
      exact hM
    · rw [(transitionClippedGaussianMeanFactor_gram D j k).2.1, zero_sub, abs_neg]
      exact (hCross j k).trans (le_max_left _ _)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [(transitionClippedGaussianMeanFactor_gram D j k).2.2.1, zero_sub, abs_neg]
      have hSym (a b : Fin (d+d)) : (J * J.transpose) a b = (J * J.transpose) b a := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [hSym]
      exact (hCross k j).trans (le_max_left _ _)
    · rw [(transitionClippedGaussianMeanFactor_gram D j k).2.2.2, zero_sub, abs_neg]
      exact (hSecond j k).trans (le_max_right _ _)

/-- The retained-block Gaussian law is the pushforward of the mean law
with a deterministically zero second coordinate. -/
theorem gaussianLaw_transitionClippedGaussianMeanFactor {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) :
    gaussianLaw (transitionClippedGaussianMeanFactor D) =
      (gaussianLaw D).map (fun w => Fin.append w (0 : Vector d)) := by
  let m := transitionClippedGaussianMeanFactor D
  let app (z : Vector d × Vector d) := Fin.append z.1 z.2
  let embed (w : Vector d) := Fin.append w (0 : Vector d)
  let P := (standardGaussian d).prod (standardGaussian d)
  have hApp : MeasurePreserving app P (standardGaussian (d+d)) :=
    append_measurePreserving_standardGaussian d d
  have hEmbed : Measurable embed := hApp.measurable.comp (measurable_id.prodMk measurable_const)
  change (standardGaussian (d+d)).map m.mulVec =
    ((standardGaussian d).map D.mulVec).map embed
  rw [← hApp.map_eq, Measure.map_map (measurable_mulVec _) hApp.measurable,
    Measure.map_map hEmbed (measurable_mulVec _)]
  have hEq : m.mulVec ∘ app = (embed ∘ D.mulVec) ∘ Prod.fst :=
    funext fun z => transitionClippedGaussianMeanFactor_mulVec_append D z.1 z.2
  rw [hEq, ← Measure.map_map (hEmbed.comp (measurable_mulVec _)) measurable_fst]
  simp [P, Measure.map_fst_prod]

/-- Expectation under the covariance with the second-moment block removed
reduces to the actual mean Gaussian law. -/
theorem integral_gaussianLaw_transitionClippedGaussianMeanFactor {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) {F : Vector (d+d) → ℝ} (hF : Measurable F) :
    (∫ z, F z ∂gaussianLaw (transitionClippedGaussianMeanFactor D)) =
      ∫ w, F (Fin.append w (0 : Vector d)) ∂gaussianLaw D := by
  have hApp := (append_measurePreserving_standardGaussian d d).measurable
  have hEmbed : Measurable (fun w : Vector d => Fin.append w (0 : Vector d)) :=
    hApp.comp (measurable_id.prodMk measurable_const)
  rw [gaussianLaw_transitionClippedGaussianMeanFactor, integral_map hEmbed.aemeasurable hF.aestronglyMeasurable]

end

end ModerateDeviations
