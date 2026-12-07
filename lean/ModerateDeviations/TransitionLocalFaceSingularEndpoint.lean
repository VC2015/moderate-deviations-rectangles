import ModerateDeviations.TransitionLocalFaceSingularDirections
import ModerateDeviations.TransitionLocalFaceSingularDifferences
import ModerateDeviations.MaximumReduction
import RectangleCLTCompanion.SplitV4.Printed.GaussianOrthogonalIndependence

/-! Relative control of the Gaussian exit along a threshold segment. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

/-- Translating the parameter of an affine ray takes its derivative at
zero to the same derivative at an arbitrary parameter. -/
theorem localFace_hasDerivAt_ray_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (b w : E) (t : ℝ) {z : ℝ}
    (h : HasDerivAt (fun r : ℝ => f (b + t • w + r • w)) z 0) :
    HasDerivAt (fun r : ℝ => f (b + r • w)) z t := by
  have hSub := (hasDerivAt_id t).sub_const t
  have hh := h.comp_of_eq t hSub (sub_self t).symm
  convert hh using 1
  · funext r
    change f (b + r • w) = f (b + t • w + (r - t) • w)
    rw [add_assoc, ← add_smul]
    have he : t + (r - t) = r := by ring
    rw [he]
  · ring

private theorem localFace_exit_positive {m r : ℕ} (hm : 0 < m)
    (u : Fin m → Vector r) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b : Vector m) : 0 < gaussianFaceExit u b := by
  let j := (⟨0, hm⟩ : Fin m)
  let B := max 0 (b j)
  have hB : 0 ≤ B := le_max_left _ _
  have hmap := RectangleCLT.Companion.SplitV4.Printed.standardGaussian_map_unit_faceDot (u j) (hu j)
  have h := standardUpperTail_pos hB
  rw [← hmap, Measure.real, Measure.map_apply (measurable_thresholdDot _) measurableSet_Ioi] at h
  refine h.trans_le (measureReal_mono (fun g hg => ?_))
  exact ⟨j, (le_max_right _ _).trans_lt hg⟩

/-- The gradient bound transports the relative exit scale between any two
endpoints of a threshold segment. -/
theorem localFace_exit_le_mul_exp_of_segment {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b w : Vector m) (hu : ∀ j, vectorNormSq (u j) = 1)
    {A : ℝ} (hReg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ResidualThresholdRegularity u (b + t • w) j)
    (hGrad : ∀ t ∈ Icc (0 : ℝ) 1, (∑ j, |gaussianThresholdFirst u (b + t • w) j|) ≤
      A * gaussianFaceExit u (b + t • w)) :
    gaussianFaceExit u (b + w) ≤ gaussianFaceExit u b * Real.exp (A * ‖w‖) := by
  by_cases hm : m = 0
  · subst m
    simp [gaussianFaceExit]
  have hm₀ := Nat.pos_of_ne_zero hm
  let P := gaussianFaceExit u
  let g (t : ℝ) := P (b + t • w)
  let h (t : ℝ) := -(∑ j, gaussianThresholdFirst u (b + t • w) j * w j) / g t
  have hPos (t : ℝ) : 0 < g t := localFace_exit_positive hm₀ u hu _
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (Real.log ∘ g) (h t) t :=
    (localFace_hasDerivAt_ray_translate P b w t
      (localFace_hasDerivAt_exit_ray u (b + t • w) w hu (hReg t ht))).log (hPos t).ne'
  have hBd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |h t| ≤ A * ‖w‖ := by
    dsimp only [h]
    rw [abs_div, abs_neg, abs_of_pos (hPos t), div_le_iff₀ (hPos t)]
    calc
      _ ≤ ∑ j, |gaussianThresholdFirst u (b + t • w) j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |gaussianThresholdFirst u (b + t • w) j| * ‖w‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j)
          (abs_nonneg _)
      _ = (∑ j, |gaussianThresholdFirst u (b + t • w) j|) * ‖w‖ := (Finset.sum_mul ..).symm
      _ ≤ (A * g t) * ‖w‖ := mul_le_mul_of_nonneg_right (hGrad t ht) (norm_nonneg _)
      _ = _ := by ring
  have hLog := (le_abs_self _).trans (localFace_unitSegment_difference_le (Real.log ∘ g) h hDeriv hBd)
  have hExp := Real.exp_le_exp.mpr hLog
  change Real.exp (Real.log (g 1) - Real.log (g 0)) ≤ _ at hExp
  rw [Real.exp_sub, Real.exp_log (hPos 1), Real.exp_log (hPos 0), div_le_iff₀ (hPos 0)] at hExp
  simpa only [g, one_smul, zero_smul, add_zero, mul_comm (Real.exp (A * ‖w‖))] using hExp

end ModerateDeviations
