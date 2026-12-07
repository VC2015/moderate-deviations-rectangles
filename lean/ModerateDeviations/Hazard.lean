import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace ModerateDeviations

/-- The calculus step of the rectangle hazard comparison. The winning-face
decomposition must supply the bound on the derivative of the exit probability
along the hazard path. -/
theorem hazard_path_exp_bound {F : ℝ → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hF : ContinuousOn F (Set.Icc 0 z))
    (hDerivative : ∀ t ∈ Set.Ioo 0 z, ∃ v, HasDerivAt F v t ∧ v ≤ F t) :
    F z ≤ Real.exp z * F 0 := by
  let weighted : ℝ → ℝ := fun t => Real.exp (-t) * F t
  have hContinuous : ContinuousOn weighted (Set.Icc 0 z) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hF
  have hWeighted (t : ℝ) (ht : t ∈ interior (Set.Icc 0 z)) :
      ∃ v, HasDerivAt weighted v t ∧ v ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨v, hv, hle⟩ := hDerivative t ht
    refine ⟨Real.exp (-t) * (v - F t), ?_,
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)⟩
    have hExp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    rw [show Real.exp (-t) * (v - F t) =
      (Real.exp (-t) * (-1)) * F t + Real.exp (-t) * v by ring]
    exact hExp.mul hv
  have hAntitone : AntitoneOn weighted (Set.Icc 0 z) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 z) hContinuous
      (fun t ht => (hWeighted t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨v, hv, hle⟩ := hWeighted t ht
        rw [hv.deriv]
        exact hle)
  have hh := hAntitone (show (0 : ℝ) ∈ Set.Icc 0 z from ⟨le_rfl, hz⟩)
    (show z ∈ Set.Icc 0 z from ⟨hz, le_rfl⟩) hz
  change Real.exp (-z) * F z ≤ Real.exp (-(0 : ℝ)) * F 0 at hh
  rw [neg_zero, Real.exp_zero, one_mul] at hh
  calc
    F z = Real.exp z * (Real.exp (-z) * F z) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp z * F 0 := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

end ModerateDeviations
