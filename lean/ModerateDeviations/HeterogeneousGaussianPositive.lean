import RectangleCLT.GaussianNormalMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-! Positivity of every nondegenerate Gaussian section of a positive-mass event. -/

namespace ModerateDeviations
open MeasureTheory RectangleCLT
open scoped ENNReal
/-- A positive Gaussian event has positive probability under every shifted
nondegenerate isotropic Gaussian. -/
theorem shifted_scaled_standardGaussian_ne_zero {d : ℕ} (y : Vector d)
    {a : ℝ} (ha : 0 < a) {K : Set (Vector d)} (hK : MeasurableSet K)
    (hK₀ : standardGaussian d K ≠ 0) :
    ((standardGaussian d).map (fun z => y + a • z)) K ≠ 0 := by
  let f (z : Vector d) := y + a • z
  let g (z : Vector d) := a⁻¹ • (z - y)
  let γ := standardGaussian d
  have hF : Measurable f := by dsimp [f]; fun_prop
  have hVγ : (volume : Measure (Vector d)) ≪ γ := by
    dsimp only [γ]
    rw [standardGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous' (standardGaussianDensity_measurable d).ennreal_ofReal.aemeasurable
      (ae_of_all _ (fun z => (ENNReal.ofReal_pos.mpr (standardGaussianDensity_pos d z)).ne'))
  have hγV : γ ≪ (volume : Measure (Vector d)) := by
    dsimp only [γ]
    rw [standardGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hPres : Measure.QuasiMeasurePreserving g volume volume := by
    have h₀ := Measure.quasiMeasurePreserving_smul (volume : Measure (Vector d)) (inv_ne_zero ha.ne')
    exact h₀.comp (measurePreserving_add_right (volume : Measure (Vector d)) (-y)).quasiMeasurePreserving
  intro hZero
  change (γ.map f) K = 0 at hZero
  rw [Measure.map_apply hF hK] at hZero
  have h := hPres.preimage_null (hVγ hZero)
  have heq : g ⁻¹' (f ⁻¹' K) = K := by
    ext z
    have hf : f (g z) = z := by
      dsimp only [f, g]
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      abel
    simp only [Set.mem_preimage, hf]
  rw [heq] at h
  exact hK₀ (hγV h)
end ModerateDeviations
