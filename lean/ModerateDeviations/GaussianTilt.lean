import RectangleCLT.GaussianMoments
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exponential tilting of a single Gaussian multiplier in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped ENNReal

noncomputable section

/-- The unit-normal likelihood ratio for a shift by `s`. -/
def gaussianTiltWeight (s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (s * x - s ^ 2 / 2))

theorem measurable_gaussianTiltWeight (s : ℝ) : Measurable (gaussianTiltWeight s) := by
  unfold gaussianTiltWeight
  fun_prop

/-- Completing the square identifies the tilted standard normal as a normal
with mean `s` and unit variance. -/
theorem gaussianReal_withDensity_tilt (s : ℝ) :
    (gaussianReal 0 1).withDensity (gaussianTiltWeight s) = gaussianReal s 1 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero s one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (measurable_gaussianTiltWeight s)]
  congr 1
  funext x
  unfold gaussianPDF gaussianTiltWeight
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Translate just one of the independent Gaussian multipliers. -/
def shiftGaussianCoordinate {n : ℕ} (i : Fin (n + 1)) (s : ℝ) :
    Vector (n + 1) → Vector (n + 1) :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  fun z => e.symm (((e z).1 + s), (e z).2)

theorem measurable_shiftGaussianCoordinate {n : ℕ} (i : Fin (n + 1)) (s : ℝ) :
    Measurable (shiftGaussianCoordinate i s) := by
  unfold shiftGaussianCoordinate
  exact Measurable.comp (MeasurableEquiv.measurable _)
    (((measurable_fst.comp (MeasurableEquiv.measurable _)).add_const _).prodMk
      (measurable_snd.comp (MeasurableEquiv.measurable _)))


@[simp]
theorem shiftGaussianCoordinate_apply_self {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (z : Vector (n + 1)) : shiftGaussianCoordinate i s z i = z i + s := by
  simp [shiftGaussianCoordinate, Fin.removeNth]

@[simp]
theorem shiftGaussianCoordinate_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (z : Vector (n + 1)) (j : Fin n) : shiftGaussianCoordinate i s z (i.succAbove j) =
    z (i.succAbove j) := by
  simp [shiftGaussianCoordinate, Fin.removeNth]

/-- The coordinate shift changes each linear Gaussian face by the coefficient
of that multiplier times the shift. -/
theorem dotProduct_shiftGaussianCoordinate {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (a z : Vector (n + 1)) :
    dotProduct a (shiftGaussianCoordinate i s z) = dotProduct a z + s * a i := by
  unfold dotProduct
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
  simp only [shiftGaussianCoordinate_apply_self, shiftGaussianCoordinate_apply_succAbove]
  ring

/-- Applying the likelihood ratio for one coordinate leaves all other
multipliers distributed as independent standard normals. -/
theorem standardGaussian_withDensity_coordinateTilt {n : ℕ}
    (i : Fin (n + 1)) (s : ℝ) :
    (standardGaussian (n + 1)).withDensity (fun z => gaussianTiltWeight s (z i)) =
      (standardGaussian (n + 1)).map (shiftGaussianCoordinate i s) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let ν := gaussianReal 0 1
  let μ := standardGaussian (n + 1)
  let ρ := standardGaussian n
  have he : MeasurePreserving e μ (ν.prod ρ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  have hDensity :
      (μ.withDensity (fun z => gaussianTiltWeight s (z i))).map e =
        (ν.prod ρ).withDensity (fun y => gaussianTiltWeight s y.1) := by
    ext1 A hA
    rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
      withDensity_apply _ hA, ← he.map_eq]
    exact (setLIntegral_map (μ := μ) (f := fun y : ℝ × Vector n => gaussianTiltWeight s y.1)
      hA ((measurable_gaussianTiltWeight s).comp measurable_fst) e.measurable).symm
  have hShift :
      (μ.map (shiftGaussianCoordinate i s)).map e =
        (ν.map (fun x => x + s)).prod ρ := by
    rw [Measure.map_map e.measurable (measurable_shiftGaussianCoordinate i s)]
    have hComp : (e ∘ shiftGaussianCoordinate i s) =
        (Prod.map (fun x : ℝ => x + s) id) ∘ e := by
      funext z
      simp only [Function.comp_apply, shiftGaussianCoordinate, e, MeasurableEquiv.apply_symm_apply]
      rfl
    have hS : Measurable (fun x : ℝ => x + s) := measurable_id.add_const _
    rw [hComp, ← Measure.map_map (hS.prodMap measurable_id) e.measurable, he.map_eq,
      ← Measure.map_prod_map _ _ hS measurable_id, Measure.map_id]
  apply MeasurableEquiv.map_measurableEquiv_injective e
  rw [hDensity, hShift, ← prod_withDensity_left (measurable_gaussianTiltWeight s),
    gaussianReal_withDensity_tilt, gaussianReal_map_add_const]
  simp [ν]

/-- The exponential tilt bounds the joint event that the tilted coordinate
exceeds a prescribed signed threshold and that the original draw is in `E`. -/
theorem gaussianCoordinateTilt_joint_le {n : ℕ} (i : Fin (n + 1))
    (s a : ℝ) {E : Set (Vector (n + 1))} (hE : MeasurableSet E) :
    (standardGaussian (n + 1)).real (E ∩ {z | a < s * z i}) ≤
      Real.exp (-a + s ^ 2 / 2) *
        (standardGaussian (n + 1)).real (shiftGaussianCoordinate i s ⁻¹' E) := by
  let μ := standardGaussian (n + 1)
  let T := E ∩ {z : Vector (n + 1) | a < s * z i}
  let w := fun z : Vector (n + 1) => gaussianTiltWeight s (z i)
  let f := Real.exp (a - s ^ 2 / 2)
  have hf : 0 < f := Real.exp_pos _
  have hMeas : Measurable (fun z : Vector (n + 1) => s * z i) :=
    measurable_const.mul (measurable_pi_apply i)
  have hTailMeas : MeasurableSet T := hE.inter (measurableSet_lt measurable_const hMeas)
  have hBound : ENNReal.ofReal f * μ T ≤ (μ.withDensity w) E := by
    rw [withDensity_apply _ hE]
    calc
      ENNReal.ofReal f * μ T = ∫⁻ _ in T, ENNReal.ofReal f ∂μ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ z in T, w z ∂μ := by
        apply setLIntegral_mono' hTailMeas
        intro z hz
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (sub_le_sub_right hz.2.le _))
      _ ≤ ∫⁻ z in E, w z ∂μ := lintegral_mono_set Set.inter_subset_left
  have hDensity : (μ.withDensity w) E = μ (shiftGaussianCoordinate i s ⁻¹' E) := by
    rw [standardGaussian_withDensity_coordinateTilt i s,
      Measure.map_apply (measurable_shiftGaussianCoordinate i s) hE]
  rw [hDensity] at hBound
  have hReal := ENNReal.toReal_mono (measure_ne_top μ _) hBound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hf.le] at hReal
  change f * μ.real T ≤ μ.real (shiftGaussianCoordinate i s ⁻¹' E) at hReal
  change μ.real T ≤ Real.exp (-a + s ^ 2 / 2) * μ.real (shiftGaussianCoordinate i s ⁻¹' E)
  have hInv : Real.exp (-a + s ^ 2 / 2) = f⁻¹ := by
    rw [show -a + s ^ 2 / 2 = -(a - s ^ 2 / 2) by ring, Real.exp_neg]
  rw [hInv, ← div_eq_inv_mul]
  exact (le_div_iff₀ hf).mpr (by simpa only [mul_comm f] using hReal)

end

end ModerateDeviations
