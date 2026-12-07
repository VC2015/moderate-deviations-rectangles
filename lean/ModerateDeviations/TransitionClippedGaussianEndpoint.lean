import ModerateDeviations.TransitionSaturatedExitThreshold
import ModerateDeviations.TransitionBandCovarianceVariable
import RectangleCLT.GaussianComparisonLaw

/-! Restoring the hard Gaussian exit after removing the second-moment block. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- The actual saturated test indexed by the selected rectangle faces. -/
def transitionClippedGaussianTest {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (σ : Vector (d+1)) (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    (r x : ℝ) : Vector (d+1) × Vector (d+1) → ℝ :=
  transitionSaturatedExit (transitionStandardizedFactor A σ)
    (fun j => (transitionEnumerateFace I j).1) (fun j => transitionFaceSign (transitionEnumerateFace I j))
    r x (fun j => b (transitionEnumerateFace I j)) (fun j => σ (transitionEnumerateFace I j).1)

/-- With the second-moment block zero, the test is the actual exit
conditional on the saturated mean translation. -/
theorem transitionClippedGaussianTest_zero_eq_exit {d : ℕ}
    (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (σ : Vector (d+1)) (hσ : ∀ j, 0 < σ j)
    (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    {r x : ℝ} (hr : 0 < r) (w : Vector (d+1)) :
    transitionClippedGaussianTest A σ I b r x (w,0) =
      (gaussianLaw A).real {g | (fun j => transitionSaturation (r*x) (w j)) + g ∈
        (transitionRectangle I b).carrierᶜ} := by
  let v : Vector (d+1) := fun j => transitionSaturation (r*x) (w j)
  let Q := (transitionRectangle I b).carrierᶜ
  let E : Set (Vector (d+1)) := (fun g => v + g) ⁻¹' Q
  have hE : MeasurableSet E := (transitionRectangle I b).measurableSet_carrier.compl.preimage
    (measurable_const.add measurable_id)
  change transitionClippedGaussianTest A σ I b r x (w,0) = (gaussianLaw A).real E
  rw [gaussianLaw, map_measureReal_apply (measurable_mulVec A) hE]
  unfold transitionClippedGaussianTest transitionSaturatedExit gaussianFaceExit
  congr 1
  ext z
  have hZ : transitionVarianceSaturation r 0 = 1 := by
    rw [transitionVarianceSaturation, transitionSaturation_eq hr (by simp [hr.le]), add_zero, Real.sqrt_one]
  have hFace (j : Fin I.card) :
      transitionSaturatedThreshold r x (fun j => b (transitionEnumerateFace I j))
          (fun j => σ (transitionEnumerateFace I j).1) (fun j => (transitionEnumerateFace I j).1)
          (fun j => transitionFaceSign (transitionEnumerateFace I j)) (w, 0) j <
        faceDot (transitionFaceSign (transitionEnumerateFace I j) •
          transitionStandardizedFactor A σ (transitionEnumerateFace I j).1) z ↔
      b (transitionEnumerateFace I j) < transitionSignedValue (transitionEnumerateFace I j) (v + A.mulVec z) := by
    let f := transitionEnumerateFace I j
    have hDot :
        faceDot (transitionFaceSign f • transitionStandardizedFactor A σ f.1) z =
          transitionFaceSign f * A.mulVec z f.1 / σ f.1 := by
      simp only [faceDot, transitionStandardizedFactor, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    change (b f * transitionVarianceSaturation r (0 / (1+x)) -
      transitionFaceSign f * v f.1) / σ f.1 <
      faceDot (transitionFaceSign f • transitionStandardizedFactor A σ f.1) z ↔
      b f < transitionSignedValue f (v + A.mulVec z)
    rw [zero_div, hZ, mul_one, hDot, div_lt_div_iff_of_pos_right (hσ f.1),
      transitionSignedValue_eq_sign_mul, Pi.add_apply, mul_add]
    exact sub_lt_iff_lt_add'
  change (∃ j, transitionSaturatedThreshold r x _ _ _ _ (w,0) j < _) ↔ v + A.mulVec z ∈ Q
  have he : v + A.mulVec z ∈ Q ↔
      ∃ f ∈ I, b f < transitionSignedValue f (v + A.mulVec z) := by
    have h := preimage_compl_transitionRectangle (id : Vector (d+1) → Vector (d+1)) I b
    exact Set.ext_iff.mp h (v + A.mulVec z)
  rw [he]
  simp_rw [hFace]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, transitionEnumerateFace_mem I j, hj⟩
  · rintro ⟨f, hf, hz⟩
    obtain ⟨j, -, rfl⟩ := transitionEnumerateFace_surjOn I hf
    exact ⟨j, hz⟩

/-- Removing saturation at the Gaussian endpoint costs at most the
probability of leaving the mean corridor. This bound allows singular laws. -/
theorem transitionClippedGaussianTest_integral_sub_exit_le {d : ℕ}
    (A D W : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (σ : Vector (d+1)) (hσ : ∀ j, 0 < σ j)
    (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hW : W * W.transpose = D * D.transpose + A * A.transpose) :
    |(∫ w, transitionClippedGaussianTest A σ I b r x (w,0) ∂gaussianLaw D) -
      gaussianExitProbability (gaussianLaw W) (transitionRectangle I b)| ≤
      (gaussianLaw D).real {w | r*x < ‖w‖} := by
  let Q := (transitionRectangle I b).carrierᶜ
  let F := transitionClippedGaussianTest A σ I b r x
  let v (w : Vector (d+1)) : Vector (d+1) := fun j => transitionSaturation (r*x) (w j)
  let s (z : Vector (d+1) × Vector (d+1)) := v z.1 + z.2
  let m (z : Vector (d+1) × Vector (d+1)) := z.1 + z.2
  let E := s ⁻¹' Q
  let H := m ⁻¹' Q
  let B : Set (Vector (d+1)) := {w | r*x < ‖w‖}
  let P := (gaussianLaw D).prod (gaussianLaw A)
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_norm
  have hS : Measurable s := (measurable_pi_iff.mpr (fun j => ((transitionSaturation_contDiff
    (r*x) (k := 1)).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_fst)))).add
    measurable_snd
  have hM : Measurable m := measurable_fst.add measurable_snd
  have hQ := (transitionRectangle I b).measurableSet_carrier.compl
  have hE := hQ.preimage hS
  have hH := hQ.preimage hM
  have hEB := hB.preimage (measurable_fst : Measurable (Prod.fst : Vector (d+1) × Vector (d+1) → _))
  have hEInt : Integrable (E.indicator (fun _ => (1 : ℝ))) P := (integrable_const _).indicator hE
  have hHInt : Integrable (H.indicator (fun _ => (1 : ℝ))) P := (integrable_const _).indicator hH
  have hF : (∫ w, F (w,0) ∂gaussianLaw D) = ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂P := by
    rw [integral_prod _ hEInt]
    apply integral_congr_ae
    filter_upwards with w
    change transitionClippedGaussianTest A σ I b r x (w,0) = _
    rw [transitionClippedGaussianTest_zero_eq_exit A σ hσ I b hr w]
    change (gaussianLaw A).real ((fun g => (w,g)) ⁻¹' E) = _
    have hSection : MeasurableSet ((fun g : Vector (d+1) => (w,g)) ⁻¹' E) :=
      hE.preimage ((measurable_const : Measurable fun _ : Vector (d+1) => w).prodMk measurable_id)
    exact (integral_indicator_one (μ := gaussianLaw A) hSection).symm
  have hHard : gaussianExitProbability (gaussianLaw W) (transitionRectangle I b) =
      ∫ z, H.indicator (fun _ => (1 : ℝ)) z ∂P := by
    have hGram : W * W.transpose =
        (1 : ℝ)^2 • (D * D.transpose) + (1 : ℝ)^2 • (A * A.transpose) := by simpa using hW
    have hMap : P.map m = gaussianLaw W := by
      have h := gaussianLaw_scaled_sum D A W (1 : ℝ) (1 : ℝ) hGram
      have hEq : gaussianScaledSum (p := d+1) 1 1 = m := by
        funext z
        simp only [gaussianScaledSum, one_smul, m]
      rw [hEq] at h
      exact h
    change (gaussianLaw W).real Q = _
    rw [← hMap, map_measureReal_apply hM hQ, ← integral_indicator_one hH]
    rfl
  have hBad : (gaussianLaw D).real B =
      ∫ z, (Prod.fst ⁻¹' B).indicator (fun _ => (1 : ℝ)) z ∂P := by
    have hFst : MeasurePreserving Prod.fst P (gaussianLaw D) :=
      ⟨measurable_fst, by simp [P, Measure.map_fst_prod]⟩
    exact (hFst.measureReal_preimage hB.nullMeasurableSet).symm.trans (integral_indicator_one hEB).symm
  rw [hF, hHard, ← integral_sub hEInt hHInt, hBad]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hEInt.sub hHInt).abs ((integrable_const _).indicator hEB) ?_)
  intro z
  by_cases hz : z.1 ∈ B
  · change _ ≤ (Prod.fst ⁻¹' B).indicator _ z
    rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' B from hz)]
    by_cases he : z ∈ E <;> by_cases hh : z ∈ H <;> simp [he, hh]
  · have hCorr : ‖z.1‖ ≤ r*x := le_of_not_gt hz
    have hv : v z.1 = z.1 := by
      funext j
      exact transitionSaturation_eq (mul_pos hr hx) ((norm_le_pi_norm z.1 j).trans hCorr)
    have hSame : z ∈ E ↔ z ∈ H := by
      change v z.1 + z.2 ∈ Q ↔ z.1 + z.2 ∈ Q
      rw [hv]
    have hBz : z ∉ Prod.fst ⁻¹' B := hz
    by_cases he : z ∈ E
    · simp [hBz, he, hSame.mp he]
    · have hh : z ∉ H := fun h => he (hSame.mpr h)
      simp [hBz, he, hh]

end

end ModerateDeviations
