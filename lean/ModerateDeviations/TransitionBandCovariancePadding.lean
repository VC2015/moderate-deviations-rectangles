import ModerateDeviations.TransitionBandCovarianceTest
import ModerateDeviations.TransitionLocalFaceSingularFactor

/-! The independent coordinate noise in the smooth exit test gives the actual padded Gaussian law. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 Set
open scoped BigOperators Matrix ENNReal

noncomputable section

/-- Spatial shifts act on each signed threshold by its signed coordinate. -/
def transitionBandFaceShift {d : ℕ} (I : Finset (TransitionFace d)) : Vector d →L[ℝ] Vector I.card :=
  ContinuousLinearMap.pi (fun j => transitionFaceSign (transitionEnumerateFace I j) •
    ContinuousLinearMap.proj (transitionEnumerateFace I j).1)

@[simp] theorem transitionBandFaceShift_apply {d : ℕ} (I : Finset (TransitionFace d))
    (x : Vector d) (j : Fin I.card) :
    transitionBandFaceShift I x j = transitionFaceSign (transitionEnumerateFace I j) *
      x (transitionEnumerateFace I j).1 := rfl

/-- Averaging the smooth test over a Gaussian factor gives the strict exit of
the actual independently padded factor at the translated signed thresholds. -/
theorem transitionGaussianBaseline_integral_eq_paddedExit {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hb : ∀ f ∈ I, 0 < b f)
    (A : Matrix (Fin d) (Fin d) ℝ) (w : Vector d) :
    (∫ g, transitionGaussianBaseline s I b
      (w + (logisticRegularizationScale s • A).mulVec g) ∂standardGaussian d) =
      gaussianFaceExit (fun j => transitionFaceSign (transitionEnumerateFace I j) •
        logisticPaddedNormals A s (transitionEnumerateFace I j).1)
        ((fun j => b (transitionEnumerateFace I j)) - transitionBandFaceShift I w) := by
  let V (g : Vector d) := (logisticRegularizationScale s • A).mulVec g
  let U (j : Fin I.card) := transitionFaceSign (transitionEnumerateFace I j) •
    logisticPaddedNormals A s (transitionEnumerateFace I j).1
  let r : Vector I.card := (fun j => b (transitionEnumerateFace I j)) - transitionBandFaceShift I w
  let P : Set (Vector (d + d)) := {z | ∃ j, r j < faceDot (U j) z}
  let app (g : Vector d × Vector d) := Fin.append g.1 g.2
  let E : Set (Vector d × Vector d) := app ⁻¹' P
  let law := standardGaussian d
  have hApp : MeasurePreserving app (law.prod law) (standardGaussian (d+d)) :=
    append_measurePreserving_standardGaussian d d
  have hP : MeasurableSet P := by
    unfold P
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_thresholdDot _))
  have hE := hP.preimage hApp.measurable
  have hEi (g : Vector d) : (fun z : Vector d => (g,z)) ⁻¹' E =
      {z | ∃ f ∈ I, b f < transitionSignedValue f (w + V g + s • z)} := by
    ext z
    change (∃ j, r j < faceDot (U j) (Fin.append g z)) ↔ _
    have hFace (j : Fin I.card) : r j < faceDot (U j) (Fin.append g z) ↔
        b (transitionEnumerateFace I j) <
          transitionSignedValue (transitionEnumerateFace I j) (w + V g + s • z) := by
      simp only [U, r, threshold_faceDot_smul_left, padded_faceDot_append A s (g,z),
        Prod.fst, Prod.snd, Pi.sub_apply, transitionBandFaceShift_apply,
        transitionSignedValue_eq_sign_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hv (k : Fin d) : V g k = logisticRegularizationScale s * faceDot (A k) g := by
        simp only [V, Matrix.mulVec, dotProduct, faceDot, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
      rw [hv]
      rw [sub_lt_iff_lt_add']
      ring_nf
    simp only [hFace, mem_setOf_eq]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, transitionEnumerateFace_mem I j, hj⟩
    · rintro ⟨f, hf, hz⟩
      obtain ⟨j, -, rfl⟩ := transitionEnumerateFace_surjOn I hf
      exact ⟨j, hz⟩
  have hInt : Integrable (E.indicator (fun _ => (1 : ℝ))) (law.prod law) :=
    (integrable_const _).indicator hE
  change (∫ g, transitionGaussianBaseline s I b (w + V g) ∂law) = (standardGaussian (d+d)).real P
  rw [← hApp.measureReal_preimage hP.nullMeasurableSet, ← integral_indicator_one hE]
  change _ = ∫ g, E.indicator (fun _ => (1 : ℝ)) g ∂law.prod law
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards with g
  rw [transitionGaussianBaseline_eq_probability hs I b hb]
  have hSection : MeasurableSet ((fun z : Vector d => (g,z)) ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [← hEi, ← integral_indicator_one hSection]
  rfl

/-- A nonempty set of selected faces gives a strictly positive convolved exit
at every spatial translate. -/
theorem transitionGaussianBaseline_pos {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (hI : I.Nonempty) (hb : ∀ f ∈ I, 0 < b f) (w : Vector d) :
    0 < transitionGaussianBaseline s I b w := by
  obtain ⟨f, hf⟩ := hI
  let a := transitionFaceSign f
  let q := (b f - a * w f.1) / s
  let g (z : Vector d) := a * z f.1
  have hg : Measurable g := measurable_const.mul (measurable_pi_apply _)
  have hMap : (standardGaussian d).map g = gaussianReal 0 1 := by
    change (standardGaussian d).map ((fun x : ℝ => a * x) ∘ (fun z : Vector d => z f.1)) = _
    have hma : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
    rw [← Measure.map_map hma (measurable_pi_apply f.1),
      standardGaussian_map_eval, gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
      rw [← sq_abs, abs_transitionFaceSign, one_pow]
  have hTail : 0 < (standardGaussian d).real (g ⁻¹' Ioi q) := by
    rw [← map_measureReal_apply hg measurableSet_Ioi, hMap]
    exact normalSurvival_pos q
  rw [transitionGaussianBaseline_eq_probability hs I b hb]
  refine hTail.trans_le (measureReal_mono ?_)
  intro z hz
  refine ⟨f, hf, ?_⟩
  change q < g z at hz
  have h := (div_lt_iff₀ hs).mp hz
  simp only [q, g] at h
  simp only [transitionSignedValue_eq_sign_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change b f < a * (w f.1 + s * z f.1)
  nlinarith only [h]

end

end ModerateDeviations
