import ModerateDeviations.TransitionSaturatedExitThresholdJets
import ModerateDeviations.TransitionMultiplicativeTaylor
import RectangleCLTArxivV1.SupplementalHLocalBoundary

/-! The actual saturated exit is positive and has a relative first
Fréchet derivative bound in the maximum norm. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- A selected unit normal supplies the standard Gaussian lower tail
for the actual signed-face exit. -/
theorem transitionSaturatedExit_survival_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j : Fin m)
    (hu : vectorNormSq (u j) = 1) : normalSurvival (b j) ≤ gaussianFaceExit u b := by
  let P : Set (Vector (n + 1)) := {z | ∃ k, b k < faceDot (u k) z}
  have hP : MeasurableSet P := by
    unfold P
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun k =>
      measurableSet_lt measurable_const (continuous_faceDot_left (u k)).measurable)
  let M := (gaussianReal 0 1).prod (standardGaussian (n + 1))
  calc
    _ = M.real (Ioi (b j) ×ˢ (univ : Set (Vector (n + 1)))) := by
      simp only [M, measureReal_prod_prod, normalSurvival, measureReal_univ_eq_one, mul_one]
    _ ≤ M.real (gaussianNormalSectionMap (u j) ⁻¹' P) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ⟨t, z⟩ hz
      refine ⟨j, ?_⟩
      change b j < faceDot (u j) (gaussianSectionPoint (u j) t z)
      rw [gaussianSectionPoint_on_hyperplane _ _ hu]
      exact hz.1
    _ = _ := (gaussianNormalSectionMap_measurePreserving (u j) hu).measureReal_preimage
      hP.nullMeasurableSet

/-- The signed threshold map is smooth in its mean and second moment
arguments. Its dependence on each face is through two scalar projections. -/
theorem transitionSaturatedThreshold_contDiff {d m : ℕ}
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) (x : ℝ)
    (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m) {k : ℕ∞} :
    ContDiff ℝ k (transitionSaturatedThreshold r x b σ i s) := by
  refine contDiff_pi.mpr (fun j => ?_)
  let L₁ : Vector d × Vector d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i j)).comp (ContinuousLinearMap.fst ℝ (Vector d) (Vector d))
  let L₂ : Vector d × Vector d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i j)).comp (ContinuousLinearMap.snd ℝ (Vector d) (Vector d))
  have hL₂ : ContDiff ℝ k (fun v : Vector d × Vector d => v.2 (i j) / (1 + x)) :=
    L₂.contDiff.div_const _
  exact (((contDiff_const (c := b j)).mul
    ((transitionVarianceSaturation_contDiff hr hr').comp hL₂)).sub
    ((contDiff_const (c := s j)).mul ((transitionSaturation_contDiff _).comp L₁.contDiff))).div_const _

/-- Uniform first derivative bound for the exact two-projection threshold
map. The constant depends only on the chosen saturation radius. -/
theorem transitionSaturatedThreshold_fderiv_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ C ≥ 0, ∀ {d m : ℕ} (x : ℝ) (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m),
      1 ≤ x → (∀ j, |b j| ≤ 2 * x) → (∀ j, 1 / 2 ≤ σ j) → (∀ j, |s j| = 1) →
      ∀ v : Vector d × Vector d, ‖fderiv ℝ (transitionSaturatedThreshold r x b σ i s) v‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 0
  refine ⟨C, hC, ?_⟩
  intro d m x b σ i s hx hb hσ hs v
  let T := transitionSaturatedThreshold r x b σ i s
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro w
  have hT : ‖iteratedFDeriv ℝ 1 T v‖ ≤ C := h x b σ i s hx hb hσ hs v
  have hw := (iteratedFDeriv ℝ 1 T v).le_opNorm (fun _ => w)
  simp only [iteratedFDeriv_one_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

/-- Exact relative first derivative of the conditional test function,
with no dimensional factor. The condition on the covariance factor
ensures that all included signed Gaussian faces are regular. -/
theorem transitionSaturatedExit_first_relative {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 192) :
    ∃ C ≥ 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Fin m → Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      1 ≤ x → (∀ j, |b j - x| ≤ r * x) → (∀ j, |σ j - 1| ≤ r) →
      let F := transitionSaturatedExit U i s r x b σ
      Differentiable ℝ F ∧ (∀ v, 0 < F v) ∧
        ∀ v, ‖fderiv ℝ F v‖ ≤ C * (1 + x) * F v := by
  obtain ⟨K, hK, hThreshold⟩ := transitionSaturatedThreshold_fderiv_bound hr (by linarith)
  let C := 2 * K * Real.exp (3 / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b σ x j₀ honto hU hs hi hx hb hσ F
  let u := fun j => s j • U (i j)
  let T := transitionSaturatedThreshold r x b σ i s
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hu (j : Fin m) : vectorNormSq (u j) = 1 := by
    change vectorNormSq (s j • U (i j)) = 1
    simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change s j ^ 2 * vectorNormSq (U (i j)) = 1
    rw [hU, ← sq_abs, hs, one_pow, mul_one]
  have hBand (v) (j : Fin m) := transitionSaturatedThreshold_mem_band hr hx₀ le_rfl hr' b σ i s hb hσ hs v j
  have hTb (v) (j : Fin m) : 0 < T v j ∧ T v j ≤ 2 * x := by
    have h := abs_le.mp (hBand v j)
    constructor <;> linarith only [h.1, h.2, hx₀]
  have hReg (v) : LocalThresholdRegularity u (T v) := by
    obtain ⟨hI, hW⟩ := localFace_coordinate_witnesses U i s (T v) honto hs hi (fun j => (hTb v j).1)
    exact localFace_thresholdRegularity_of_residual (actualFacet_residualThresholdRegularity u _ hI hW)
  have hT : Differentiable ℝ T :=
    (transitionSaturatedThreshold_contDiff hr.le (by linarith : r < 1/2) x b σ i s (k := 1)).differentiable
      (by norm_num)
  have hD (v) : HasFDerivAt F
      (-((∑ j, gaussianThresholdFirst u (T v) j • (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ)).comp
        (fderiv ℝ T v))) v := by
    have h := (hasFDerivAt_gaussianThresholdCDF_of_slack u (T v) hu (hReg v)).comp v (hT v).hasFDerivAt
    change HasFDerivAt (fun w => gaussianFaceExit u (T w)) _ v
    simpa only [gaussianFaceExit_eq_one_sub_CDF, Function.comp_apply, zero_sub] using
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) v).sub h
  have hF (v) : 0 < F v := (normalSurvival_pos _).trans_le
    (transitionSaturatedExit_survival_le u (T v) j₀ (hu j₀))
  refine ⟨fun v => (hD v).differentiableAt, hF, ?_⟩
  intro v
  have hTF : ‖fderiv ℝ T v‖ ≤ K := by
    apply hThreshold x b σ i s hx (fun j => ?_) (fun j => ?_) hs v
    · have h := (abs_sub (b j - x) (-x)).trans
        (add_le_add (hb j) (show |-x| ≤ x by rw [abs_neg, abs_of_pos hx₀]))
      rw [sub_neg_eq_add, sub_add_cancel] at h
      nlinarith only [h, mul_le_mul_of_nonneg_right (show r ≤ 1 by linarith [hr']) hx₀.le]
    · linarith only [(abs_le.mp (hσ j)).1, hr']
  rw [(hD v).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hC (by positivity)) (hF v).le)
  intro w
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_neg]
  have hG := localFace_sum_abs_first_le u (T v) hu (hReg v) (by positivity : 0 ≤ 2 * x)
    (fun j => ⟨(hTb v j).1.le, (hTb v j).2⟩)
  have hw : ‖fderiv ℝ T v w‖ ≤ K * ‖w‖ :=
    ((fderiv ℝ T v).le_opNorm w).trans (mul_le_mul_of_nonneg_right hTF (norm_nonneg _))
  calc
    _ ≤ ∑ j, |gaussianThresholdFirst u (T v) j| * (K * ‖w‖) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (fderiv ℝ T v w) j).trans hw) (abs_nonneg _)
    _ ≤ (Real.exp (3 / 2) * (1 + 2 * x) * F v) * (K * ‖w‖) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hG (by positivity)
    _ = (Real.exp (3 / 2) * F v * K * ‖w‖) * (1 + 2 * x) := by ring
    _ ≤ (Real.exp (3 / 2) * F v * K * ‖w‖) * (2 * (1 + x)) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hF v).le) hK) (norm_nonneg w))
    _ = (C * (1 + x) * F v) * ‖w‖ := by dsimp only [C]; ring

end

end ModerateDeviations
