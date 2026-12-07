import ModerateDeviations.BoundedBridgeScaling
import ModerateDeviations.EnvelopeTrimmingGaussian
import ModerateDeviations.HazardDisplacements
import ModerateDeviations.IntrinsicGaussianRestorationWidth

/-! Gaussian rectangle deformations under multiplicative changes of the thresholds. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Filter RectangleCLT RectangleCLT.Companion.SplitV4
open RectangleCLTArxivV1
open scoped BigOperators Function Topology

noncomputable section

/-- A constant for the weighted Gaussian boundary estimate. -/
def multiplicativeThresholdHazardConstant : ℝ := 2 * Real.exp (3 / 2)

private theorem multiplicativeThresholdHazardConstant_pos : 0 < multiplicativeThresholdHazardConstant := by
  unfold multiplicativeThresholdHazardConstant
  positivity

/-- Absolute threshold velocity times the standard-normal hazard grows
quadratically on the positive side and is bounded on the negative side. -/
theorem abs_mul_normalHazard_le (x : ℝ) :
    |x| * (gaussianPDFReal 0 1 x / normalSurvival x) ≤
      multiplicativeThresholdHazardConstant * (1 + (max x 0) ^ 2) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left hx]
    refine (mul_le_mul_of_nonneg_left (normal_hazard_le_linear x hx) hx).trans ?_
    unfold multiplicativeThresholdHazardConstant
    have hx' : x * (1 + x) ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left hx' (Real.exp_pos (3 / 2)).le]
  · have hx' := le_of_not_ge hx
    have hSurv : normalSurvival 0 ≤ normalSurvival x :=
      measureReal_mono (Ioi_subset_Ioi hx') (measure_ne_top _ _)
    have hPDF : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 0 * Real.exp (-(x^2)/2) := by
      simp [gaussianPDFReal]
    have hExp : |x| * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
      have hxExp : |x| ≤ Real.exp (x^2/2) := by
        rw [abs_of_nonpos hx']
        linarith only [Real.add_one_le_exp (x^2/2), sq_nonneg (x+1)]
      calc
        _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right hxExp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show x^2/2 + -(x^2)/2 = 0 by ring, Real.exp_zero]
    have h0 : gaussianPDFReal 0 1 0 / normalSurvival 0 ≤ Real.exp (3 / 2) := by
      simpa using normal_hazard_le_linear 0 le_rfl
    rw [max_eq_right hx']
    calc
      _ ≤ |x| * (gaussianPDFReal 0 1 x / normalSurvival 0) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (normalSurvival_pos _) hSurv)
          (abs_nonneg x)
      _ = (|x| * Real.exp (-(x ^ 2) / 2)) * (gaussianPDFReal 0 1 0 / normalSurvival 0) := by
        rw [hPDF]; ring
      _ ≤ 1 * Real.exp (3 / 2) := mul_le_mul hExp h0
        (div_nonneg (gaussianPDFReal_nonneg _ _ _) (normalSurvival_pos _).le) zero_le_one
      _ ≤ _ := by unfold multiplicativeThresholdHazardConstant; nlinarith [Real.exp_nonneg (3 / 2)]

/-- Absolute maximum of the actual Gaussian face projections. -/
def gaussianFaceMaximum {m n : ℕ} (A : Fin m → Vector n) (g : Vector n) : ℝ :=
  ‖fun j => faceDot (A j) g‖

private theorem gaussianLinear_faceDot {m n : ℕ} (A : Fin m → Vector n) (j : Fin m)
    (g : Vector n) : GenericChaining.gaussianLinear (clusterGaussianRow A j) g = faceDot (A j) g := by
  simp only [GenericChaining.gaussianLinear, clusterGaussianRow, WithLp.equiv_symm_pi_apply, faceDot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem gaussianFaceMaximum_measurable {m n : ℕ} (A : Fin m → Vector n) :
    Measurable (gaussianFaceMaximum A) :=
  (measurable_pi_lambda _ fun j => (continuous_faceDot_left (A j)).measurable).norm

private theorem gaussianFaceMaximum_square_integrable {m n : ℕ} (A : Fin m → Vector n) :
    Integrable (fun g => gaussianFaceMaximum A g ^ 2) (standardGaussian n) := by
  have hI (j : Fin m) : Integrable (fun g => faceDot (A j) g ^ 2) (standardGaussian n) := by
    simpa only [gaussianLinear_faceDot] using
      GenericChaining.gaussianLinear_integrable_pow (clusterGaussianRow A j) 2
  have hSum := integrable_finset_sum (s := Finset.univ) (fun j _ => hI j)
  refine hSum.mono' ((gaussianFaceMaximum_measurable A).pow_const 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro g
  let S := ∑ j : Fin m, faceDot (A j) g ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h : gaussianFaceMaximum A g ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2
    intro j
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg S)).mp
    rw [sq_abs, Real.sq_sqrt hS]
    exact Finset.single_le_sum (f := fun j => faceDot (A j) g ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  change ‖gaussianFaceMaximum A g ^ 2‖ ≤ S
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt hS]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem abs_multiplicativeFaceSum_le {m n : ℕ} (A : Fin m → Vector (n + 1))
    (hUnit : ∀ j, vectorNormSq (A j) = 1) (hIndep : LinearIndependent ℝ A)
    (b c : Vector m) {D : ℝ} (hD : 0 ≤ D) (hC : ∀ j, |c j| ≤ D) :
    |∑ j, (-(c j * b j) * (gaussianPDFReal 0 1 (b j) / normalSurvival (b j))) *
        normalSurvival (b j) * gaussianThresholdSectionProbability (Finset.univ.erase j) A b (A j) (b j)| ≤
      multiplicativeThresholdHazardConstant * D *
        (1 + ∫ g, gaussianFaceMaximum A g ^ 2 ∂standardGaussian (n + 1)) := by
  let γ := standardGaussian (n + 1)
  let K := multiplicativeThresholdHazardConstant * D
  let W (g : Vector (n + 1)) := K * (1 + gaussianFaceMaximum A g ^ 2)
  have hK : 0 ≤ K := mul_nonneg multiplicativeThresholdHazardConstant_pos.le hD
  have hW : Integrable W γ := ((integrable_const (1 : ℝ)).add (gaussianFaceMaximum_square_integrable A)).const_mul K
  have hW₀ (g) : 0 ≤ W g := mul_nonneg hK (by positivity)
  have hDisj : Pairwise (Disjoint on (strictWinner A b)) := by
    intro j l hjl
    apply Set.disjoint_left.mpr
    intro g hj hl
    exact lt_asymm (hj.2 l hjl.symm) (hl.2 j hjl)
  have hEach (j : Fin m) :
      |(-(c j * b j) * (gaussianPDFReal 0 1 (b j) / normalSurvival (b j))) *
        normalSurvival (b j) * gaussianThresholdSectionProbability (Finset.univ.erase j) A b (A j) (b j)| ≤
      ∫ g in strictWinner A b j, W g ∂γ := by
    let sectionMass := gaussianThresholdSectionProbability (Finset.univ.erase j) A b (A j) (b j)
    let survival := normalSurvival (b j)
    let hazard := gaussianPDFReal 0 1 (b j) / survival
    let w := K * (1 + (max (b j) 0) ^ 2)
    have hh : 0 ≤ hazard := div_nonneg (gaussianPDFReal_nonneg _ _ _) (normalSurvival_pos _).le
    have hs : 0 ≤ survival := (normalSurvival_pos (b j)).le
    have hm : 0 ≤ sectionMass := gaussianThresholdSectionProbability_nonneg (Finset.univ.erase j) A b (A j) (b j)
    have hw : 0 ≤ w := mul_nonneg hK (by positivity)
    have hwinner (g) (hg : g ∈ strictWinner A b j) : w ≤ W g := by
      have hNorm : |faceDot (A j) g| ≤ gaussianFaceMaximum A g := by
        simpa only [Real.norm_eq_abs, gaussianFaceMaximum] using norm_le_pi_norm (fun j => faceDot (A j) g) j
      have hPos : max (b j) 0 ≤ gaussianFaceMaximum A g :=
        max_le (hg.1.le.trans ((le_abs_self _).trans hNorm)) (norm_nonneg _)
      unfold w W
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (pow_le_pow_left₀ (le_max_right _ _) hPos 2) _) hK
    change |(-(c j * b j) * hazard) * survival * sectionMass| ≤ _
    calc
      _ = |c j| * (|b j| * hazard) * (survival * sectionMass) := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hh, abs_of_nonneg hs, abs_of_nonneg hm]
        ring
      _ ≤ w * (survival * sectionMass) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hs hm)
        exact (mul_le_mul (hC j) (abs_mul_normalHazard_le (b j))
          (mul_nonneg (abs_nonneg _) hh) hD).trans_eq (by dsimp [w, K]; ring)
      _ ≤ w * γ.real (strictWinner A b j) :=
        mul_le_mul_of_nonneg_left (normalSurvival_mul_section_le_winner A hUnit hIndep b j) hw
      _ = ∫ _ in strictWinner A b j, w ∂γ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrable_const _) hW.integrableOn
        (measurableSet_strictWinner A b j) hwinner
  calc
    _ ≤ ∑ j, ∫ g in strictWinner A b j, W g ∂γ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hEach j))
    _ = ∫ g in ⋃ j, strictWinner A b j, W g ∂γ := by
      rw [integral_iUnion (measurableSet_strictWinner A b) hDisj hW.integrableOn, tsum_fintype]
    _ ≤ ∫ g, W g ∂γ := setIntegral_le_integral hW (Filter.Eventually.of_forall hW₀)
    _ = _ := by
      unfold W
      rw [integral_const_mul, integral_add (integrable_const (1 : ℝ))
        (gaussianFaceMaximum_square_integrable A), integral_const]
      simp [K, measureReal_univ_eq_one]

/-- For independent unit Gaussian normals, imposing an arbitrary signed
multiplicative change of each finite threshold costs the maximum log change
times the second moment of the absolute Gaussian maximum. -/
theorem gaussianFaceExit_multiplicativeThreshold_le_moment {m n : ℕ}
    (A : Fin m → Vector (n + 1)) (hUnit : ∀ j, vectorNormSq (A j) = 1)
    (hIndep : LinearIndependent ℝ A) (b c : Vector m) {D : ℝ} (hD : 0 ≤ D)
    (hC : ∀ j, |c j| ≤ D) :
    |gaussianFaceExit A (fun j => Real.exp (c j) * b j) - gaussianFaceExit A b| ≤
      multiplicativeThresholdHazardConstant * D *
        (1 + ∫ g, gaussianFaceMaximum A g ^ 2 ∂standardGaussian (n + 1)) := by
  let path (t : ℝ) (j : Fin m) := Real.exp (c j * t) * b j
  let speed (t : ℝ) (j : Fin m) := -(c j * path t j) *
    (gaussianPDFReal 0 1 (path t j) / normalSurvival (path t j))
  let d (t : ℝ) := ∑ j, speed t j * normalSurvival (path t j) *
    gaussianThresholdSectionProbability (Finset.univ.erase j) A (path t) (A j) (path t j)
  have hDeriv (t : ℝ) : HasDerivAt (fun s => gaussianFaceExit A (path s)) (d t) t := by
    apply hasDerivAt_gaussianFaceExit_of_weightedHazardVelocity A hUnit hIndep path t (speed t)
    intro j
    have h := (((hasDerivAt_id t).const_mul (c j)).exp).mul_const (b j)
    have hPdf := (gaussianPDFReal_pos 0 1 (path t j) (by norm_num)).ne'
    have hSurv := (normalSurvival_pos (path t j)).ne'
    convert h using 1
    dsimp [speed, path]
    field_simp [hPdf, hSurv]
    ring
  have hPath := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hDeriv t).hasDerivWithinAt) (fun t _ => by
      rw [Real.norm_eq_abs]
      exact abs_multiplicativeFaceSum_le A hUnit hIndep (path t) c hD hC)
  simpa only [path, mul_one, mul_zero, Real.exp_zero, one_mul, Real.norm_eq_abs, ← abs_sub_comm] using hPath

/-- The Gaussian width of the signed face family, measured in the original
Gaussian factor space. -/
def gaussianFaceWidth {m n : ℕ} (A : Fin m → Vector n) : ℝ :=
  GenericChaining.gaussianWidth (signedVectors (clusterGaussianRow A))

private theorem gaussianFaceMaximum_eq_gaussianMaximum {m n : ℕ} (A : Fin m → Vector n)
    (g : Vector n) : gaussianFaceMaximum A g =
      GenericChaining.gaussianMaximum (signedVectors (clusterGaussianRow A)) g := by
  unfold gaussianFaceMaximum GenericChaining.gaussianMaximum
  simp only [signedGaussianLinear, gaussianLinear_faceDot, signedMaximum_eq_norm]

/-- The second moment of the Gaussian absolute face maximum is bounded by a
universal constant times one plus its squared width. -/
theorem gaussianFaceMaximum_square_integral_le_of_width {m n : ℕ} (A : Fin m → Vector n)
    (hUnit : ∀ j, vectorNormSq (A j) = 1) :
    (∫ g, gaussianFaceMaximum A g ^ 2 ∂standardGaussian n) ≤
      6 * ((36 * GenericChaining.gaussianMajorizingConstant * gaussianFaceWidth A) ^ 2 + 42 ^ 2) := by
  let a := signedVectors (clusterGaussianRow A)
  let w := gaussianFaceWidth A
  let C := 36 * GenericChaining.gaussianMajorizingConstant * w
  let B := 2 * C ^ 2 + 2 * 42 ^ 2
  have ha (j : SignedIndex m) : ‖a j‖ ≤ 1 := by
    cases j with
    | none => simp [a, signedVectors]
    | some p =>
      obtain ⟨s, j⟩ := p
      have h : ‖clusterGaussianRow A j‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ)]
        simpa [clusterGaussianRow, Real.norm_eq_abs, vectorNormSq] using hUnit j
      have h' := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
      cases s <;> simp [a, signedVectors, h']
  have hw : 0 ≤ w := GenericChaining.gaussianWidth_nonneg _
  have hPosC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) GenericChaining.gaussianMajorizingConstant_pos.le) hw
  have hPosB : 0 < B := by dsimp [B]; positivity
  have hTail (v : ℝ) (hv : 1 ≤ v) : (standardGaussian n).real
      {g | C + 42 * Real.sqrt v < gaussianFaceMaximum A g} ≤ Real.exp (-v) := by
    simpa only [gaussianFaceMaximum_eq_gaussianMaximum] using
      gaussianMaximum_upper_tail_of_width a none rfl ha hv
  have h := GenericChaining.integral_le_of_scaled_dyadic_tail_coarse
    (gaussianFaceMaximum_square_integrable A) 0 hPosB ?_
  · dsimp [B, C, w] at h
    linarith only [h]
  · intro v hv
    have hSub : {g : Vector n | (0 + v) * B < gaussianFaceMaximum A g ^ 2} ⊆
        {g | C + 42 * Real.sqrt v < gaussianFaceMaximum A g} := by
      intro g hg
      change (0 + v) * B < gaussianFaceMaximum A g ^ 2 at hg
      change C + 42 * Real.sqrt v < gaussianFaceMaximum A g
      apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
      have hSq : (C + 42 * Real.sqrt v) ^ 2 ≤ 2 * C^2 + 2 * 42^2 * v := by
        nlinarith only [sq_nonneg (C - 42 * Real.sqrt v), Real.sq_sqrt (by linarith : 0 ≤ v)]
      have hFactor : 2 * C^2 + 2 * 42^2 * v ≤ (0 + v) * B := by
        dsimp [B]
        nlinarith only [mul_nonneg (by linarith : 0 ≤ v - 1) (sq_nonneg C)]
      exact hSq.trans_lt (hFactor.trans_lt hg)
    refine ((measureReal_mono hSub (measure_ne_top _ _)).trans (hTail v hv)).trans ?_
    have hExp : 0 < Real.exp (-v) := Real.exp_pos _
    have hExp1 : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    apply (le_div_iff₀ (sub_pos.mpr hExp1)).mpr
    nlinarith only [hExp.le, sq_nonneg (Real.exp (-v))]

/-- Independent unit faces admit the multiplicative threshold deformation
bound in terms of one plus their squared Gaussian width. -/
theorem gaussianFaceExit_multiplicativeThreshold_le_width {m n : ℕ}
    (A : Fin m → Vector (n + 1)) (hUnit : ∀ j, vectorNormSq (A j) = 1)
    (hIndep : LinearIndependent ℝ A) (b c : Vector m) {D : ℝ} (hD : 0 ≤ D)
    (hC : ∀ j, |c j| ≤ D) :
    |gaussianFaceExit A (fun j => Real.exp (c j) * b j) - gaussianFaceExit A b| ≤
      multiplicativeThresholdHazardConstant * D *
        (1 + 6 * ((36 * GenericChaining.gaussianMajorizingConstant * gaussianFaceWidth A) ^ 2 + 42 ^ 2)) :=
  (gaussianFaceExit_multiplicativeThreshold_le_moment A hUnit hIndep b c hD hC).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (gaussianFaceMaximum_square_integral_le_of_width A hUnit) 1)
      (mul_nonneg multiplicativeThresholdHazardConstant_pos.le hD))

/-- The signed face width is the expectation of the absolute face maximum. -/
theorem gaussianFaceWidth_eq_integral {m n : ℕ} (A : Fin m → Vector n) :
    gaussianFaceWidth A = ∫ g, gaussianFaceMaximum A g ∂standardGaussian n := by
  unfold gaussianFaceWidth GenericChaining.gaussianWidth
  simp only [gaussianFaceMaximum_eq_gaussianMaximum]
  rfl

private theorem gaussianFaceMaximum_integrable {m n : ℕ} (A : Fin m → Vector n) :
    Integrable (gaussianFaceMaximum A) (standardGaussian n) := by
  change Integrable (fun g => gaussianFaceMaximum A g) (GenericChaining.standardGaussian n)
  simp_rw [gaussianFaceMaximum_eq_gaussianMaximum]
  exact GenericChaining.gaussianMaximum_integrable (signedVectors (clusterGaussianRow A))

private theorem gaussianFaceMaximum_identity {m : ℕ} (g : Vector m) :
    gaussianFaceMaximum (1 : Matrix (Fin m) (Fin m) ℝ) g = ‖g‖ := by
  unfold gaussianFaceMaximum
  congr 1
  funext j
  simp [faceDot, Matrix.one_apply]

private theorem gaussianFaceWidth_padded_le {m n : ℕ} (A : Fin m → Vector n)
    {p : ℝ} (hp : 0 ≤ p) :
    gaussianFaceWidth (logisticPaddedNormals A p) ≤
      gaussianFaceWidth A + p * gaussianFaceWidth (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let γ := (standardGaussian n).prod (standardGaussian m)
  let D := logisticPaddedNormals A p
  let I : Matrix (Fin m) (Fin m) ℝ := 1
  let f := gaussianFaceMaximum D
  let a := gaussianFaceMaximum A
  let b := gaussianFaceMaximum I
  let append (g : Vector n × Vector m) := Fin.append g.1 g.2
  have hApp : MeasurePreserving append γ (standardGaussian (n + m)) :=
    append_measurePreserving_standardGaussian n m
  have hFst : MeasurePreserving (Prod.fst : Vector n × Vector m → Vector n) γ (standardGaussian n) :=
    ⟨measurable_fst, by simp [γ, Measure.map_fst_prod]⟩
  have hSnd : MeasurePreserving (Prod.snd : Vector n × Vector m → Vector m) γ (standardGaussian m) :=
    ⟨measurable_snd, by simp [γ, Measure.map_snd_prod]⟩
  have hI₁ : Integrable (a ∘ Prod.fst) γ :=
    (hFst.integrable_comp (gaussianFaceMaximum_measurable A).aestronglyMeasurable).mpr
      (gaussianFaceMaximum_integrable A)
  have hI₂ : Integrable (b ∘ Prod.snd) γ :=
    (hSnd.integrable_comp (gaussianFaceMaximum_measurable I).aestronglyMeasurable).mpr
      (gaussianFaceMaximum_integrable I)
  have hIF : Integrable (f ∘ append) γ :=
    (hApp.integrable_comp (gaussianFaceMaximum_measurable D).aestronglyMeasurable).mpr
      (gaussianFaceMaximum_integrable D)
  have hScale0 : 0 ≤ logisticRegularizationScale p := Real.sqrt_nonneg _
  have hScale1 : logisticRegularizationScale p ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith only [sq_nonneg p]⟩
  have hLe (g : Vector n × Vector m) : f (append g) ≤ a g.1 + p * b g.2 := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hp (norm_nonneg _)))).2
    intro j
    change ‖faceDot (logisticPaddedNormals A p j) (Fin.append g.1 g.2)‖ ≤ _
    rw [Real.norm_eq_abs, padded_faceDot_append]
    calc
      _ ≤ |logisticRegularizationScale p * faceDot (A j) g.1| + |p * g.2 j| := abs_add_le _ _
      _ = logisticRegularizationScale p * |faceDot (A j) g.1| + p * |g.2 j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hScale0, abs_of_nonneg hp]
      _ ≤ a g.1 + p * b g.2 := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right hScale1 (abs_nonneg _)).trans (by
            simpa only [one_mul, Real.norm_eq_abs] using norm_le_pi_norm (fun j => faceDot (A j) g.1) j)
        · apply mul_le_mul_of_nonneg_left _ hp
          exact (by simpa only [Real.norm_eq_abs, b, I, gaussianFaceMaximum_identity] using norm_le_pi_norm g.2 j)
  rw [gaussianFaceWidth_eq_integral, gaussianFaceWidth_eq_integral, gaussianFaceWidth_eq_integral]
  calc
    _ = ∫ g, f (append g) ∂γ := by
      rw [← hApp.map_eq, integral_map hApp.measurable.aemeasurable
        (gaussianFaceMaximum_measurable D).aestronglyMeasurable]
    _ ≤ ∫ g, a g.1 + p * b g.2 ∂γ := integral_mono hIF (hI₁.add (hI₂.const_mul p)) hLe
    _ = _ := by
      change (∫ g, (a ∘ Prod.fst) g + p * (b ∘ Prod.snd) g ∂γ) =
        (∫ g, a g ∂standardGaussian n) + p * (∫ g, b g ∂standardGaussian m)
      rw [integral_add hI₁ (hI₂.const_mul p), integral_const_mul]
      simp only [Function.comp_apply]
      rw [← integral_map (f := a) hFst.measurable.aemeasurable
        (gaussianFaceMaximum_measurable A).aestronglyMeasurable, hFst.map_eq,
        ← integral_map (f := b) hSnd.measurable.aemeasurable
          (gaussianFaceMaximum_measurable I).aestronglyMeasurable, hSnd.map_eq]

/-- The width-sensitive multiplicative threshold bound extends to unit
Gaussian face families of arbitrary rank. -/
theorem gaussianFaceExit_multiplicativeThreshold_le_width_singular {m n : ℕ}
    (A : Fin m → Vector n) (hUnit : ∀ j, vectorNormSq (A j) = 1)
    (b c : Vector m) {D : ℝ} (hD : 0 ≤ D) (hC : ∀ j, |c j| ≤ D) :
    |gaussianFaceExit A (fun j => Real.exp (c j) * b j) - gaussianFaceExit A b| ≤
      multiplicativeThresholdHazardConstant * D *
        (1 + 6 * ((36 * GenericChaining.gaussianMajorizingConstant * gaussianFaceWidth A) ^ 2 + 42 ^ 2)) := by
  cases m with
  | zero =>
    have hz (t : Vector 0) : gaussianFaceExit A t = 0 := by simp [gaussianFaceExit]
    rw [hz, hz, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg multiplicativeThresholdHazardConstant_pos.le hD) (by positivity)
  | succ m =>
    let p (N : ℕ) := 1 / ((N : ℝ) + 2)
    let padded (N : ℕ) := logisticPaddedNormals (r := n) (m := m + 1) A (p N)
    let b' (j : Fin (m + 1)) := Real.exp (c j) * b j
    let Q := gaussianFaceWidth (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    let C := 36 * GenericChaining.gaussianMajorizingConstant
    have hC0 : 0 ≤ C := mul_nonneg (by norm_num) GenericChaining.gaussianMajorizingConstant_pos.le
    have hp0 (N : ℕ) : 0 < p N := by dsimp [p]; positivity
    have hp1 (N : ℕ) : p N < 1 := by
      dsimp only [p]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hpLim : Tendsto p atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [p, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    have hL := ((tendsto_gaussianFaceExit_padded A hUnit b' p hpLim).sub
      (tendsto_gaussianFaceExit_padded A hUnit b p hpLim)).abs
    have hWidthLimit : Tendsto (fun N => gaussianFaceWidth A + p N * Q) atTop
        (𝓝 (gaussianFaceWidth A)) := by
      simpa only [zero_mul, add_zero] using (hpLim.mul_const Q).const_add (gaussianFaceWidth A)
    have hR : Tendsto (fun N => multiplicativeThresholdHazardConstant * D *
        (1 + 6 * ((C * (gaussianFaceWidth A + p N * Q)) ^ 2 + 42 ^ 2))) atTop
        (𝓝 (multiplicativeThresholdHazardConstant * D *
          (1 + 6 * ((C * gaussianFaceWidth A) ^ 2 + 42 ^ 2)))) :=
      (((((hWidthLimit.const_mul C).pow 2).add_const (42 ^ 2)).const_mul 6).const_add 1).const_mul _
    apply le_of_tendsto_of_tendsto' hL hR
    intro N
    have hU := logisticPaddedNormals_unit A hUnit (hp0 N).le (hp1 N)
    have hI := logisticPaddedNormals_linearIndependent A (hp0 N).ne'
    refine (gaussianFaceExit_multiplicativeThreshold_le_width (n := n + m) (padded N) hU hI
      b c hD hC).trans ?_
    have hPadW := gaussianFaceWidth_padded_le A (hp0 N).le
    have hSquare : (C * gaussianFaceWidth (padded N)) ^ 2 ≤ (C * (gaussianFaceWidth A + p N * Q)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hC0 (GenericChaining.gaussianWidth_nonneg _))
        (mul_le_mul_of_nonneg_left hPadW hC0) 2
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg multiplicativeThresholdHazardConstant_pos.le hD)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hSquare (42 ^ 2)) (by norm_num)) 1

/-- Universal coefficient for the multiplicative threshold bound with the
squared Gaussian width of a vector with unit marginal variances. -/
def gaussianRectangleMultiplicativeConstant : ℝ :=
  multiplicativeThresholdHazardConstant *
    ((1 + 6 * 42 ^ 2) * (Real.pi / 2) + 6 * (36 * GenericChaining.gaussianMajorizingConstant) ^ 2)

/-- Multiplicatively deforming the finite thresholds of a signed Gaussian
rectangle costs the squared width times the maximum coordinate log change.
The Gaussian covariance can be singular and the signed faces can repeat. -/
theorem gaussianSignedRectangle_multiplicativeThreshold_le {d : ℕ} (hd : 0 < d)
    {ι : Type*} [Fintype ι] (A : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1)
    (coord : ι → Fin d) (sign b : ι → ℝ) (hSign : ∀ j, |sign j| = 1)
    (c : Vector d) {D : ℝ} (hD : 0 ≤ D) (hC : ∀ j, |c j| ≤ D) :
    |(gaussianLaw A).real {x | ∃ j, Real.exp (c (coord j)) * b j < sign j * x (coord j)} -
      (gaussianLaw A).real {x | ∃ j, b j < sign j * x (coord j)}| ≤
      gaussianRectangleMultiplicativeConstant * D * (gaussianMaximumMean A) ^ 2 := by
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let B : Fin m → Vector d := fun j l => sign (e.symm j) * A (coord (e.symm j)) l
  have hU (j : Fin m) : vectorNormSq (B j) = 1 := by
    have hs : (sign (e.symm j)) ^ 2 = 1 := by rw [← sq_abs, hSign, one_pow]
    simp only [vectorNormSq, B, mul_pow, hs, one_mul]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hUnit (coord (e.symm j))
  have hProj (g : Vector d) (j : Fin m) :
      faceDot (B j) g = sign (e.symm j) * A.mulVec g (coord (e.symm j)) := by
    simp only [faceDot, Matrix.mulVec, dotProduct, Finset.mul_sum, B, mul_assoc]
  have hMax (g : Vector d) : gaussianFaceMaximum B g ≤ gaussianFaceMaximum A g := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j
    rw [Real.norm_eq_abs, hProj, abs_mul, hSign, one_mul]
    simpa only [gaussianFaceMaximum, faceDot, Real.norm_eq_abs, Matrix.mulVec, dotProduct] using
      norm_le_pi_norm (A.mulVec g) (coord (e.symm j))
  have hWA : gaussianFaceWidth A = gaussianMaximumMean A := gaussianWidth_signedFactorRows A
  have hWB : gaussianFaceWidth B ≤ gaussianMaximumMean A := by
    rw [← hWA, gaussianFaceWidth_eq_integral, gaussianFaceWidth_eq_integral]
    exact integral_mono (gaussianFaceMaximum_integrable B) (gaussianFaceMaximum_integrable A) hMax
  have hExit (t : ι → ℝ) : (gaussianLaw A).real {x | ∃ j, t j < sign j * x (coord j)} =
      gaussianFaceExit B (fun j => t (e.symm j)) := by
    have hMeas : MeasurableSet {x : Vector d | ∃ j, t j < sign j * x (coord j)} := by
      classical
      simp only [setOf_exists]
      exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const
        ((measurable_pi_apply (coord j) : Measurable (fun x : Vector d => x (coord j))).const_mul (sign j)))
    unfold gaussianFaceExit gaussianLaw
    rw [Measure.real, Measure.map_apply (measurable_mulVec A) hMeas]
    congr 2
    ext x
    simp only [mem_preimage, mem_setOf_eq, hProj]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, by simpa only [Equiv.symm_apply_apply] using hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, hj⟩
  let w := gaussianMaximumMean A
  let K := 36 * GenericChaining.gaussianMajorizingConstant
  have hK : 0 ≤ K := mul_nonneg (by norm_num) GenericChaining.gaussianMajorizingConstant_pos.le
  have hWSq : (K * gaussianFaceWidth B) ^ 2 ≤ (K * w) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hK (GenericChaining.gaussianWidth_nonneg _))
      (mul_le_mul_of_nonneg_left hWB hK) 2
  have hFloor := pow_le_pow_left₀ (Real.sqrt_nonneg (2 / Real.pi))
    (sqrt_two_div_pi_le_gaussianMaximumMean hd A hUnit) 2
  rw [Real.sq_sqrt (by positivity)] at hFloor
  have hWSqOne : 1 ≤ (Real.pi / 2) * w ^ 2 := by
    calc
      _ = (Real.pi / 2) * (2 / Real.pi) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (by positivity)
  rw [hExit, hExit]
  refine (gaussianFaceExit_multiplicativeThreshold_le_width_singular B hU
    (fun j => b (e.symm j)) (fun j => c (coord (e.symm j))) hD (fun j => hC _)).trans ?_
  calc
    _ ≤ multiplicativeThresholdHazardConstant * D * (1 + 6 * ((K * w) ^ 2 + 42 ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
        (add_le_add_right hWSq (42 ^ 2)) (by norm_num)) 1)
          (mul_nonneg multiplicativeThresholdHazardConstant_pos.le hD)
    _ ≤ multiplicativeThresholdHazardConstant * D *
        (((1 + 6 * 42^2) * (Real.pi / 2) + 6 * K^2) * w^2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg multiplicativeThresholdHazardConstant_pos.le hD)
      nlinarith only [mul_le_mul_of_nonneg_left hWSqOne (by norm_num : (0 : ℝ) ≤ 1 + 6 * 42 ^ 2)]
    _ = _ := by unfold gaussianRectangleMultiplicativeConstant; dsimp only [K, w]; ring

/-- Multiply each coordinate's two extended-real endpoints by the positive
scale `exp (c j)`. -/
def multiplicativeThresholdRectangle {d : ℕ} (Q : ClosedRectangle d) (c : Vector d) : ClosedRectangle d :=
  bridgeScaleRectangle Q (fun j => Real.exp (-c j)) (fun _ => Real.exp_pos _)

theorem mem_multiplicativeThresholdRectangle {d : ℕ} (Q : ClosedRectangle d)
    (c x : Vector d) :
    x ∈ (multiplicativeThresholdRectangle Q c).carrier ↔
      (fun j => x j / Real.exp (c j)) ∈ Q.carrier := by
  have hId : (fun j => x j / Real.exp (c j) / Real.exp (-c j)) = x := by
    funext j
    rw [div_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero, div_one]
  have h := mem_bridgeScaleRectangle Q (fun j => Real.exp (-c j)) (fun _ => Real.exp_pos _)
    (fun j => x j / Real.exp (c j))
  rw [hId] at h
  exact h

/-- A closed Gaussian rectangle with arbitrary extended-real endpoints
satisfies the width-squared multiplicative deformation bound. -/
theorem gaussianClosedRectangle_multiplicativeThreshold_le {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1)
    (Q : ClosedRectangle d) (c : Vector d) {D : ℝ} (hD : 0 ≤ D) (hC : ∀ j, |c j| ≤ D) :
    |(gaussianLaw A).real (multiplicativeThresholdRectangle Q c).carrier - (gaussianLaw A).real Q.carrier| ≤
      gaussianRectangleMultiplicativeConstant * D * (gaussianMaximumMean A) ^ 2 := by
  let T := envelopeRectangleThresholds Q
  by_cases hBot : ∃ j, T j = ⊥
  · obtain ⟨j, hj⟩ := hBot
    have hEmpty : Q.carrier = ∅ := by
      refine Set.subset_empty_iff.mp ?_
      intro x hx
      apply False.elim
      have h := (mem_envelopeRectangleThresholds_iff Q x).mp hx j
      change (envelopeSignedCoordinates x j : EReal) ≤ T j at h
      exact (not_le_of_gt (EReal.bot_lt_coe _)) (hj ▸ h)
    have hScaled : (multiplicativeThresholdRectangle Q c).carrier = ∅ := by
      ext x
      rw [mem_multiplicativeThresholdRectangle, hEmpty]
      rfl
    rw [hEmpty, hScaled, measureReal_empty, sub_self, abs_zero]
    unfold gaussianRectangleMultiplicativeConstant
    have := multiplicativeThresholdHazardConstant_pos
    positivity
  · classical
    let coord : Fin (d+d) → Fin d := Fin.append id id
    let sign : Fin (d+d) → ℝ := Fin.append (fun _ : Fin d => 1) (fun _ : Fin d => -1)
    let ι := {j : Fin (d+d) // T j ≠ ⊤}
    let b (j : ι) := (T j.val).toReal
    have hSign (j : Fin (d+d)) : |sign j| = 1 := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [sign, Fin.append_left, Fin.append_right, abs_one, abs_neg]
    have hEval (x : Vector d) (j : Fin (d+d)) :
        envelopeSignedCoordinates x j = sign j * x (coord j) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [envelopeSignedCoordinates, sign, coord, Fin.append_left, Fin.append_right,
          Pi.neg_apply, id_eq, one_mul, neg_one_mul]
    have hEvent (a : Vector d) : (multiplicativeThresholdRectangle Q a).carrierᶜ =
        {x | ∃ j : ι, Real.exp (a (coord j.val)) * b j < sign j.val * x (coord j.val)} := by
      ext x
      rw [mem_compl_iff, mem_multiplicativeThresholdRectangle, mem_envelopeRectangleThresholds_iff, not_forall]
      simp only [not_le, mem_setOf_eq, hEval]
      constructor
      · rintro ⟨j, hj⟩
        change T j < ((sign j * (x (coord j) / Real.exp (a (coord j)))) : EReal) at hj
        have ht : T j ≠ ⊤ := ne_top_of_lt hj
        let i : ι := ⟨j, ht⟩
        have hb : (b i : EReal) = T j := EReal.coe_toReal ht (fun h => hBot ⟨j, h⟩)
        refine ⟨i, ?_⟩
        have hh : b i < sign j * (x (coord j) / Real.exp (a (coord j))) :=
          EReal.coe_lt_coe_iff.mp (by simpa only [hb] using hj)
        rw [← mul_div_assoc] at hh
        simpa only [mul_comm (Real.exp _)] using (lt_div_iff₀ (Real.exp_pos _)).mp hh
      · rintro ⟨j, hj⟩
        have hb : (b j : EReal) = T j.val := EReal.coe_toReal j.property (fun h => hBot ⟨j.val, h⟩)
        refine ⟨j.val, ?_⟩
        change T j.val < ((sign j.val * (x (coord j.val) / Real.exp (a (coord j.val)))) : EReal)
        have hh : b j < sign j.val * (x (coord j.val) / Real.exp (a (coord j.val))) := by
          rw [← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _), mul_comm (b j)]
          exact hj
        rw [← hb]
        simpa only [EReal.coe_mul, EReal.coe_div] using (EReal.coe_lt_coe_iff.mpr hh)
    have hZero : (multiplicativeThresholdRectangle Q 0).carrier = Q.carrier := by
      ext x
      rw [mem_multiplicativeThresholdRectangle]
      simp only [Pi.zero_apply, Real.exp_zero, div_one]
    have hA := hEvent c
    have hB := hEvent 0
    rw [hZero] at hB
    simp only [Pi.zero_apply, Real.exp_zero, one_mul] at hB
    have hh := gaussianSignedRectangle_multiplicativeThreshold_le hd A hUnit
      (fun j : ι => coord j.val) (fun j : ι => sign j.val) b (fun j => hSign j.val) c hD hC
    rw [← hA, ← hB, measureReal_compl (ClosedRectangle.measurableSet_carrier _),
      measureReal_compl Q.measurableSet_carrier] at hh
    rwa [sub_sub_sub_cancel_left, abs_sub_comm] at hh

end

end ModerateDeviations
