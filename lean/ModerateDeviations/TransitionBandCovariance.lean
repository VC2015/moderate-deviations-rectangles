import ModerateDeviations.TransitionBandCovarianceContraction
import ModerateDeviations.TransitionBandCovarianceHessian
import ModerateDeviations.TransitionGaussianLogComparison
import ModerateDeviations.TransitionLocalFace
import ModerateDeviations.TransitionRestorationGaussian
import ModerateDeviations.TransitionClippedModel

/-! Covariance interpolation for the actual Gaussian exit of nearby signed faces. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix Topology

noncomputable section

private theorem transition_gram_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : ℝ) :
    (v • A) * (v • A).transpose = v ^ 2 • (A * A.transpose) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

private theorem transition_gram_path_gap {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    {c t : ℝ} (hA : transitionTwoSidedGap (A * A.transpose) c)
    (hB : transitionTwoSidedGap (B * B.transpose) c) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    transitionTwoSidedGap (gaussianComparisonCovariance (A * A.transpose) (B * B.transpose) t) c := by
  intro j k hjk
  rw [gaussianComparisonCovariance_apply]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hA j k hjk) (sub_nonneg.mpr ht₁))
    (mul_le_mul_of_nonneg_left (hB j k hjk) ht₀)).trans_eq (by ring)

/-- The local-band covariance estimate for the actual Gaussian rectangle laws.
The logarithmic dimension lower bound is unnecessary for this step. -/
theorem transition_gaussian_band_covariance {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ),
    (∀ j, (A * A.transpose) j j = 1) → (∀ j, (B * B.transpose) j j = 1) →
    transitionTwoSidedGap (A * A.transpose) c → transitionTwoSidedGap (B * B.transpose) c →
    ∀ {x : ℝ}, 0 < x → ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f - x| ≤ (c / 12) * x) →
    |Real.log (gaussianExitProbability (gaussianLaw B) (transitionRectangle I b) /
      gaussianExitProbability (gaussianLaw A) (transitionRectangle I b))| ≤
      C * (1 + x) ^ 2 * matrixMaxEntryNorm (B * B.transpose - A * A.transpose) := by
  obtain ⟨C, hC, hLocal⟩ := localFace_relative_first_second hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d A B hA hB hAg hBg x hx I b hI hBand
  cases d with
  | zero =>
    obtain ⟨f, _⟩ := hI
    exact Fin.elim0 f.1
  | succ d =>
    let i (j : Fin I.card) := (transitionEnumerateFace I j).1
    let s (j : Fin I.card) := transitionFaceSign (transitionEnumerateFace I j)
    let r (j : Fin I.card) := b (transitionEnumerateFace I j)
    let N := matrixMaxEntryNorm (B * B.transpose - A * A.transpose)
    let p (q : ℝ) (K : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :=
      gaussianFaceExit (fun j => s j • logisticPaddedNormals K q (i j)) r
    have hb (f : TransitionFace (d+1)) (hf : f ∈ I) : 0 < b f := by
      have h := (abs_le.mp (hBand f hf)).1
      have hc' := mul_le_mul_of_nonneg_right hc₁ hx.le
      nlinarith only [h, hc', hx]
    have hs (j : Fin I.card) := abs_transitionFaceSign (transitionEnumerateFace I j)
    have hi : Function.Injective (fun j => (i j, s j)) :=
      transitionFace_index_sign_injective.comp (transitionEnumerateFace_injective I)
    have hN : 0 ≤ N := norm_nonneg _
    have hEntry (j k : Fin (d+1)) : |(B * B.transpose) j k - (A * A.transpose) j k| ≤ N := by
      let M := B * B.transpose - A * A.transpose
      exact (norm_le_pi_norm (fun l => M j l) k).trans (norm_le_pi_norm (fun l k => M l k) j)
    have hAP : (A * A.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
    have hBP : (B * B.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
    have hPad {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
        |Real.log (p q B / p q A)| ≤ C * (1 + x) ^ 2 * N := by
      let a := logisticRegularizationScale q
      let A' := a • A
      let B' := a • B
      let F := transitionGaussianBaseline q I b
      let P := (gaussianLaw A').prod (gaussianLaw B')
      let E (t : ℝ) := ∫ z, F (FaceSmoother.gaussianComparisonPoint t z) ∂P
      let Dlt (j k : Fin (d+1)) := (B' * B'.transpose) j k - (A' * A'.transpose) j k
      let H (w : Vector (d+1)) (j k : Fin (d+1)) :=
        iteratedFDeriv ℝ 2 F w (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)
      let D (t : ℝ) := ∫ z, (1 / 2 : ℝ) * ∑ j, ∑ k, Dlt j k *
        H (FaceSmoother.gaussianComparisonPoint t z) j k ∂P
      have hF := transitionGaussianBaseline_contDiff q I b
      have hFpos := transitionGaussianBaseline_pos hq I b hI hb
      have hF₁ (w : Vector (d+1)) : ‖F w‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hFpos w).le]
        rw [transitionGaussianBaseline_eq_probability hq I b hb]
        exact measureReal_le_one
      have hBounds (w : Vector (d+1)) (j k : Fin (d+1)) :=
        transitionGaussianBaseline_derivative_bounds hq I b hb w j k
      have hG (w : Vector (d+1)) : (∑ j, |fderiv ℝ F w (Pi.single j 1)|) ≤
          (d + 1 : ℝ) * (2 / q) := by
        calc
          _ ≤ ∑ _ : Fin (d+1), 2 / q := Finset.sum_le_sum fun j _ => (hBounds w j j).1
          _ = _ := by simp
      have hH (w : Vector (d+1)) : (∑ j, ∑ k, |H w j k|) ≤
          (d + 1 : ℝ) * ((d + 1 : ℝ) * (4 / q^2)) := by
        calc
          _ ≤ ∑ _ : Fin (d+1), ∑ _ : Fin (d+1), 4 / q^2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => (hBounds w j k).2
          _ = _ := by simp
      have hHcont (j k : Fin (d+1)) : Continuous (fun w => H w j k) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Vector (d+1)) ℝ
          (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)).continuous.comp
          (hF.continuous_iteratedFDeriv (m := 2) (by norm_num))
      have hEpos (t : ℝ) : 0 < E t := by
        have hCont := hF.continuous.comp (FaceSmoother.continuous_gaussianComparisonPoint t)
        have hInt : Integrable (fun z => F (FaceSmoother.gaussianComparisonPoint t z)) P :=
          (integrable_const (1 : ℝ)).mono' hCont.aestronglyMeasurable (ae_of_all _ fun z => hF₁ _)
        apply (integral_pos_iff_support_of_nonneg (fun z => (hFpos (FaceSmoother.gaussianComparisonPoint t z)).le)
          hInt).mpr
        rw [show Function.support (fun z => F (FaceSmoother.gaussianComparisonPoint t z)) = univ by
          ext z
          exact iff_true_intro ((hFpos (FaceSmoother.gaussianComparisonPoint t z)).ne'), measure_univ]
        exact zero_lt_one
      have hEcont : Continuous E := by
        unfold E
        apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
        · intro t
          exact (hF.continuous.comp (FaceSmoother.continuous_gaussianComparisonPoint t)).aestronglyMeasurable
        · intro t
          exact ae_of_all _ (fun z => hF₁ _)
        · exact integrable_const _
        · filter_upwards [] with z
          apply hF.continuous.comp
          unfold FaceSmoother.gaussianComparisonPoint
          fun_prop
      have hEder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt E (D t) t :=
        hasDerivAt_transitionGaussianExpectation hF hF₁ (by positivity) hG hH A' B' ht.1 ht.2
      have hEnd (K : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :
          (∫ v, F v ∂gaussianLaw (a • K)) = p q K := by
        rw [gaussianLaw, integral_map (measurable_mulVec _).aemeasurable hF.continuous.aestronglyMeasurable]
        simpa only [zero_add, map_zero, sub_zero] using
          transitionGaussianBaseline_integral_eq_paddedExit hq I b hb K 0
      have hE₀ : E 0 = p q A := by
        rw [← hEnd]
        simp only [E, P, A', FaceSmoother.gaussianComparisonPoint, sub_zero, Real.sqrt_one, Real.sqrt_zero,
          one_smul, zero_smul, add_zero, integral_fun_fst, measureReal_univ_eq_one]
      have hE₁ : E 1 = p q B := by
        rw [← hEnd]
        simp only [E, P, B', FaceSmoother.gaussianComparisonPoint, sub_self, Real.sqrt_one, Real.sqrt_zero,
          one_smul, zero_smul, zero_add, integral_fun_snd, measureReal_univ_eq_one]
      have hDt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |D t| ≤ (C * (1+x)^2 * N) * E t := by
        obtain ⟨K, hK⟩ := gaussianComparison_factor_exists
          (gaussianComparisonCovariance_posSemidef hAP hBP ht.1.le ht.2.le)
        have hKdiag : ∀ j, (K * K.transpose) j j = 1 := by
          rw [hK]
          exact gaussianComparisonCovariance_unit_diagonal _ _ hA hB t
        have hKunit (j : Fin (d+1)) : vectorNormSq (K j) = 1 := by
          simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hKdiag j
        have hKgap : transitionTwoSidedGap (K * K.transpose) c := by
          rw [hK]
          exact transition_gram_path_gap A B hAg hBg ht.1.le ht.2.le
        have hKg (j k : Fin (d+1)) (hjk : j ≠ k) : |faceDot (K j) (K k)| ≤ 1-c := by
          simpa only [faceDot, Matrix.mul_apply, Matrix.transpose_apply] using hKgap j k hjk
        let U := logisticPaddedNormals K q
        let u (j : Fin I.card) := s j • U (i j)
        have hUunit := logisticPaddedNormals_unit K hKunit hq.le hq₁
        have hUg := localFace_paddedNormals_gap K hq.le hq₁ hKg
        have hOnto := localFace_paddedNormals_surjective K hq.ne'
        have hu := (localFace_signed_unit_gap U i s hUunit hs hi hUg).1
        have hReg (v : Vector I.card) (hv : ∀ j, 0 < v j) : ∀ j, ResidualThresholdRegularity u v j := by
          obtain ⟨hInt, hWitness⟩ := localFace_coordinate_witnesses U i s v hOnto hs hi hv
          exact actualFacet_residualThresholdRegularity u v hInt hWitness
        have hRel := (hLocal U i s r x hOnto hUunit hs hi hUg hx
          (fun j => hBand _ (transitionEnumerateFace_mem I j))).2
        let W := (a • K).mulVec
        have hCov : (a • K) * (a • K).transpose =
            Real.sqrt (1-t)^2 • (A' * A'.transpose) + Real.sqrt t^2 • (B' * B'.transpose) := by
          rw [transition_gram_smul, hK, Real.sq_sqrt (sub_nonneg.mpr ht.2.le), Real.sq_sqrt ht.1.le]
          simp only [A', B', transition_gram_smul, gaussianComparisonCovariance, smul_add, smul_smul]
          rw [mul_comm (1-t), mul_comm t]
        have hMap : P.map (FaceSmoother.gaussianComparisonPoint t) = gaussianLaw (a • K) :=
          gaussianLaw_scaled_sum A' B' (a • K) _ _ hCov
        have hExpect : E t = p q K := by
          rw [← hEnd K, ← hMap, integral_map
            (FaceSmoother.continuous_gaussianComparisonPoint t).aemeasurable hF.continuous.aestronglyMeasurable]
        have hInt (j k : Fin (d+1)) : Integrable (fun g => H (W g) j k) (standardGaussian (d+1)) :=
          (integrable_const (4 / q^2 : ℝ)).mono'
            ((hHcont j k).comp (continuous_const.matrix_mulVec continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun g => (hBounds (W g) j k).2)
        let M (j k : Fin (d+1)) := ∫ g, H (W g) j k ∂standardGaussian (d+1)
        have hM (j k : Fin (d+1)) : M j k =
            -(∑ v, ∑ l, (transitionBandFaceShift I (Pi.single j 1) v *
              transitionBandFaceShift I (Pi.single k 1) l) * gaussianThresholdMixed u r v l) :=
          transition_expected_coordinateHessian_of_shifted_face_exit (standardGaussian (d+1))
            hF hF₁ (fun g j => (hBounds g j j).1) (fun g j k => (hBounds g j k).2)
            W (measurable_mulVec _) u hu r (fun j => hb _ (transitionEnumerateFace_mem I j))
            hReg (transitionBandFaceShift I) (transitionGaussianBaseline_integral_eq_paddedExit hq I b hb K) j k
        have hMbound : (∑ j, ∑ k, |M j k|) ≤ C * (E t) * (1+x)^2 := by
          simp_rw [hM]
          rw [hExpect]
          exact (transitionBandFaceShift_hessian_abs_sum_le I (gaussianThresholdMixed u r)).trans hRel
        let J (w : Vector (d+1)) := (1 / 2 : ℝ) * ∑ j, ∑ k, Dlt j k * H w j k
        have hJ : Continuous J := by
          exact continuous_const.mul (continuous_finset_sum _ fun j _ =>
            continuous_finset_sum _ fun k _ => continuous_const.mul (hHcont j k))
        have hEq : D t = (1 / 2 : ℝ) * ∑ j, ∑ k, Dlt j k * M j k := by
          change (∫ z, J (FaceSmoother.gaussianComparisonPoint t z) ∂P) = _
          rw [← integral_map (FaceSmoother.continuous_gaussianComparisonPoint t).aemeasurable
            hJ.aestronglyMeasurable, hMap, gaussianLaw,
            integral_map (measurable_mulVec _).aemeasurable hJ.aestronglyMeasurable]
          change (∫ g, (1 / 2 : ℝ) * ∑ j, ∑ k, Dlt j k * H (W g) j k ∂standardGaussian (d+1)) = _
          rw [integral_const_mul, integral_finset_sum _ (fun j _ =>
            integrable_finset_sum _ fun k _ => (hInt j k).const_mul _)]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [integral_finset_sum _ (fun k _ => (hInt j k).const_mul _)]
          simp only [integral_const_mul, M]
        have hDelta (j k : Fin (d+1)) : |Dlt j k| ≤ N := by
          dsimp only [Dlt, A', B']
          rw [transition_gram_smul, transition_gram_smul, Matrix.smul_apply, Matrix.smul_apply,
            smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a)]
          have ha : a^2 ≤ 1 := by
            dsimp [a, logisticRegularizationScale]
            rw [Real.sq_sqrt (by nlinarith)]
            nlinarith
          exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hEntry j k)
        rw [hEq, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        have hS :=
          (Finset.abs_sum_le_sum_abs (fun j => ∑ k, Dlt j k * M j k) Finset.univ).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs (fun k => Dlt j k * M j k) Finset.univ)
        calc
          _ ≤ (1/2 : ℝ) * ∑ j, ∑ k, |Dlt j k * M j k| := mul_le_mul_of_nonneg_left hS (by norm_num)
          _ ≤ (1/2 : ℝ) * ∑ j, ∑ k, N * |M j k| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_) (by norm_num)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hDelta j k) (abs_nonneg _)
          _ = (1/2 : ℝ) * (N * (∑ j, ∑ k, |M j k|)) := by simp only [Finset.mul_sum]
          _ ≤ (1/2 : ℝ) * (N * (C * E t * (1+x)^2)) := by gcongr
          _ ≤ _ := by
            have hnon : 0 ≤ C * (1 + x)^2 * N * E t :=
              mul_nonneg (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hN) (hEpos t).le
            nlinarith only [hnon]
      have hLogCont : ContinuousOn (fun t => Real.log (E t)) (Icc 0 1) :=
        hEcont.continuousOn.log (fun t _ => (hEpos t).ne')
      have hMain := abs_sub_le_integral_of_derivative_bound (d := fun t => D t / E t)
        (g := fun _ => C * (1+x)^2 * N) hLogCont
        (fun t ht => (hEder t ht).log (hEpos t).ne') continuous_const.integrableOn_Icc
        (fun t ht => by rw [abs_div, abs_of_pos (hEpos t), div_le_iff₀ (hEpos t)]; exact hDt t ht)
      rw [← hE₁, ← hE₀, Real.log_div (hEpos 1).ne' (hEpos 0).ne']
      simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hMain
    let q (m : ℕ) : ℝ := ((m : ℝ) + 2)⁻¹
    have hq : Tendsto q atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
        (fun m => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) tendsto_natCast_atTop_atTop)
    have hqp (m : ℕ) : 0 < q m := by dsimp [q]; positivity
    have hql (m : ℕ) : q m < 1 := by
      change ((m : ℝ) + 2)⁻¹ < 1
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact (inv_lt_one₀ (by positivity)).mpr (by linarith)
    let e (K : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :=
      gaussianExitProbability (gaussianLaw K) (transitionRectangle I b)
    have hLim (K : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (h : ∀ j, (K * K.transpose) j j = 1) :
        Tendsto (fun m => p (q m) K) atTop (𝓝 (e K)) := by
      rw [show e K = _ from transitionRectangle_gaussianExit_eq_faceExit K I b]
      exact tendsto_localFace_signedExit_padded K i s r
        (fun j => by simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using h j)
        hs q hq
    have hePos (K : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (h : ∀ j, (K * K.transpose) j j = 1) :
        0 < e K :=
      (normalSurvival_pos (2*x)).trans_le (transitionRectangle_gaussianExit_ge_standardUpperTail K h hI
        (fun f hf => by
          have h' := (abs_le.mp (hBand f hf)).2
          nlinarith only [h', mul_le_mul_of_nonneg_right hc₁ hx.le, hx]))
    have hRatio := (hLim B hB).div (hLim A hA) (hePos A hA).ne'
    have hLog := (Real.continuousAt_log (div_pos (hePos B hB) (hePos A hA)).ne').tendsto.comp hRatio
    apply le_of_tendsto hLog.abs
    exact Eventually.of_forall fun m => hPad (hqp m) (hql m)

/-- The fixed-unit-diagonal band covariance input in the clipped theorem. -/
theorem transitionBandCovarianceInput_proved (a : ℝ) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, TransitionBandCovarianceInput a c C := by
  obtain ⟨C, hC, h⟩ := transition_gaussian_band_covariance hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d F G hF hG hFg hGg x hx _ I b hI hb
  exact h F G hF hG hFg hGg (zero_lt_one.trans_le hx) I b hI hb

end

end ModerateDeviations
