import ModerateDeviations.TransitionClippedCorridorAverage
import ModerateDeviations.TransitionClippedParameterChoice
import ModerateDeviations.TransitionClippedRawBudgets
import ModerateDeviations.TransitionClippedRegularizedFactor
import ModerateDeviations.TransitionClippedSaturatedAverageDerivatives
import ModerateDeviations.TransitionClippedSaturatedAverageFactors
import ModerateDeviations.TransitionClippedSaturatedAverageScales

/-! The clipped comparison needed in Appendix D.3. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4

universe u

noncomputable section

private theorem transition_matrix_entries_le_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) :
    |M j k| ≤ matrixMaxEntryNorm M := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (M j) k).trans (norm_le_pi_norm (fun j k => M j k) j)

private theorem transition_matrix_norm_le_of_entries {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hM : ∀ j k, |M j k| ≤ B) : matrixMaxEntryNorm M ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro k
  simpa only [Real.norm_eq_abs] using hM j k

private theorem transition_matrix_norm_sub_comm {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    matrixMaxEntryNorm (M - N) = matrixMaxEntryNorm (N - M) := by
  change ‖(fun j k => M j k - N j k)‖ = ‖(fun j k => N j k - M j k)‖
  have h : (fun j k => M j k - N j k) = -(fun j k => N j k - M j k) := by
    funext j k
    simp only [Pi.neg_apply, neg_sub]
  rw [h, norm_neg]

set_option maxHeartbeats 1200000 in
/-- Appendix D.3 with the logarithmic scale used in Theorem 2.12. A
positive ridge proportional to `θ/(1+x)^2` keeps the saturated Gaussian
test smooth and is included in both relative covariance budgets. -/
theorem transitionClippedComparisonInput_proved {a c m : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hm : 0 < m) :
    ∃ ε C θ₀ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < θ₀ ∧ TransitionClippedComparisonInput.{u} a c ε m C θ₀ := by
  let r := c / 2048
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 / 2048 := by dsimp [r]; linarith
  obtain ⟨K, hK, ε, hε, hε₄, hParams⟩ := transitionClipped_parameters_exist hr hm.le
  obtain ⟨Cder, hCder, hDer⟩ := transitionClippedSaturatedDerivatives_of_baseline ha hc hc₁ hr
    (le_refl (c / 2048))
  let Qconst := transitionClippedCovarianceWidthConstant m K
  let Tconst := transitionClippedDenominatorWidthConstant m K
  let Lfloor := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
  let S := 1 / a + Lfloor
  let O := oneSidedAdditiveConstant (c / 4) * (4 * S * Real.sqrt S)
  let Lcond := 1 + Qconst + 3 + 4 * Tconst + O * (4 * (16 * K))
  let Lavg := 64 + 4 / ε ^ 2 + 64 * (1 + 4 * ε) + 3 * (16 / ε + 1)
  let L := Lcond + Lavg
  have hQconst : 0 ≤ Qconst := by dsimp [Qconst, transitionClippedCovarianceWidthConstant]; positivity
  have hTconst : 0 ≤ Tconst := by dsimp [Tconst, transitionClippedDenominatorWidthConstant]; positivity
  have hO : 0 ≤ O := by
    dsimp only [O]
    exact mul_nonneg (oneSidedAdditiveConstant_pos (c / 4)).le (by dsimp [S, Lfloor]; positivity)
  have hLC : 1 ≤ Lcond := by dsimp only [Lcond]; nlinarith only [hQconst, hTconst, mul_nonneg hO hK.le]
  have hLG : 0 ≤ Lavg := by dsimp [Lavg]; positivity
  have hL : 0 ≤ L := add_nonneg (zero_le_one.trans hLC) hLG
  have hLcond : Lcond ≤ L := le_add_of_nonneg_right hLG
  have hLavg : Lavg ≤ L := le_add_of_nonneg_left (zero_le_one.trans hLC)
  have hLWidths : Qconst + Tconst ≤ L := by
    apply le_trans _ hLcond
    dsimp only [Lcond]
    nlinarith only [hTconst, mul_nonneg hO hK.le]
  have hLThree : 3 ≤ L := by
    apply le_trans _ hLcond
    dsimp only [Lcond]
    nlinarith only [hQconst, hTconst, mul_nonneg hO hK.le]
  have hCder₀ := zero_le_one.trans hCder
  have hc₄ : 0 < c / 4 := by positivity
  have hc₄₁ : c / 4 ≤ 1 := by linarith
  obtain ⟨Cavg, hCavg, hAvg⟩ := transition_clipped_saturated_average hc₄ hc₄₁ hCder₀ hCder₀ hCder₀ hLG
  obtain ⟨Ccond, hCcond, hCond⟩ := transition_clipped_corridor_average ha hc hc₁
  obtain ⟨θ₀, hθ₀, hSmall⟩ := hParams L hL
  let C := 6 * (Ccond * Lcond + Cavg + Ccond * Lcond * Cavg + 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε, C, θ₀, hε, hC, hθ₀, ?_⟩
  intro Ω _ μ _ n d Y hn hd hY hInd x H β hx hdX hH hHlog z v hBound hThird hMean hθSmall R hRaw hR hRgap I b hI hb Q p
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let θ := β * (H / z) ^ 3
  let h := K * β * H / z ^ 2
  let u := (m + 2) * H
  let δ := 2 * Real.sqrt u * Real.sqrt (4 * h * β) + 4 * (2 * h ^ 2) * u
  let t := 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u
  let M := β / v
  let Q₀ := transitionInnerBaselineCovariance μ Y h
  have hH₀ := zero_lt_one.trans_le hH
  have hz : 0 < z := by dsimp [z]; linarith
  have hz₁ : 1 ≤ z := by dsimp [z]; linarith
  have hz₂ : 1 ≤ z ^ 2 := one_le_pow₀ hz₁
  have hLog := transitionLogScale_lower_bounds hn hd hx
  have hzH : z ^ 2 ≤ 4 * H := hLog.2.2.trans (mul_le_mul_of_nonneg_left hHlog (by norm_num))
  have hDLog : dimensionLog (d + 1) ≤ H := by
    have hh := hHlog
    rw [transitionLogScale_eq hn hd] at hh
    have hn₁ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
    linarith only [hh, hn₁, sq_nonneg x]
  have hDLog' : Real.log (((d + 1 : ℕ) : ℝ)) ≤ H := by
    have hd' : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr hd
    have h := hDLog
    unfold dimensionLog at h
    rw [Real.log_mul (Real.exp_ne_zero _) hd'.ne', Real.log_exp] at h
    linarith only [h]
  have hv : 0 < v := div_pos (mul_pos hε hz) hH₀
  have hv₄ : v ≤ 1 / 4 := by
    change ε * z / H ≤ _
    have hZ := hLog.2.1.trans hHlog
    calc
      _ = ε * (z / H) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hH₀).mpr hZ) hε.le
      _ ≤ _ := by simpa only [mul_one] using hε₄
  have hRawDiag (j : Fin (d + 1)) : transitionRawSecondMoment μ Y j j = 1 := hRaw ▸ hR j
  have hSecond (j : Fin (d + 1)) : (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1 := by
    simpa only [transitionRawSecondMoment, pow_two] using hRawDiag j
  obtain ⟨hβ, hn₂⟩ := transitionClipped_rawUnit_positive_budgets hd Y hY hv.le hv₄ hBound hThird hRawDiag
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hP := hSmall hθ.le hθSmall
  obtain ⟨_, hh, hhv, hzv, hD0, hV0, hShift, hBaseline⟩ := transitionClipped_parameter_corridor_bounds
    hr hm.le hK hε hε₄ hx hH hβ hzH hP
  have hWidths := transitionClipped_parameter_fluctuations_fit hm.le hK.le hε hx hH hβ.le hzH hLWidths hP
  have hRates := transitionClipped_fluctuation_scales hm.le hK.le hε hx hH hβ.le hzH hP.theta_le_one
  have hScales := transitionClipped_conditional_scales hH hz hβ.le hε hK.le hzH hP.theta_le_one
  have hZδ : z ^ 2 * δ ≤ Qconst * θ := hRates.1
  have hZt : z ^ 2 * t ≤ Tconst * θ := hRates.2.1
  have hδ₀ : 0 ≤ δ := by dsimp [δ, u]; positivity
  have ht₀ : 0 ≤ t := by dsimp [t, u]; positivity
  have hMeanBud (j : Fin (d + 1)) := transitionClipped_row_mean_budgets Y hY hv hBound hMean j
  have hD1 (j : Fin (d + 1)) : |∑ i, ∫ ω, Y i ω j ∂μ| +
      (2 * Real.sqrt u * Real.sqrt (4 * M + 10 * β / h) + 4 * v * u) ≤ r * x := by
    exact ((add_le_add_right (hMeanBud j).1 _).trans_eq (by ring)).trans hD0
  have hRawEntries (j k : Fin (d + 1)) : |(R * R.transpose) j k| ≤ 1 := by
    by_cases e : j = k
    · subst k; rw [hR]; norm_num
    · exact (hRgap j k e).trans (by linarith)
  have hRawEntry (j k : Fin (d + 1)) :
      (∑ i, ∫ ω, Y i ω j * Y i ω k ∂μ) = (R * R.transpose) j k := by rw [hRaw]; rfl
  have hBase (j k : Fin (d + 1)) : |Q₀ j k - (R * R.transpose) j k| ≤ r / 2 := by
    rw [← hRawEntry j k]
    exact (transitionInnerBaselineCovariance_raw_abs_sub_le Y hY hInd hh hhv hBound hThird
      (fun j => (hMeanBud j).2) j k).trans hBaseline
  have hBaseCap (j k : Fin (d + 1)) : |Q₀ j k| ≤ 2 := by
    calc
      _ ≤ |Q₀ j k - (R * R.transpose) j k| + |(R * R.transpose) j k| := by
        simpa only [sub_add_cancel] using abs_add_le (Q₀ j k - (R * R.transpose) j k) ((R * R.transpose) j k)
      _ ≤ r / 2 + 1 := add_le_add (hBase j k) (hRawEntries j k)
      _ ≤ _ := by linarith
  let ridge := θ / z ^ 2
  have hRidge : 0 < ridge := by dsimp [ridge]; positivity
  have hRidge₁ : ridge ≤ 1 := (div_le_one (sq_pos_of_pos hz)).mpr (hP.theta_le_one.trans hz₂)
  obtain ⟨A, _, hAonto, hAreg⟩ := transition_clipped_regularized_factor_exists Q₀
    (transitionInnerBaselineCovariance_posSemidef Y hY hh.le) hRidge hRidge₁ (by norm_num : (0 : ℝ) ≤ 2) hBaseCap
  have hReg : matrixMaxEntryNorm (A * A.transpose - Q₀) ≤ 3 * ridge := hAreg.trans_eq (by ring)
  have hRidgeSmall : 3 * ridge ≤ r / 2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hLThree hθ.le).trans hP.scaled_budget)
    exact mul_le_mul_of_nonneg_left (div_le_self hθ.le hz₂) (by norm_num)
  have hCloseA (j k : Fin (d + 1)) : |(A * A.transpose) j k - (R * R.transpose) j k| ≤ r := by
    have h := (transition_matrix_entries_le_norm (A * A.transpose - Q₀) j k).trans (hReg.trans hRidgeSmall)
    exact (abs_sub_le _ _ _).trans ((add_le_add h (hBase j k)).trans_eq (by ring))
  let σ (j : Fin (d + 1)) := Real.sqrt ((A * A.transpose) j j)
  have hAVar (j : Fin (d + 1)) : |(A * A.transpose) j j - 1| ≤ r := by
    simpa only [hR j] using hCloseA j j
  have hApos (j : Fin (d + 1)) : 0 < (A * A.transpose) j j := by
    linarith only [(abs_le.mp (hAVar j)).1, hr₁]
  have hσ (j : Fin (d + 1)) : 0 < σ j := Real.sqrt_pos.mpr (hApos j)
  have hσSq (j : Fin (d + 1)) : (A * A.transpose) j j = (σ j) ^ 2 := (Real.sq_sqrt (hApos j).le).symm
  have hσDev (j : Fin (d + 1)) : |σ j - 1| ≤ c / 2048 :=
    (abs_sqrt_sub_one_le_abs_sub_one (hApos j).le).trans (hAVar j)
  have hSA := transition_clipped_standardized_factor_gap (R * R.transpose) A hc hc₁
    (show r ≤ c / 4 by dsimp [r]; linarith) hR hRgap hCloseA
  let F := transitionClippedGaussianTest A σ I b r x ∘ transitionClippedSaturatedStatistics μ Y h z
  have hFder := hDer A σ hAonto hσSq hσDev hSA I b hI hx hdX hb
  obtain ⟨J, D, W, hJ, hJD, hDCov, hWCov, hWB⟩ := transitionClippedSaturated_factors Y hY hInd
    hh.le hhv hz.le hzv hBound hThird hSecond A
  have hDSmall := transitionClipped_gaussian_mean_corridor D hr hm.le hx hH hDLog (fun j => by
    rw [hDCov]
    exact (le_abs_self _).trans ((transitionInnerShift_covariance_abs_le Y hY hInd hh hhv hBound hThird
      (fun j => (hMeanBud j).2) j j).trans hShift))
  have hCovW : matrixMaxEntryNorm (covariance μ (sumVector Y) - R * R.transpose) ≤ M := by
    apply transition_matrix_norm_le_of_entries _ (by dsimp [M]; positivity)
    intro j k
    change |covariance μ (sumVector Y) j k - (R * R.transpose) j k| ≤ M
    rw [← hRawEntry j k]
    exact transitionInner_raw_covariance_abs_sub_le Y hY hInd hv.le hBound (fun j => (hMeanBud j).2) j k
  have hWClose : matrixMaxEntryNorm (W * W.transpose - R * R.transpose) ≤ M + 3 * ridge := by
    apply (matrixMaxEntryNorm_sub_le (W * W.transpose) (covariance μ (sumVector Y)) (R * R.transpose)).trans
    rw [hWB, add_comm M]
    exact add_le_add hReg hCovW
  have hCovAllow : matrixMaxEntryNorm (W * W.transpose - R * R.transpose) ≤ 3 * (β / v + θ / z ^ 2) := by
    refine hWClose.trans ?_
    have hM : 0 ≤ M := by dsimp [M]; positivity
    change 0 ≤ β / v at hM
    dsimp only [M, ridge]
    linarith only [hM]
  have hBudgets := transitionClippedSaturatedBudgets_of_clipping_scales hH hz hβ.le hε
    (show 0 ≤ (3 : ℝ) by norm_num) hzH hP.theta_le_one
    ((transitionClippedSaturatedMean_norm_le μ Y).trans hMean) hCovAllow
  have hWClose' : matrixMaxEntryNorm (W * W.transpose - R * R.transpose) ≤ r / 2 := by
    refine (le_mul_of_one_le_left (norm_nonneg _) hz₂).trans (hBudgets.target.trans ?_)
    exact (mul_le_mul_of_nonneg_right hLavg hθ.le).trans hP.scaled_budget
  have hWDev (j k : Fin (d + 1)) : |(W * W.transpose) j k - (R * R.transpose) j k| ≤ r :=
    ((transition_matrix_entries_le_norm (W * W.transpose - R * R.transpose) j k).trans hWClose').trans
      (by linarith only [hr])
  let τ (j : Fin (d + 1)) := Real.sqrt ((W * W.transpose) j j)
  have hWD (j : Fin (d + 1)) : |(W * W.transpose) j j - 1| ≤ r := by
    simpa only [hR j] using hWDev j j
  have hτ (j : Fin (d + 1)) : 1 / 2 ≤ τ j ∧ τ j ≤ 2 := transition_clipped_stddev_bounds hc₁ le_rfl (hWD j)
  have hτSq (j : Fin (d + 1)) : (W * W.transpose) j j = (τ j) ^ 2 :=
    (Real.sq_sqrt (by linarith only [(abs_le.mp (hWD j)).1, hr₁])).symm
  have hWGap := transition_clipped_standardized_factor_gap (R * R.transpose) W hc hc₁
    (show r ≤ c / 4 by dsimp [r]; linarith) hR hRgap hWDev
  have hWBb (f : TransitionFace (d + 1)) (hf : f ∈ I) : |b f / τ f.1 - x| ≤ (c / 4 / 12) * x := by
    have h := (transition_clipped_standardized_face_band hc hc₁ (zero_le_one.trans hx)
      (r := 0) (t := 0) (ρ := r) hr.le hr.le le_rfl
      I b 0 1 0 (fun j => (W * W.transpose) j j) hb (by simp) (by simp)
      (by simp) hWD f hf).1
    simpa only [Pi.one_apply, Real.sqrt_one, mul_one, Pi.zero_apply, add_zero, sub_zero,
      transitionSignedValue_eq_sign_mul, mul_zero, τ, show c / 4 / 12 = c / 48 by ring] using h
  have hBR (f : TransitionFace (d + 1)) (hf : f ∈ I) : |b f - x| ≤ (c / 4 / 12) * x :=
    (hb f hf).trans (by nlinarith only [mul_nonneg hc.le (zero_le_one.trans hx)])
  have hAverage := hAvg Y hY hInd A D W R J σ τ I b hI hr (by linarith only [hr₁]) hx hh.le hhv
    hzv hβ.le hθ.le hP.theta_le_one (Real.exp_nonneg _) hBound hThird hSecond hJ hJD hWCov hσ hτ hτSq
    hR hWGap (fun j k hjk => (hRgap j k hjk).trans (by linarith)) hWBb hBR hDSmall hBudgets hFder
  have hF : Measurable F := measurable_transitionClippedGaussianTest_comp_statistics μ Y hY A σ I b h
    hr.le (by linarith only [hr₁]) x
  have hSθ : Lcond * θ ≤ r / 2 :=
    (mul_le_mul_of_nonneg_right hLcond hθ.le).trans hP.scaled_budget
  have hCθ : Lcond * θ ≤ 1 := hSθ.trans (by linarith only [hr₁])
  have hCovCost : z ^ 2 * (δ + matrixMaxEntryNorm (Q₀ - A * A.transpose) + 4 * t) ≤ Lcond * θ := by
    have hReg' := hReg
    rw [transition_matrix_norm_sub_comm] at hReg'
    have hR : z ^ 2 * (3 * ridge) = 3 * θ := by dsimp [ridge]; field_simp [hz.ne']
    have h := (mul_le_mul_of_nonneg_left hReg' (sq_nonneg z)).trans_eq hR
    have hθQ := mul_nonneg hθ.le (mul_nonneg hO hK.le)
    dsimp only [Lcond]
    nlinarith only [hZδ, hZt, h, hθQ, hθ.le]
  have hOrdBudget : O * (4 * h) * z ^ 3 ≤ min (Lcond * θ) (1 / 8) := by
    have hInnerCost : h * z ^ 3 ≤ 16 * K * θ := hScales.2.1
    have hTarget : O * (4 * h) * z ^ 3 ≤ Lcond * θ := by
      have hRest : 0 ≤ 1 + Qconst + 3 + 4 * Tconst := by positivity
      calc
        _ = (4 * O) * (h * z ^ 3) := by ring
        _ ≤ (4 * O) * (16 * K * θ) := mul_le_mul_of_nonneg_left hInnerCost (by positivity)
        _ = (O * (4 * (16 * K))) * θ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hRest) hθ.le
    exact le_min hTarget (hTarget.trans (hSθ.trans (by linarith only [hr₁])))
  exact hCond Y hn₂ hY hInd hh hhv hβ.le (div_nonneg hβ.le hv.le) hH₀ hm.le hx hdX hDLog'
    hr le_rfl hδ₀ hWidths.1 ht₀ (hWidths.2.trans (half_le_self hr.le)) hθ.le hLC hCθ hCavg
    hBound hThird (fun j => (hMeanBud j).2) hSecond hD1 hV0 (le_refl δ) (le_refl t)
    R A hR hRgap hBase hCloseA hCovCost hOrdBudget I b hI hb hF hAverage

end

end ModerateDeviations
