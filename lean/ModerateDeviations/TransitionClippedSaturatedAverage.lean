import ModerateDeviations.TransitionClippedSaturatedAverageLog
import ModerateDeviations.TransitionClippedGaussianEndpointComparison
import ModerateDeviations.TransitionClippedGaussianEndpointTail
import ModerateDeviations.TransitionInnerClippingJointCovariance
import ModerateDeviations.TransitionInnerClippingBaseline

/-! The averaged saturated comparison for the actual clipped sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- These are the four budgets incurred by row replacement, translating the
joint Gaussian, removing covariance blocks, and comparing the restored law. -/
structure TransitionClippedSaturatedBudgets (θ L z v β meanSize covarianceSize : ℝ) : Prop where
  rows : β*z^3 ≤ L*θ
  mean : z*meanSize ≤ L*θ
  blocks : z^2*(z*β+z^2*v*β) ≤ L*θ
  target : z^2*covarianceSize ≤ L*θ

/-- Smoothness and relative derivative bounds for the particular flattened
saturated test. Only the covariance step needs an entrywise derivative sum. -/
structure TransitionClippedSaturatedDerivatives {d : ℕ}
    (F : Vector d → ℝ) (z C₁ C₂ C₃ : ℝ) : Prop where
  smooth : ContDiff ℝ 3 F
  positive : ∀ w, 0 < F w
  first : ∀ w, ‖fderiv ℝ F w‖ ≤ C₁*z*F w
  second : ∀ w, (∑ j : Fin d, ∑ k : Fin d,
    |iteratedFDeriv ℝ 2 F w (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)|) ≤ C₂*z^2*F w
  third : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ C₃*z^3*F w

/-- The nonzero mean block of the joint clipped statistic. The normalized
second-moment block already has zero mean. -/
def transitionClippedSaturatedMean {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Y : Fin n → Ω → Vector d) : Vector (d+d) :=
  Fin.append (fun j => ∑ i, ∫ ω, Y i ω j ∂μ) (0 : Vector d)

/-- The two arguments of the actual saturated test on the sample space. -/
def transitionClippedSaturatedStatistics {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (Y : Fin n → Ω → Vector d) (h z : ℝ) (ω : Ω) : Vector d × Vector d :=
  (sumVector (transitionInnerShiftRows μ Y h) ω,
    fun j => z * ((∑ i, transitionInnerV (μ.map (Y i)) h (Y i ω) j) - 1))

/-- The conditional shift and scaled second-moment statistics are
measurable functions of the original rows. -/
theorem measurable_transitionClippedSaturatedStatistics {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    (h z : ℝ) : Measurable (transitionClippedSaturatedStatistics μ Y h z) := by
  have hD : Measurable (sumVector (transitionInnerShiftRows μ Y h)) :=
    Finset.measurable_sum _ (fun i _ => (measurable_transitionInnerD (μ.map (Y i)) h).comp (hY i))
  have hU : Measurable (fun ω j => z*((∑ i, transitionInnerV (μ.map (Y i)) h (Y i ω) j)-1)) := by
    apply measurable_pi_lambda
    intro j
    exact ((Finset.measurable_sum _ (fun i _ => (measurable_pi_apply j).comp
      ((measurable_transitionInnerV (μ.map (Y i)) h).comp (hY i)))).sub_const _).const_mul _
  exact hD.prodMk hU

/-- The actual saturated test evaluated on the clipped statistics is measurable. -/
theorem measurable_transitionClippedGaussianTest_comp_statistics
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (μ : Measure Ω)
    (Y : Fin n → Ω → Vector (d+1)) (hY : ∀ i, Measurable (Y i))
    (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (σ : Vector (d+1))
    (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    (h : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) (x : ℝ) :
    Measurable (fun ω => transitionClippedGaussianTest A σ I b r x
      (transitionClippedSaturatedStatistics μ Y h (1+x) ω)) :=
  (measurable_transitionClippedGaussianTest A σ I b hr hr' x).comp
    (measurable_transitionClippedSaturatedStatistics μ Y hY h (1+x))

private theorem transitionClippedSaturatedMean_add_rows {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {h v z : ℝ} (hh : 0 ≤ h) (hhv : h ≤ v) (hz : 0 ≤ z) (hzv : z*v ≤ 1)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hSecond : ∀ j, (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1) (ω : Ω) :
    transitionClippedSaturatedMean μ Y + sumVector (transitionInnerCenteredJointRows μ Y h z) ω =
      Fin.append (transitionClippedSaturatedStatistics μ Y h z ω).1
        (transitionClippedSaturatedStatistics μ Y h z ω).2 := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have hK := (transitionInnerCenteredJointRows_sum Y hY hh hhv hz hzv hBound hSecond ω k).1
    simp only [Pi.add_apply, transitionClippedSaturatedMean, Fin.append_left]
    rw [hK]
    simp only [transitionClippedSaturatedStatistics, sumVector, Finset.sum_apply, transitionInnerShiftRows]
    ring
  · have hK := (transitionInnerCenteredJointRows_sum Y hY hh hhv hz hzv hBound hSecond ω k).2
    simp only [Pi.add_apply, transitionClippedSaturatedMean, Fin.append_right, Pi.zero_apply, zero_add,
      hK, transitionClippedSaturatedStatistics]

/-- The averaged saturated comparison in Appendix D.3. The Gaussian
replacement uses the actual covariance of the independent centered joint
rows, and both derivatives and numerical budgets apply to the exact test
and covariance factors used in the statement. -/
theorem transition_clipped_saturated_average {c C₁ C₂ C₃ L : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hL : 0 ≤ L) :
    ∃ K ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} (Y : Fin n → Ω → Vector (d+1)),
    (∀ i, Measurable (Y i)) → iIndepFun Y μ →
    ∀ (A D W R : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
      (J : Matrix (Fin ((d+1)+(d+1))) (Fin ((d+1)+(d+1))) ℝ)
      (σ τ : Vector (d+1)) (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ),
    I.Nonempty → ∀ {r x h v β θ E : ℝ}, 0 < r → r < 1/2 → 1 ≤ x → 0 ≤ h → h ≤ v →
    (1+x)*v ≤ 1 → 0 ≤ β → 0 ≤ θ → θ ≤ 1 → 0 ≤ E →
    (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v) →
    (∑ i, ∫ ω, ‖Y i ω‖^3 ∂μ) ≤ β →
    (∀ j, (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1) →
    J * J.transpose = covariance μ (sumVector (transitionInnerCenteredJointRows μ Y h (1+x))) →
    (∀ j k, (D * D.transpose) j k =
      (J * J.transpose) (Fin.castAdd (d+1) j) (Fin.castAdd (d+1) k)) →
    W * W.transpose = D * D.transpose + A * A.transpose →
    (∀ j, 0 < σ j) → (∀ j, 1/2 ≤ τ j ∧ τ j ≤ 2) →
    (∀ j, (W * W.transpose) j j = (τ j)^2) → (∀ j, (R * R.transpose) j j = 1) →
    transitionTwoSidedGap (transitionStandardizedFactor W τ * (transitionStandardizedFactor W τ).transpose) c →
    transitionTwoSidedGap (R * R.transpose) c →
    (∀ f ∈ I, |b f / τ f.1 - x| ≤ (c/12)*x) →
    (∀ f ∈ I, |b f - x| ≤ (c/12)*x) →
    (gaussianLaw D).real {w | r*x < ‖w‖} ≤ E →
    TransitionClippedSaturatedBudgets θ L (1+x) v β ‖transitionClippedSaturatedMean μ Y‖
      (matrixMaxEntryNorm (W * W.transpose - R * R.transpose)) →
    TransitionClippedSaturatedDerivatives (transitionClippedGaussianTest_flat A σ I b r x) (1+x) C₁ C₂ C₃ →
    let p := gaussianExitProbability (gaussianLaw R) (transitionRectangle I b)
    |(∫ ω, transitionClippedGaussianTest A σ I b r x
        (transitionClippedSaturatedStatistics μ Y h (1+x) ω) ∂μ) / p - 1| ≤ K*(θ+E/p) := by
  obtain ⟨C, hC, hTarget⟩ := transitionClippedGaussianTest_target_endpoint hc hc₁
  let H := 5 * Real.exp (4*(2*C₁)) / (6*(1-(Real.sqrt 2)⁻¹))
  let B₁ := (8*H*C₃+C₁+C₂)*L
  let B₂ := C*L
  have hH : 0 ≤ H := by
    have hs : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hd : 0 < 1-(Real.sqrt 2)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hs)
    exact div_nonneg (by positivity) (by positivity)
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  refine ⟨Real.exp B₁*(B₁+B₂*Real.exp B₂+1), by positivity, ?_⟩
  intro Ω _ μ _ n d Y hY hInd A D W R J σ τ I b hI r x h v β θ E hr hr' hx hh hhv hzv hβ hθ hθ' hE
    hBound hThird hSecond hJ hD hW hσ hτ hWv hR hWg hRg hWb hRb hTail hBud hDer p
  let z := 1+x
  let m := transitionClippedSaturatedMean μ Y
  let Rows := transitionInnerCenteredJointRows μ Y h z
  let F := transitionClippedGaussianTest_flat A σ I b r x
  let Q := transitionClippedGaussianMeanFactor D
  let M := ∫ ω, F (m + sumVector Rows ω) ∂μ
  let S := ∫ w, transitionClippedGaussianTest A σ I b r x (w,0) ∂gaussianLaw D
  let δ := matrixMaxEntryNorm (W * W.transpose - R * R.transpose)
  have hz : 0 < z := by dsimp [z]; linarith
  have hv : 0 ≤ v := hh.trans hhv
  have hOne (w : Vector (((d+1)+(d+1)))) : F w ≤ 1 := measureReal_le_one
  obtain ⟨hRows,hRows₃⟩ := transitionInnerCenteredJointRows_bounds Y hY hInd hh hhv hz.le hzv hBound hThird
  have hBlocks (j k : Fin (d+1)) :=
    transitionInnerCenteredJointRows_covariance_blocks Y hY hInd hh hhv hz.le hzv hBound hThird j k
  have hBlock : matrixMaxEntryNorm (Q*Q.transpose - J*J.transpose) ≤ 2*(z*β+z^2*v*β) := by
    refine (transitionClippedGaussianMeanFactor_discrepancy_le J D hD
      (show 0 ≤ 2*z*β by positivity) (fun j k => by rw [hJ]; exact (hBlocks j k).1)
      (fun j k => by rw [hJ]; exact (hBlocks j k).2)).trans ?_
    exact max_le (by nlinarith only [show 0 ≤ z^2*v*β by positivity])
      (by nlinarith only [show 0 ≤ z*β by positivity])
  have hzv' : z*v ≤ 1 := hzv
  have hC₀ : (C₁*z)*(2*v) ≤ 2*C₁ := by
    nlinarith only [mul_le_mul_of_nonneg_left hzv' hC₁]
  have hLog := transition_clipped_jointLogComparison_norm_third hRows hDer.smooth hDer.positive hOne
    hDer.first hDer.second hDer.third hC₀ m J Q hJ
  rw [integral_transitionClippedGaussianTest_meanBlock A D σ I b hr.le hr' x] at hLog
  have hLog' : |Real.log (M/S)| ≤ B₁*θ := by
    refine hLog.trans ?_
    change H*(C₃*z^3)*(∑ i, ∫ ω, ‖Rows i ω‖^3 ∂μ) + (C₁*z)*‖m‖ +
      (C₂*z^2)*matrixMaxEntryNorm (Q*Q.transpose-J*J.transpose)/2 ≤ _
    have hRows₃' : (∑ i, ∫ ω, ‖Rows i ω‖^3 ∂μ) ≤ 8*β := hRows₃
    have hRows' := mul_le_mul_of_nonneg_left hRows₃'
      (show 0 ≤ H*(C₃*z^3) by positivity)
    have hBlock' := mul_le_mul_of_nonneg_left hBlock (show 0 ≤ C₂*z^2 by positivity)
    have hRowBud : β*z^3 ≤ L*θ := hBud.rows
    have hMeanBud : z*‖m‖ ≤ L*θ := hBud.mean
    have hBlockBud : z^2*(z*β+z^2*v*β) ≤ L*θ := hBud.blocks
    have hβ' := mul_le_mul_of_nonneg_left hRowBud (show 0 ≤ 8*H*C₃ by positivity)
    have hMean' := mul_le_mul_of_nonneg_left hMeanBud hC₁
    have hBlock'' := mul_le_mul_of_nonneg_left hBlockBud hC₂
    have hRowsCost : H*(C₃*z^3)*(∑ i, ∫ ω, ‖Rows i ω‖^3 ∂μ) ≤ (8*H*C₃)*(L*θ) :=
      hRows'.trans ((show H*(C₃*z^3)*(8*β) = (8*H*C₃)*(β*z^3) by ring).le.trans hβ')
    have hMeanCost : (C₁*z)*‖m‖ ≤ C₁*(L*θ) := by rwa [mul_assoc]
    have hBlockCost : (C₂*z^2)*matrixMaxEntryNorm (Q*Q.transpose-J*J.transpose)/2 ≤ C₂*(L*θ) :=
      (div_le_div_of_nonneg_right hBlock' (by norm_num)).trans
        ((show C₂*z^2*(2*(z*β+z^2*v*β))/2 = C₂*(z^2*(z*β+z^2*v*β)) by ring).le.trans hBlock'')
    exact (add_le_add (add_le_add hRowsCost hMeanCost) hBlockCost).trans_eq (by dsimp only [B₁]; ring)
  have hp : 0 < p := (normalSurvival_pos (2*x)).trans_le
    (transitionRectangle_gaussianExit_ge_standardUpperTail R hR hI (fun f hf => by
      nlinarith only [(abs_le.mp (hRb f hf)).2, mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx), hx]))
  have hMp : 0 < M := by
    have hSum : Measurable (sumVector Rows) := Finset.measurable_sum _ (fun i _ => hRows.measurable i)
    exact transition_clipped_integral_pos (hDer.smooth.continuous.measurable.comp (measurable_const.add hSum))
      (fun ω => hDer.positive _) (fun ω => hOne _)
  have hSp : 0 < S := by
    have hP : 0 < (∫ w, F w ∂gaussianLaw Q) :=
      transition_clipped_integral_pos hDer.smooth.continuous.measurable hDer.positive hOne
    rwa [integral_transitionClippedGaussianTest_meanBlock A D σ I b hr.le hr' x] at hP
  have hTarget₀ := hTarget A D W R σ τ hσ I b hI hr hx hW
    hτ hWv hR hWg hRg hWb hRb
  have hSEnd : |S/p-1| ≤ (B₂*Real.exp B₂)*θ+E/p := by
    apply transitionClippedGaussianTest_relative_of_target_bound hp hB₂ hθ hθ'
      (t := C*z^2*δ)
    · calc
        C*z^2*δ = C*(z^2*δ) := by ring
        _ ≤ C*(L*θ) := mul_le_mul_of_nonneg_left hBud.target hC.le
        _ = B₂*θ := by dsimp only [B₂]; ring
    · exact hTarget₀.trans (add_le_add_right hTail _)
  have hFinal := transition_clipped_average_of_log_and_endpoint hMp hSp hp hE hθ hθ' hB₁
    (show 0 ≤ B₂*Real.exp B₂ by positivity) hLog' hSEnd
  have hEq : M = ∫ ω, transitionClippedGaussianTest A σ I b r x
      (transitionClippedSaturatedStatistics μ Y h z ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [transitionClippedSaturatedMean_add_rows Y hY hh hhv hz.le hzv hBound hSecond ω]
    simp only [F, transitionClippedGaussianTest_flat, Fin.append_left, Fin.append_right]
  rwa [hEq] at hFinal

end

end ModerateDeviations
