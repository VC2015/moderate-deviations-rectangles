import ModerateDeviations.TransitionClippedGaussianEndpoint
import ModerateDeviations.TransitionClippedGaussianEndpointBlock
import ModerateDeviations.TransitionSaturatedExitFirst

/-! Comparing the restored hard exit with the target Gaussian law. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- The joint index vector stores the mean in its first block. -/
def transitionClippedGaussianTest_flat {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (σ : Vector (d+1)) (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    (r x : ℝ) (z : Vector ((d+1)+(d+1))) : ℝ :=
  transitionClippedGaussianTest A σ I b r x
    (fun j => z (Fin.castAdd (d+1) j), fun j => z (Fin.natAdd (d+1) j))

/-- The saturated exit is measurable even when the conditional covariance
factor may be singular. -/
theorem measurable_transitionClippedGaussianTest {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (σ : Vector (d+1)) (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) (x : ℝ) :
    Measurable (transitionClippedGaussianTest A σ I b r x) := by
  let i (j : Fin I.card) := (transitionEnumerateFace I j).1
  let s (j : Fin I.card) := transitionFaceSign (transitionEnumerateFace I j)
  let q (j : Fin I.card) := b (transitionEnumerateFace I j)
  let σ' (j : Fin I.card) := σ (i j)
  let U := transitionStandardizedFactor A σ
  let T := transitionSaturatedThreshold r x q σ' i s
  let E : Set ((Vector (d+1) × Vector (d+1)) × Vector (d+1)) :=
    {z | ∃ j, T z.1 j < faceDot (s j • U (i j)) z.2}
  have hT : Measurable T :=
    (transitionSaturatedThreshold_contDiff hr hr' x q σ' i s (k := 1)).continuous.measurable
  have hE : MeasurableSet E := by
    simp only [E, setOf_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_lt
      ((measurable_pi_apply j).comp (hT.comp measurable_fst))
      ((measurable_thresholdDot _).comp measurable_snd)
  have hInt : Measurable (fun w : Vector (d+1) × Vector (d+1) =>
      ∫ g, E.indicator (fun _ => (1 : ℝ)) (w,g) ∂standardGaussian (d+1)) :=
    ((measurable_const.indicator hE).stronglyMeasurable.integral_prod_right'
      (ν := standardGaussian (d+1))).measurable
  have hEq (w : Vector (d+1) × Vector (d+1)) :
      transitionClippedGaussianTest A σ I b r x w =
        ∫ g, E.indicator (fun _ => (1 : ℝ)) (w,g) ∂standardGaussian (d+1) := by
    have hSection : MeasurableSet ((fun g : Vector (d+1) => (w,g)) ⁻¹' E) :=
      hE.preimage ((measurable_const : Measurable fun _ : Vector (d+1) => w).prodMk measurable_id)
    exact (integral_indicator_one (μ := standardGaussian (d+1)) hSection).symm
  rw [show transitionClippedGaussianTest A σ I b r x = _ from funext hEq]
  exact hInt

/-- Removing the second-moment covariance leaves exactly the expectation
of the actual saturated test at zero second-moment increments. -/
theorem integral_transitionClippedGaussianTest_meanBlock {d : ℕ}
    (A D : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (σ : Vector (d+1))
    (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) (x : ℝ) :
    (∫ z, transitionClippedGaussianTest_flat A σ I b r x z
      ∂gaussianLaw (transitionClippedGaussianMeanFactor D)) =
    ∫ w, transitionClippedGaussianTest A σ I b r x (w,0) ∂gaussianLaw D := by
  let split (z : Vector ((d+1)+(d+1))) :=
    ((fun j : Fin (d+1) => z (Fin.castAdd (d+1) j)), (fun j : Fin (d+1) => z (Fin.natAdd (d+1) j)))
  have hs : Measurable split := (measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have hF : Measurable (transitionClippedGaussianTest_flat A σ I b r x) :=
    (measurable_transitionClippedGaussianTest A σ I b hr hr' x).comp hs
  rw [integral_gaussianLaw_transitionClippedGaussianMeanFactor D hF]
  apply integral_congr_ae
  filter_upwards with w
  simp only [transitionClippedGaussianTest_flat, Fin.append_left, Fin.append_right]

private theorem transition_abs_sub_of_log_ratio {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log (a / b)| ≤ t) : |a-b| ≤ (Real.exp t-1)*b := by
  have hLo : Real.exp (-t) ≤ a / b := by
    rw [← Real.exp_log (div_pos ha hb)]
    exact Real.exp_le_exp.mpr (abs_le.mp h).1
  have hHi : a / b ≤ Real.exp t := by
    rw [← Real.exp_log (div_pos ha hb)]
    exact Real.exp_le_exp.mpr (abs_le.mp h).2
  have hL := (le_div_iff₀ hb).mp hLo
  have hU := (div_le_iff₀ hb).mp hHi
  have hExp : 2 ≤ Real.exp t + Real.exp (-t) := by
    linarith only [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith only [hL, mul_le_mul_of_nonneg_right hExp hb.le]
  · linarith only [hU]

/-- The hard-exit restoration error at the mean Gaussian and the subsequent
covariance error can be charged separately in absolute probability. -/
theorem transitionClippedGaussianTest_target_endpoint {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} (A D W R : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (σ τ : Vector (d+1)), (∀ j, 0 < σ j) →
    ∀ (I : Finset (TransitionFace (d+1))) (b : TransitionFace (d+1) → ℝ), I.Nonempty →
    ∀ {r x : ℝ}, 0 < r → 1 ≤ x →
    W * W.transpose = D * D.transpose + A * A.transpose →
    (∀ j, 1/2 ≤ τ j ∧ τ j ≤ 2) →
    (∀ j, (W * W.transpose) j j = (τ j)^2) →
    (∀ j, (R * R.transpose) j j = 1) →
    transitionTwoSidedGap (transitionStandardizedFactor W τ * (transitionStandardizedFactor W τ).transpose) c →
    transitionTwoSidedGap (R * R.transpose) c →
    (∀ f ∈ I, |b f / τ f.1 - x| ≤ (c/12)*x) →
    (∀ f ∈ I, |b f - x| ≤ (c/12)*x) →
    let p := gaussianExitProbability (gaussianLaw R) (transitionRectangle I b)
    let t := C*(1+x)^2*matrixMaxEntryNorm (W * W.transpose - R * R.transpose)
    |(∫ w, transitionClippedGaussianTest A σ I b r x (w,0) ∂gaussianLaw D) - p| ≤
      (gaussianLaw D).real {w | r*x < ‖w‖} + (Real.exp t-1)*p := by
  obtain ⟨C, hC, hCov⟩ := transition_gaussian_band_covariance_variable hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d A D W R σ τ hσ I b hI r x hr hx hW hτ hWv hR hWg hRg hWb hRb p t
  let pW := gaussianExitProbability (gaussianLaw W) (transitionRectangle I b)
  let T := transitionStandardizedFactor W τ
  let bT (f : TransitionFace (d+1)) := b f / τ f.1
  have hτ₀ (j : Fin (d+1)) := (by norm_num : (0 : ℝ) < 1/2).trans_le (hτ j).1
  have hT (j : Fin (d+1)) : (T * T.transpose) j j = 1 := by
    dsimp only [T]
    rw [transitionStandardizedFactor_gram, hWv, pow_two, div_self (mul_ne_zero (hτ₀ j).ne' (hτ₀ j).ne')]
  have hB (q : TransitionFace (d+1) → ℝ) (h : ∀ f ∈ I, |q f-x| ≤ (c/12)*x)
      (f : TransitionFace (d+1)) (hf : f ∈ I) : q f ≤ 2*x := by
    have h' := (abs_le.mp (h f hf)).2
    nlinarith only [h', mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx), hx]
  have hp : 0 < p := (normalSurvival_pos (2*x)).trans_le
    (transitionRectangle_gaussianExit_ge_standardUpperTail R hR hI (hB b hRb))
  have hpW : 0 < pW := by
    change 0 < gaussianExitProbability (gaussianLaw W) (transitionRectangle I b)
    rw [← transitionStandardizedFactor_gaussianExit W τ hτ₀ I b]
    exact (normalSurvival_pos (2*x)).trans_le
      (transitionRectangle_gaussianExit_ge_standardUpperTail T hT hI (hB bT hWb))
  have hOne : transitionStandardizedFactor R (1 : Vector (d+1)) = R := by
    funext j k
    simp [transitionStandardizedFactor]
  have hLog : |Real.log (pW/p)| ≤ t := hCov R W (1 : Vector (d+1)) τ
    (fun j => by norm_num) hτ (fun j => by simpa using hR j) hWv
    (by rw [hOne]; exact hRg) hWg hx I b hI (by simpa using hRb) hWb
  have hHard := transitionClippedGaussianTest_integral_sub_exit_le A D W σ hσ I b hr
    (zero_lt_one.trans_le hx) hW
  let S := ∫ w, transitionClippedGaussianTest A σ I b r x (w,0) ∂gaussianLaw D
  change |S - p| ≤ _
  calc
    _ = |(S-pW)+(pW-p)| := by ring_nf
    _ ≤ |S-pW| + |pW-p| := abs_add_le _ _
    _ ≤ _ := add_le_add hHard (transition_abs_sub_of_log_ratio hpW hp hLog)

/-- A covariance exponent of order `θ` yields the stated relative
endpoint budget, while the discarded Gaussian corridor mass stays absolute. -/
theorem transitionClippedGaussianTest_relative_of_target_bound {S p E t K θ : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ht : t ≤ K*θ) (h : |S-p| ≤ E + (Real.exp t-1)*p) :
    |S/p-1| ≤ (K*Real.exp K)*θ + E/p := by
  let u := K*θ
  have hu : 0 ≤ u := mul_nonneg hK hθ
  have huK : u ≤ K := by
    dsimp only [u]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ' hK
  have hExp : Real.exp u-1 ≤ u*Real.exp u := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    nlinarith only [h']
  have hBudget : Real.exp t-1 ≤ (K*Real.exp K)*θ := by
    calc
      _ ≤ Real.exp u-1 := sub_le_sub_right (Real.exp_le_exp.mpr ht) 1
      _ ≤ _ := hExp
      _ ≤ u*Real.exp K := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huK) hu
      _ = _ := by dsimp [u]; ring
  rw [show S/p-1 = (S-p)/p by field_simp [hp.ne'], abs_div, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  rw [add_div, mul_div_assoc, div_self hp.ne', mul_one]
  exact (add_le_add_left hBudget _).trans_eq (add_comm _ _)

end

end ModerateDeviations
