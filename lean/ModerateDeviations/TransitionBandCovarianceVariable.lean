import ModerateDeviations.TransitionBandCovariance
import ModerateDeviations.TransitionGaussianThresholdChange

/-! Covariance comparison when the marginal variances can change. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- Divide each Gaussian factor row by its corresponding marginal standard deviation. -/
def transitionStandardizedFactor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : Vector d) :
    Matrix (Fin d) (Fin d) ℝ := fun j l => A j l / σ j

/-- The standardized Gram matrix is obtained by dividing both covariance indices. -/
theorem transitionStandardizedFactor_gram {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : Vector d)
    (j k : Fin d) :
    (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) j k =
      (A * A.transpose) j k / (σ j * σ k) := by
  simp only [transitionStandardizedFactor, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_div, div_mul_div_comm]

/-- Standardizing the law and the selected thresholds together preserves the actual exit. -/
theorem transitionStandardizedFactor_gaussianExit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : Vector d) (hσ : ∀ j, 0 < σ j) (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    gaussianExitProbability (gaussianLaw (transitionStandardizedFactor A σ))
      (transitionRectangle I (fun f => b f / σ f.1)) =
      gaussianExitProbability (gaussianLaw A) (transitionRectangle I b) := by
  rw [transitionRectangle_gaussianExit_eq_faceExit, transitionRectangle_gaussianExit_eq_faceExit]
  unfold gaussianFaceExit
  congr 1
  ext z
  simp only [mem_setOf_eq]
  apply exists_congr
  intro j
  let f := transitionEnumerateFace I j
  change b f / σ f.1 < faceDot (transitionFaceSign f • transitionStandardizedFactor A σ f.1) z ↔
    b f < faceDot (transitionFaceSign f • A f.1) z
  have hDot :
      faceDot (transitionFaceSign f • transitionStandardizedFactor A σ f.1) z =
        faceDot (transitionFaceSign f • A f.1) z / σ f.1 := by
    simp only [faceDot, transitionStandardizedFactor, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hDot]
  exact div_lt_div_iff_of_pos_right (hσ f.1)

private theorem transition_standardized_sd_change {a b δ : ℝ}
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hδ : |b^2 - a^2| ≤ δ) :
    |b-a| ≤ δ := by
  have hOne : 1 ≤ b + a := by linarith only [ha,hb]
  rw [show b^2 - a^2 = (b-a)*(b+a) by ring, abs_mul,
    abs_of_nonneg (zero_le_one.trans hOne)] at hδ
  exact (le_mul_of_one_le_right (abs_nonneg _) hOne).trans hδ

private theorem transition_gram_unit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ : Vector d) (hσ : ∀ j, 0 < σ j) (hA : ∀ j, (A * A.transpose) j j = (σ j)^2) :
    ∀ j, (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) j j = 1 := by
  intro j
  rw [transitionStandardizedFactor_gram, hA, pow_two,
    div_self (mul_ne_zero (hσ j).ne' (hσ j).ne')]

private theorem transition_gram_abs_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (j k : Fin d) :
    |(A * A.transpose) j k| ≤ 1 := by
  have hNorm (l : Fin d) : vectorNormSq (A l) = 1 := by
    simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hA l
  have h := abs_faceDot_le_euclidean_norm (A j) (A k)
  rw [thresholdEuclideanNormal_unit _ (hNorm j), thresholdEuclideanNormal_unit _ (hNorm k), mul_one] at h
  simpa only [faceDot, Matrix.mul_apply, Matrix.transpose_apply] using h

/-- The local-band log-relative comparison with varying marginal standard
deviations in `[1/2, 2]`. Both endpoint correlations and both standardized
threshold vectors obey the local band hypotheses. -/
theorem transition_gaussian_band_covariance_variable {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (σ τ : Vector d),
    (∀ j, 1/2 ≤ σ j ∧ σ j ≤ 2) → (∀ j, 1/2 ≤ τ j ∧ τ j ≤ 2) →
    (∀ j, (A * A.transpose) j j = (σ j)^2) → (∀ j, (B * B.transpose) j j = (τ j)^2) →
    transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) c →
    transitionTwoSidedGap (transitionStandardizedFactor B τ * (transitionStandardizedFactor B τ).transpose) c →
    ∀ {x : ℝ}, 1 ≤ x → ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f / σ f.1 - x| ≤ (c / 12) * x) →
    (∀ f ∈ I, |b f / τ f.1 - x| ≤ (c / 12) * x) →
    |Real.log (gaussianExitProbability (gaussianLaw B) (transitionRectangle I b) /
      gaussianExitProbability (gaussianLaw A) (transitionRectangle I b))| ≤
      C * (1 + x)^2 * matrixMaxEntryNorm (B * B.transpose - A * A.transpose) := by
  obtain ⟨C, hC, hCov⟩ := transition_gaussian_band_covariance hc hc₁
  refine ⟨20*C + 12*Real.exp (3/2), by positivity, ?_⟩
  intro d A B σ τ hσ hτ hA hB hAg hBg x hx I b hI hBandA hBandB
  let A' := transitionStandardizedFactor A σ
  let B' := transitionStandardizedFactor B τ
  let bA (f : TransitionFace d) := b f / σ f.1
  let bB (f : TransitionFace d) := b f / τ f.1
  let δ := matrixMaxEntryNorm (B * B.transpose - A * A.transpose)
  have hδ : 0 ≤ δ := norm_nonneg _
  have hx₀ := zero_lt_one.trans_le hx
  have hσ₀ (j : Fin d) := (by norm_num : (0 : ℝ) < 1/2).trans_le (hσ j).1
  have hτ₀ (j : Fin d) := (by norm_num : (0 : ℝ) < 1/2).trans_le (hτ j).1
  have hAu : ∀ j, (A' * A'.transpose) j j = 1 := transition_gram_unit A σ hσ₀ hA
  have hBu : ∀ j, (B' * B'.transpose) j j = 1 := transition_gram_unit B τ hτ₀ hB
  have hEntry (j k : Fin d) : |(B * B.transpose) j k - (A * A.transpose) j k| ≤ δ := by
    let M := B * B.transpose - A * A.transpose
    exact (norm_le_pi_norm (fun l => M j l) k).trans (norm_le_pi_norm (fun l k => M l k) j)
  have hSD (j : Fin d) : |τ j - σ j| ≤ δ := by
    refine transition_standardized_sd_change (hσ j).1 (hτ j).1 ?_
    rw [← hA, ← hB]
    exact hEntry j j
  have hProd (j k : Fin d) : |τ j * τ k - σ j * σ k| ≤ 4*δ := by
    rw [show τ j * τ k - σ j * σ k =
      (τ j - σ j)*τ k + σ j*(τ k - σ k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hτ₀ k), abs_of_pos (hσ₀ j)]
    exact (add_le_add (mul_le_mul (hSD j) (hτ k).2 (hτ₀ k).le hδ)
      (mul_le_mul (hσ j).2 (hSD k) (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  have hCorr : matrixMaxEntryNorm (B' * B'.transpose - A' * A'.transpose) ≤ 20*δ := by
    unfold matrixMaxEntryNorm
    have hNonneg : 0 ≤ 20*δ := by positivity
    apply (pi_norm_le_iff_of_nonneg hNonneg).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg hNonneg).mpr
    intro k
    change |(B' * B'.transpose) j k - (A' * A'.transpose) j k| ≤ 20*δ
    have hOrd : (1/4 : ℝ) ≤ τ j*τ k := by
      calc
        _ = (1/2 : ℝ)*(1/2) := by norm_num
        _ ≤ τ j*τ k := mul_le_mul (hτ j).1 (hτ k).1 (by norm_num) (hτ₀ j).le
    have hDen := mul_pos (hτ₀ j) (hτ₀ k)
    have hEq : (B' * B'.transpose) j k - (A' * A'.transpose) j k =
        ((B * B.transpose) j k - (A * A.transpose) j k) / (τ j * τ k) -
        (A' * A'.transpose) j k * ((τ j * τ k - σ j * σ k) / (τ j * τ k)) := by
      dsimp only [A', B']
      rw [transitionStandardizedFactor_gram, transitionStandardizedFactor_gram]
      field_simp [ne_of_gt (hσ₀ j), ne_of_gt (hσ₀ k), ne_of_gt (hτ₀ j), ne_of_gt (hτ₀ k)]
      ring
    have hCost (u v : ℝ) (hu : |u| ≤ v) (hv : 0 ≤ v) : |u / (τ j*τ k)| ≤ 4*v := by
      rw [abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
      refine hu.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hOrd hv]
    rw [hEq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 4*δ + 1*(4*(4*δ)) := add_le_add (hCost _ _ (hEntry j k) hδ)
        (mul_le_mul (transition_gram_abs_le_one A' hAu j k) (hCost _ _ (hProd j k) (by positivity))
          (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hBound (q : TransitionFace d → ℝ) (h : ∀ f ∈ I, |q f - x| ≤ (c/12)*x)
      (f : TransitionFace d) (hf : f ∈ I) : 0 ≤ q f ∧ q f ≤ 2*x := by
    have h' := abs_le.mp (h f hf)
    have hc' := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    constructor <;> nlinarith only [h'.1, h'.2, hc', hx]
  have hbA := hBound bA hBandA
  have hbB := hBound bB hBandB
  have hMove (f : TransitionFace d) (hf : f ∈ I) : |bB f-bA f| ≤ 4*x*δ := by
    have he : bB f - bA f = bA f * ((σ f.1 - τ f.1) / τ f.1) := by
      dsimp [bA,bB]
      field_simp [(hσ₀ f.1).ne', (hτ₀ f.1).ne']
      ring
    rw [he, abs_mul, abs_of_nonneg (hbA f hf).1, abs_div, abs_of_pos (hτ₀ f.1), abs_sub_comm]
    have hD : |τ f.1-σ f.1| / τ f.1 ≤ 2*δ := by
      rw [div_le_iff₀ (hτ₀ f.1)]
      exact (hSD f.1).trans (by nlinarith only [mul_le_mul_of_nonneg_left (hτ f.1).1 hδ])
    exact (mul_le_mul (hbA f hf).2 hD
      (div_nonneg (abs_nonneg _) (hτ₀ f.1).le) (by positivity)).trans_eq (by ring)
  let e (F : Matrix (Fin d) (Fin d) ℝ) (q : TransitionFace d → ℝ) :=
    gaussianExitProbability (gaussianLaw F) (transitionRectangle I q)
  have hePos (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
      (q : TransitionFace d → ℝ) (hq : ∀ f ∈ I, q f ≤ 2*x) : 0 < e F q :=
    (normalSurvival_pos (2*x)).trans_le (transitionRectangle_gaussianExit_ge_standardUpperTail F hF hI hq)
  have h₁ := hCov A' B' hAu hBu hAg hBg hx₀ I bA hI hBandA
  have h₂ := transitionRectangle_gaussianExit_log_thresholdChange B' hBu hI hx
    (show 0 ≤ 4*x*δ by positivity) hbA hbB hMove
  have hAEq : e A' bA = e A b := transitionStandardizedFactor_gaussianExit A σ hσ₀ I b
  have hBEq : e B' bB = e B b := transitionStandardizedFactor_gaussianExit B τ hτ₀ I b
  change |Real.log (e B b / e A b)| ≤ _
  rw [← hAEq, ← hBEq]
  have hpA := hePos A' hAu bA (fun f hf => (hbA f hf).2)
  have hpB := hePos B' hBu bB (fun f hf => (hbB f hf).2)
  have hpC := hePos B' hBu bA (fun f hf => (hbA f hf).2)
  calc
    _ = |Real.log (e B' bB / e B' bA) + Real.log (e B' bA / e A' bA)| := by
      rw [Real.log_div hpB.ne' hpA.ne', Real.log_div hpB.ne' hpC.ne', Real.log_div hpC.ne' hpA.ne']
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 3 * Real.exp (3 / 2) * x * (4*x*δ) + C * (1+x)^2 * (20*δ) :=
      add_le_add h₂ (h₁.trans (mul_le_mul_of_nonneg_left hCorr (by positivity)))
    _ ≤ _ := by
      have hM := mul_le_mul_of_nonneg_left (show x^2 ≤ (1+x)^2 by nlinarith)
        (show 0 ≤ 12*Real.exp (3/2)*δ by positivity)
      nlinarith only [hM]

/-- The variable-diagonal comparison using the standard deviations of the
actual Gaussian laws and diagonal bounds on their covariance matrices. -/
theorem transition_gaussian_band_covariance_variable_of_variance_bounds {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ),
    (∀ j, 1/4 ≤ (A * A.transpose) j j ∧ (A * A.transpose) j j ≤ 4) →
    (∀ j, 1/4 ≤ (B * B.transpose) j j ∧ (B * B.transpose) j j ≤ 4) →
    let σ (j : Fin d) := Real.sqrt ((A * A.transpose) j j)
    let τ (j : Fin d) := Real.sqrt ((B * B.transpose) j j)
    transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) c →
    transitionTwoSidedGap (transitionStandardizedFactor B τ * (transitionStandardizedFactor B τ).transpose) c →
    ∀ {x : ℝ}, 1 ≤ x → ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f / σ f.1 - x| ≤ (c / 12) * x) →
    (∀ f ∈ I, |b f / τ f.1 - x| ≤ (c / 12) * x) →
    |Real.log (gaussianExitProbability (gaussianLaw B) (transitionRectangle I b) /
      gaussianExitProbability (gaussianLaw A) (transitionRectangle I b))| ≤
      C * (1 + x)^2 * matrixMaxEntryNorm (B * B.transpose - A * A.transpose) := by
  obtain ⟨C, hC, h⟩ := transition_gaussian_band_covariance_variable hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d A B hA hB σ τ hAg hBg x hx I b hI hBa hBb
  have hSd {v : ℝ} (hv₀ : 1/4 ≤ v) (hv₁ : v ≤ 4) : 1/2 ≤ Real.sqrt v ∧ Real.sqrt v ≤ 2 := by
    refine ⟨Real.le_sqrt_of_sq_le (by nlinarith only [hv₀]), ?_⟩
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hv₁]⟩
  exact h A B σ τ (fun j => hSd (hA j).1 (hA j).2) (fun j => hSd (hB j).1 (hB j).2)
    (fun j => (Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1/4).trans (hA j).1)).symm)
    (fun j => (Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1/4).trans (hB j).1)).symm)
    hAg hBg hx I b hI hBa hBb

end

end ModerateDeviations
