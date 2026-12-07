import ModerateDeviations.TransitionBandCovarianceVariable

/-! The band covariance comparison with arbitrary fixed marginal variance bounds. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open RectangleCLT.Companion.SplitV4
open scoped BigOperators Matrix

noncomputable section

/-- The local-band covariance comparison with varying marginal standard
deviations in any fixed positive interval. The two endpoint conditions
suffice, and the Gaussian factors can be singular. -/
theorem transition_gaussian_band_covariance_variable_of_stddev_bounds
    {c l u : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ C > 0, ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (σ τ : Vector d),
    (∀ j, l ≤ σ j ∧ σ j ≤ u) → (∀ j, l ≤ τ j ∧ τ j ≤ u) →
    (∀ j, (A * A.transpose) j j = (σ j)^2) → (∀ j, (B * B.transpose) j j = (τ j)^2) →
    transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) c →
    transitionTwoSidedGap (transitionStandardizedFactor B τ * (transitionStandardizedFactor B τ).transpose) c →
    ∀ {x : ℝ}, 0 < x → ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f / σ f.1 - x| ≤ (c/12)*x) →
    (∀ f ∈ I, |b f / τ f.1 - x| ≤ (c/12)*x) →
    |Real.log (gaussianExitProbability (gaussianLaw B) (transitionRectangle I b) /
      gaussianExitProbability (gaussianLaw A) (transitionRectangle I b))| ≤
      C*(1+x)^2*matrixMaxEntryNorm (B * B.transpose - A * A.transpose) := by
  obtain ⟨C,hC,hCov⟩ := transition_gaussian_band_covariance hc hc₁
  let κ := (1+u/l)/l^2
  let H := (3*Real.exp (3/2))/l^2
  have hu : 0 < u := hl.trans_le hlu
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨C*κ+H, by positivity, ?_⟩
  intro d A B σ τ hσ hτ hA hB hAg hBg x hx I b hI hBandA hBandB
  let A' := transitionStandardizedFactor A σ
  let B' := transitionStandardizedFactor B τ
  let bA (f : TransitionFace d) := b f / σ f.1
  let bB (f : TransitionFace d) := b f / τ f.1
  let δ := matrixMaxEntryNorm (B * B.transpose - A * A.transpose)
  have hδ : 0 ≤ δ := norm_nonneg _
  have hσ₀ (j : Fin d) := hl.trans_le (hσ j).1
  have hτ₀ (j : Fin d) := hl.trans_le (hτ j).1
  have hUnit (G : Matrix (Fin d) (Fin d) ℝ) (s : Vector d) (hs : ∀ j, 0 < s j)
      (hG : ∀ j, (G * G.transpose) j j = (s j)^2) (j : Fin d) :
      (transitionStandardizedFactor G s * (transitionStandardizedFactor G s).transpose) j j = 1 := by
    rw [transitionStandardizedFactor_gram, hG, pow_two, div_self (mul_ne_zero (hs j).ne' (hs j).ne')]
  have hAu : ∀ j, (A' * A'.transpose) j j = 1 := hUnit A σ hσ₀ hA
  have hBu : ∀ j, (B' * B'.transpose) j j = 1 := hUnit B τ hτ₀ hB
  have hAbsA (j k : Fin d) : |(A' * A'.transpose) j k| ≤ 1 := by
    by_cases hjk : j = k
    · subst k
      rw [hAu, abs_one]
    · exact (hAg j k hjk).trans (by linarith only [hc])
  have hEntry (j k : Fin d) : |(B * B.transpose) j k - (A * A.transpose) j k| ≤ δ := by
    let M := B * B.transpose - A * A.transpose
    exact (norm_le_pi_norm (fun t => M j t) k).trans (norm_le_pi_norm (fun t k => M t k) j)
  have hSD (j : Fin d) : |τ j-σ j| ≤ δ/(2*l) := by
    have hh := hEntry j j
    rw [hA,hB,show τ j^2 - σ j^2 = (τ j-σ j)*(τ j+σ j) by ring,
      abs_mul, abs_of_pos (add_pos (hτ₀ j) (hσ₀ j))] at hh
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (show 2*l ≤ τ j+σ j by linarith only [(hσ j).1,(hτ j).1])
        (abs_nonneg _)).trans hh)
  have hProd (j k : Fin d) : |τ j*τ k-σ j*σ k| ≤ u*(δ/l) := by
    rw [show τ j*τ k-σ j*σ k = (τ j-σ j)*τ k + σ j*(τ k-σ k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (hτ₀ k),abs_of_pos (hσ₀ j)]
    exact (add_le_add (mul_le_mul (hSD j) (hτ k).2 (hτ₀ k).le (by positivity))
      (mul_le_mul (hσ j).2 (hSD k) (abs_nonneg _) hu.le)).trans_eq (by ring)
  have hCorr : matrixMaxEntryNorm (B' * B'.transpose - A' * A'.transpose) ≤ κ*δ := by
    have hKδ : 0 ≤ κ*δ := by positivity
    apply (pi_norm_le_iff_of_nonneg hKδ).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg hKδ).mpr
    intro k
    change |(B' * B'.transpose) j k-(A' * A'.transpose) j k| ≤ κ*δ
    have hDen := mul_pos (hτ₀ j) (hτ₀ k)
    have hOrd : l^2 ≤ τ j*τ k := by
      rw [pow_two]
      exact mul_le_mul (hτ j).1 (hτ k).1 hl.le (hτ₀ j).le
    have hCost (p q : ℝ) (hp : |p| ≤ q) (hq : 0 ≤ q) : |p/(τ j*τ k)| ≤ q/l^2 := by
      rw [abs_div,abs_of_pos hDen]
      exact (div_le_div_of_nonneg_right hp hDen.le).trans
        (div_le_div_of_nonneg_left hq (sq_pos_of_pos hl) hOrd)
    have hEq : (B' * B'.transpose) j k-(A' * A'.transpose) j k =
        ((B * B.transpose) j k-(A * A.transpose) j k)/(τ j*τ k) -
        (A' * A'.transpose) j k*((τ j*τ k-σ j*σ k)/(τ j*τ k)) := by
      dsimp only [A',B']
      rw [transitionStandardizedFactor_gram, transitionStandardizedFactor_gram]
      field_simp [(hσ₀ j).ne',(hσ₀ k).ne',(hτ₀ j).ne',(hτ₀ k).ne']
      ring
    rw [hEq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ δ/l^2+1*((u*(δ/l))/l^2) := add_le_add (hCost _ _ (hEntry j k) hδ)
        (mul_le_mul (hAbsA j k) (hCost _ _ (hProd j k) (by positivity)) (abs_nonneg _) (by norm_num))
      _ = _ := by dsimp only [κ]; ring
  have hBound (q : TransitionFace d → ℝ) (hq : ∀ f ∈ I, |q f-x| ≤ (c/12)*x)
      (f : TransitionFace d) (hf : f ∈ I) : 0 ≤ q f ∧ q f ≤ 2*x := by
    have h := abs_le.mp (hq f hf)
    have hc' := mul_le_mul_of_nonneg_right hc₁ hx.le
    constructor <;> nlinarith only [h.1,h.2,hc',hx]
  have hbA := hBound bA hBandA
  have hbB := hBound bB hBandB
  have hMove (f : TransitionFace d) (hf : f ∈ I) : |bB f-bA f| ≤ x*(δ/l^2) := by
    have he : bB f-bA f = bA f*((σ f.1-τ f.1)/τ f.1) := by
      dsimp [bA,bB]
      field_simp [(hσ₀ f.1).ne',(hτ₀ f.1).ne']
      ring
    rw [he,abs_mul,abs_of_nonneg (hbA f hf).1,abs_div,abs_of_pos (hτ₀ f.1),abs_sub_comm]
    have hD : |τ f.1-σ f.1|/τ f.1 ≤ (δ/(2*l))/l :=
      (div_le_div_of_nonneg_right (hSD f.1) (hτ₀ f.1).le).trans
        (div_le_div_of_nonneg_left (by positivity) hl (hτ f.1).1)
    exact (mul_le_mul (hbA f hf).2 hD
      (div_nonneg (abs_nonneg _) (hτ₀ f.1).le) (by positivity)).trans_eq (by
        field_simp [hl.ne']; ring)
  let e (F : Matrix (Fin d) (Fin d) ℝ) (q : TransitionFace d → ℝ) :=
    gaussianExitProbability (gaussianLaw F) (transitionRectangle I q)
  have hePos (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
      (q : TransitionFace d → ℝ) (hq : ∀ f ∈ I, q f ≤ 2*x) : 0 < e F q :=
    (normalSurvival_pos (2*x)).trans_le (transitionRectangle_gaussianExit_ge_standardUpperTail F hF hI hq)
  have h₁ := hCov A' B' hAu hBu hAg hBg hx I bA hI hBandA
  let X := max 1 x
  have hxX : x ≤ X := le_max_right _ _
  have hₓ : X ≤ 1+x := max_le (by linarith only [hx]) (by linarith)
  have h₂ := transitionRectangle_gaussianExit_log_thresholdChange B' hBu hI
    (show 1 ≤ X from le_max_left _ _) (show 0 ≤ x*(δ/l^2) by positivity)
    (fun f hf => ⟨(hbA f hf).1,(hbA f hf).2.trans (by gcongr)⟩)
    (fun f hf => ⟨(hbB f hf).1,(hbB f hf).2.trans (by gcongr)⟩) hMove
  have hAEq : e A' bA = e A b := transitionStandardizedFactor_gaussianExit A σ hσ₀ I b
  have hBEq : e B' bB = e B b := transitionStandardizedFactor_gaussianExit B τ hτ₀ I b
  change |Real.log (e B b / e A b)| ≤ _
  rw [← hAEq,← hBEq]
  have hpA := hePos A' hAu bA (fun f hf => (hbA f hf).2)
  have hpB := hePos B' hBu bB (fun f hf => (hbB f hf).2)
  have hpC := hePos B' hBu bA (fun f hf => (hbA f hf).2)
  have hCost : 3*Real.exp (3/2)*X*(x*(δ/l^2)) ≤ H*(1+x)^2*δ := by
    have hX : X*x ≤ (1+x)^2 := by
      rw [pow_two]
      exact mul_le_mul hₓ (by linarith) hx.le (by positivity)
    calc
      _ = (H*δ)*(X*x) := by dsimp only [H]; ring
      _ ≤ (H*δ)*(1+x)^2 := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  calc
    _ = |Real.log (e B' bB / e B' bA) + Real.log (e B' bA / e A' bA)| := by
      rw [Real.log_div hpB.ne' hpA.ne',Real.log_div hpB.ne' hpC.ne',Real.log_div hpC.ne' hpA.ne']
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ H*(1+x)^2*δ + C*(1+x)^2*(κ*δ) :=
      add_le_add (h₂.trans hCost) (h₁.trans (mul_le_mul_of_nonneg_left hCorr (by positivity)))
    _ = _ := by ring

/-- The comparison in terms of arbitrary positive lower and finite upper
bounds on the covariance diagonals. -/
theorem transition_gaussian_band_covariance_variable_of_general_variance_bounds
    {c v w : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hv : 0 < v) (hvw : v ≤ w) :
    ∃ C > 0, ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ),
    (∀ j, v ≤ (A * A.transpose) j j ∧ (A * A.transpose) j j ≤ w) →
    (∀ j, v ≤ (B * B.transpose) j j ∧ (B * B.transpose) j j ≤ w) →
    let σ (j : Fin d) := Real.sqrt ((A * A.transpose) j j)
    let τ (j : Fin d) := Real.sqrt ((B * B.transpose) j j)
    transitionTwoSidedGap (transitionStandardizedFactor A σ * (transitionStandardizedFactor A σ).transpose) c →
    transitionTwoSidedGap (transitionStandardizedFactor B τ * (transitionStandardizedFactor B τ).transpose) c →
    ∀ {x : ℝ}, 0 < x → ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
    (∀ f ∈ I, |b f / σ f.1 - x| ≤ (c/12)*x) →
    (∀ f ∈ I, |b f / τ f.1 - x| ≤ (c/12)*x) →
    |Real.log (gaussianExitProbability (gaussianLaw B) (transitionRectangle I b) /
      gaussianExitProbability (gaussianLaw A) (transitionRectangle I b))| ≤
      C*(1+x)^2*matrixMaxEntryNorm (B * B.transpose - A * A.transpose) := by
  obtain ⟨C,hC,h⟩ := transition_gaussian_band_covariance_variable_of_stddev_bounds hc hc₁
    (Real.sqrt_pos.mpr hv) (Real.sqrt_le_sqrt hvw)
  refine ⟨C,hC,?_⟩
  intro d A B hA hB σ τ hAg hBg x hx I b hI hBa hBb
  exact h A B σ τ (fun j => ⟨Real.sqrt_le_sqrt (hA j).1,Real.sqrt_le_sqrt (hA j).2⟩)
    (fun j => ⟨Real.sqrt_le_sqrt (hB j).1,Real.sqrt_le_sqrt (hB j).2⟩)
    (fun j => (Real.sq_sqrt (hv.le.trans (hA j).1)).symm)
    (fun j => (Real.sq_sqrt (hv.le.trans (hB j).1)).symm)
    hAg hBg hx I b hI hBa hBb

end

end ModerateDeviations
