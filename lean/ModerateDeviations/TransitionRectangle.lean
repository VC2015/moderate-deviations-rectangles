import ModerateDeviations.TransitionComparisonComposition

/-! The nearby-threshold theorem from the two comparison estimates. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1

universe u

noncomputable section

private theorem transition_smallness_budget {c q κ θ₀ : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hκ : 0 < κ) (hθ : 0 < θ₀) :
    ∃ η₀ > 0, ∀ {η : ℝ}, 0 ≤ η → η ≤ η₀ →
      η ≤ 1 ∧ κ ^ (-q) * η ≤ 1 / 2 ∧
      16 * (2 * κ ^ (2 - q) * η + η ^ (2 / q)) ≤ c / 8 ∧
      16 * κ ^ (3 - q) * η ≤ θ₀ := by
  let W := κ ^ (-q)
  let K := 2 * κ ^ (2 - q)
  let T := 16 * κ ^ (3 - q)
  let η₀ := min 1 (min ((2 * W)⁻¹) (min (c / (256 * K)) (min ((c / 256) ^ (q / 2)) (θ₀ / T))))
  have hW : 0 < W := Real.rpow_pos_of_pos hκ _
  have hK : 0 < K := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ _)
  have hT : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ _)
  have hη₀ : 0 < η₀ := by
    dsimp only [η₀]
    exact lt_min (by norm_num) (lt_min (inv_pos.mpr (mul_pos (by norm_num) hW))
      (lt_min (div_pos hc (mul_pos (by norm_num) hK))
        (lt_min (Real.rpow_pos_of_pos (div_pos hc (by norm_num)) _) (div_pos hθ hT))))
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη hUpper
  change η ≤ min 1 (min ((2 * W)⁻¹) (min (c / (256 * K)) (min ((c / 256) ^ (q / 2)) (θ₀ / T)))) at hUpper
  simp only [le_min_iff] at hUpper
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hUpper
  have hTail : W * η ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left h₂ hW.le
    rwa [show W * (2 * W)⁻¹ = 1 / 2 by field_simp [hW.ne']; ring] at h
  have hTerm : K * η ≤ c / 256 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 256) hK)).mp h₃
    nlinarith only [h]
  have hPow : η ^ (2 / q) ≤ c / 256 := by
    have h := Real.rpow_le_rpow hη h₄ (by positivity : 0 ≤ 2 / q)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ c / 256), show q / 2 * (2 / q) = 1 by
      field_simp [hq.ne'], Real.rpow_one] at h
  exact ⟨h₁, hTail, by change 16 * (K * η + η ^ (2 / q)) ≤ c / 8; linarith only [hTerm, hPow],
    by
      change T * η ≤ θ₀
      simpa only [mul_comm T η] using (le_div_iff₀ hT).mp h₅⟩

/-- Appendix D.4, conditional only on the clipped estimate from Appendix D.3
and the fixed-diagonal instance of the Gaussian covariance estimate. -/
theorem transitionRectangleComparison_of_clipped_and_covariance
    {a c q κ m D K θ₀ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3)
    (hκ : 0 < κ) (hD : 0 < D) (hK : 0 ≤ K) (hθ : 0 < θ₀)
    (hm : (9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|) + 1 ≤ m)
    (hClipped : TransitionClippedComparisonInput.{0} a (c / 2) (2 * κ) m D θ₀)
    (hCov : TransitionBandCovarianceInput a (c / 2) K) :
    ∃ C > 0, ∃ η₀ > 0, TransitionRectangleComparisonInput.{u} a c q C η₀ := by
  have hq₀ : 0 < q := by linarith
  obtain ⟨η₀, hη₀, hBudget⟩ := transition_smallness_budget hc hq₀ hκ hθ
  let A := K * 64 * (2 * κ ^ (2 - q))
  let B := K * 64
  let L := D * (16 * κ ^ (3 - q) + 1)
  let P := (1 + L) * Real.exp A
  let E := (A + L) * Real.exp A
  let Ctail := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
  let t := max (B + 6 * Real.exp (3 / 2)) (Ctail / (c / 2048))
  let C := E + (P + 1) * (transitionDiscardWeightConstant t * κ ^ (-q))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have ht : 0 ≤ t := (by positivity : 0 ≤ B + 6 * Real.exp (3 / 2)).trans (le_max_left _ _)
  have hW : 0 ≤ transitionDiscardWeightConstant t := by
    unfold transitionDiscardWeightConstant
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))) (Real.exp_nonneg _)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, η₀, hη₀, ?_⟩
  intro Ω inst μ instμ n d X h hGap hMom x hx hDim I b hI hb hη₀'
  let η := transitionRectangleRate n d q (transitionAverageEnvelopeMoment μ X q) x
  let z := 1 + x
  let H := transitionLogScale n d x
  let v := κ * z / H
  let Y := normalizedObservationArray X
  let F := h.gaussianFactor
  let Q := transitionRectangle I b
  let ρ := κ ^ (-q) * η
  let laws := transitionNormalizedRowLaw μ X
  letI (i : Fin n) : IsProbabilityMeasure (laws i) :=
    isProbabilityMeasure_map (h.transitionNormalizedRow_measurable i).aemeasurable
  have hn : 0 < n := by have := h.sampleSize; omega
  have hz : 0 < z := by dsimp [z]; linarith
  have hH : 0 < H := hz.trans_le (transitionLogScale_lower_bounds hn h.dimension hx).2.1
  have hv : 0 < v := div_pos (mul_pos hκ hz) hH
  have hη : 0 ≤ η := (inv_nonneg.mpr (Nat.cast_nonneg n)).trans
    (h.transitionRectangleRate_ge_inv_sample hq.le hq₃ hx hMom)
  obtain ⟨hη₁, hρ, hδ, hβ⟩ := hBudget hη hη₀'
  have hρ₁ : ρ ≤ 1 := hρ.trans (by norm_num)
  have hPow : η ^ (2 / q) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hη hη₁ (by positivity : 0 ≤ 2 / q)
  have hN (mask : Fin n → Bool) : 0 ≤ exceptionalCount mask :=
    Finset.sum_nonneg fun i _ => by cases mask i <;> simp
  have hF : F * F.transpose = correlation μ X := h.gaussianFactor_covariance
  have hFdiag (j : Fin d) : (F * F.transpose) j j = 1 := by rw [hF, h.correlation_diagonal]
  have hFgap : transitionTwoSidedGap (F * F.transpose) (c / 2) := by
    rw [hF]
    intro j k hjk
    exact (hGap j k hjk).trans (by linarith)
  have hCovBudget (mask : Fin n → Bool) {G : Matrix (Fin d) (Fin d) ℝ}
      (hDist : z ^ 2 * matrixMaxEntryNorm (G * G.transpose - correlation μ X) ≤
        64 * (2 * κ ^ (2 - q) * η + exceptionalCount mask * η ^ (2 / q))) :
      K * (1 + x) ^ 2 * matrixMaxEntryNorm (G * G.transpose - F * F.transpose) ≤
        A * η + B * exceptionalCount mask * η ^ (2 / q) := by
    rw [hF, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hDist hK).trans_eq ?_
    dsimp only [A, B]
    ring
  have hMean : (∑ i, μ.real {ω | v < ‖Y i ω‖}) ≤ ρ := by
    let Rq := transitionNormalizedMomentSum μ X q
    have hRq : 0 ≤ Rq := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hCount := (transitionRestoration_cutoff_scales hRq hH hz hκ hq₀.ne').1
    have hηEq : η = Rq * (H / z) ^ q :=
      transitionRectangleRate_eq_normalizedMomentSum μ X hn h.dimension hq₀ hx
    calc
      _ ≤ ∑ i, (∫ ω, ‖Y i ω‖ ^ q ∂μ) * v ^ (-q) := Finset.sum_le_sum fun i _ =>
        discardedEnvelopeProbability_le hv hq₀ (h.transitionNormalizedRow_moment_integrable hMom i) le_rfl
      _ = Rq * v ^ (-q) := (Finset.sum_mul _ _ _).symm
      _ = ρ := by change Rq * v ^ (-q) = κ ^ (-q) * η; rw [hηEq]; exact hCount
  have hRetained (mask : Fin n → Bool) (hNc : exceptionalCount mask ≤ (c / 2048) * x ^ 2)
      (b' : TransitionFace d → ℝ) (hb' : ∀ f ∈ I, |b' f - x| ≤ (c / 512) * x) :=
    h.transitionRetained_relative_of_clippedInput hc hc₁ hq hq₃ hκ hD.le hx hDim hm hGap hMom hClipped
      mask hNc I b' hI hb' hρ hδ hβ
  have hLog (b' : TransitionFace d → ℝ) (hb' : ∀ f ∈ I, |b' f - x| ≤ (c / 512) * x)
      (G : Matrix (Fin d) (Fin d) ℝ)
      (hG : ∀ j, (G * G.transpose) j j = 1) (hGgap : transitionTwoSidedGap (G * G.transpose) (c / 2)) :=
    hCov F G hFdiag hG hFgap hGgap hx hDim I b' hI (fun f hf =>
      (hb' f hf).trans (by nlinarith only [mul_nonneg hc.le (zero_le_one.trans hx)]))
  have hPositive (b' : TransitionFace d → ℝ) (hb' : ∀ f ∈ I, |b' f - x| ≤ (c / 512) * x) :
      0 < gaussianExitProbability (gaussianLaw F) (transitionRectangle I b') := by
    refine (Real.exp_pos _).trans_le (transitionRectangle_gaussianExit_exp_floor F hFdiag hI hx ?_)
    intro f hf
    have hcx := mul_le_mul_of_nonneg_right hc₁ (zero_le_one.trans hx)
    nlinarith only [(abs_le.mp (hb' f hf)).2, hcx, hx]
  have hCompare := transition_rectangle_relative_of_retained_comparisons hn
    h.transitionNormalizedRow_measurable h.transitionNormalizedRow_independent F hFdiag hx hc hc₁
    (T := v) hρ₁ hMean (ε := E * η) (K := P) (s := B) (by positivity) hP hB I b hI hb
  have hZero (mask : Fin n → Bool) (hZero : exceptionalCount mask = 0) :
      |exitProbability (conditionalGoodProductLaw laws v) (selfNormalizedSum (rawRetainedEnvelope mask)) Q /
        gaussianExitProbability (gaussianLaw F) Q - 1| ≤ E * η := by
    have hNc : exceptionalCount mask ≤ (c / 2048) * x ^ 2 := by rw [hZero]; positivity
    have hb' (f : TransitionFace d) (hf : f ∈ I) : |b f - x| ≤ (c / 512) * x := by
      exact (show |b f - x| ≤ (c / 1024) * x from hb f hf).trans
        (by nlinarith only [mul_nonneg hc.le (zero_le_one.trans hx)])
    obtain ⟨G, _, hG, hGgap, hDiff, hpG, hClip⟩ := hRetained mask hNc b hb'
    have hCost := (hLog b hb' G hG hGgap).trans (hCovBudget mask hDiff)
    rw [hZero, mul_zero, zero_mul, add_zero] at hCost
    exact transition_compose_clipped_relative (hPositive b hb') hpG hη hη₁ hA hL.le hCost hClip
  have hFew (mask : Fin n → Bool) (_ : 0 < exceptionalCount mask)
      (hNc : exceptionalCount mask ≤ (c / 2048) * x ^ 2) :
      let Q' := transitionRectangle I (fun f => Real.sqrt (b f ^ 2 - exceptionalCount mask))
      exitProbability (conditionalGoodProductLaw laws v) (selfNormalizedSum (rawRetainedEnvelope mask)) Q' ≤
        P * gaussianExitProbability (gaussianLaw F) Q' * Real.exp (B * exceptionalCount mask) := by
    let b' (f : TransitionFace d) := Real.sqrt (b f ^ 2 - exceptionalCount mask)
    have hb' (f : TransitionFace d) (hf : f ∈ I) : |b' f - x| ≤ (c / 512) * x :=
      (transition_lowered_threshold_bounds hc₁ (zero_lt_one.trans_le hx) (hb f hf) (hN mask) hNc).2.2.2.2
    obtain ⟨G, _, hG, hGgap, hDiff, hpG, hClip⟩ := hRetained mask hNc b' hb'
    have hCost := (hLog b' hb' G hG hGgap).trans (hCovBudget mask hDiff)
    have hCost' := hCost.trans (add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hη₁ hA)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow (mul_nonneg hB (hN mask))))
    exact transition_compose_clipped_upper (hPositive b' hb') hpG hη₁ hL.le hCost' hClip
  have hResult := hCompare hZero hFew
  change |exitProbability μ (selfNormalizedSum Y) Q / gaussianExitProbability (gaussianLaw F) Q - 1| ≤
    E * η + (P + 1) * (transitionDiscardWeightConstant t * ρ) at hResult
  change |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability (gaussianLaw F) Q - 1| ≤ C * η
  rw [selfNormalizedSum_normalizedObservationArray hn X] at hResult
  exact hResult.trans_eq (by dsimp only [C, ρ]; ring)

/-- The quantifier order of Theorem 2.12 follows from clipped and covariance
estimates with dimension-independent constants. -/
theorem transitionRectangleTheorem_of_clipped_and_covariance
    (hClipped : ∀ {a c m : ℝ}, 0 < a → 0 < c → c ≤ 1 → 0 < m →
      ∃ ε D θ₀ : ℝ, 0 < ε ∧ 0 < D ∧ 0 < θ₀ ∧ TransitionClippedComparisonInput.{0} a c ε m D θ₀)
    (hCov : ∀ {a c : ℝ}, 0 < a → 0 < c → c ≤ 1 → ∃ K > 0, TransitionBandCovarianceInput a c K) :
    TransitionRectangleTheorem.{u} := by
  intro a c q ha hc hc₁ hq hq₃
  let m := (9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hc₂ : c / 2 ≤ 1 := by linarith
  obtain ⟨ε, D, θ₀, hε, hD, hθ, hClip⟩ := hClipped ha (half_pos hc) hc₂ hm
  obtain ⟨K, hK, hBand⟩ := hCov ha (half_pos hc) hc₂
  have hClip' : TransitionClippedComparisonInput.{0} a (c / 2) (2 * (ε / 2)) m D θ₀ := by
    rw [show 2 * (ε / 2) = ε by ring]
    exact hClip
  obtain ⟨C, hC, η₀, hη₀, hComparison⟩ := transitionRectangleComparison_of_clipped_and_covariance
    hc hc₁ hq hq₃ (half_pos hε) hD hK.le hθ (le_refl m) hClip' hBand
  exact ⟨C, η₀, hC, hη₀, hComparison⟩

end

end ModerateDeviations
