import ModerateDeviations.TransitionClippedProof

/-! Restoring the two fixed scaling constants in Appendix D.3. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

universe u

noncomputable section

/-- The clipped relative bound with arbitrary fixed constants in the
logarithmic scale and aggregate row mean assumptions of Appendix D.3. -/
theorem transitionClippedComparison_general_proved {a c m C₀ C₂ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hm : 0 < m)
    (hC₀ : 0 < C₀) (_hC₂ : 0 ≤ C₂) :
    ∃ ε C θ₀ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < θ₀ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} {Y : Fin n → Ω → Vector d},
      0 < n → 0 < d → (∀ i, Measurable (Y i)) → iIndepFun Y μ →
      ∀ {x H β : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 →
      1 ≤ H → transitionLogScale n d x ≤ C₀ * H →
      let z := 1 + x
      let v := ε * z / H
      (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v) →
      (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ β →
      (∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖) ≤ C₂ * β / v ^ 2 →
      β * (H / z) ^ 3 ≤ θ₀ →
      ∀ (F : Matrix (Fin d) (Fin d) ℝ),
      F * F.transpose = transitionRawSecondMoment μ Y →
      (∀ j, (F * F.transpose) j j = 1) → transitionTwoSidedGap (F * F.transpose) c →
      ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ), I.Nonempty →
      (∀ f ∈ I, |b f - x| ≤ (c / 192) * x) →
      let Q := transitionRectangle I b
      let p := gaussianExitProbability (gaussianLaw F) Q
      |exitProbability μ (selfNormalizedSum Y) Q / p - 1| ≤
        C * (β * (H / z) ^ 3 + Real.exp (-(m * H)) / p) := by
  let A := max 1 C₀
  have hA : 1 ≤ A := le_max_left _ _
  have hAp := hC₀.trans_le (show C₀ ≤ A from le_max_right _ _)
  obtain ⟨e, D, τ, he, hD, hτ, hClipped⟩ := transitionClippedComparisonInput_proved.{u}
    ha hc hc₁ (div_pos hm hAp)
  let B := max 1 C₂
  let K := B * A ^ 3
  have hB : 1 ≤ B := le_max_left _ _
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hA)
  have hKp := zero_lt_one.trans_le hK
  refine ⟨e / A, D * K, τ / K, div_pos he hAp, mul_pos hD hKp, div_pos hτ hKp, ?_⟩
  intro Ω _ μ _ n d Y hn hd hY hInd x H β hx hDim hH hLog z v hBound hThird hMean hSmall F hRaw hDiag
    hGap I b hI hb Q p
  have hβ : 0 ≤ β := (Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => by positivity))).trans hThird
  have hH' : 1 ≤ A * H := one_le_mul_of_one_le_of_one_le hA hH
  have hLog' := hLog.trans (mul_le_mul_of_nonneg_right (show C₀ ≤ A from le_max_right _ _)
    (zero_le_one.trans hH))
  have hV : e * (1 + x) / (A * H) = v := by dsimp only [v, z]; rw [div_mul_eq_div_div, div_mul_eq_mul_div]
  have hBudget : (B * β) * (A * H / z) ^ 3 = K * (β * (H / z) ^ 3) := by
    rw [mul_div_assoc, mul_pow]
    dsimp only [K]
    ring
  have hBthird : (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ B * β :=
    hThird.trans (le_mul_of_one_le_left hβ hB)
  have hBmean : (∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖) ≤ (B * β) / v ^ 2 :=
    hMean.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ) (sq_nonneg _))
  have hKsmall : (B * β) * (A * H / z) ^ 3 ≤ τ := by
    rw [hBudget]
    exact (mul_le_mul_of_nonneg_left hSmall hKp.le).trans_eq (mul_div_cancel₀ τ hKp.ne')
  have hRes := hClipped (Y := Y) hn hd hY hInd hx hDim hH' hLog'
    (by simpa only [hV] using hBound) hBthird (by simpa only [hV] using hBmean) hKsmall F hRaw hDiag hGap I b hI hb
  change |exitProbability μ (selfNormalizedSum Y) Q / p - 1| ≤
    D * ((B * β) * (A * H / z) ^ 3 + Real.exp (-((m / A) * (A * H))) / p) at hRes
  have hmH : (m / A) * (A * H) = m * H := by rw [← mul_assoc, div_mul_cancel₀ _ hAp.ne']
  rw [hBudget, hmH] at hRes
  have hTail : 0 ≤ Real.exp (-(m * H)) / p := div_nonneg (Real.exp_nonneg _) measureReal_nonneg
  refine hRes.trans ?_
  calc
    _ ≤ D * (K * (β * (H / z) ^ 3) + K * (Real.exp (-(m * H)) / p)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left hTail hK) _) hD.le
    _ = _ := by ring

end

end ModerateDeviations
