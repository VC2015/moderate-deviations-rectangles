import ModerateDeviations.TransitionClippedSaturatedAverage
import ModerateDeviations.TransitionClippedScale

/-! Numeric rate substitutions for the averaged saturated comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- The manuscript's scales supply the four averaged budgets. The target
covariance allowance includes a term of the same size as the identity
fraction used to regularize the baseline. -/
theorem transitionClippedSaturatedBudgets_of_clipping_scales
    {H z β ε M D K : ℝ}
    (hH : 1 ≤ H) (hz : 0 < z) (hβ : 0 ≤ β) (hε : 0 < ε) (hK : 0 ≤ K)
    (hzH : z^2 ≤ 4*H) :
    let θ := β*(H/z)^3
    let v := ε*z/H
    θ ≤ 1 →
    M ≤ β/v^2 →
    D ≤ K*(β/v + θ/z^2) →
    TransitionClippedSaturatedBudgets θ
      (64 + 4/ε^2 + 64*(1 + 4*ε) + K*(16/ε+1)) z v β M D := by
  intro θ v hθ₁ hM hD
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  obtain ⟨_, _, _, _, _, hCov, hMean, hBlock⟩ :=
    transitionClipped_conditional_scales hH hz hβ hε (le_refl (0 : ℝ)) hzH hθ₁
  have hSix : z^6 ≤ 64*H^3 := by
    have h := pow_le_pow_left₀ (sq_nonneg z) hzH 3
    nlinarith only [h]
  have hRows : β*z^3 ≤ 64*θ := by
    have hE : β*z^3 = θ*(z^6/H^3) := by
      dsimp only [θ]
      field_simp [hH₀.ne', hz.ne']
      ring
    rw [hE]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hSix) hθ).trans_eq (by ring)
  have hMean' : z*M ≤ (4/ε^2)*θ := by
    exact (mul_le_mul_of_nonneg_left hM hz.le).trans (hMean.trans_eq (by ring))
  have hTarget : z^2*D ≤ (K*(16/ε+1))*θ := by
    have hEq : z^2*(K*(β/v+θ/z^2)) = K*(z^2*(β/v)+θ) := by
      field_simp [hz.ne']
      ring
    calc
      _ ≤ z^2*(K*(β/v+θ/z^2)) := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      _ = K*(z^2*(β/v)+θ) := hEq
      _ ≤ K*(16*θ/ε+θ) := mul_le_mul_of_nonneg_left (add_le_add_right hCov _) hK
      _ = _ := by ring
  let L := 64 + 4/ε^2 + 64*(1 + 4*ε) + K*(16/ε+1)
  have h1 : 64 ≤ L := by
    dsimp only [L]
    have : 0 ≤ 4/ε^2 := by positivity
    have : 0 ≤ 64*(1+4*ε) := by positivity
    have : 0 ≤ K*(16/ε+1) := by positivity
    linarith
  have h2 : 4/ε^2 ≤ L := by
    dsimp only [L]
    have : 0 ≤ K*(16/ε+1) := by positivity
    have : 0 ≤ 64*(1+4*ε) := by positivity
    linarith
  have h3 : 64*(1+4*ε) ≤ L := by
    dsimp only [L]
    have : 0 ≤ K*(16/ε+1) := by positivity
    have : 0 ≤ 4/ε^2 := by positivity
    linarith
  have h4 : K*(16/ε+1) ≤ L := by
    dsimp only [L]
    have : 0 ≤ 64*(1+4*ε) := by positivity
    have : 0 ≤ 4/ε^2 := by positivity
    linarith
  exact ⟨hRows.trans (mul_le_mul_of_nonneg_right h1 hθ),
    hMean'.trans (mul_le_mul_of_nonneg_right h2 hθ),
    hBlock.trans (mul_le_mul_of_nonneg_right h3 hθ),
    hTarget.trans (mul_le_mul_of_nonneg_right h4 hθ)⟩

/-- The first-block aggregate mean has no larger maximum norm than the
sum of the individual clipped row mean norms. -/
theorem transitionClippedSaturatedMean_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) (Y : Fin n → Ω → Vector d) :
    ‖transitionClippedSaturatedMean μ Y‖ ≤
      ∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖ := by
  let m (i : Fin n) (j : Fin d) := ∫ ω, Y i ω j ∂μ
  have hSum : 0 ≤ ∑ i, ‖m i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hSum).mpr
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [transitionClippedSaturatedMean, Fin.append_left, Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => norm_le_pi_norm (m i) k)
  · have hZero : transitionClippedSaturatedMean μ Y (Fin.natAdd d k) = 0 := by
      simp only [transitionClippedSaturatedMean, Fin.append_right, Pi.zero_apply]
    rw [hZero, norm_zero]
    exact hSum

/-- One normalized second moment forces a strictly positive aggregate third
moment budget. In particular the regularizing fraction can be positive. -/
theorem transitionClipped_thirdBudget_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {v β : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hThird : (∑ i, ∫ ω, ‖Y i ω‖^3 ∂μ) ≤ β) (j : Fin d)
    (hSecond : (∑ i, ∫ ω, Y i ω j^2 ∂μ) = 1) : 0 < β := by
  by_contra! hβ
  have hZero (i : Fin n) : (∫ ω, ‖Y i ω‖^3 ∂μ) = 0 := by
    have hTerm (l : Fin n) : 0 ≤ (∫ ω, ‖Y l ω‖^3 ∂μ) := integral_nonneg (fun _ => by positivity)
    exact le_antisymm ((Finset.single_le_sum (fun k _ => hTerm k) (Finset.mem_univ i)).trans
      (hThird.trans hβ)) (hTerm i)
  have hRow (i : Fin n) : (∫ ω, Y i ω j^2 ∂μ) = 0 := by
    have hInt : Integrable (fun ω => ‖Y i ω‖^3) μ :=
      (integrable_const (v^3)).mono' ((hY i).norm.pow_const 3).aestronglyMeasurable
        ((hBound i).mono fun ω hω => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) hω 3)
    have hAe := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hInt).mp (hZero i)
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hAe] with ω hω
        change ‖Y i ω‖^3 = 0 at hω
        rw [norm_eq_zero.mp (pow_eq_zero hω)]
        simp
      _ = _ := by simp
  simp only [hRow, Finset.sum_const_zero] at hSecond
  exact zero_ne_one hSecond

end

end ModerateDeviations
