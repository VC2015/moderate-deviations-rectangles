import ModerateDeviations.ContrastConcentration
import Mathlib.Data.Real.StarOrdered

/-! Appendix B's squared contrast bounds for bounded coordinate envelopes. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

private theorem Observations.ae_abs_sampleContrast_le (h : Observations μ X)
    {B : ℝ} (hB : 0 ≤ B) (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (v : Fin d × Fin d) (i : Fin n) : ∀ᵐ ω ∂μ, |sampleContrast v (X i ω)| ≤ 2 * B := by
  have H := h.boundedIndependent hB hEnvelope
  filter_upwards [H.abs_coordinate_le i v.1, H.abs_coordinate_le i v.2] with ω h₁ h₂
  unfold sampleContrast
  split_ifs
  · linarith only [h₁, hB]
  · exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])
  · exact (abs_sub_le _ 0 _).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith only [h₁, h₂])

private theorem Observations.sampleContrastStdDev_le (h : Observations μ X)
    {B : ℝ} (hB : 0 ≤ B) (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (v : Fin d × Fin d) : Real.sqrt (sampleContrastVariance (correlation μ X) v) ≤ 2 * B := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.sampleSize; omega)
  have hV : sampleContrastVariance (correlation μ X) v ≤ (2 * B) ^ 2 := by
    rw [h.sampleContrastVariance_eq, div_le_iff₀ hn]
    calc
      _ ≤ ∑ _ : Fin n, (2 * B) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hp := h.sampleContrast_memLp v i
        have hint : Integrable (fun ω => sampleContrast v (X i ω) ^ 2) μ := by
          simpa only [pow_two] using hp.integrable_mul hp
        have hm := integral_mono_ae hint (integrable_const ((2 * B) ^ 2)) (by
          filter_upwards [h.ae_abs_sampleContrast_le hB hEnvelope v i] with ω hω
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2)
        simpa using hm
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  exact (Real.sqrt_le_sqrt hV).trans_eq (Real.sqrt_sq (by positivity))

private theorem boundedSignedContrastRadius_rescale {B σ t : ℝ} {n : ℕ}
    (hσ : 0 < σ) (ht : 0 ≤ t) (hn : 0 < (n : ℝ)) :
    let r := Real.sqrt (t / (n : ℝ))
    boundedSignedContrastRadius (2 * B / σ) n t * σ ^ 2 =
      4 * B * σ * r + 8 * B ^ 2 * r ^ 2 + (2 * σ * r + 4 * B * r ^ 2) ^ 2 := by
  let r := Real.sqrt (t / (n : ℝ))
  let s := Real.sqrt (n : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have hsSq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn.le
  have hr : r = Real.sqrt t / s := Real.sqrt_div ht _
  have hrSq : r ^ 2 = t / (n : ℝ) := Real.sq_sqrt (div_nonneg ht hn.le)
  have hQ : empiricalSecondMomentRadius (2 * B / σ) n t * σ ^ 2 =
      4 * B * σ * r + 8 * B ^ 2 * r ^ 2 := by
    change (Real.sqrt t * (2 * (2 * B / σ * s)) + t * (2 * (2 * B / σ) ^ 2)) /
      (n : ℝ) * σ ^ 2 = _
    rw [hrSq, hr, ← hsSq]
    field_simp [hσ.ne', hs.ne']
    ring
  have hM : (ordinarySumRadius (2 * B / σ) n t / s) * σ = 2 * σ * r + 4 * B * r ^ 2 := by
    change (Real.sqrt t * (2 * s) + t * (2 * (2 * B / σ))) / s / s * σ = _
    rw [hrSq, hr, ← hsSq]
    field_simp [hσ.ne', hs.ne']
    ring
  change (empiricalSecondMomentRadius (2 * B / σ) n t +
    (ordinarySumRadius (2 * B / σ) n t / s) ^ 2) * σ ^ 2 = _
  rw [add_mul, hQ, ← mul_pow, hM]

/-- A single probability bound for both empirical covariances and all
coordinate, sum, and difference contrasts. This uses only an envelope on the
original coordinates and stays valid when a contrast variance vanishes. -/
theorem Observations.multiplier_sampleContrast_tail_coordinate_envelope (h : Observations μ X)
    {B u : ℝ} (hB : 0 ≤ B) (hu : 1 ≤ u) (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    let δ := Real.sqrt (signedContrastLogScale d u / (n : ℝ))
    μ.real {ω | ¬ ∀ (centered : Bool) v,
      |sampleContrastVariance (covariance (multiplierLaw centered false (fun i => X i ω)) id) v -
        sampleContrastVariance (correlation μ X) v| ≤
      (8 * B + 304 * B ^ 2) *
        (Real.sqrt (sampleContrastVariance (correlation μ X) v) * δ + δ ^ 2)} ≤ 2 * Real.exp (-u) := by
  let L := signedContrastLogScale d u
  let t := signedContrastConfidence d u
  let δ := Real.sqrt (L / (n : ℝ))
  let r := Real.sqrt (t / (n : ℝ))
  let σ (v : Fin d × Fin d) := Real.sqrt (sampleContrastVariance (correlation μ X) v)
  let K (v : Fin d × Fin d) := 2 * B / σ v
  let A (v : Fin d × Fin d) := empiricalSecondMomentRadius (K v) n t
  let M (v : Fin d × Fin d) := (ordinarySumRadius (K v) n t / Real.sqrt (n : ℝ)) ^ 2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.sampleSize; omega)
  have ht : 0 < t := signedContrastConfidence_pos h (by linarith)
  have htL : t ≤ 2 * L := signedContrastConfidence_le h.dimension hu
  have hL₀ : 0 ≤ L := by linarith only [ht, htL]
  have hδ₀ : 0 ≤ δ := Real.sqrt_nonneg _
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hδSq : δ ^ 2 = L / (n : ℝ) := Real.sq_sqrt (div_nonneg hL₀ hn.le)
  have hrSq : r ^ 2 = t / (n : ℝ) := Real.sq_sqrt (div_nonneg ht.le hn.le)
  have hδ₁ : δ ≤ 1 := by
    change Real.sqrt (L / (n : ℝ)) ≤ 1
    have hh : L / (n : ℝ) ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using hL)
    simpa using Real.sqrt_le_sqrt hh
  have hrδSq : r ^ 2 ≤ 2 * δ ^ 2 := by
    rw [hrSq, hδSq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right htL hn.le
  have hrδ : r ≤ 2 * δ := by
    have hh : r ^ 2 ≤ (2 * δ) ^ 2 := hrδSq.trans (by nlinarith [sq_nonneg δ])
    exact (sq_le_sq₀ hr₀ (by positivity)).mp hh
  have hr₂ : r ≤ 2 := hrδ.trans (by linarith only [hδ₁])
  have hRadius (v : Fin d × Fin d) :
      (A v + M v) * sampleContrastVariance (correlation μ X) v ≤
        (8 * B + 304 * B ^ 2) * (σ v * δ + δ ^ 2) := by
    have hσ₀ : 0 ≤ σ v := Real.sqrt_nonneg _
    have hσSq : σ v ^ 2 = sampleContrastVariance (correlation μ X) v :=
      Real.sq_sqrt (h.sampleContrastVariance_nonneg v)
    rw [← hσSq]
    rcases hσ₀.eq_or_lt with hσ | hσ
    · rw [← hσ]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_add]
      positivity
    · change boundedSignedContrastRadius (2 * B / σ v) n t * σ v ^ 2 ≤ _
      rw [boundedSignedContrastRadius_rescale hσ ht.le hn]
      change 4 * B * σ v * r + 8 * B ^ 2 * r ^ 2 + (2 * σ v * r + 4 * B * r ^ 2) ^ 2 ≤ _
      have hσB := h.sampleContrastStdDev_le hB hEnvelope v
      change σ v ≤ 2 * B at hσB
      have hMean : 2 * σ v * r + 4 * B * r ^ 2 ≤ 12 * B * r := by
        have h₁ := mul_le_mul_of_nonneg_right hσB hr₀
        have h₂ : r ^ 2 ≤ 2 * r := by nlinarith [mul_le_mul_of_nonneg_right hr₂ hr₀]
        have h₃ := mul_le_mul_of_nonneg_left h₂ hB
        linarith only [h₁, h₃]
      have hMeanSq := pow_le_pow_left₀ (show 0 ≤ 2 * σ v * r + 4 * B * r ^ 2 by positivity) hMean 2
      have hLin := mul_le_mul_of_nonneg_left hrδ (show 0 ≤ 4 * B * σ v by positivity)
      have hQuad := mul_le_mul_of_nonneg_left hrδSq (show 0 ≤ B ^ 2 by positivity)
      nlinarith only [hMeanSq, hLin, hQuad, mul_nonneg (sq_nonneg B) (mul_nonneg hσ₀ hδ₀),
        mul_nonneg hB (sq_nonneg δ)]
  have hTails := h.multiplier_sampleContrast_tail_of_scalar_tails (A := A) (M := M)
    (b := 2 * Real.exp (-t)) (by positivity) (fun v hv => by
      have hs : 0 < σ v := Real.sqrt_pos.mpr hv
      apply h.scalarContrast_bernstein v hv (K := K v) (by positivity) ht
      intro i
      filter_upwards [h.ae_abs_sampleContrast_le hB hEnvelope v i] with ω hω
      change |sampleContrast v (X i ω) / σ v| ≤ 2 * B / σ v
      rw [abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right hω hs.le)
  rw [signedContrastConfidence_probability h u] at hTails
  apply (measureReal_mono ?_).trans hTails
  intro ω hBad hGood
  exact hBad (fun centered v => (hGood centered v).trans (hRadius v))

/-- Polarizing the absolute contrast bounds controls every entry of the
actual raw and centered multiplier covariances on one sample event. -/
theorem Observations.multiplier_covariance_entrywise_tail_bounded (h : Observations μ X)
    {B u : ℝ} (hB : 0 ≤ B) (hu : 1 ≤ u) (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    let δ := Real.sqrt (signedContrastLogScale d u / (n : ℝ))
    let η := (8 * B + 304 * B ^ 2) * (2 * B + 1) * δ
    μ.real {ω | ¬ ∀ (centered : Bool) (j k : Fin d),
      |covariance (multiplierLaw centered false (fun i => X i ω)) id j k -
        correlation μ X j k| ≤ η} ≤ 2 * Real.exp (-u) := by
  let L := signedContrastLogScale d u
  let δ := Real.sqrt (L / (n : ℝ))
  let C := 8 * B + 304 * B ^ 2
  let η := C * (2 * B + 1) * δ
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.sampleSize; omega)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ₁ : δ ≤ 1 := by
    change Real.sqrt (L / (n : ℝ)) ≤ 1
    exact (Real.sqrt_le_sqrt ((div_le_iff₀ hn).mpr (by simpa using hL))).trans_eq Real.sqrt_one
  have hδ₂ : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hC : 0 ≤ C := by unfold C; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  have hTail := h.multiplier_sampleContrast_tail_coordinate_envelope hB hu hL hEnvelope
  apply (measureReal_mono ?_).trans hTail
  intro ω hBad hGood
  apply hBad
  intro centered j k
  let S := covariance (multiplierLaw centered false (fun i => X i ω)) id
  let R := correlation μ X
  have hSymS (i l : Fin d) : S l i = S i l :=
    congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i l) (covariance_transpose _ _)
  have hSymR (i l : Fin d) : R l i = R i l :=
    congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i l) (covariance_transpose _ _)
  have hContrast (v : Fin d × Fin d) : |sampleContrastVariance S v - sampleContrastVariance R v| ≤ η := by
    refine (hGood centered v).trans ?_
    change C * (Real.sqrt (sampleContrastVariance R v) * δ + δ ^ 2) ≤ η
    rw [show η = C * (2 * B * δ + δ) by unfold η; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (h.sampleContrastStdDev_le hB hEnvelope v) hδ) hδ₂) hC
  have hOff (i l : Fin d) (hil : i < l) : |S i l - R i l| ≤ η := by
    have hPlus := hContrast (i, l)
    have hMinus := hContrast (l, i)
    simp only [sampleContrastVariance, hil.ne, hil, Prod.fst, Prod.snd, if_false, if_true,
      signedPairVariance, one_mul, hSymS i l, hSymR i l] at hPlus
    simp only [sampleContrastVariance, hil.ne', not_lt_of_ge hil.le, Prod.fst, Prod.snd,
      if_false, signedPairVariance, neg_one_mul, hSymS i l, hSymR i l] at hMinus
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hPlus
    obtain ⟨hm₁, hm₂⟩ := abs_le.mp hMinus
    exact abs_le.mpr ⟨by linarith only [hp₁, hm₂, hη], by linarith only [hp₂, hm₁, hη]⟩
  change |S j k - R j k| ≤ η
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact hOff j k hjk
  · simpa only [sampleContrastVariance, if_true] using hContrast (j, j)
  · rw [hSymS k j, hSymR k j]
    exact hOff k j hkj

end

end ModerateDeviations
