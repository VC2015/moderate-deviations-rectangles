import ModerateDeviations.MixtureComparisonReduction

/-! The lower-bound argument for the clipped mixture sum in MSP (17)--(24). -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- Paley--Zygmund at half the mean, in the form used by the median argument. -/
theorem paleyZygmund_half_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hMeas : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (h₂ : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ 4 * (∫ x, (f x) ^ 2 ∂μ) *
      μ.real {x | (∫ z, f z ∂μ) / 2 ≤ f x} := by
  let m := ∫ x, f x ∂μ
  let v := ∫ x, (f x) ^ 2 ∂μ
  let A : Set Ω := {x | m / 2 ≤ f x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hMeas
  have h₁ : Integrable f μ := h₂.integrable (by norm_num)
  have hI₂ : Integrable (fun x => (f x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).mp h₂
  have hm : 0 ≤ m := integral_nonneg hf
  have hv : 0 ≤ v := integral_nonneg (fun _ => sq_nonneg _)
  have hSmall : (∫ x in Aᶜ, f x ∂μ) ≤ m / 2 := by
    calc
      _ ≤ ∫ _ in Aᶜ, m / 2 ∂μ := by
        apply integral_mono_ae h₁.restrict (integrable_const _)
        filter_upwards [ae_restrict_mem hA.compl] with x hx
        have hx' : ¬m / 2 ≤ f x := hx
        exact (lt_of_not_ge hx').le
      _ = μ.real Aᶜ * (m / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ) (s := Aᶜ)) (div_nonneg hm (by norm_num))
  have hmIn : m / 2 ≤ ∫ x in A, f x ∂μ := by
    have hAdd : (∫ x in A, f x ∂μ) + (∫ x in Aᶜ, f x ∂μ) = m := integral_add_compl hA h₁
    linarith only [hAdd, hSmall]
  have hC := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict A)
    Real.HolderConjugate.two_two (ae_of_all _ hf) (ae_of_all _ fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (show MemLp f (ENNReal.ofReal 2) (μ.restrict A) from by
      norm_num
      exact h₂.mono_measure Measure.restrict_le_self)
    (show MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict A) from memLp_const _)
  have hCS : (∫ x in A, f x ∂μ) ≤ Real.sqrt (∫ x in A, (f x) ^ 2 ∂μ) * Real.sqrt (μ.real A) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hC
    simpa only [mul_one, Real.rpow_two, Real.one_rpow, one_pow, setIntegral_const, smul_eq_mul, mul_one] using hC
  have hVar : (∫ x in A, (f x) ^ 2 ∂μ) ≤ v := by
    have hAdd := integral_add_compl hA hI₂
    have hRest : 0 ≤ ∫ x in Aᶜ, (f x) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    change _ + _ = v at hAdd
    linarith only [hAdd, hRest]
  have hProduct := hmIn.trans (hCS.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVar) (Real.sqrt_nonneg _)))
  have hSquare := pow_le_pow_left₀ (div_nonneg hm (by norm_num)) hProduct 2
  rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt measureReal_nonneg] at hSquare
  change m ^ 2 ≤ 4 * v * μ.real A
  nlinarith only [hSquare]

/-- The lower bound on the original clipped second moment, the L² mixture
transfer, and the bounded iid L¹/L² inequality imply the lower mixture tail
in MSP (24). The constants allow any valid L² comparison coefficient. -/
theorem clipped_mixture_tail_lower_of_moments {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {F : Ω → ℝ} {G : Ω' → ℝ}
    (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x) (hG₂ : MemLp G 2 ν)
    {M C A L : ℝ} (hM : 0 < M) (hC : 0 < C) (hA : 0 < A)
    (hLow : M ^ 2 / 4 ≤ ∫ x, (F x) ^ 2 ∂μ)
    (hTransfer : (∫ x, (F x) ^ 2 ∂μ) ≤ C ^ 2 * (∫ x, (G x) ^ 2 ∂ν))
    (hL₁ : A * Real.sqrt (∫ x, (G x) ^ 2 ∂ν) - L ≤ ∫ x, G x ∂ν)
    (hL : L ≤ A * M / (4 * C)) :
    A ^ 2 / 16 ≤ ν.real {x | A * M / (8 * C) ≤ G x} := by
  let q := ∫ x, (G x) ^ 2 ∂ν
  let m := ∫ x, G x ∂ν
  have hq₀ : 0 ≤ q := integral_nonneg (fun _ => sq_nonneg _)
  have hS : M / (2 * C) ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    have hBound : M ^ 2 / 4 ≤ C ^ 2 * q := hLow.trans hTransfer
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hC))).mpr
    nlinarith only [hBound]
  have hqp : 0 < q := Real.sqrt_pos.mp ((div_pos hM (mul_pos (by norm_num) hC)).trans_le hS)
  have hLhalf : L ≤ (A / 2) * Real.sqrt q := by
    exact hL.trans (by
      calc
        _ = (A / 2) * (M / (2 * C)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS (div_nonneg hA.le (by norm_num : (0 : ℝ) ≤ 2)))
  have hMhalf : (A / 2) * Real.sqrt q ≤ m := by
    change A * Real.sqrt q - L ≤ m at hL₁
    linarith only [hL₁, hLhalf]
  have ht : A * M / (8 * C) ≤ m / 2 := by
    have h := mul_le_mul_of_nonneg_left hS (div_nonneg hA.le (by norm_num : (0 : ℝ) ≤ 2))
    calc
      _ = ((A / 2) * (M / (2 * C))) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (h.trans hMhalf) (by norm_num)
  have hMoment := paleyZygmund_half_mean_sq_le hGm hG hG₂
  change m ^ 2 ≤ 4 * q * ν.real {x | m / 2 ≤ G x} at hMoment
  have hSq := pow_le_pow_left₀ (mul_nonneg (div_nonneg hA.le (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg q)) hMhalf 2
  rw [mul_pow, Real.sq_sqrt hq₀] at hSq
  have hProb : A ^ 2 / 16 ≤ ν.real {x | m / 2 ≤ G x} := by
    have hh : q * (A ^ 2 / 16) ≤ q * ν.real {x | m / 2 ≤ G x} := by
      have h := hSq.trans hMoment
      nlinarith only [h]
    exact le_of_mul_le_mul_left hh hqp
  exact hProb.trans (measureReal_mono (fun x hx => ht.trans (show m / 2 ≤ G x from hx)))

end

end ModerateDeviations
