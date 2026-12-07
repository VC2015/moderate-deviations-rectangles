import ModerateDeviations.OrliczClipping
import Mathlib.Probability.Moments.Basic

/-! The raw hard truncation and discarded moments in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- Retain an observation coordinate at or below the cutoff. -/
def multiplierHardTruncate (τ x : ℝ) : ℝ := if |x| ≤ τ then x else 0

/-- The omitted coordinate itself, as used when restoring the raw multipliers. -/
def multiplierHardResidual (τ x : ℝ) : ℝ := x - multiplierHardTruncate τ x

theorem measurable_multiplierHardTruncate (τ : ℝ) : Measurable (multiplierHardTruncate τ) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const

theorem measurable_multiplierHardResidual (τ : ℝ) : Measurable (multiplierHardResidual τ) :=
  measurable_id.sub (measurable_multiplierHardTruncate τ)

theorem abs_multiplierHardTruncate_le {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |multiplierHardTruncate τ x| ≤ τ := by
  unfold multiplierHardTruncate
  split_ifs with hx
  · exact hx
  · simpa only [abs_zero] using hτ

theorem multiplierHardTruncate_sq_add_residual_sq (τ x : ℝ) :
    multiplierHardTruncate τ x ^ 2 + multiplierHardResidual τ x ^ 2 = x ^ 2 := by
  by_cases hx : |x| ≤ τ <;> simp [multiplierHardTruncate, multiplierHardResidual, hx]

/-- The Laplace parameter for the discarded magnitudes at cutoff `τ`. -/
def multiplierTruncationTilt (K γ τ : ℝ) : ℝ := τ ^ (γ - 1) / (2 * K ^ γ)

theorem multiplierTruncationTilt_pos {K γ τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    0 < multiplierTruncationTilt K γ τ := by
  unfold multiplierTruncationTilt
  positivity

theorem multiplierTruncationTilt_at_cutoff {K γ a : ℝ} (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    multiplierTruncationTilt K γ (orliczClipThreshold K γ a) = a ^ (1 - 1 / γ) / (2 * K) := by
  have hγp := zero_lt_one.trans_le hγ
  have he : (1 / γ) * (γ - 1) = 1 - 1 / γ := by field_simp [hγp.ne']
  unfold multiplierTruncationTilt orliczClipThreshold
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
    Real.rpow_sub_one hK.ne', he]
  field_simp [hK.ne', (Real.rpow_pos_of_pos hK γ).ne']
  ring

private theorem exp_half_multiplierCutoff_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(16 * dimensionLog n / 2)) ≤ ((n : ℝ) ^ 8)⁻¹ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos := zero_lt_one.trans_le hnR
  have he : 16 * dimensionLog n / 2 = ((8 : ℕ) : ℝ) * dimensionLog n := by
    norm_num
    ring
  rw [he, Real.exp_neg, Real.exp_nat_mul, dimensionLog, Real.exp_log (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hnPos.le
    (le_mul_of_one_le_left hnPos.le (Real.one_le_exp (by norm_num))) 8)

private theorem weibullEnergy_ge_cutoff {K γ a x : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hx : orliczClipThreshold K γ a ≤ |x|) :
    a ≤ weibullEnergy K γ x := by
  have hτ : 0 ≤ orliczClipThreshold K γ a := orliczClipThreshold_nonneg hK.le ha
  have hScale : orliczClipThreshold K γ a / K = a ^ (1 / γ) := by
    unfold orliczClipThreshold
    rw [mul_div_cancel_left₀ _ hK.ne']
  have hpow := Real.rpow_le_rpow (div_nonneg hτ hK.le)
    (div_le_div_of_nonneg_right hx hK.le) (zero_le_one.trans hγ)
  rwa [hScale, one_div, Real.rpow_inv_rpow ha (zero_lt_one.trans_le hγ).ne'] at hpow

private theorem hardTruncationTilt_mul_abs_le {K γ τ x : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (hτ : 0 ≤ τ) (hx : τ < |x|) :
    multiplierTruncationTilt K γ τ * |x| ≤ weibullEnergy K γ x / 2 := by
  have hxPos : 0 < |x| := hτ.trans_lt hx
  have hpow := Real.rpow_le_rpow hτ hx.le (sub_nonneg.mpr hγ)
  rw [weibullEnergy_eq_rpow_div hK.le]
  unfold multiplierTruncationTilt
  calc
    _ ≤ (|x| ^ (γ - 1) / (2 * K ^ γ)) * |x| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) hxPos.le
    _ = _ := by
      rw [Real.rpow_sub_one hxPos.ne']
      field_simp [(Real.rpow_pos_of_pos hK γ).ne', hxPos.ne']
      ring

private theorem exp_hardResidual_le {K γ a : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (x : ℝ) :
    let τ := orliczClipThreshold K γ a
    Real.exp (multiplierTruncationTilt K γ τ * |multiplierHardResidual τ x|) ≤
      1 + Real.exp (-(a / 2)) * Real.exp (weibullEnergy K γ x) := by
  let τ := orliczClipThreshold K γ a
  let s := multiplierTruncationTilt K γ τ
  have hτ : 0 ≤ τ := orliczClipThreshold_nonneg hK.le ha
  change Real.exp (s * |multiplierHardResidual τ x|) ≤ _
  by_cases hx : |x| ≤ τ
  · simp only [multiplierHardResidual, multiplierHardTruncate, if_pos hx,
      sub_self, abs_zero, mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  · have hx' : τ < |x| := lt_of_not_ge hx
    have hEnergy := weibullEnergy_ge_cutoff hK hγ ha hx'.le
    have hTilt := hardTruncationTilt_mul_abs_le hK hγ hτ hx'
    rw [multiplierHardResidual, multiplierHardTruncate, if_neg hx, sub_zero]
    calc
      _ ≤ Real.exp (weibullEnergy K γ x / 2) := Real.exp_le_exp.mpr hTilt
      _ ≤ Real.exp (-(a / 2) + weibullEnergy K γ x) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(a / 2)) * Real.exp (weibullEnergy K γ x) := Real.exp_add ..
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

private theorem sq_hardResidual_le {K γ a : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (x : ℝ) :
    multiplierHardResidual (orliczClipThreshold K γ a) x ^ 2 ≤
      (8 * Real.exp (1 / 2) * K ^ 2 * Real.exp (-(a / 2))) * Real.exp (weibullEnergy K γ x) := by
  let τ := orliczClipThreshold K γ a
  let y := |x| / K
  have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hK.le
  change multiplierHardResidual τ x ^ 2 ≤ _
  by_cases hx : |x| ≤ τ
  · simp only [multiplierHardResidual, multiplierHardTruncate, if_pos hx, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  · have hEnergy := weibullEnergy_ge_cutoff hK hγ ha (lt_of_not_ge hx).le
    have hLinear : y ≤ 1 + weibullEnergy K γ x := by
      change y ≤ 1 + y ^ γ
      by_cases h : 1 ≤ y
      · have hpow := Real.rpow_le_rpow_of_exponent_le h hγ
        rw [Real.rpow_one] at hpow
        linarith
      · linarith [Real.rpow_nonneg hy γ]
    have hSq : y ^ 2 ≤ 8 * Real.exp (y / 2) := by
      have hh := Real.pow_div_factorial_le_exp (y / 2) (by positivity : 0 ≤ y / 2) 2
      norm_num at hh
      nlinarith
    have hExp : Real.exp (y / 2) ≤
        Real.exp (1 / 2) * (Real.exp (-(a / 2)) * Real.exp (weibullEnergy K γ x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [multiplierHardResidual, multiplierHardTruncate, if_neg hx, sub_zero]
    calc
      _ = y ^ 2 * K ^ 2 := by
        dsimp only [y]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hK.ne'), sq_abs]
      _ ≤ (8 * Real.exp (y / 2)) * K ^ 2 := mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 8))
        (sq_nonneg _)).trans_eq (by ring)

namespace OrliczMomentBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {K γ a : ℝ}

theorem integrable_exp_multiplierHardResidual [IsFiniteMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    let τ := orliczClipThreshold K γ a
    Integrable (fun ω => Real.exp (multiplierTruncationTilt K γ τ * |multiplierHardResidual τ (X ω)|)) μ := by
  let τ := orliczClipThreshold K γ a
  let s := multiplierTruncationTilt K γ τ
  have hm : Measurable (fun ω => Real.exp (s * |multiplierHardResidual τ (X ω)|)) :=
    (measurable_const.mul ((measurable_multiplierHardResidual τ).comp h.measurable).abs).exp
  exact ((integrable_const (1 : ℝ)).add (h.integrable_exp.const_mul (Real.exp (-(a / 2))))).mono'
    hm.aestronglyMeasurable (ae_of_all μ (fun ω => by
      simpa only [Pi.add_apply, Real.norm_eq_abs, Real.abs_exp] using exp_hardResidual_le h.scale_pos hγ ha (X ω)))

/-- The Appendix E exponential moment, with arbitrary cutoff exponent. -/
theorem integral_exp_multiplierHardResidual_le [IsProbabilityMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    let τ := orliczClipThreshold K γ a
    (∫ ω, Real.exp (multiplierTruncationTilt K γ τ * |multiplierHardResidual τ (X ω)|) ∂μ) ≤
      1 + 2 * Real.exp (-(a / 2)) := by
  let E := Real.exp (-(a / 2))
  calc
    _ ≤ ∫ ω, 1 + E * Real.exp (weibullEnergy K γ (X ω)) ∂μ :=
      integral_mono (h.integrable_exp_multiplierHardResidual hγ ha)
        ((integrable_const (1 : ℝ)).add (h.integrable_exp.const_mul E))
        (fun ω => exp_hardResidual_le h.scale_pos hγ ha (X ω))
    _ = 1 + E * (∫ ω, Real.exp (weibullEnergy K γ (X ω)) ∂μ) := by
      rw [integral_add (integrable_const (1 : ℝ)) (h.integrable_exp.const_mul E), integral_const_mul]
      simp
    _ ≤ 1 + E * 2 := add_le_add_left (mul_le_mul_of_nonneg_left h.integral_exp_le (by positivity)) 1
    _ = _ := by dsimp [E]; ring

theorem integrable_multiplierHardResidual_sq (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    Integrable (fun ω => multiplierHardResidual (orliczClipThreshold K γ a) (X ω) ^ 2) μ := by
  let τ := orliczClipThreshold K γ a
  let C := 8 * Real.exp (1 / 2) * K ^ 2 * Real.exp (-(a / 2))
  have hm := ((measurable_multiplierHardResidual τ).comp h.measurable).pow_const (2 : ℕ)
  refine (h.integrable_exp.const_mul C).mono' hm.aestronglyMeasurable (ae_of_all μ (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_hardResidual_le h.scale_pos hγ ha (X ω)

/-- The second moment of the actual discarded coordinate. -/
theorem integral_multiplierHardResidual_sq_le (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    (∫ ω, multiplierHardResidual (orliczClipThreshold K γ a) (X ω) ^ 2 ∂μ) ≤
      16 * Real.exp (1 / 2) * K ^ 2 * Real.exp (-(a / 2)) := by
  let C := 8 * Real.exp (1 / 2) * K ^ 2 * Real.exp (-(a / 2))
  calc
    _ ≤ ∫ ω, C * Real.exp (weibullEnergy K γ (X ω)) ∂μ :=
      integral_mono (h.integrable_multiplierHardResidual_sq hγ ha) (h.integrable_exp.const_mul C)
        (fun ω => sq_hardResidual_le h.scale_pos hγ ha (X ω))
    _ = C * (∫ ω, Real.exp (weibullEnergy K γ (X ω)) ∂μ) := integral_const_mul C _
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left h.integral_exp_le (by positivity)
    _ = _ := by dsimp [C]; ring

/-- With the Appendix E log cutoff, even the discarded second moment decays as `n⁻⁸`. -/
theorem multiplierHardResidual_moments_at_log_cutoff [IsProbabilityMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    let τ := orliczClipThreshold K γ (16 * dimensionLog n)
    let s := multiplierTruncationTilt K γ τ
    (∫ ω, Real.exp (s * |multiplierHardResidual τ (X ω)|) ∂μ) ≤ 1 + 2 * ((n : ℝ) ^ 8)⁻¹ ∧
    (∫ ω, multiplierHardResidual τ (X ω) ^ 2 ∂μ) ≤ 16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹ := by
  have ha : 0 ≤ 16 * dimensionLog n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hExp := exp_half_multiplierCutoff_le hn
  refine ⟨(h.integral_exp_multiplierHardResidual_le hγ ha).trans ?_,
    (h.integral_multiplierHardResidual_sq_le hγ ha).trans ?_⟩
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) 1
  · exact mul_le_mul_of_nonneg_left hExp (by positivity)

/-- Truncated and discarded coordinates partition the original second moment. -/
theorem integral_multiplierHardTruncate_sq_add_residual_sq [IsFiniteMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    let τ := orliczClipThreshold K γ a
    (∫ ω, multiplierHardTruncate τ (X ω) ^ 2 ∂μ) + (∫ ω, multiplierHardResidual τ (X ω) ^ 2 ∂μ) =
      ∫ ω, X ω ^ 2 ∂μ := by
  let τ := orliczClipThreshold K γ a
  have hτ : 0 ≤ τ := orliczClipThreshold_nonneg h.scale_pos.le ha
  have hm := ((measurable_multiplierHardTruncate τ).comp h.measurable).pow_const (2 : ℕ)
  have hT : Integrable (fun ω => multiplierHardTruncate τ (X ω) ^ 2) μ := by
    apply (integrable_const (τ ^ 2)).mono' hm.aestronglyMeasurable
    exact ae_of_all μ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_multiplierHardTruncate_le hτ (X ω)) 2)
  change (∫ ω, multiplierHardTruncate τ (X ω) ^ 2 ∂μ) + (∫ ω, multiplierHardResidual τ (X ω) ^ 2 ∂μ) = _
  rw [← integral_add hT (h.integrable_multiplierHardResidual_sq hγ ha)]
  exact integral_congr_ae (ae_of_all μ fun ω => multiplierHardTruncate_sq_add_residual_sq τ (X ω))

end OrliczMomentBound

section IndependentResiduals

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {K γ a : ℝ}

/-- The Laplace transform of the discarded magnitudes factors over the independent rows. -/
theorem multiplierHardResidual_absSum_mgf_le (X : Fin n → Ω → ℝ)
    (hMom : ∀ i, OrliczMomentBound μ (X i) K γ) (hind : iIndepFun X μ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    let τ := orliczClipThreshold K γ a
    let s := multiplierTruncationTilt K γ τ
    let S := fun ω => ∑ i, |multiplierHardResidual τ (X i ω)|
    Integrable (fun ω => Real.exp (s * S ω)) μ ∧
      mgf S μ s ≤ Real.exp ((n : ℝ) * (2 * Real.exp (-(a / 2)))) := by
  let τ := orliczClipThreshold K γ a
  let s := multiplierTruncationTilt K γ τ
  let R : Fin n → Ω → ℝ := fun i ω => |multiplierHardResidual τ (X i ω)|
  let b := 2 * Real.exp (-(a / 2))
  have hR : Measurable (fun x => |multiplierHardResidual τ x|) := (measurable_multiplierHardResidual τ).abs
  have hmeas (i : Fin n) : Measurable (R i) := hR.comp (hMom i).measurable
  have hindR : iIndepFun R μ := hind.comp (fun _ x => |multiplierHardResidual τ x|) (fun _ => hR)
  have hint (i : Fin n) : Integrable (fun ω => Real.exp (s * R i ω)) μ :=
    (hMom i).integrable_exp_multiplierHardResidual hγ ha
  have hsum := hindR.integrable_exp_mul_sum hmeas (s := Finset.univ) (fun i _ => hint i)
  refine ⟨?_, ?_⟩
  · simpa only [Finset.sum_apply] using hsum
  · have he : (fun ω => ∑ i, |multiplierHardResidual τ (X i ω)|) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), R i := by ext ω; simp [R]
    change mgf (fun ω => ∑ i, |multiplierHardResidual τ (X i ω)|) μ s ≤ _
    rw [he, hindR.mgf_sum hmeas Finset.univ]
    calc
      _ ≤ ∏ _i : Fin n, Real.exp b := by
        apply Finset.prod_le_prod (fun _ _ => mgf_nonneg)
        intro i _
        exact ((hMom i).integral_exp_multiplierHardResidual_le hγ ha).trans
          (show 1 + b ≤ Real.exp b by simpa only [add_comm 1 b] using Real.add_one_le_exp b)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

theorem multiplierHardResidual_absSum_tail (X : Fin n → Ω → ℝ)
    (hK : 0 < K) (hMom : ∀ i, OrliczMomentBound μ (X i) K γ) (hind : iIndepFun X μ)
    (hγ : 1 ≤ γ) (ha : 0 < a) (u : ℝ) :
    let τ := orliczClipThreshold K γ a
    let s := multiplierTruncationTilt K γ τ
    μ.real {ω | (u + (n : ℝ) * (2 * Real.exp (-(a / 2)))) / s <
      ∑ i, |multiplierHardResidual τ (X i ω)|} ≤ Real.exp (-u) := by
  let τ := orliczClipThreshold K γ a
  let s := multiplierTruncationTilt K γ τ
  let S : Ω → ℝ := fun ω => ∑ i, |multiplierHardResidual τ (X i ω)|
  let b := (n : ℝ) * (2 * Real.exp (-(a / 2)))
  let r := (u + b) / s
  have hs : 0 < s := multiplierTruncationTilt_pos hK (mul_pos hK (Real.rpow_pos_of_pos ha _))
  have hBound := multiplierHardResidual_absSum_mgf_le X hMom hind hγ ha.le
  have hChernoff := measure_ge_le_exp_mul_mgf (X := S) (t := s) r hs.le hBound.1
  change μ.real {ω | r < S ω} ≤ _
  have hSet : {ω | r < S ω} ⊆ {ω | r ≤ S ω} :=
    fun ω hω => show r ≤ S ω from le_of_lt (show r < S ω from hω)
  apply (measureReal_mono (μ := μ) hSet).trans (hChernoff.trans _)
  calc
    _ ≤ Real.exp (-s * r) * Real.exp b := mul_le_mul_of_nonneg_left hBound.2 (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [r]
      field_simp [hs.ne']
      ring

/-- A simultaneous bound over the sample columns, allowing dependence within each observation. -/
theorem multiplierHardResidual_columnSum_tail (X : Fin n → Ω → Vector d)
    (hK : 0 < K) (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hind : iIndepFun X μ) (hγ : 1 ≤ γ) (ha : 0 < a) (u : ℝ) :
    let τ := orliczClipThreshold K γ a
    let s := multiplierTruncationTilt K γ τ
    μ.real {ω | ∃ j, (u + (n : ℝ) * (2 * Real.exp (-(a / 2)))) / s <
      ∑ i, |multiplierHardResidual τ (X i ω j)|} ≤ (d : ℝ) * Real.exp (-u) := by
  let τ := orliczClipThreshold K γ a
  let s := multiplierTruncationTilt K γ τ
  let r := (u + (n : ℝ) * (2 * Real.exp (-(a / 2)))) / s
  let E (j : Fin d) := {ω | r < ∑ i, |multiplierHardResidual τ (X i ω j)|}
  have he : {ω | ∃ j, r < ∑ i, |multiplierHardResidual τ (X i ω j)|} = ⋃ j, E j := by
    ext ω
    simp [E]
  change μ.real {ω | ∃ j, r < ∑ i, |multiplierHardResidual τ (X i ω j)|} ≤ _
  rw [he]
  calc
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin d, Real.exp (-u) := Finset.sum_le_sum (fun j _ =>
      multiplierHardResidual_absSum_tail (fun i ω => X i ω j) hK (fun i => hMom i j)
        (hind.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)) hγ ha u)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end IndependentResiduals

end

end ModerateDeviations
