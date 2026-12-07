import ModerateDeviations.EnvelopeTruncation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.Basic

/-! The first and exponential moments of the restoration cost in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- One observation's contribution to `Δₙ`. With `u = (1 + v)/√n`, a discarded
observation is large exactly when `1 < u * ‖x‖`. -/
def envelopeRestorationWeight {d : ℕ} (T u c : ℝ) (x : Vector d) : ℝ :=
  if T < ‖x‖ then
    if 1 < u * ‖x‖ then 1 else (u * ‖x‖) / Real.sqrt c
  else 0

/-- The full restoration cost, a sum of independent summands. -/
def envelopeRestorationSize {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (T u c : ℝ) (ω : Ω) : ℝ :=
  ∑ i, envelopeRestorationWeight T u c (X i ω)

/-- The sum separates the large count from the intermediate envelopes. -/
theorem envelopeRestorationSize_eq_count_add {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (T u c : ℝ) (ω : Ω) :
    envelopeRestorationSize X T u c ω =
      (∑ i, if T < ‖X i ω‖ ∧ 1 < u * ‖X i ω‖ then (1 : ℝ) else 0) +
      u / Real.sqrt c * (∑ i, if T < ‖X i ω‖ ∧ u * ‖X i ω‖ ≤ 1 then ‖X i ω‖ else 0) := by
  unfold envelopeRestorationSize
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hT : T < ‖X i ω‖
  · by_cases hLarge : 1 < u * ‖X i ω‖
    · simp [envelopeRestorationWeight, hT, hLarge, not_le.mpr hLarge]
    · simp [envelopeRestorationWeight, hT, hLarge, le_of_not_gt hLarge]
      ring
  · simp [envelopeRestorationWeight, hT]

private theorem measurable_envelopeRestorationWeight {d : ℕ} (T u c : ℝ) :
    Measurable (envelopeRestorationWeight (d := d) T u c) := by
  unfold envelopeRestorationWeight
  exact (measurable_const.ite
    (measurableSet_lt measurable_const (measurable_norm.const_mul u))
    ((measurable_norm.const_mul u).div_const _)).ite
    (measurableSet_lt measurable_const measurable_norm) measurable_const

private theorem envelopeRestorationWeight_bounds {d : ℕ} (x : Vector d) {T u c : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (hc₁ : c ≤ 1) :
    0 ≤ envelopeRestorationWeight T u c x ∧
      envelopeRestorationWeight T u c x ≤ (Real.sqrt c)⁻¹ := by
  have hS : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  unfold envelopeRestorationWeight
  split_ifs with hT hLarge
  · refine ⟨zero_le_one, ?_⟩
    rw [← one_div]
    exact (le_div_iff₀ hS).2 (by simpa only [one_mul, Real.sqrt_one] using Real.sqrt_le_sqrt hc₁)
  · exact ⟨by positivity, by simpa only [one_div] using
      div_le_div_of_nonneg_right (le_of_not_gt hLarge) hS.le⟩
  · exact ⟨le_rfl, inv_nonneg.mpr hS.le⟩

private theorem envelopeRestorationWeight_moment {d : ℕ} (x : Vector d) {T u c q : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (hc₁ : c ≤ 1) (hT : 0 < T) (hq : 1 < q) :
    envelopeRestorationWeight T u c x ≤ (u / Real.sqrt c * T ^ (1 - q)) * ‖x‖ ^ q := by
  have hS : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hS₁ : Real.sqrt c ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc₁
  by_cases hTx : T < ‖x‖
  · have hx : x ∈ (goodTruncationSet T)ᶜ := show ¬ ‖x‖ ≤ T from not_le.mpr hTx
    have hNorm := bad_norm_pow_le_moment x hT 1 (by simpa only [Nat.cast_one] using hq)
    rw [Set.indicator_of_mem hx, pow_one, Nat.cast_one,
      div_eq_mul_inv, ← Real.rpow_neg hT.le, neg_sub] at hNorm
    calc
      envelopeRestorationWeight T u c x ≤ u * ‖x‖ / Real.sqrt c := by
        simp only [envelopeRestorationWeight, hTx, if_true]
        split_ifs with hLarge
        · exact (le_div_iff₀ hS).2 (by linarith)
        · rfl
      _ = u / Real.sqrt c * ‖x‖ := by ring
      _ ≤ u / Real.sqrt c * (‖x‖ ^ q * T ^ (1 - q)) :=
        mul_le_mul_of_nonneg_left hNorm (div_nonneg hu hS.le)
      _ = _ := by ring
  · rw [envelopeRestorationWeight, if_neg hTx]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

private theorem envelopeRestorationWeight_integrable (hMeas : ∀ i, Measurable (X i))
    {T u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (hc₁ : c ≤ 1) (i : Fin n) :
    Integrable (fun ω => envelopeRestorationWeight T u c (X i ω)) μ := by
  apply (integrable_const ((Real.sqrt c)⁻¹)).mono'
    ((measurable_envelopeRestorationWeight T u c).comp (hMeas i)).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    have h := envelopeRestorationWeight_bounds (X i ω) hu hc hc₁ (T := T)
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

private theorem envelopeRestorationWeight_budget (hMeas : ∀ i, Measurable (X i))
    {T u c q K : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (hc₁ : c ≤ 1) (hT : 0 < T) (hq : 1 < q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    (∑ i, ∫ ω, envelopeRestorationWeight T u c (X i ω) ∂μ) ≤
      (n : ℝ) * ((u / Real.sqrt c * T ^ (1 - q)) * K) := by
  calc
    _ ≤ ∑ _i : Fin n, (u / Real.sqrt c * T ^ (1 - q)) * K := by
      apply Finset.sum_le_sum
      intro i _
      refine (integral_mono (envelopeRestorationWeight_integrable hMeas hu hc hc₁ i)
        ((hMom i).const_mul _) (fun ω => envelopeRestorationWeight_moment (X i ω) hu hc hc₁ hT hq)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hBudget i) (by positivity)
    _ = _ := by simp

private theorem envelopeRestorationBudget_at_paper_scale {N H c K T q : ℝ}
    (hN : 0 < N) (hH : 1 ≤ H) (hc : 0 < c) (hK : 0 ≤ K) (hT : 0 < T) :
    let u := (1 + Real.sqrt (8 * H)) / Real.sqrt N
    N * ((u / Real.sqrt c * T ^ (1 - q)) * K) ≤
      (4 * K / Real.sqrt c) * (Real.sqrt (N * H) * T ^ (1 - q)) := by
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hV : Real.sqrt (8 * H) ≤ 3 * Real.sqrt H := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)).2 (by norm_num)) (Real.sqrt_nonneg _)
  have hH₁ : 1 ≤ Real.sqrt H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH
  have hu : (1 + Real.sqrt (8 * H)) / Real.sqrt N ≤ 4 * Real.sqrt H / Real.sqrt N :=
    div_le_div_of_nonneg_right (by linarith only [hV, hH₁]) (Real.sqrt_nonneg _)
  have hR : N / Real.sqrt N = Real.sqrt N := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hN).ne').2
    exact (Real.mul_self_sqrt hN.le).symm
  calc
    _ ≤ N * ((4 * Real.sqrt H / Real.sqrt N / Real.sqrt c * T ^ (1 - q)) * K) := by gcongr
    _ = (4 * K / Real.sqrt c) * ((N / Real.sqrt N) * Real.sqrt H * T ^ (1 - q)) := by ring
    _ = _ := by rw [hR, Real.sqrt_mul hN.le]

/-- The exact restoration cost has the printed first moment bound with an explicit constant. -/
theorem envelopeRestorationSize_mean_le (h : Observations μ X) {H c T q K : ℝ}
    (hH : 1 ≤ H) (hc : 0 < c) (hc₁ : c ≤ 1) (hT : 0 < T) (hq : 1 < q) (hK : 0 ≤ K)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
    (∫ ω, envelopeRestorationSize X T u c ω ∂μ) ≤
      (4 * K / Real.sqrt c) * (Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)) := by
  let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le h.sampleSize)
  change (∫ ω, ∑ i, envelopeRestorationWeight T u c (X i ω) ∂μ) ≤ _
  rw [integral_finset_sum _ (fun i _ => envelopeRestorationWeight_integrable h.measurable hu hc hc₁ i)]
  exact (envelopeRestorationWeight_budget h.measurable hu hc hc₁ hT hq hMom hBudget).trans
    (envelopeRestorationBudget_at_paper_scale hn hH hc hK hT)

private theorem exp_mul_le_chord {b x t : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hxb : x ≤ b) :
    Real.exp (t * x) ≤ 1 + ((Real.exp (t * b) - 1) / b) * x := by
  have hxb' : x / b ≤ 1 := (div_le_iff₀ hb).2 (by simpa only [one_mul] using hxb)
  have hExp := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * b))
    (sub_nonneg.mpr hxb') (div_nonneg hx hb.le) (show (1 - x / b) + x / b = 1 by ring)
  have hScale : (x / b) * (t * b) = t * x := by field_simp [hb.ne']; ring
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, hScale] at hExp
  exact hExp.trans_eq (by ring)

private theorem bounded_nonnegative_mgf {Y : Ω → ℝ} (hY : Measurable Y) {b t : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hBound : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ b) :
    Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
      mgf Y μ t ≤ Real.exp (((Real.exp (t * b) - 1) / b) * ∫ ω, Y ω ∂μ) := by
  have hInt : Integrable Y μ := by
    apply (integrable_const b).mono' hY.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hBound ω).1] using (hBound ω).2
  have hExpInt : Integrable (fun ω => Real.exp (t * Y ω)) μ := by
    apply (integrable_const (Real.exp (t * b))).mono' (hY.const_mul t).exp.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBound ω).2 ht)
  let C := (Real.exp (t * b) - 1) / b
  refine ⟨hExpInt, ?_⟩
  change (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ Real.exp (C * ∫ ω, Y ω ∂μ)
  calc
    _ ≤ ∫ ω, 1 + C * Y ω ∂μ := integral_mono hExpInt
      ((integrable_const 1).add (hInt.const_mul C))
      (fun ω => exp_mul_le_chord hb (hBound ω).1 (hBound ω).2)
    _ = 1 + C * ∫ ω, Y ω ∂μ := by
      rw [integral_add (integrable_const 1) (hInt.const_mul C), integral_const_mul]
      simp
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (C * ∫ ω, Y ω ∂μ)

set_option maxHeartbeats 600000 in
private theorem independent_bounded_nonnegative_sum_mgf {Y : Fin n → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hIndep : iIndepFun Y μ) {b t v : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hBound : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ b)
    (hBudget : (∑ i, ∫ ω, Y i ω ∂μ) ≤ v) :
    Integrable (fun ω => Real.exp (t * ∑ i, Y i ω)) μ ∧
      mgf (fun ω => ∑ i, Y i ω) μ t ≤ Real.exp (((Real.exp (t * b) - 1) / b) * v) := by
  let C := (Real.exp (t * b) - 1) / b
  have hC : 0 ≤ C := div_nonneg
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht hb.le))) hb.le
  have hOne (i : Fin n) : Integrable (fun ω => Real.exp (t * Y i ω)) μ ∧
      mgf (Y i) μ t ≤ Real.exp (C * ∫ ω, Y i ω ∂μ) :=
    bounded_nonnegative_mgf (hY i) hb ht (hBound i)
  have hInt := hIndep.integrable_exp_mul_sum (t := t) hY (s := Finset.univ) (fun i _ => (hOne i).1)
  refine ⟨by simpa only [Finset.sum_apply] using hInt, ?_⟩
  have hFn : (fun ω => ∑ i, Y i ω) = ∑ i, Y i := by funext ω; rw [Finset.sum_apply]
  rw [hFn, hIndep.mgf_sum hY Finset.univ]
  calc
    _ ≤ ∏ i, Real.exp (C * ∫ ω, Y i ω ∂μ) :=
      Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun i _ => (hOne i).2)
    _ = Real.exp (C * ∑ i, ∫ ω, Y i ω ∂μ) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBudget hC)

/-- The independent bounded contributions yield the exponential moment at any
nonnegative parameter. This constant depends only on that parameter, the
denominator floor and the envelope moment bound. -/
theorem envelopeRestorationSize_mgf_le (h : Observations μ X) {H c T q K t : ℝ}
    (hH : 1 ≤ H) (hc : 0 < c) (hc₁ : c ≤ 1) (hT : 0 < T) (hq : 1 < q) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) :
    let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    Integrable (fun ω => Real.exp (t * envelopeRestorationSize X T u c ω)) μ ∧
      mgf (envelopeRestorationSize X T u c) μ t ≤
        Real.exp ((Real.exp (t / Real.sqrt c) - 1) * (4 * K) * A) := by
  let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
  let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
  let b := (Real.sqrt c)⁻¹
  let Y (i : Fin n) := envelopeRestorationWeight T u c ∘ X i
  have hu : 0 ≤ u := by unfold u; positivity
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hc)
  have hMeas (i : Fin n) : Measurable (Y i) :=
    (measurable_envelopeRestorationWeight T u c).comp (h.measurable i)
  have hIndep : iIndepFun Y μ := h.independent.comp (fun _ => envelopeRestorationWeight T u c)
    (fun _ => measurable_envelopeRestorationWeight T u c)
  have hMean := envelopeRestorationSize_mean_le h hH hc hc₁ hT hq hK hMom hBudget
  change (∫ ω, ∑ i, envelopeRestorationWeight T u c (X i ω) ∂μ) ≤ (4 * K / Real.sqrt c) * A at hMean
  rw [integral_finset_sum _ (fun i _ => envelopeRestorationWeight_integrable h.measurable hu hc hc₁ i)] at hMean
  have hExp := independent_bounded_nonnegative_sum_mgf hMeas hIndep hb ht
    (fun i ω => envelopeRestorationWeight_bounds (X i ω) hu hc hc₁) hMean
  have hConstant : ((Real.exp (t * b) - 1) / b) * ((4 * K / Real.sqrt c) * A) =
      (Real.exp (t / Real.sqrt c) - 1) * (4 * K) * A := by
    unfold b
    rw [← div_eq_mul_inv t, div_inv_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hc).ne']
    ring
  rw [hConstant] at hExp
  exact hExp

/-- The probability and exponentially weighted probability of a rare restoration. -/
theorem envelopeRestorationSize_rare_bounds (h : Observations μ X) {H c T q K t : ℝ}
    (hH : 1 ≤ H) (hc : 0 < c) (hc₁ : c ≤ 1) (hT : 0 < T) (hq : 1 < q) (hK : 0 ≤ K)
    (ht : 0 < t) (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K)
    (hSmall : Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ 1) :
    let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * K)
    let Δ := envelopeRestorationSize X T u c
    μ.real {ω | 1 / 2 < Δ ω} ≤ (8 * K / Real.sqrt c) * A ∧
      (∫ ω in {ω | 1 / 2 < Δ ω}, Real.exp (t * Δ ω) ∂μ) ≤
        ((Real.exp C - 1) / (1 - Real.exp (-(t / 2)))) * A := by
  let u := (1 + Real.sqrt (8 * H)) / Real.sqrt (n : ℝ)
  let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
  let C := (Real.exp (t / Real.sqrt c) - 1) * (4 * K)
  let Δ := envelopeRestorationSize X T u c
  let s : Set Ω := {ω | 1 / 2 < Δ ω}
  have hu : 0 ≤ u := by unfold u; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hΔ (ω : Ω) : 0 ≤ Δ ω := Finset.sum_nonneg fun i _ =>
    (envelopeRestorationWeight_bounds (X i ω) hu hc hc₁).1
  have hMeas : Measurable Δ := Finset.measurable_sum _ (fun i _ =>
    (measurable_envelopeRestorationWeight T u c).comp (h.measurable i))
  have hs : MeasurableSet s := measurableSet_lt measurable_const hMeas
  have hΔInt : Integrable Δ μ := by
    change Integrable (fun ω => ∑ i, envelopeRestorationWeight T u c (X i ω)) μ
    exact integrable_finset_sum _ (fun i _ => envelopeRestorationWeight_integrable h.measurable hu hc hc₁ i)
  have hMean : (∫ ω, Δ ω ∂μ) ≤ (4 * K / Real.sqrt c) * A :=
    envelopeRestorationSize_mean_le h hH hc hc₁ hT hq hK hMom hBudget
  have hExp := envelopeRestorationSize_mgf_le h hH hc hc₁ hT hq hK ht.le hMom hBudget
  have hExpInt : Integrable (fun ω => Real.exp (t * Δ ω)) μ := hExp.1
  have hExpBound : (∫ ω, Real.exp (t * Δ ω) ∂μ) ≤ Real.exp (C * A) := hExp.2
  have hLinearExp : Real.exp (C * A) ≤ 1 + (Real.exp C - 1) * A := by
    simpa only [mul_one, div_one] using exp_mul_le_chord (b := 1) (t := C) zero_lt_one hA hSmall
  change μ.real s ≤ (8 * K / Real.sqrt c) * A ∧ _
  constructor
  · have hSub : s ⊆ {ω | (1 / 2 : ℝ) ≤ Δ ω} := by
      intro ω hω
      exact (show 1 / 2 < Δ ω from hω).le
    have hMarkov := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSub) (by norm_num)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hΔ) hΔInt (1 / 2))
    calc
      μ.real s ≤ 2 * ((4 * K / Real.sqrt c) * A) := by linarith only [hMean, hMarkov]
      _ = _ := by ring
  · let D := 1 - Real.exp (-(t / 2))
    have hD : 0 < D := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hPoint (ω : Ω) : D * s.indicator (fun x => Real.exp (t * Δ x)) ω ≤
        Real.exp (t * Δ ω) - 1 := by
      by_cases hω : ω ∈ s
      · have hω' : 1 / 2 < Δ ω := hω
        have hLe : t / 2 ≤ t * Δ ω := by
          linarith only [mul_le_mul_of_nonneg_left hω'.le ht.le]
        rw [Set.indicator_of_mem hω]
        calc
          _ ≤ (1 - Real.exp (-(t * Δ ω))) * Real.exp (t * Δ ω) :=
            mul_le_mul_of_nonneg_right
              (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hLe)) _) (Real.exp_nonneg _)
          _ = _ := by rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      · rw [Set.indicator_of_not_mem hω, mul_zero]
        exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht.le (hΔ ω)))
    have hWeighted := integral_mono ((hExpInt.indicator hs).const_mul D)
      (hExpInt.sub (integrable_const (1 : ℝ))) hPoint
    rw [integral_const_mul, integral_indicator hs] at hWeighted
    simp only [Pi.sub_apply] at hWeighted
    rw [integral_sub hExpInt (integrable_const (1 : ℝ))] at hWeighted
    simp only [integral_const, measureReal_univ_eq_one, one_smul] at hWeighted
    change (∫ ω in s, Real.exp (t * Δ ω) ∂μ) ≤ ((Real.exp C - 1) / D) * A
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hD).2
    linarith only [hWeighted, hExpBound, hLinearExp]

end

end ModerateDeviations
