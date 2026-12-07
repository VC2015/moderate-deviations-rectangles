import ModerateDeviations.EnvelopeCentering
import ModerateDeviations.BoundedRelative
import RectangleCLTCompanion.SplitV4.ConditionalTruncationKernel

/-! A denominator floor for the uncentered retained sample in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

private theorem integrable_cappedSquare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) : Integrable (fun x => min (f x ^ 2) c) μ := by
  apply (integrable_const c).mono' ((hf.pow_const 2).min measurable_const).aestronglyMeasurable
  exact ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hc)]
    exact min_le_right _ _

/-- A fixed cap with aggregate mean at least `n a` gives an exponential lower
tail for every uncentered column of independent rows. -/
theorem independent_cappedSquaredColumns_lower_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}
    (hn : 0 < n) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hFloor : ∀ j, (n : ℝ) * a ≤ ∑ i, ∫ ω, min (X i ω j ^ 2) c ∂μ) :
    μ.real {ω | ∃ j, ∑ i, X i ω j ^ 2 < (n : ℝ) * a / 2} ≤
      (d : ℝ) * Real.exp (-((n : ℝ) * a ^ 2 / (64 * c ^ 2))) := by
  let u := (n : ℝ) * a ^ 2 / (64 * c ^ 2)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu : 0 < u := by unfold u; positivity
  let E (j : Fin d) := {ω | ∑ i, X i ω j ^ 2 < (n : ℝ) * a / 2}
  have hTail (j : Fin d) : μ.real (E j) ≤ Real.exp (-u) := by
    let Y : Fin n → Ω → ℝ := fun i ω => min (X i ω j ^ 2) c
    let m (i : Fin n) := ∫ ω, Y i ω ∂μ
    let Z : Fin n → Ω → ℝ := fun i ω => m i - Y i ω
    have hcoord : Measurable (fun x : Vector d => x j) := measurable_pi_apply j
    have hYm (i : Fin n) : Measurable (Y i) :=
      ((hcoord.comp (hX i)).pow_const 2).min measurable_const
    have hYi (i : Fin n) : Integrable (Y i) μ :=
      integrable_cappedSquare (hcoord.comp (hX i)) hc.le
    have hY0 (i : Fin n) (ω : Ω) : 0 ≤ Y i ω := le_min (sq_nonneg _) hc.le
    have hYc (i : Fin n) (ω : Ω) : Y i ω ≤ c := min_le_right _ _
    have hm0 (i : Fin n) : 0 ≤ m i := integral_nonneg (hY0 i)
    have hmc (i : Fin n) : m i ≤ c := by
      simpa only [m, integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul] using
        integral_mono (hYi i) (integrable_const c) (hYc i)
    have hsum : (n : ℝ) * a ≤ ∑ i, m i := hFloor j
    have hac : a ≤ c := by
      apply le_of_mul_le_mul_left _ hn'
      have hs : (∑ i, m i) ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => hmc i
      exact hsum.trans (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using hs)
    have hZm (i : Fin n) : Measurable (Z i) := measurable_const.sub (hYm i)
    have hZI : iIndepFun Z μ :=
      hInd.comp (fun i (x : Vector d) => m i - min (x j ^ 2) c)
        (fun _ => measurable_const.sub ((hcoord.pow_const 2).min measurable_const))
    have hmean (i : Fin n) : (∫ ω, Z i ω ∂μ) = 0 := by
      dsimp only [Z]
      rw [integral_sub (integrable_const (m i)) (hYi i)]
      simp [m]
    have hZc (i : Fin n) : ∀ᵐ ω ∂μ, |Z i ω| ≤ c :=
      ae_of_all μ fun ω => abs_le.mpr
        ⟨by change -c ≤ m i - Y i ω; linarith [hm0 i, hYc i ω],
          by change m i - Y i ω ≤ c; linarith [hmc i, hY0 i ω]⟩
    have hZi (i : Fin n) : Integrable (Z i) μ ∧ Integrable (fun ω => Z i ω ^ 2) μ :=
      integrable_and_sq_of_ae_bound _ (hZm i) c hc.le (hZc i)
    let s : ℝ≥0 := ⟨Real.sqrt (n : ℝ) * c, mul_nonneg (Real.sqrt_nonneg _) hc.le⟩
    have hvar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (s : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin n, c ^ 2 := Finset.sum_le_sum (fun i _ => by
          have h := integral_mono_ae (hZi i).2 (integrable_const (c ^ 2))
            ((hZc i).mono fun ω hω => by
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2)
          simpa only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul] using h)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            s, NNReal.coe_mk, mul_pow, Real.sq_sqrt hn'.le]
    have hSqrt : Real.sqrt u = Real.sqrt (n : ℝ) * a / (8 * c) := by
      dsimp only [u]
      rw [show (64 : ℝ) * c ^ 2 = (8 * c) ^ 2 by ring, Real.sqrt_div (by positivity),
        Real.sqrt_mul hn'.le, Real.sqrt_sq ha.le, Real.sqrt_sq (by positivity)]
    have hrad : 2 * Real.sqrt u * (s : ℝ) + 2 * c * u ≤ (n : ℝ) * a / 2 := by
      have h₁ : 2 * Real.sqrt u * (s : ℝ) = (n : ℝ) * a / 4 := by
        rw [hSqrt]
        simp only [s, NNReal.coe_mk]
        have hCancel : 2 * c / (8 * c) = (1 / 4 : ℝ) := by
          field_simp [hc.ne'] <;> ring
        calc
          _ = Real.sqrt (n : ℝ) ^ 2 * a * (2 * c / (8 * c)) := by ring
          _ = _ := by rw [hCancel, Real.sq_sqrt hn'.le]; ring
      have h₂ : 2 * c * u ≤ (n : ℝ) * a / 32 := by
        have hc' : 0 < 64 * c ^ 2 := by positivity
        dsimp only [u]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hc').2
        have h₀ := mul_le_mul_of_nonneg_left hac
          (show 0 ≤ 2 * c * (n : ℝ) * a by positivity)
        nlinarith only [h₀]
      linarith only [h₁, h₂, show 0 ≤ (n : ℝ) * a by positivity]
    refine (measureReal_mono (s₂ := {ω | 2 * Real.sqrt u * (s : ℝ) + 2 * c * u ≤ ∑ i, Z i ω}) ?_).trans ?_
    · intro ω hω
      have hRaw : (∑ i, X i ω j ^ 2) < (n : ℝ) * a / 2 := hω
      have hCap : (∑ i, Y i ω) ≤ ∑ i, X i ω j ^ 2 :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
      change _ ≤ (∑ i, (m i - Y i ω))
      rw [Finset.sum_sub_distrib]
      linarith only [hrad, hRaw, hCap, hsum]
    · exact bounded_sum_upper_tail Z hZm hZI (fun i => (hZi i).1) (fun i => (hZi i).2)
        hmean c hc s hZc hvar hu
  have hSet : {ω | ∃ j, ∑ i, X i ω j ^ 2 < (n : ℝ) * a / 2} = ⋃ j, E j := by
    ext ω
    simp [E]
  rw [hSet]
  calc
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin d, Real.exp (-u) := Finset.sum_le_sum fun j _ => hTail j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, u]


/-- A uniform envelope moment bounds the loss from capping squares at a
fixed level. The cap can stay fixed as the sample size increases. -/
theorem independent_squaredColumns_lower_tail_of_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}
    (hn : 0 < n) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ)
    {a v M K q : ℝ} (ha : 0 < a) (hM : 0 < M) (hq : 2 < q)
    (hI : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hMom : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K)
    (hFloor : ∀ j, (n : ℝ) * v ≤ ∑ i, ∫ ω, X i ω j ^ 2 ∂μ)
    (hBudget : K / M ^ (q - 2) ≤ v - a) :
    μ.real {ω | ∃ j, ∑ i, X i ω j ^ 2 < (n : ℝ) * a / 2} ≤
      (d : ℝ) * Real.exp (-((n : ℝ) * a ^ 2 / (64 * (M ^ 2) ^ 2))) := by
  classical
  apply independent_cappedSquaredColumns_lower_tail hn hX hInd ha (sq_pos_of_pos hM)
  intro j
  let e := K / M ^ (q - 2)
  have hpoint (i : Fin n) :
      (∫ ω, X i ω j ^ 2 ∂μ) ≤ (∫ ω, min (X i ω j ^ 2) (M ^ 2) ∂μ) + e := by
    have hm : Measurable (fun ω => X i ω j) := (measurable_pi_apply j).comp (hX i)
    have hs (ω : Ω) : X i ω j ^ 2 ≤ ‖X i ω‖ ^ 2 := by
      rw [← sq_abs (X i ω j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (X i ω) j) 2
    have hi : Integrable (fun ω => X i ω j ^ 2) μ := by
      apply ((integrable_const (1 : ℝ)).add (hI i)).mono' (hm.pow_const 2).aestronglyMeasurable
      exact ae_of_all μ fun ω => by
        rw [Real.norm_eq_abs, abs_sq]
        exact (hs ω).trans (norm_pow_two_le_one_add_rpow (X i ω) hq.le)
    have hc := integrable_cappedSquare (μ := μ) hm (sq_nonneg M)
    have hb (ω : Ω) : X i ω j ^ 2 - min (X i ω j ^ 2) (M ^ 2) ≤
        ‖X i ω‖ ^ q / M ^ (q - 2) := by
      by_cases hnorm : ‖X i ω‖ ≤ M
      · rw [min_eq_left ((hs ω).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)), sub_self]
        positivity
      · have hnmem : X i ω ∈ (goodTruncationSet M)ᶜ := hnorm
        have h := bad_norm_pow_le_moment (X i ω) hM 2 hq
        rw [Set.indicator_of_mem hnmem] at h
        exact (sub_le_self _ (le_min (sq_nonneg _) (sq_nonneg _))).trans
          ((hs ω).trans (by simpa only [Nat.cast_ofNat] using h))
    have hInt :
        (∫ ω, X i ω j ^ 2 ∂μ) - (∫ ω, min (X i ω j ^ 2) (M ^ 2) ∂μ) ≤ e := by
      rw [← integral_sub hi hc]
      calc
        _ ≤ ∫ ω, ‖X i ω‖ ^ q / M ^ (q - 2) ∂μ :=
          integral_mono (hi.sub hc) ((hI i).div_const _) hb
        _ = _ / M ^ (q - 2) := integral_div _ _
        _ ≤ e := div_le_div_of_nonneg_right (hMom i) (Real.rpow_nonneg hM.le _)
    linarith only [hInt]
  have hsum : (n : ℝ) * v ≤ (∑ i, ∫ ω, min (X i ω j ^ 2) (M ^ 2) ∂μ) + (n : ℝ) * e := by
    refine (hFloor j).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using h
  have hb := mul_le_mul_of_nonneg_left hBudget (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  change (n : ℝ) * e ≤ (n : ℝ) * (v - a) at hb
  linarith only [hsum, hb]

/-- The cap in the retained-denominator estimate depends only on the uniform
moment and the gap between the raw and capped expectation floors. -/
def retainedDenominatorCap (K q gap : ℝ) : ℝ :=
  (max 1 (K / gap)) ^ (1 / (q - 2))

private theorem retainedDenominatorCap_pos (K q gap : ℝ) :
    0 < retainedDenominatorCap K q gap :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

private theorem retainedDenominatorCap_budget (K : ℝ) {q gap : ℝ}
    (hq : 2 < q) (hgap : 0 < gap) : K / retainedDenominatorCap K q gap ^ (q - 2) ≤ gap := by
  have hm : 0 < max 1 (K / gap) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpow : retainedDenominatorCap K q gap ^ (q - 2) = max 1 (K / gap) := by
    rw [retainedDenominatorCap, ← Real.rpow_mul hm.le, one_div_mul_cancel (sub_ne_zero.mpr hq.ne'),
      Real.rpow_one]
  rw [hpow]
  exact (div_le_iff₀ hm).2 (by
    rw [mul_comm]
    exact (div_le_iff₀ hgap).1 (le_max_right _ _))


private theorem conditionalGoodLaw_envelope_moment {d : ℕ} (μ : Measure (Vector d))
    [IsProbabilityMeasure μ] {B T q : ℝ}
    (h : ConditionalTruncationMomentHypotheses μ B T q) :
    Integrable (fun x => ‖x‖ ^ q) (goodConditionalLaw μ T) ∧
      (∫ x, ‖x‖ ^ q ∂goodConditionalLaw μ T) ≤ 2 * B ^ q := by
  have hT : 0 ≤ T := by linarith only [h.B_pos, h.threshold]
  have hq : 0 ≤ q := by linarith only [h.q_gt_two]
  have hM : Measurable (fun x : Vector d => ‖x‖ ^ q) :=
    (Real.continuous_rpow_const hq).measurable.comp measurable_norm
  refine ⟨?_, ?_⟩
  · apply (integrable_const (T ^ q)).mono' hM.aestronglyMeasurable
    filter_upwards [goodConditionalLaw_ae_norm_le μ hT] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx hq
  · have hGoodPos : 0 < μ.real (goodTruncationSet T) :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.good_probability_ge_half
    have hInv : (μ.real (goodTruncationSet T))⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀ hGoodPos).2 (by linarith only [h.good_probability_ge_half])
    have hRest : (∫ x in goodTruncationSet T, ‖x‖ ^ q ∂μ) ≤ B ^ q :=
      (setIntegral_le_integral h.integrable_q
        (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg x) q)).trans h.moment_le
    unfold goodConditionalLaw
    rw [conditionalVectorLaw_eq_cond μ _ h.good_mass_ne_zero, ProbabilityTheory.cond,
      integral_smul_measure]
    simp only [ENNReal.toReal_inv, smul_eq_mul, Measure.real]
    exact mul_le_mul hInv hRest
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg x) q) (by norm_num)

variable {n d : ℕ}

set_option maxHeartbeats 600000 in
/-- On the actual conditional product law, every retained uncentered squared
column has a common lower bound outside an exponentially small event. -/
theorem retainedEnvelope_denominator_lower_tail
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    {B T q a v : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 0 < n) (ha : 0 < a) (hav : a < v) (mask : Fin n → Bool)
    (hCov : ∀ j, v ≤ conditionalCovarianceForMask laws T mask j j) :
    let M := retainedDenominatorCap (2 * B ^ q) q (v - a)
    (conditionalGoodProductLaw laws T).real
      {x | ∃ j, ∑ i, rawRetainedEnvelope mask i x j ^ 2 < (n : ℝ) * a / 2} ≤
      (d : ℝ) * Real.exp (-((n : ℝ) * a ^ 2 / (64 * (M ^ 2) ^ 2))) := by
  let ν := conditionalGoodProductLaw laws T
  let Y := rawRetainedEnvelope (d := d) mask
  have hq : 2 < q := (hMom ⟨0, hn⟩).q_gt_two
  have hq0 : q ≠ 0 := by linarith
  have hM : Measurable (fun x : Vector d => ‖x‖ ^ q) :=
    (Real.continuous_rpow_const (by linarith only [hq] : 0 ≤ q)).measurable.comp measurable_norm
  have hY (i : Fin n) : Measurable (Y i) := by
    change Measurable (fun x : Fin n → Vector d => if mask i then 0 else x i)
    split
    · exact measurable_const
    · exact measurable_pi_apply i
  have hInd : iIndepFun Y ν := by
    have hMeas (i : Fin n) : Measurable (fun x : Vector d => if mask i then 0 else x) := by
      split
      · exact measurable_const
      · exact measurable_id
    have h := (conditionalGoodProductLaw_independent laws T).comp
      (fun i (x : Vector d) => if mask i then 0 else x) hMeas
    unfold Y rawRetainedEnvelope
    exact h
  have hEval (i : Fin n) : Measurable (fun x : Fin n → Vector d => x i) := measurable_pi_apply i
  have hMap (i : Fin n) : ν.map (fun x => x i) = goodConditionalLaw (laws i) T :=
    conditionalGoodProductLaw_map_eval laws T i
  have hI (i : Fin n) : Integrable (fun x => ‖Y i x‖ ^ q) ν := by
    by_cases hi : mask i = true
    · simp only [Y, rawRetainedEnvelope, if_pos hi]
      exact integrable_const _
    · simp only [Y, rawRetainedEnvelope, if_neg hi]
      have h := (conditionalGoodLaw_envelope_moment (laws i) (hMom i)).1
      rw [← hMap i] at h
      exact h.comp_measurable (hEval i)
  have hQ (i : Fin n) : (∫ x, ‖Y i x‖ ^ q ∂ν) ≤ 2 * B ^ q := by
    by_cases hi : mask i = true
    · simp only [Y, rawRetainedEnvelope, if_pos hi, norm_zero, Real.zero_rpow hq0, integral_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hMom i).B_pos.le _)
    · simp only [Y, rawRetainedEnvelope, if_neg hi]
      calc
        _ = ∫ y, ‖y‖ ^ q ∂ν.map (fun x => x i) :=
          (integral_map (hEval i).aemeasurable hM.aestronglyMeasurable).symm
        _ ≤ _ := by rw [hMap i]; exact (conditionalGoodLaw_envelope_moment (laws i) (hMom i)).2
  have hFloor (j : Fin d) : (n : ℝ) * v ≤ ∑ i, ∫ x, Y i x j ^ 2 ∂ν := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := hCov j
    change v ≤ (1 / (n : ℝ)) *
      ∑ i, if mask i then 0 else covariance (goodConditionalLaw (laws i) T) id j j at h
    rw [one_div, ← div_eq_inv_mul] at h
    have h' := (le_div_iff₀ hn').1 h
    rw [mul_comm] at h'
    refine h'.trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : mask i = true
    · simp [Y, rawRetainedEnvelope, hi]
    · simp only [Y, rawRetainedEnvelope, if_neg hi]
      have hSq : (∫ x, x i j ^ 2 ∂ν) = ∫ y, y j ^ 2 ∂goodConditionalLaw (laws i) T := by
        rw [← hMap i]
        have hm : Measurable (fun y : Vector d => y j ^ 2) :=
          (measurable_pi_apply j).pow_const 2
        exact (integral_map (hEval i).aemeasurable hm.aestronglyMeasurable).symm
      rw [hSq]
      simp only [covariance, id_eq, ← pow_two]
      exact sub_le_self _ (sq_nonneg _)
  exact independent_squaredColumns_lower_tail_of_moment hn hY hInd ha
    (retainedDenominatorCap_pos _ _ _) hq hI hQ hFloor
    (retainedDenominatorCap_budget _ hq (sub_pos.mpr hav))


/-- The fixed cap and exponent for a good mask with covariance error at most
one half. They use only the uniform envelope moment and its exponent. -/
def retainedDenominatorExponent (B q : ℝ) : ℝ :=
  (1 / 4 : ℝ) ^ 2 / (64 * (retainedDenominatorCap (2 * B ^ q) q (1 / 4) ^ 2) ^ 2)

theorem retainedDenominatorExponent_pos (B q : ℝ) :
    0 < retainedDenominatorExponent B q := by
  unfold retainedDenominatorExponent
  have := retainedDenominatorCap_pos (2 * B ^ q) q (1 / 4)
  positivity


/-- Smallness of the balanced manuscript rate entails the linear logarithmic
condition used to calibrate the denominator tail. -/
theorem retainedDenominator_size_of_balance {B q N H ell : ℝ}
    (hq : 0 < q) (hN : 0 < N) (hH : 1 ≤ H) (hell : 1 ≤ ell)
    (hT : 1 ≤ envelopeTruncationCutoff N H ell q)
    (hSize : Real.sqrt (N * H) * (envelopeTruncationCutoff N H ell q) ^ (1 - q) ≤
      Real.sqrt (retainedDenominatorExponent B q / 2)) :
    2 * H ≤ N * retainedDenominatorExponent B q := by
  let T := envelopeTruncationCutoff N H ell q
  let A := Real.sqrt (N * H) * T ^ (1 - q)
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hell₀ : 0 < ell := zero_lt_one.trans_le hell
  have hL : 1 ≤ Real.sqrt ell := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hell
  have hFactor : 1 ≤ T * H * Real.sqrt ell :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT hH) hL
  have hRatio : Real.sqrt H / Real.sqrt N ≤ A := by
    change Real.sqrt H / Real.sqrt N ≤ Real.sqrt (N * H) * T ^ (1 - q)
    rw [envelopeTruncation_balance hN hH₀ hell₀ hq]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg N)
    have h := mul_le_mul_of_nonneg_right hFactor (Real.sqrt_nonneg H)
    nlinarith only [h]
  have hLow : H / N ≤ A ^ 2 := by
    simpa only [div_pow, Real.sq_sqrt hH₀.le, Real.sq_sqrt hN.le] using
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg H) (Real.sqrt_nonneg N)) hRatio 2
  have hExp := retainedDenominatorExponent_pos B q
  have hUp : A ^ 2 ≤ retainedDenominatorExponent B q / 2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ retainedDenominatorExponent B q / 2)] using
      pow_le_pow_left₀ ((div_nonneg (Real.sqrt_nonneg H) (Real.sqrt_nonneg N)).trans hRatio) hSize 2
  have h := (div_le_iff₀ hN).1 (hLow.trans hUp)
  nlinarith only [h]

/-- The uncentered empirical second moments are at least `1 / 8` on a good
mask, outside the fixed-cap exponential event. -/
theorem retainedEnvelope_denominator_lower_tail_goodMask
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    {B T q : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 0 < n) (mask : Fin n → Bool)
    (R : Matrix (Fin d) (Fin d) ℝ) (hDiag : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2) :
    (conditionalGoodProductLaw laws T).real
      {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope mask) x j < 1 / 8} ≤
      (d : ℝ) * Real.exp (-((n : ℝ) * retainedDenominatorExponent B q)) := by
  let C := conditionalCovarianceForMask laws T mask
  have hCov (j : Fin d) : (1 / 2 : ℝ) ≤ C j j := by
    have hs : |(C - R) j j| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (fun k => (C - R) j k) j).trans
        ((norm_le_pi_norm (fun k l => (C - R) k l) j).trans hGood)
    rw [Matrix.sub_apply, hDiag j] at hs
    linarith only [(abs_le.mp hs).1]
  have hTail := retainedEnvelope_denominator_lower_tail laws hMom hn
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) mask hCov
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSet :
      {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope mask) x j < 1 / 8} =
        {x | ∃ j, ∑ i, rawRetainedEnvelope (d := d) mask i x j ^ 2 < (n : ℝ) * (1 / 4) / 2} := by
    rw [show (n : ℝ) * (1 / 4) / 2 = (1 / 8 : ℝ) * n by ring]
    ext x
    simp only [Set.mem_setOf_eq, empiricalSecondMoment, one_div (n : ℝ), ← div_eq_inv_mul,
      div_lt_iff₀ hn']
  rw [hSet]
  simpa only [retainedDenominatorExponent, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
    mul_div_assoc] using hTail

/-- The retained-denominator exceptional probability is below the required
relative-tail scale once the logarithmic complexity is small enough. -/
theorem retainedDenominator_exp_le_relativeBudget {B q α : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hSize : 2 * rectangleLogScale n d α ≤ (n : ℝ) * retainedDenominatorExponent B q) :
    (d : ℝ) * Real.exp (-((n : ℝ) * retainedDenominatorExponent B q)) ≤ α / (n : ℝ) ^ 2 := by
  let H := rectangleLogScale n d α
  change 2 * H ≤ _ at hSize
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hExp : Real.exp (-H) ≤ α / ((n : ℝ) * d) := by
    have hInv : (n : ℝ) * d / α ≤ Real.exp H := by
      unfold H rectangleLogScale
      rw [Real.exp_log (by positivity)]
      apply div_le_div_of_nonneg_right _ hα.le
      have h₁ : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n : ℝ) * d by positivity)]
    rw [Real.exp_neg]
    simpa only [inv_div] using (inv_le_inv₀ (Real.exp_pos H) (by positivity)).2 hInv
  calc
    _ ≤ (d : ℝ) * Real.exp (-2 * H) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hSize])) hd'.le
    _ = (d : ℝ) * Real.exp (-H) ^ 2 := by
      rw [show -2 * H = -H + -H by ring, Real.exp_add, pow_two]
    _ ≤ (d : ℝ) * (α / ((n : ℝ) * d)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) hExp 2) hd'.le
    _ = (α / (n : ℝ) ^ 2) * (α / (d : ℝ)) := by
      field_simp [hn'.ne', hd'.ne']
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hd').2 (hα₁.trans hd₁))

/-- A good mask has a common uncentered denominator event with conditional
exception probability at most `α / n²`. -/
theorem retainedEnvelope_denominator_lower_tail_relativeBudget
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    {B T q α : ℝ}
    (hMom : ∀ i, ConditionalTruncationMomentHypotheses (laws i) B T q)
    (hn : 0 < n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) (mask : Fin n → Bool)
    (R : Matrix (Fin d) (Fin d) ℝ) (hDiag : ∀ j, R j j = 1)
    (hGood : matrixMaxEntryNorm (conditionalCovarianceForMask laws T mask - R) ≤ 1 / 2)
    (hSize : 2 * rectangleLogScale n d α ≤ (n : ℝ) * retainedDenominatorExponent B q) :
    (conditionalGoodProductLaw laws T).real
      {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope mask) x j < 1 / 8} ≤ α / (n : ℝ) ^ 2 :=
  (retainedEnvelope_denominator_lower_tail_goodMask laws hMom hn mask R hDiag hGood).trans
    (retainedDenominator_exp_le_relativeBudget hn hd hα hα₁ hSize)


theorem measurableSet_retainedEnvelope_denominator_failure
    (mask : Fin n → Bool) (c : ℝ) :
    MeasurableSet {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope (d := d) mask) x j < c} := by
  simp only [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  apply measurableSet_lt _ measurable_const
  have hm (i : Fin n) : Measurable (fun x : Fin n → Vector d => rawRetainedEnvelope mask i x j) := by
    unfold rawRetainedEnvelope
    split
    · exact measurable_const
    · exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (Finset.measurable_sum _ (fun i _ => (hm i).pow_const 2)).const_mul _

/-- Fixing the discarded values leaves the conditional retained denominator
event unchanged under the actual discarded-data kernel. -/
theorem retainedEnvelope_denominator_kernel_eq
    (laws : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (laws i)]
    (T c : ℝ) (tag : TruncationTag d n) :
    (conditionalTruncationKernel laws T tag).real
      {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope tag.1) x j < c} =
      (conditionalGoodProductLaw laws T).real
        {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope tag.1) x j < c} := by
  let E := {x | ∃ j, empiricalSecondMoment (rawRetainedEnvelope (d := d) tag.1) x j < c}
  let F := fun g => selectConditionalArrays tag.1 (tag.2, g)
  have hF : Measurable F :=
    (measurable_selectConditionalArrays tag.1).comp (measurable_const.prodMk measurable_id)
  have hE : MeasurableSet E := measurableSet_retainedEnvelope_denominator_failure tag.1 c
  have hRaw (g : Fin n → Vector d) (i : Fin n) :
      rawRetainedEnvelope tag.1 i (F g) = rawRetainedEnvelope tag.1 i g := by
    unfold F rawRetainedEnvelope selectConditionalArrays
    split_ifs <;> rfl
  have hPre : F ⁻¹' E = E := by
    ext g
    simp only [Set.mem_preimage, E, Set.mem_setOf_eq, empiricalSecondMoment, hRaw]
  change (conditionalTruncationKernel laws T tag).real E = (conditionalGoodProductLaw laws T).real E
  rw [conditionalTruncationKernel_apply, Measure.real, Measure.real]
  change ((conditionalGoodProductLaw laws T).map F E).toReal = _
  rw [Measure.map_apply hF hE, hPre]

end

end ModerateDeviations
