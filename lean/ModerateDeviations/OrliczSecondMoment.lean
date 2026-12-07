import ModerateDeviations.OrliczClippingCoupling
import ModerateDeviations.Denominator

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ} {K γ a u : ℝ}

private theorem fourth_le_weibullMajorant (hK : 0 < K) (hγ : 1 ≤ γ) (x : ℝ) :
    x ^ 4 ≤ (24 * Real.exp 1 * K ^ 4) * Real.exp (weibullEnergy K γ x) := by
  let y := |x| / K
  have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hK.le
  have hLinear : y ≤ 1 + y ^ γ := by
    by_cases h : 1 ≤ y
    · have hp := Real.rpow_le_rpow_of_exponent_le h hγ
      rw [Real.rpow_one] at hp
      linarith
    · linarith [Real.rpow_nonneg hy γ]
  have hExp : Real.exp y ≤ Real.exp 1 * Real.exp (weibullEnergy K γ x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hLinear
  have hFourth : y ^ 4 ≤ 24 * Real.exp y := by
    have hh := Real.pow_div_factorial_le_exp y hy 4
    norm_num at hh
    linarith
  calc
    _ = y ^ 4 * K ^ 4 := by
      dsimp [y]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hK.ne')]
      simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
    _ ≤ (24 * Real.exp y) * K ^ 4 := mul_le_mul_of_nonneg_right hFourth (by positivity)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 24))
        (by positivity : 0 ≤ K ^ 4)).trans_eq
      ring

theorem OrliczMomentBound.integrable_fourth {X : Ω → ℝ}
    (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) : Integrable (fun ω => X ω ^ 4) μ := by
  have hm := h.measurable.pow_const (4 : ℕ)
  refine (h.integrable_exp.const_mul (24 * Real.exp 1 * K ^ 4)).mono' hm.aestronglyMeasurable
    (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ X ω ^ 4)]
  exact fourth_le_weibullMajorant h.scale_pos hγ (X ω)

theorem OrliczMomentBound.integral_fourth_le {X : Ω → ℝ}
    (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) :
    (∫ ω, X ω ^ 4 ∂μ) ≤ 48 * Real.exp 1 * K ^ 4 := by
  let D := 24 * Real.exp 1 * K ^ 4
  calc
    _ ≤ ∫ ω, D * Real.exp (weibullEnergy K γ (X ω)) ∂μ :=
      integral_mono (h.integrable_fourth hγ) (h.integrable_exp.const_mul D)
        (fun ω => fourth_le_weibullMajorant h.scale_pos hγ (X ω))
    _ = D * (∫ ω, Real.exp (weibullEnergy K γ (X ω)) ∂μ) := integral_const_mul _ _
    _ ≤ D * 2 := mul_le_mul_of_nonneg_left h.integral_exp_le (by dsimp [D]; positivity)
    _ = _ := by dsimp [D]; ring

theorem OrliczMomentBound.tail_le {X : Ω → ℝ} [IsFiniteMeasure μ]
    (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) (hu : 0 ≤ u) :
    μ.real {ω | orliczClipThreshold K γ u < |X ω|} ≤ 2 * Real.exp (-u) := by
  have hT := orliczClipThreshold_nonneg (γ := γ) h.scale_pos.le hu
  have hSet : {ω | orliczClipThreshold K γ u < |X ω|} ⊆
      {ω | 0 < |clipResidual (orliczClipThreshold K γ u) (X ω)|} := by
    intro ω hω
    change orliczClipThreshold K γ u < |X ω| at hω
    change 0 < |clipResidual (orliczClipThreshold K γ u) (X ω)|
    rwa [abs_clipResidual_eq_sub hT hω, sub_pos]
  have ht := (measureReal_mono (μ := μ) hSet).trans (h.residual_tail_le hγ hu (s := 0) le_rfl)
  simpa only [zero_div, Real.zero_rpow (zero_lt_one.trans_le hγ).ne', neg_zero,
    Real.exp_zero, mul_one] using ht

private theorem abs_clipAt_le_abs {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |clipAt T x| ≤ |x| := by
  rw [abs_le]
  unfold clipAt
  exact ⟨(le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hT) (neg_abs_le x)).trans (le_max_right _ _),
    max_le ((neg_nonpos.mpr hT).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩

private theorem abs_sub_clippedSquare_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |x ^ 2 - clipAt T x ^ 2| ≤ 2 * |x| * |clipResidual T x| := by
  calc
    _ = |x + clipAt T x| * |clipResidual T x| := by
      rw [← abs_mul, clipResidual]
      congr 1
      ring
    _ ≤ (|x| + |clipAt T x|) * |clipResidual T x| :=
      mul_le_mul_of_nonneg_right (abs_add _ _) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_clipAt_le_abs hT x]) (abs_nonneg _)

private theorem abs_sub_clippedSquare_le_residual {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |x ^ 2 - clipAt T x ^ 2| ≤ 2 * T * |clipResidual T x| + clipResidual T x ^ 2 := by
  have hIdent : x ^ 2 - clipAt T x ^ 2 = 2 * clipAt T x * clipResidual T x + clipResidual T x ^ 2 := by
    unfold clipResidual
    ring
  rw [hIdent]
  apply (abs_add _ _).trans
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (sq_nonneg (clipResidual T x))]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_clipAt_le hT x) (by norm_num)) (abs_nonneg _)) _

variable [IsProbabilityMeasure μ]

private theorem orliczAbsResidualSum_tail (X : Fin n → Ω → ℝ)
    (hK : 0 < K) (hX : ∀ i, OrliczMomentBound μ (X i) K γ) (hind : iIndepFun X μ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (u : ℝ) :
    let T := orliczClipThreshold K γ a
    μ.real {ω | K * (u + (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))) <
      ∑ i, |clipResidual T (X i ω)|} ≤ Real.exp (-u) := by
  let T := orliczClipThreshold K γ a
  let b := (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))
  let Y := fun ω => ∑ i, |clipResidual T (X i ω)|
  have hBound := orliczAbsResidualSum_mgf_le X hX hind hγ ha
  change μ.real {ω | K * (u + b) < Y ω} ≤ _
  have hChernoff := measure_ge_le_exp_mul_mgf (X := Y) (t := 1 / K) (K * (u + b))
    (by positivity) hBound.1
  have hSet : {ω | K * (u + b) < Y ω} ⊆ {ω | K * (u + b) ≤ Y ω} :=
    fun ω hω => show K * (u + b) ≤ Y ω from le_of_lt (show K * (u + b) < Y ω from hω)
  apply (measureReal_mono (μ := μ) hSet).trans (hChernoff.trans _)
  calc
    _ ≤ Real.exp (-(1 / K) * (K * (u + b))) * Real.exp b :=
      mul_le_mul_of_nonneg_left hBound.2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; field_simp [hK.ne']; ring

def orliczClippedSquareRadius (n : ℕ) (K T u : ℝ) : ℝ :=
  (Real.sqrt u * (2 * Real.sqrt ((n : ℝ) * (48 * Real.exp 1 * K ^ 4))) + u * (2 * T ^ 2)) / (n : ℝ)

/-- A bounded and magnitude-reducing coordinate transform has Bernstein
concentration for its empirical squares about their mean. -/
theorem orliczBoundedSquare_coordinate_tail {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) {T : ℝ} (clip : ℝ → ℝ) (hMeas : Measurable clip)
    (hBound : ∀ x, |clip x| ≤ T) (hDom : ∀ x, |clip x| ≤ |x|)
    (hu : 0 < u) (j : Fin d) :
    let Q := fun i ω => clip (X i ω j) ^ 2
    μ.real {ω | orliczClippedSquareRadius n K T u <
      |(1 / (n : ℝ)) * ∑ i, (Q i ω - ∫ w, Q i w ∂μ)|} ≤ 2 * Real.exp (-u) := by
  let Q : Fin n → Ω → ℝ := fun i ω => clip (X i ω j) ^ 2
  let m : Fin n → ℝ := fun i => ∫ ω, Q i ω ∂μ
  let Z : Fin n → Ω → ℝ := fun i ω => Q i ω - m i
  have hT : 0 ≤ T := (abs_nonneg _).trans (hBound 0)
  have hClip : Measurable (fun x : Vector d => clip (x j)) :=
    hMeas.comp (measurable_pi_apply j)
  have hQm (i : Fin n) : Measurable (Q i) := (hClip.comp (h.measurable i)).pow_const 2
  have hQ0 (i : Fin n) (ω : Ω) : 0 ≤ Q i ω := sq_nonneg _
  have hQBound (i : Fin n) (ω : Ω) : Q i ω ≤ T ^ 2 := by
    simpa only [Q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound (X i ω j)) 2
  have hQi (i : Fin n) : Integrable (Q i) μ ∧ Integrable (fun ω => Q i ω ^ 2) μ :=
    integrable_and_sq_of_ae_bound (Q i) (hQm i) (T ^ 2) (sq_nonneg _)
      (ae_of_all μ (fun ω => by rw [abs_of_nonneg (hQ0 i ω)]; exact hQBound i ω))
  have hm0 (i : Fin n) : 0 ≤ m i := integral_nonneg (hQ0 i)
  have hmBound (i : Fin n) : m i ≤ T ^ 2 := by
    simpa only [m, integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono (hQi i).1 (integrable_const (T ^ 2)) (hQBound i)
  have hZm (i : Fin n) : Measurable (Z i) := (hQm i).sub_const _
  have hind : iIndepFun Z μ := h.independent.comp (fun i (x : Vector d) => clip (x j) ^ 2 - m i)
    (fun i => (hClip.pow_const 2).sub_const (m i))
  have hZMean (i : Fin n) : (∫ ω, Z i ω ∂μ) = 0 := by
    dsimp only [Z]
    rw [integral_sub (hQi i).1 (integrable_const (m i))]
    simp [m]
  have hZBound (i : Fin n) : ∀ᵐ ω ∂μ, |Z i ω| ≤ T ^ 2 := by
    apply ae_of_all μ
    intro ω
    change |Q i ω - m i| ≤ T ^ 2
    exact abs_le.mpr ⟨by linarith [hQ0 i ω, hmBound i], by linarith [hQBound i ω, hm0 i]⟩
  have hZSecond (i : Fin n) : (∫ ω, Z i ω ^ 2 ∂μ) ≤ 48 * Real.exp 1 * K ^ 4 := by
    have hLp := (memLp_two_iff_integrable_sq (hQm i).aestronglyMeasurable).mpr (hQi i).2
    refine (integral_centered_sq_le hLp).trans ((integral_mono (hQi i).2 ((hX i j).integrable_fourth hγ) ?_).trans
      ((hX i j).integral_fourth_le hγ))
    intro ω
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hDom (X i ω j)) 4
    simpa only [Q, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using hh
  let L : ℝ≥0 := ⟨Real.sqrt ((n : ℝ) * (48 * Real.exp 1 * K ^ 4)), Real.sqrt_nonneg _⟩
  have hVar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (L : ℝ) ^ 2 := by
    apply (Finset.sum_le_sum (fun i _ => hZSecond i)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L,
      NNReal.coe_mk, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * (48 * Real.exp 1 * K ^ 4))]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  change μ.real {ω | orliczClippedSquareRadius n K T u < |(1 / (n : ℝ)) * ∑ i, Z i ω|} ≤ _
  have hevent : {ω | orliczClippedSquareRadius n K T u < |(1 / (n : ℝ)) * ∑ i, Z i ω|} =
      {ω | Real.sqrt u * (2 * (L : ℝ)) + u * (2 * T ^ 2) < |∑ i, Z i ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq, orliczClippedSquareRadius, one_div, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le),
      L, NNReal.coe_mk]
    rw [mul_comm ((n : ℝ)⁻¹), ← div_eq_mul_inv, div_lt_div_iff_of_pos_right hn]
  rw [hevent]
  exact bounded_sum_abs_tail_of_bound Z hZm hind hZMean (T ^ 2) (sq_nonneg _) L hZBound hVar hu

/-- Bernstein concentration for the actual raw clipped squares, around their
own aggregate expectation. The variance bound uses uniform fourth moments. -/
theorem orliczClippedSquare_coordinate_tail {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hu : 0 < u) (j : Fin d) :
    let T := orliczClipThreshold K γ a
    let Q := fun i ω => clipAt T (X i ω j) ^ 2
    μ.real {ω | orliczClippedSquareRadius n K T u <
      |(1 / (n : ℝ)) * ∑ i, (Q i ω - ∫ w, Q i w ∂μ)|} ≤ 2 * Real.exp (-u) := by
  let T := orliczClipThreshold K γ a
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  exact orliczBoundedSquare_coordinate_tail h hX hγ (clipAt T) (clipAt_continuous T).measurable
    (abs_clipAt_le hT) (abs_clipAt_le_abs hT) hu j

/-- The bias in an individual raw clipped second moment. -/
theorem OrliczMomentBound.clippedSquare_bias_le {X : Ω → ℝ}
    (h : OrliczMomentBound μ X K γ) (hX : MemLp X 2 μ) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    let T := orliczClipThreshold K γ a
    |(∫ ω, X ω ^ 2 ∂μ) - (∫ ω, clipAt T (X ω) ^ 2 ∂μ)| ≤
      2 * T * (K * (2 * Real.exp 1 * Real.exp (-a))) + 4 * Real.exp 1 * K ^ 2 * Real.exp (-a) := by
  let T := orliczClipThreshold K γ a
  let r := fun ω => clipResidual T (X ω)
  let c := fun ω => clipAt T (X ω)
  have hT : 0 ≤ T := orliczClipThreshold_nonneg h.scale_pos.le ha
  have hIntX := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hIntC : Integrable (fun ω => c ω ^ 2) μ :=
    (integrable_and_sq_of_ae_bound c ((clipAt_continuous T).measurable.comp h.measurable) T hT
      (ae_of_all μ fun ω => abs_clipAt_le hT (X ω))).2
  have hIntR2 : Integrable (fun ω => r ω ^ 2) μ := h.integrable_residual_sq hγ ha
  have hRmeas : Measurable r := (clipResidual_continuous T).measurable.comp h.measurable
  have hRLp := (memLp_two_iff_integrable_sq hRmeas.aestronglyMeasurable).mpr hIntR2
  have hIntAbs : Integrable (fun ω => |r ω|) μ := (hRLp.integrable (by norm_num)).norm
  let f := fun ω => X ω ^ 2 - c ω ^ 2
  have hf : Integrable f μ := hIntX.sub hIntC
  change |(∫ ω, X ω ^ 2 ∂μ) - (∫ ω, c ω ^ 2 ∂μ)| ≤ _
  rw [← integral_sub hIntX hIntC]
  calc
    _ ≤ ∫ ω, |f ω| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
    _ ≤ ∫ ω, 2 * T * |r ω| + r ω ^ 2 ∂μ := by
      exact integral_mono hf.norm ((hIntAbs.const_mul _).add hIntR2)
        (fun ω => abs_sub_clippedSquare_le_residual hT (X ω))
    _ = (2 * T) * (∫ ω, |r ω| ∂μ) + (∫ ω, r ω ^ 2 ∂μ) := by
      rw [integral_add (hIntAbs.const_mul (2 * T)) hIntR2, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h.integral_abs_residual_le hγ ha) (by positivity))
      (h.integral_residual_sq_le hγ ha)

/-- Truncation, Bernstein and the two sample tail radii for `V_j - 1`. -/
def orliczEmpiricalSecondMomentRadius (n : ℕ) (K γ a u : ℝ) : ℝ :=
  let T := orliczClipThreshold K γ a
  orliczClippedSquareRadius n K T u +
    2 * orliczClipThreshold K γ u * (K * (u + (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / (n : ℝ) +
    (2 * T * (K * (2 * Real.exp 1 * Real.exp (-a))) + 4 * Real.exp 1 * K ^ 2 * Real.exp (-a))

theorem orliczEmpiricalSecondMoment_coordinate_tail {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hu : 0 < u) (j : Fin d) :
    μ.real {ω | orliczEmpiricalSecondMomentRadius n K γ a u < |empiricalSecondMoment X ω j - 1|} ≤
      (3 + 2 * (n : ℝ)) * Real.exp (-u) := by
  classical
  let T := orliczClipThreshold K γ a
  let U := orliczClipThreshold K γ u
  let L := K * (u + (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))
  let bias := 2 * T * (K * (2 * Real.exp 1 * Real.exp (-a))) + 4 * Real.exp 1 * K ^ 2 * Real.exp (-a)
  let Q : Fin n → Ω → ℝ := fun i ω => clipAt T (X i ω j) ^ 2
  let m : Fin n → ℝ := fun i => ∫ ω, Q i ω ∂μ
  let b : Fin n → ℝ := fun i => ∫ ω, X i ω j ^ 2 ∂μ
  let S : Ω → ℝ := fun ω => ∑ i, |clipResidual T (X i ω j)|
  let E : Fin n → Set Ω := fun i => {ω | U < |X i ω j|}
  let E₁ := {ω | orliczClippedSquareRadius n K T u < |(1 / (n : ℝ)) * ∑ i, (Q i ω - m i)|}
  let E₂ := {ω | L < S ω}
  let E₃ := ⋃ i, E i
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hnInv : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr hn.le
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hU : 0 ≤ U := orliczClipThreshold_nonneg hK.le hu.le
  have hBias : |(1 / (n : ℝ)) * ∑ i, (b i - m i)| ≤ bias := by
    rw [abs_mul, abs_of_nonneg hnInv]
    calc
      _ ≤ 1 / (n : ℝ) * ∑ i, |b i - m i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnInv
      _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, bias := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => (hX i j).clippedSquare_bias_le (h.squareIntegrable i j) hγ ha)) hnInv
      _ = bias := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn.ne']
  have hSplit (ω : Ω) : empiricalSecondMoment X ω j - 1 =
      (1 / (n : ℝ)) * (∑ i, (Q i ω - m i)) + (1 / (n : ℝ)) * (∑ i, (X i ω j ^ 2 - Q i ω)) -
        (1 / (n : ℝ)) * (∑ i, (b i - m i)) := by
    calc
      _ = empiricalSecondMoment X ω j - (1 / (n : ℝ)) * (∑ i, b i) :=
        congrArg (empiricalSecondMoment X ω j - ·) (h.aggregateVariance j).symm
      _ = _ := by
        simp only [empiricalSecondMoment, Finset.sum_sub_distrib]
        ring
  have hSet : {ω | orliczEmpiricalSecondMomentRadius n K γ a u < |empiricalSecondMoment X ω j - 1|} ⊆
      (E₁ ∪ E₂) ∪ E₃ := by
    intro ω hω
    by_cases hBad : ω ∈ (E₁ ∪ E₂) ∪ E₃
    · exact hBad
    exfalso
    have hClip : |(1 / (n : ℝ)) * ∑ i, (Q i ω - m i)| ≤ orliczClippedSquareRadius n K T u :=
      le_of_not_gt (fun hh => hBad (Or.inl (Or.inl hh)))
    have hRes : S ω ≤ L := le_of_not_gt (fun hh => hBad (Or.inl (Or.inr hh)))
    have hPoint (i : Fin n) : |X i ω j| ≤ U := le_of_not_gt (fun hh => hBad
      (Or.inr (Set.mem_iUnion.mpr ⟨i, hh⟩)))
    have hPerturb : |(1 / (n : ℝ)) * ∑ i, (X i ω j ^ 2 - Q i ω)| ≤ 2 * U * L / (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg hnInv]
      have hEach (i : Fin n) : |X i ω j ^ 2 - Q i ω| ≤ 2 * U * |clipResidual T (X i ω j)| :=
        (abs_sub_clippedSquare_le hT _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPoint i) (by norm_num)) (abs_nonneg _))
      calc
        _ ≤ (1 / (n : ℝ)) * ∑ i, |X i ω j ^ 2 - Q i ω| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnInv
        _ ≤ (1 / (n : ℝ)) * ∑ i, 2 * U * |clipResidual T (X i ω j)| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hEach i)) hnInv
        _ = (1 / (n : ℝ)) * (2 * U * S ω) := by simp only [S, ← Finset.mul_sum]
        _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRes (by positivity)) hnInv).trans_eq (by ring)
    have hGood : |empiricalSecondMoment X ω j - 1| ≤ orliczEmpiricalSecondMomentRadius n K γ a u := by
      rw [hSplit]
      exact (abs_sub _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add hClip hPerturb)) hBias)
    exact (not_lt_of_ge hGood) hω
  have hE₁ : μ.real E₁ ≤ 2 * Real.exp (-u) := orliczClippedSquare_coordinate_tail h hK hX hγ ha hu j
  have hE₂ : μ.real E₂ ≤ Real.exp (-u) := orliczAbsResidualSum_tail (fun i ω => X i ω j)
    hK (fun i => hX i j) (h.independent.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)) hγ ha u
  have hE₃ : μ.real E₃ ≤ (n : ℝ) * (2 * Real.exp (-u)) := by
    calc
      _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, 2 * Real.exp (-u) := Finset.sum_le_sum (fun i _ => (hX i j).tail_le hγ hu.le)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ μ.real ((E₁ ∪ E₂) ∪ E₃) := measureReal_mono hSet
    _ ≤ μ.real E₁ + μ.real E₂ + μ.real E₃ :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ 2 * Real.exp (-u) + Real.exp (-u) + (n : ℝ) * (2 * Real.exp (-u)) :=
      add_le_add (add_le_add hE₁ hE₂) hE₃
    _ = _ := by ring

/-- An actual simultaneous empirical-second-moment bound in the general-γ
observation model, valid in particular on an independent replicated array. -/
theorem orliczEmpiricalSecondMoment_tail {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hu : 0 < u) :
    μ.real {ω | ∃ j, orliczEmpiricalSecondMomentRadius n K γ a u < |empiricalSecondMoment X ω j - 1|} ≤
      (d : ℝ) * ((3 + 2 * (n : ℝ)) * Real.exp (-u)) := by
  let E (j : Fin d) := {ω | orliczEmpiricalSecondMomentRadius n K γ a u < |empiricalSecondMoment X ω j - 1|}
  have hE : {ω | ∃ j, orliczEmpiricalSecondMomentRadius n K γ a u < |empiricalSecondMoment X ω j - 1|} =
      ⋃ j, E j := by ext ω; simp [E]
  rw [hE]
  calc
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin d, (3 + 2 * (n : ℝ)) * Real.exp (-u) := Finset.sum_le_sum (fun j _ =>
      orliczEmpiricalSecondMoment_coordinate_tail h hK hX hγ ha hu j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end ModerateDeviations
