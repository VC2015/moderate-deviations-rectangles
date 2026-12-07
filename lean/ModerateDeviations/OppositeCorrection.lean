import ModerateDeviations.Model
import ModerateDeviations.Multipliers
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The opposite-pair correction in Appendix B. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators InnerProductSpace

noncomputable section

/-- An aggregate correlation of minus one forces observation-wise
opposition on one common event of probability one. -/
theorem Observations.ae_observation_columns_opposite
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {j k : Fin d}
    (hCorr : correlation μ X j k = -1) :
    ∀ᵐ ω ∂μ, ∀ i, X i ω k = -X i ω j := by
  let Q (i : Fin n) := ∫ ω, (X i ω j + X i ω k) ^ 2 ∂μ
  have hIntegrable (i : Fin n) :
      Integrable (fun ω => (X i ω j + X i ω k) ^ 2) μ := by
    have hp := (h.squareIntegrable i j).add (h.squareIntegrable i k)
    simpa only [pow_two] using hp.integrable_mul hp
  have hExpand (i : Fin n) : Q i =
      (∫ ω, X i ω j ^ 2 ∂μ) + (∫ ω, X i ω k ^ 2 ∂μ) +
        2 * (∫ ω, X i ω j * X i ω k ∂μ) := by
    have hj : Integrable (fun ω => X i ω j ^ 2) μ := by
      simpa only [pow_two] using (h.squareIntegrable i j).integrable_mul (h.squareIntegrable i j)
    have hk : Integrable (fun ω => X i ω k ^ 2) μ := by
      simpa only [pow_two] using (h.squareIntegrable i k).integrable_mul (h.squareIntegrable i k)
    have hjk : Integrable (fun ω => X i ω j * X i ω k) μ :=
      (h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k)
    unfold Q
    rw [show (fun ω => (X i ω j + X i ω k) ^ 2) =
        (fun ω => (X i ω j ^ 2 + X i ω k ^ 2) + 2 * (X i ω j * X i ω k)) by
          funext ω
          ring]
    calc
      _ = (∫ ω, X i ω j ^ 2 + X i ω k ^ 2 ∂μ) +
          (∫ ω, 2 * (X i ω j * X i ω k) ∂μ) :=
        integral_add (hj.add hk) (hjk.const_mul 2)
      _ = _ := by
        rw [show (∫ ω, X i ω j ^ 2 + X i ω k ^ 2 ∂μ) =
          (∫ ω, X i ω j ^ 2 ∂μ) + (∫ ω, X i ω k ^ 2 ∂μ) from integral_add hj hk,
          integral_const_mul]
  have hSumExpand : (∑ i, Q i) =
      (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) + (∑ i, ∫ ω, X i ω k ^ 2 ∂μ) +
        2 * (∑ i, ∫ ω, X i ω j * X i ω k ∂μ) := by
    simp only [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hScaled : (1 / (n : ℝ)) * (∑ i, Q i) = 0 := by
    rw [hSumExpand, mul_add, mul_add, mul_left_comm (1 / (n : ℝ)) 2,
      h.aggregateVariance j, h.aggregateVariance k, ← h.correlation_apply, hCorr]
    norm_num
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hSum : ∑ i, Q i = 0 := (mul_eq_zero.mp hScaled).resolve_left (one_div_ne_zero hn.ne')
  have hNonneg (i : Fin n) : 0 ≤ Q i := integral_nonneg (fun ω => sq_nonneg _)
  rw [ae_all_iff]
  intro i
  have hQi : Q i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hNonneg i)).mp hSum i (Finset.mem_univ i)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (hIntegrable i)).mp hQi]
    with ω hω
  have hz : X i ω j + X i ω k = 0 := sq_eq_zero_iff.mp hω
  linarith only [hz]

theorem multiplierCoefficients_opposite {n d : ℕ} {sample : Fin n → Vector d} {j k : Fin d}
    (hOpp : ∀ i, sample i k = -sample i j) (centered standardized : Bool) (i : Fin n) :
    multiplierCoefficients centered standardized sample k i =
      -multiplierCoefficients centered standardized sample j i := by
  have hMean : multiplierSampleMean sample k = -multiplierSampleMean sample j := by
    simp only [multiplierSampleMean, hOpp, Finset.sum_neg_distrib, mul_neg]
  have hResidual (l : Fin n) :
      multiplierResidual centered sample l k = -multiplierResidual centered sample l j := by
    cases centered <;> simp [multiplierResidual, hOpp, hMean] <;> ring
  have hDenom : multiplierDenominator centered standardized sample k =
      multiplierDenominator centered standardized sample j := by
    cases standardized <;> simp [multiplierDenominator, hResidual]
  simp only [multiplierCoefficients, hResidual, hDenom, neg_div]

/-- Perfect opposition is preserved for all four multipliers with the same
observations and Gaussian draw, including zero empirical variance. -/
theorem Observations.ae_multiplierDraw_opposite
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {j k : Fin d}
    (hCorr : correlation μ X j k = -1) :
    ∀ᵐ ω ∂μ, ∀ (centered standardized : Bool) (e : Vector n),
      multiplierDraw centered standardized (fun i => X i ω) e k =
        -multiplierDraw centered standardized (fun i => X i ω) e j := by
  filter_upwards [h.ae_observation_columns_opposite hCorr] with ω hω
  intro centered standardized e
  simp only [multiplierDraw, Matrix.mulVec, dotProduct,
    multiplierCoefficients_opposite hω centered standardized, neg_mul, Finset.sum_neg_distrib]


private def axialCoefficient (t : ℝ) : ℝ := t ^ 2 / 2 - 1

private def transverseCoefficient (t : ℝ) : ℝ := t * Real.sqrt (1 - t ^ 2 / 4)

private theorem transverse_radicand {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 / 4 ≤ 1 - t ^ 2 / 4 := by
  have htSq : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
  linarith

private theorem coefficients_unit {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    axialCoefficient t ^ 2 + transverseCoefficient t ^ 2 = 1 := by
  have hRad := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (transverse_radicand ht₀ ht₁)
  unfold axialCoefficient transverseCoefficient
  rw [mul_pow, Real.sq_sqrt hRad]
  ring

private theorem axialCoefficient_diff {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |axialCoefficient s - axialCoefficient t| ≤ |s - t| := by
  rw [show axialCoefficient s - axialCoefficient t = (s - t) * ((s + t) / 2) by
    unfold axialCoefficient; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + t) / 2)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : (s + t) / 2 ≤ 1)
    (abs_nonneg (s - t))

private theorem transverseCoefficient_diff {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |transverseCoefficient s - transverseCoefficient t| ≤ 2 * |s - t| := by
  let a := Real.sqrt (1 - s ^ 2 / 4)
  let b := Real.sqrt (1 - t ^ 2 / 4)
  have haSq : a ^ 2 = 1 - s ^ 2 / 4 :=
    Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (transverse_radicand hs₀ hs₁))
  have hbSq : b ^ 2 = 1 - t ^ 2 / 4 :=
    Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (transverse_radicand ht₀ ht₁))
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have ha₁ : a ≤ 1 := (sq_le_sq₀ ha₀ zero_le_one).mp (by rw [haSq]; nlinarith [sq_nonneg s])
  have hHalf (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
      1 / 2 ≤ Real.sqrt (1 - v ^ 2 / 4) := by
    have hRad := transverse_radicand hv₀ hv₁
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hRad)]
    linarith
  have hab : 1 ≤ a + b := by
    have haHalf : 1 / 2 ≤ a := hHalf s hs₀ hs₁
    have hbHalf : 1 / 2 ≤ b := hHalf t ht₀ ht₁
    linarith
  have hDiff : |a - b| ≤ |s - t| := by
    have heq : (a - b) * (a + b) = (t - s) * ((s + t) / 4) := by nlinarith only [haSq, hbSq]
    calc
      _ = |a - b| * 1 := (mul_one _).symm
      _ ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = |t - s| * ((s + t) / 4) := by
        rw [← abs_of_nonneg (add_nonneg ha₀ hb₀), ← abs_mul, heq, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (s + t) / 4)]
      _ ≤ |s - t| := by
        rw [abs_sub_comm t s]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : (s + t) / 4 ≤ 1)
          (abs_nonneg (s - t))
  change |s * a - t * b| ≤ _
  rw [show s * a - t * b = (s - t) * a + t * (a - b) by ring]
  calc
    _ ≤ |(s - t) * a| + |t * (a - b)| := abs_add_le _ _
    _ = |s - t| * a + t * |a - b| := by rw [abs_mul, abs_mul, abs_of_nonneg ha₀, abs_of_nonneg ht₀]
    _ ≤ |s - t| + |s - t| := add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ (abs_nonneg (s - t)))
      (by simpa only [one_mul] using mul_le_mul ht₁ hDiff (abs_nonneg (a - b)) zero_le_one)
    _ = _ := by ring

private theorem unit_pair_chord_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hNear : ‖u + v‖ ≤ 1) (hPerp : ∃ z : E, ‖z‖ = 1 ∧ ⟪u, z⟫_ℝ = 0) :
    ∃ z : E, ‖z‖ = 1 ∧ ⟪u, z⟫_ℝ = 0 ∧
      v = axialCoefficient ‖u + v‖ • u + transverseCoefficient ‖u + v‖ • z := by
  let t := ‖u + v‖
  have ht₀ : 0 ≤ t := norm_nonneg _
  change ∃ z : E, ‖z‖ = 1 ∧ ⟪u, z⟫_ℝ = 0 ∧
    v = axialCoefficient t • u + transverseCoefficient t • z
  by_cases ht : t = 0
  · obtain ⟨z, hz, huz⟩ := hPerp
    refine ⟨z, hz, huz, ?_⟩
    have hzsum : u + v = 0 := norm_eq_zero.mp ht
    have hvNeg : v = -u := calc
      v = (u + v) - u := by abel
      _ = -u := by rw [hzsum, zero_sub]
    simpa [ht, axialCoefficient, transverseCoefficient] using hvNeg
  · have htPos := lt_of_le_of_ne ht₀ (Ne.symm ht)
    have hCoeffPos : 0 < transverseCoefficient t :=
      mul_pos htPos (Real.sqrt_pos.mpr ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
        (transverse_radicand ht₀ hNear)))
    have hInner : ⟪u, v⟫_ℝ = axialCoefficient t := by
      have hs := norm_add_sq_real u v
      rw [hu, hv] at hs
      change t ^ 2 = _ at hs
      unfold axialCoefficient
      linarith only [hs]
    let y := v - axialCoefficient t • u
    have hyOrth : ⟪u, y⟫_ℝ = 0 := by
      simp [y, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hInner]
    have hySq : ‖y‖ ^ 2 = transverseCoefficient t ^ 2 := by
      have hUnit := coefficients_unit ht₀ hNear
      simp only [y, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u v, hInner, hv,
        norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
      nlinarith only [hUnit]
    have hyNorm := (sq_eq_sq₀ (norm_nonneg _) hCoeffPos.le).mp hySq
    let z := (transverseCoefficient t)⁻¹ • y
    refine ⟨z, ?_, ?_, ?_⟩
    · simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCoeffPos), hyNorm]
      exact inv_mul_cancel₀ hCoeffPos.ne'
    · simp [z, real_inner_smul_right, hyOrth]
    · have heq : transverseCoefficient t • z = y := by
        simp only [z, smul_smul, mul_inv_cancel₀ hCoeffPos.ne', one_smul]
      rw [heq]
      dsimp only [y]
      abel

/-- A unit pair close to opposition can be corrected to the prescribed
population inner product. The correction is bounded by three times the
error in the opposition chord. The perpendicular direction is used when
the empirical pair is exactly opposite. -/
theorem exists_nearby_unit_with_prescribed_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hNear : ‖u + v‖ ≤ 1) (hPerp : ∃ z : E, ‖z‖ = 1 ∧ ⟪u, z⟫_ℝ = 0)
    {r : ℝ} (hr : -1 ≤ r) (hrNear : Real.sqrt (2 * (1 + r)) ≤ 1) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = r ∧
      ‖w - v‖ ≤ 3 * |Real.sqrt (2 * (1 + r)) - ‖u + v‖| := by
  let t := ‖u + v‖
  let s := Real.sqrt (2 * (1 + r))
  obtain ⟨z, hz, huz, hvEq⟩ := unit_pair_chord_decomposition hu hv hNear hPerp
  change v = axialCoefficient t • u + transverseCoefficient t • z at hvEq
  have ht₀ : 0 ≤ t := norm_nonneg _
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = 2 * (1 + r) := Real.sq_sqrt (by linarith)
  have hsAxial : axialCoefficient s = r := by unfold axialCoefficient; rw [hsSq]; ring
  let w := axialCoefficient s • u + transverseCoefficient s • z
  refine ⟨w, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    calc
      _ = axialCoefficient s ^ 2 + transverseCoefficient s ^ 2 := by
        simp [w, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
          real_inner_smul_right, hu, hz, huz, sq_abs]
      _ = _ := by simpa only [one_pow] using coefficients_unit hs₀ hrNear
  · simp [w, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, huz, hsAxial]
  · have hWv : w - v = (axialCoefficient s - axialCoefficient t) • u +
        (transverseCoefficient s - transverseCoefficient t) • z := by
      rw [hvEq, sub_smul, sub_smul]
      dsimp only [w]
      abel
    rw [hWv]
    calc
      _ ≤ ‖(axialCoefficient s - axialCoefficient t) • u‖ +
          ‖(transverseCoefficient s - transverseCoefficient t) • z‖ := norm_add_le _ _
      _ = |axialCoefficient s - axialCoefficient t| +
          |transverseCoefficient s - transverseCoefficient t| := by
        simp [norm_smul, Real.norm_eq_abs, hu, hz]
      _ ≤ |s - t| + 2 * |s - t| := add_le_add (axialCoefficient_diff hs₀ hrNear ht₀ hNear)
        (transverseCoefficient_diff hs₀ hrNear ht₀ hNear)
      _ = _ := by change _ = 3 * |s - t|; ring

end

end ModerateDeviations
