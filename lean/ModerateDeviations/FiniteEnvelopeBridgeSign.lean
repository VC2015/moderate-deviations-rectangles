import ModerateDeviations.BoundedBridgeIntegral
import ModerateDeviations.BridgeSignArray

/-! The signed population comparison at a positive coordinate variance floor. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The uncentered rows are centered by the independent signs. Positive
population coordinate scales are sufficient for the bounded signed CLT. -/
theorem populationSignPower_additive_of_variance_floor
    {Ω : Type*} [MeasurableSpace Ω] {n d m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Fin n → Ω → Vector d} (hn : 2 ≤ n) (hd : 0 < d) (hm : 0 < m)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B)
    (σ : Vector d) (hFloor : ∀ j, (1 / 2 : ℝ) ≤ σ j)
    (hScale : ∀ j, σ j ^ 2 = bridgeSecondMoment μ Y j j)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = bridgeSecondMoment μ Y)
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ Y A.carrier -
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
        boundedBridgeConditionalRate n d m B := by
  let scale : Vector d → Vector d := fun z j => z j / σ j
  let Z : Fin n → Ω → Vector d := fun i ω => scale (Y i ω)
  have hPos (j : Fin d) : 0 < σ j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hFloor j)
  have hScaleMeas : Measurable scale :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j).div_const _
  have hZ (i : Fin n) : Measurable (Z i) := hScaleMeas.comp (hY i)
  have hZInd : iIndepFun Z μ := hInd.comp (fun _ => scale) (fun _ => hScaleMeas)
  have hB' : 0 ≤ B / (1 / 2 : ℝ) := div_nonneg hB (by norm_num)
  have hZBound (i : Fin n) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ B / (1 / 2 : ℝ) := by
    filter_upwards [hBound i] with ω hω
    apply (pi_norm_le_iff_of_nonneg hB').mpr
    intro j
    rw [Real.norm_eq_abs, show Z i ω j = Y i ω j / σ j from rfl, abs_div, abs_of_pos (hPos j)]
    exact div_le_div₀ hB (by simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (Y i ω) j).trans hω) (by norm_num) (hFloor j)
  have hSecond (j k : Fin d) :
      bridgeSecondMoment μ Z j k = bridgeSecondMoment μ Y j k / (σ j * σ k) := by
    unfold bridgeSecondMoment
    have hProd (i : Fin n) (ω : Ω) :
        Z i ω j * Z i ω k = (Y i ω j * Y i ω k) / (σ j * σ k) :=
      div_mul_div_comm _ _ _ _
    simp_rw [hProd, integral_div, ← Finset.sum_div]
    exact (mul_div_assoc _ _ _).symm
  have hUnit (j : Fin d) : (1 / (n : ℝ)) * (∑ i, ∫ ω, Z i ω j ^ 2 ∂μ) = 1 := by
    change (1 / (n : ℝ)) * (∑ i, ∫ ω, Z i ω j ^ 2 ∂μ) = _
    simp_rw [pow_two]
    change bridgeSecondMoment μ Z j j = 1
    rw [hSecond, ← hScale, pow_two, div_self (mul_ne_zero (hPos j).ne' (hPos j).ne')]
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j => (σ j)⁻¹
  let G := D * F
  have hDiagScale (z : Vector d) : D.mulVec z = scale z := by
    ext j
    simp [D, scale, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  have hGramD : D * (F * F.transpose) * D.transpose = bridgeSecondMoment μ Z := by
    rw [hF]
    ext j k
    rw [hSecond]
    simp [D, div_eq_mul_inv]
    ring
  have hG : G * G.transpose = bridgeSecondMoment μ Z := by
    simpa only [G, Matrix.transpose_mul, ← Matrix.mul_assoc] using hGramD
  have hDiag (j : Fin d) : (G * G.transpose) j j ≤ 1 := by
    rw [hG]
    simpa only [bridgeSecondMoment, ← pow_two] using (hUnit j).le
  have hWidth : gaussianMaximumMean G ≤ 2 * Real.sqrt (dimensionLog d) := by
    simpa only [one_mul] using gaussianMaximumMean_le_of_diagonal_le hd G zero_le_one hDiag
  let Q := bridgeScaleRectangle A σ hPos
  have hSet : scale ⁻¹' Q.carrier = A.carrier := by
    ext z
    exact mem_bridgeScaleRectangle A σ hPos z
  have hDraw (ω : Ω) (e : Vector n) : multiplierDraw false false (fun i => Z i ω) e =
      scale (multiplierDraw false false (fun i => Y i ω) e) := by
    ext j
    simp only [multiplierDraw_apply, multiplierResidual, multiplierDenominator,
      Bool.false_eq_true, if_false, Z, scale]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_div, div_div, mul_comm (σ j)]
  have hSigned : sharedRademacherNoExitProbability m μ Z Q.carrier =
      sharedRademacherNoExitProbability m μ Y A.carrier := by
    unfold sharedRademacherNoExitProbability sharedSampleNoExitProbability
    congr 1
    ext z
    simp only [Set.mem_setOf_eq, hDraw]
    exact forall_congr' fun r => mem_bridgeScaleRectangle A σ hPos _
  have hLaw : (gaussianLaw F).map scale = gaussianLaw G := by
    rw [show scale = D.mulVec from (funext hDiagScale).symm]
    unfold gaussianLaw
    rw [Measure.map_map (measurable_mulVec D) (measurable_mulVec F)]
    congr 1
    funext x
    exact Matrix.mulVec_mulVec x D F
  have hGauss : gaussianExitProbability (gaussianLaw G) Q =
      gaussianExitProbability (gaussianLaw F) A := by
    rw [← hLaw]
    simp only [gaussianExitProbability, exitProbability, Set.preimage_id, Measure.real,
      Measure.map_apply hScaleMeas Q.measurableSet_carrier.compl, Set.preimage_compl, hSet]
  have hComp := sharedRademacherNoExitProbability_additive hm
    (observations_bridgeSignedArray hm hn hd hZ hZInd hUnit hB' hZBound) hB' hZBound G hG Q
  rw [hSigned, hGauss] at hComp
  exact hComp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_right hWidth _) hB')
          (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm hd))))
        (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
    intrinsicUniversalConstant_pos.le)

end

end ModerateDeviations
