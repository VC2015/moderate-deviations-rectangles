import ModerateDeviations.BridgeSignArray
import ModerateDeviations.SignedContrastRelative

/-! The bounded comparison of conditional signed draws with their Gaussian law. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

theorem conditionalSignPower_eq_sharedPointMass {n d : ℕ} (m : ℕ)
    (sample : Fin n → Vector d) (A : ClosedRectangle d) :
    ((copyMeasure n rademacherLaw).real
      (multiplierDraw false false sample ⁻¹' A.carrier)) ^ m =
      sharedRademacherNoExitProbability m (Measure.dirac ()) (fun i _ => sample i) A.carrier := by
  unfold sharedRademacherNoExitProbability
  rw [sharedSampleNoExitProbability_eq_integral _ _ _
    (fun z : Unit × Vector n => multiplierDraw false false sample z.2)
    ((measurable_multiplierDraw_fixed false false sample).comp measurable_snd)
    A.measurableSet_carrier]
  simp

private theorem bridgeSecondMoment_pointMass_eq_gram {n d : ℕ}
    (sample : Fin n → Vector d) :
    bridgeSecondMoment (Measure.dirac ()) (fun i _ => sample i) =
      multiplierCoefficients false false sample * (multiplierCoefficients false false sample).transpose := by
  ext j k
  have hFalse : ¬ false = true := by decide
  simp only [bridgeSecondMoment, integral_const, MeasureTheory.measureReal_univ_eq_one, one_smul,
    Matrix.mul_apply, Matrix.transpose_apply, multiplierCoefficients, multiplierResidual,
    multiplierDenominator, if_neg hFalse, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n),
    ← Finset.sum_div]
  ring

/-- Holding the sample fixed, the Gaussian approximation for the independent
bounded signs uses the empirical covariance of the actual raw multiplier draw. -/
theorem conditionalSignPower_additive_of_unit_empirical {n d m : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (hm : 0 < m) (sample : Fin n → Vector d)
    (hUnit : ∀ j, (1 / (n : ℝ)) * (∑ i, sample i j ^ 2) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ‖sample i‖ ≤ B)
    (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : F * F.transpose = multiplierCoefficients false false sample *
      (multiplierCoefficients false false sample).transpose) (A : ClosedRectangle d) :
    |((copyMeasure n rademacherLaw).real
        (multiplierDraw false false sample ⁻¹' A.carrier)) ^ m -
      (1 - exitProbability (multiplierLaw false false sample) id A) ^ m| ≤
      intrinsicUniversalConstant *
        ((B * (gaussianMaximumMean F + Real.sqrt (2 * Real.log (m : ℝ))) *
          dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n)) := by
  let μ : Measure Unit := Measure.dirac ()
  let Y : Fin n → Unit → Vector d := fun i _ => sample i
  have hSecond : F * F.transpose = bridgeSecondMoment μ Y :=
    hF.trans (bridgeSecondMoment_pointMass_eq_gram sample).symm
  have hBound' (i : Fin n) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B :=
    ae_of_all _ (fun _ => hBound i)
  have hVar : ∀ j, (1 / (n : ℝ)) * (∑ i, ∫ ω, (Y i ω j) ^ 2 ∂μ) = 1 := by
    intro j
    simpa only [Y, integral_const, MeasureTheory.measureReal_univ_eq_one, one_smul] using hUnit j
  have hInd : iIndepFun Y μ := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    simp only [μ, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Set.mem_iInter,
      Set.mem_preimage, Y]
    by_cases h : ∀ i ∈ s, sample i ∈ sets i
    · rw [if_pos h]
      symm
      exact Finset.prod_eq_one (fun i hi => if_pos (h i hi))
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, hi, hAt⟩ := h
      exact (Finset.prod_eq_zero hi (if_neg hAt)).symm
  have hObs : Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y) :=
    observations_bridgeSignedArray hm hn hd (fun _ => measurable_const)
      hInd hVar hB hBound'
  rw [conditionalSignPower_eq_sharedPointMass m sample A,
    multiplierLaw_eq_gaussianLaw_of_gram false false sample F hF]
  exact sharedRademacherNoExitProbability_additive hm hObs hB hBound' F hSecond A

end

end ModerateDeviations
