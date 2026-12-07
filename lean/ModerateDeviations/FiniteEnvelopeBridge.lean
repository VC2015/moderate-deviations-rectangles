import ModerateDeviations.FiniteEnvelopeBridgeCoupling
import ModerateDeviations.FiniteEnvelopeBridgePopulation
import ModerateDeviations.FiniteEnvelopeBridgeRate

/-! The prescribed-rectangle multiplier theorem under an aggregate envelope moment. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The two covariance substitutions and the two sign comparisons bound
the actual full multiplier moment at any fixed copy count. -/
theorem finiteEnvelopeBridge_sharedPower_le (h : Observations μ X) {m : ℕ} (hm : 0 < m)
    {τ u t q : ℝ} (hτ : 0 < τ) (hu : 0 < u) (ht : 0 ≤ t) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : empiricalSecondMomentRadius τ n u + envelopeTailMoment μ X τ 2 ≤ 1 / 2)
    (c s : Bool) (A : ClosedRectangle d) :
    let a₁ := envelopeTailMoment μ X τ 1
    let a₂ := envelopeTailMoment μ X τ 2
    |(∫ ω, (1 - multiplierConditionalExit c s X A.carrier ω) ^ m ∂μ) -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      finiteEnvelopeEmpiricalCouplingRate n d m τ u t a₁ a₂ +
      (boundedBridgeConditionalRate n d m τ + 4 * (d : ℝ) * Real.exp (-u)) +
      (boundedBridgeConditionalRate n d m τ +
        (2 * (Real.sqrt a₂ * Real.sqrt (2 * t)) * (observations_copyArray (k := m) h hm).gaussianWidth +
          2 * (m : ℝ) * (d : ℝ) * Real.exp (-t))) := by
  let Y := fun i => envelopeClippedObservation τ ∘ X i
  let P := sharedMultiplierNoExitProbability m μ c s X A.carrier
  let B := sharedMultiplierNoExitProbability m μ false false Y A.carrier
  let S := sharedRademacherNoExitProbability m μ Y A.carrier
  let G := (1 - gaussianExitProbability h.gaussianTarget A) ^ m
  have hY (i : Fin n) : Measurable (Y i) :=
    (measurable_envelopeClippedObservation τ).comp (h.measurable i)
  have hBound (i : Fin n) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ τ :=
    ae_of_all _ fun ω => norm_envelopeClippedObservation_le hτ.le (X i ω)
  have hEmp := sharedSampleNoExitProbability_sub_le_integral m μ (standardGaussian n)
    (standardGaussian n) _ _ (measurable_multiplierDraw c s X h.measurable)
    (measurable_multiplierDraw false false Y hY) A.measurableSet_carrier
  simp_rw [multiplierSectionNoExit_eq_one_sub c s X _ A.measurableSet_carrier,
    multiplierSectionNoExit_eq_one_sub false false Y _ A.measurableSet_carrier] at hEmp
  have hEmp' := hEmp.trans (finiteEnvelopeBridge_multiplierPower_integral_le
    h hm hτ hu ht hq hMom hSmall c s A)
  have hCond := sharedSampleNoExitProbability_sub_le_integral
    m μ (standardGaussian n) (copyMeasure n rademacherLaw) _ _
    (measurable_multiplierDraw false false Y hY)
    (measurable_multiplierDraw false false Y hY) A.measurableSet_carrier
  simp_rw [multiplierSectionNoExit_eq_one_sub false false Y _ A.measurableSet_carrier] at hCond
  have hBad := envelopeClipped_empiricalSecondMoment_floor_tail h hτ hu hq hMom hSmall
  have hCond' := hCond.trans (sharedSample_raw_signedPower_integral_le_of_measurable
    h.sampleSize h.dimension hY hm hτ.le hBound hBad A)
  have hTailSmall : envelopeTailMoment μ X τ 2 ≤ 1 / 2 := by
    have hV : 0 ≤ empiricalSecondMomentRadius τ n u := by
      unfold empiricalSecondMomentRadius
      positivity
    exact (le_add_of_nonneg_left hV).trans hSmall
  have hPop := finiteEnvelopeBridge_population_signPower_le h hm hτ hq ht hMom hTailSmall A
  have hSum := (abs_sub_le P S G).trans
    (add_le_add ((abs_sub_le P B S).trans (add_le_add hEmp' hCond')) hPop)
  dsimp only [P] at hSum
  simpa only [sharedMultiplierNoExitProbability_eq_power_moment _ μ c s X h.measurable
    A.measurableSet_carrier, G] using hSum

/-- An explicit constant in the finite-envelope prescribed-rectangle bound. -/
def finiteEnvelopeBridgeConstant (K : ℝ) : ℝ :=
  16 * intrinsicUniversalConstant + 16 * (24 + 3 * K + 2 * Real.sqrt K) +
    16 * Real.sqrt K + 24

/-- The finite-envelope branch of Theorem 3.2 at the printed rate, for every
choice of centering and empirical standardization. -/
theorem finiteEnvelopeMultiplier_bridge_paper_rate (h : Observations μ X)
    {K q α ε : ℝ} (hK : 0 ≤ K) (hq : 2 < q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : (n : ℝ)⁻¹ * (∑ i, ∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K)
    (c s : Bool) {A : ClosedRectangle d} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hSmall : finiteEnvelopeBridgeRate n d α q ≤ 1 / (2 * (8 + K))) :
    μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      768 * (finiteEnvelopeBridgeConstant K * finiteEnvelopeBridgeRate n d α q) / ε ^ 2 := by
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let H := rectangleLogScale n d α
  let ell := dimensionLog n
  let τ := finiteEnvelopeBridgeCutoff n H ell q
  let L := H * τ ^ (1 - q / 2)
  let R := finiteEnvelopeBridgeRate n d α q
  let J := (1 : ℝ) / (n : ℝ) ^ 2
  let a₁ := envelopeTailMoment μ X τ 1
  let a₂ := envelopeTailMoment μ X τ 2
  let C := finiteEnvelopeBridgeConstant K
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hkBound : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hell₁ : 1 ≤ ell := log_exp_mul_nat_ge_one hn
  have hell : 0 < ell := zero_lt_one.trans_le hell₁
  have hMoments (m : ℕ) (hm : 0 < m) (hM : (m : ℝ) ≤ 2 / α) :
      |(∫ ω, (1 - multiplierConditionalExit c s X A.carrier ω) ^ m ∂μ) - (1 - p) ^ m| ≤
        C * R := by
    obtain ⟨hH, hLog, hCap, hException⟩ :=
      finiteEnvelopeBridge_copy_costs h.sampleSize h.dimension hm hα hα₁ hM
    have hH0 : 0 < H := zero_lt_one.trans_le hH
    have hτ : 0 < τ := finiteEnvelopeBridgeCutoff_pos hN hH0 hell
    have hBal : L + J = R := by
      change H * τ ^ (1 - q / 2) + J = _
      rw [(finiteEnvelopeBridge_balance hN hH0 hell (by linarith : 0 < q)).2]
      rfl
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hL : 0 ≤ L := mul_nonneg hH0.le (Real.rpow_nonneg hτ.le _)
    have hLead : L ≤ R := hBal ▸ le_add_of_nonneg_right hJ
    have ha₁ : 0 ≤ a₁ := envelopeTailMoment_nonneg _ _ _ _
    have ha₂ : 0 ≤ a₂ := envelopeTailMoment_nonneg _ _ _ _
    have h₁ := envelopeTailMoment_le (s := 1) h.measurable hτ (by linarith : 1 ≤ q) hMom hBudget
    have h₂ := envelopeTailMoment_le (s := 2) h.measurable hτ hq.le hMom hBudget
    obtain ⟨hFloor, hRateEq, hRoot, hSample⟩ :=
      finiteEnvelopeBridge_radius_costs hn hH hq hK ha₂ h₁ h₂ (hLead.trans hSmall)
    have hU : 0 < 2 * H := by positivity
    have hScale : Real.sqrt (2 * (2 * H)) = 2 * Real.sqrt H := by
      rw [show (2 : ℝ) * (2 * H) = 4 * H by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hWidth : h.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog d) := by
      simpa only [Observations.gaussianWidth, one_mul] using gaussianMaximumMean_le_of_diagonal_le
        h.dimension h.gaussianFactor zero_le_one
        (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal])
    let hRep := observations_copyArray (k := m) h hm
    have hRepWidth : hRep.gaussianWidth ≤ 4 * Real.sqrt H :=
      (gaussianWidth_copyArray_le h hm).trans ((add_le_add_right hWidth _).trans hCap)
    have hExp : 2 * (m : ℝ) * (d : ℝ) * Real.exp (-(2 * H)) ≤ 4 * J := by
      exact hException.trans_eq (by dsimp [J]; ring)
    have hExps : 4 * (d : ℝ) * Real.exp (-(2 * H)) ≤ 8 * J := by
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc
        _ ≤ 2 * (2 * (m : ℝ) * (d : ℝ) * Real.exp (-(2 * H))) := by
          calc
            _ ≤ (4 * (m : ℝ)) * (d : ℝ) * Real.exp (-(2 * H)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg d)
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hm₁ (by norm_num : (0 : ℝ) ≤ 4)
            _ = _ := by ring
        _ ≤ _ := by linarith only [hExp]
    have hSign : boundedBridgeConditionalRate n d m τ ≤ 8 * intrinsicUniversalConstant * L := by
      unfold boundedBridgeConditionalRate
      calc
        _ ≤ intrinsicUniversalConstant * (((τ / (1 / 2)) * (4 * Real.sqrt H) * H /
              Real.sqrt (n : ℝ)) * Real.sqrt ell) := by
          apply mul_le_mul_of_nonneg_left _ intrinsicUniversalConstant_pos.le
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hCap (by positivity)) hLog
            (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm h.dimension))) (by positivity)
        _ = 8 * intrinsicUniversalConstant *
            (τ * H * Real.sqrt H * Real.sqrt ell / Real.sqrt (n : ℝ)) := by ring
        _ = _ := congrArg (fun x : ℝ => 8 * intrinsicUniversalConstant * x) hRateEq
    have hShell : 2 * (Real.sqrt a₂ * Real.sqrt (2 * (2 * H))) * hRep.gaussianWidth ≤
        16 * Real.sqrt K * L := by
      rw [hScale]
      calc
        _ ≤ 2 * (Real.sqrt a₂ * (2 * Real.sqrt H)) * (4 * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left hRepWidth (by positivity)
        _ = 16 * (H * Real.sqrt a₂) := by
          calc
            _ = 16 * ((Real.sqrt H) ^ 2 * Real.sqrt a₂) := by ring
            _ = _ := by rw [Real.sq_sqrt hH0.le]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hRoot (by norm_num)).trans_eq (by ring)
    let U := 2 * Real.sqrt a₂ +
      2 * (ordinarySumRadius (2 * τ) n (2 * H) / Real.sqrt (n : ℝ) + a₁) +
        (empiricalSecondMomentRadius τ n (2 * H) + a₂)
    have hU0 : 0 ≤ U := by dsimp [U, ordinarySumRadius, empiricalSecondMomentRadius]; positivity
    have hEmp : finiteEnvelopeEmpiricalCouplingRate n d m τ (2 * H) (2 * H) a₁ a₂ ≤
        16 * ((24 + 3 * K + 2 * Real.sqrt K) * L) + 12 * J := by
      unfold finiteEnvelopeEmpiricalCouplingRate
      rw [hScale]
      have hCost : 8 * Real.sqrt (dimensionLog (m * d)) * (2 * Real.sqrt H) * U ≤
          16 * ((24 + 3 * K + 2 * Real.sqrt K) * L) := by
        calc
          _ ≤ 8 * Real.sqrt H * (2 * Real.sqrt H) * U := by gcongr
          _ = 16 * (H * U) := by
            calc
              _ = 16 * ((Real.sqrt H) ^ 2 * U) := by ring
              _ = _ := by rw [Real.sq_sqrt hH0.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left hSample (by norm_num)
      change 8 * Real.sqrt (dimensionLog (m * d)) * (2 * Real.sqrt H) * U +
        2 * (m : ℝ) * (d : ℝ) * Real.exp (-(2 * H)) + 4 * (d : ℝ) * Real.exp (-(2 * H)) ≤ _
      linarith only [hCost, hExp, hExps]
    have hCompared := finiteEnvelopeBridge_sharedPower_le h hm hτ hU hU.le hq.le hMom hFloor c s A
    refine hCompared.trans ?_
    change finiteEnvelopeEmpiricalCouplingRate n d m τ (2 * H) (2 * H) a₁ a₂ +
      (boundedBridgeConditionalRate n d m τ + 4 * (d : ℝ) * Real.exp (-(2 * H))) +
      (boundedBridgeConditionalRate n d m τ +
        (2 * (Real.sqrt a₂ * Real.sqrt (2 * (2 * H))) * hRep.gaussianWidth +
          2 * (m : ℝ) * (d : ℝ) * Real.exp (-(2 * H)))) ≤ C * R
    have hJR : J ≤ R := hBal ▸ le_add_of_nonneg_left hL
    have hC₀ := intrinsicUniversalConstant_pos.le
    have hPos : 0 ≤ 16 * intrinsicUniversalConstant + 16 * (24 + 3 * K + 2 * Real.sqrt K) +
        16 * Real.sqrt K := by positivity
    have hBound := mul_le_mul_of_nonneg_left hLead hPos
    have hBound' := mul_le_mul_of_nonneg_left hJR (show (0 : ℝ) ≤ 24 by norm_num)
    dsimp only [C, finiteEnvelopeBridgeConstant]
    nlinarith only [hEmp, hSign, hShell, hExp, hExps, hBound, hBound']
  have hOne : (k : ℝ) ≤ 2 / α := hkBound.trans
    (div_le_div_of_nonneg_right (by norm_num) hα.le)
  have hTwo : ((2 * k : ℕ) : ℝ) ≤ 2 / α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hkBound (by norm_num)
  exact bridge_relative_of_power_moments μ
    (measurable_multiplierConditionalExit c s X h.measurable A.measurableSet_carrier)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hp hp₁ hε hε₁
    (hMoments k hk hOne) (hMoments (2 * k) (Nat.mul_pos (by decide) hk) hTwo)

end

end ModerateDeviations
