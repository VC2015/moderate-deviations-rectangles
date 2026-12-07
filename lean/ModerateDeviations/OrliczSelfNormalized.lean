import ModerateDeviations.OrliczRelative
import ModerateDeviations.OrliczSecondMomentRates
import ModerateDeviations.SelfNormalized

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1

noncomputable section

/-- The printed self-normalized error scale in the two correlation regimes. -/
def orliczSelfNormalizedRate (n : ℕ) (γ H extra : ℝ) : ℝ :=
  orliczOrdinaryRate n γ H extra + H ^ (1 + 2 / γ) / (n : ℝ)

def orliczSelfNormalizedConstant (K C c : ℝ) : ℝ :=
  orliczComparisonConstant K C c +
    8 * orliczOrdinaryConcentrationConstant K * orliczEmpiricalSecondMomentConstant K + 8 +
    orliczEmpiricalSecondMomentConstant K + 1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The same denominator sandwich as for the bounded model, using a joint
concentration event on the actual sample. -/
private theorem orliczSelfNormalized_additive_of_goodEvent (h : Observations μ X)
    {q r δ ε : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hRadius : r ≤ 1 / 2) (A : ClosedRectangle d)
    (hBad : μ.real ({ω | q < ‖ordinarySum X ω‖} ∪
      {ω | ∃ j, r < |empiricalSecondMoment X ω j - 1|}) ≤ ε)
    (hAdd : ∀ R : Rect d, rectangleError μ (ordinarySum X) h.gaussianFactor R ≤ δ) :
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      δ + 2 * (2 * q * r) * h.gaussianWidth + ε := by
  let η := 2 * q * r
  let bad : Set Ω := {ω | q < ‖ordinarySum X ω‖} ∪
    {ω | ∃ j, r < |empiricalSecondMoment X ω j - 1|}
  let lower := (A.shiftedRect (-η)).carrier
  let upper := (A.shiftedRect η).carrier
  let accept := selfNormalizedSum X ⁻¹' A.carrier
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hSide (ω : Ω) (hω : ω ∉ bad) :
      (∀ j, |ordinarySum X ω j| ≤ q) ∧ (∀ j, |empiricalSecondMoment X ω j - 1| ≤ r) := by
    have hNorm : ‖ordinarySum X ω‖ ≤ q := le_of_not_gt (fun hh => hω (Or.inl hh))
    refine ⟨fun j => ?_, fun j => le_of_not_gt (fun hj => hω (Or.inr ⟨j, hj⟩))⟩
    simpa only [Real.norm_eq_abs] using ((pi_norm_le_iff_of_nonneg hq).mp hNorm j)
  have hLower : ordinarySum X ⁻¹' lower \ bad ⊆ accept := by
    intro ω hω
    have hs := hSide ω hω.2
    exact (selfNormalizedSum_rectangle_sandwich X ω A hs.1 hs.2 hRadius).1 hω.1
  have hUpper : accept ⊆ ordinarySum X ⁻¹' upper ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · have hs := hSide ω hb
      exact Or.inl ((selfNormalizedSum_rectangle_sandwich X ω A hs.1 hs.2 hRadius).2 hω)
  have hAccept := same_sample_event_probability_bounds μ hLower hUpper
  have hAddLower := hAdd (A.shiftedRect (-η))
  have hAddUpper := hAdd (A.shiftedRect η)
  change |μ.real (ordinarySum X ⁻¹' lower) - h.gaussianTarget.real lower| ≤ δ at hAddLower
  change |μ.real (ordinarySum X ⁻¹' upper) - h.gaussianTarget.real upper| ≤ δ at hAddUpper
  have hGLower : h.gaussianTarget.real lower ≤ h.gaussianTarget.real A.carrier :=
    measureReal_mono (fun z hz => A.mem_of_mem_contracted (fun j => by simpa using hη) hz)
  have hGUpper : h.gaussianTarget.real A.carrier ≤ h.gaussianTarget.real upper :=
    measureReal_mono (fun z hz => A.mem_expanded_of_mem (fun j => by simpa using hη) hz)
  have hShell : h.gaussianTarget.real upper - h.gaussianTarget.real lower ≤ 2 * η * h.gaussianWidth :=
    gaussianRectangleShift_probability_sub_le h A hη
  rw [exitProbability_eq_one_sub μ _ h.measurable_selfNormalizedSum A,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id, Set.preimage_id,
    sub_sub_sub_cancel_left, abs_sub_comm]
  change |μ.real accept - h.gaussianTarget.real A.carrier| ≤ δ + 2 * η * h.gaussianWidth + ε
  change μ.real bad ≤ ε at hBad
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hAccept.1, (abs_le.mp hAddLower).1, hGUpper, hShell, hBad]
  · linarith only [hAccept.2, (abs_le.mp hAddUpper).2, hGLower, hShell, hBad]

private theorem orliczSelfNormalized_additive_at_logScale (h : Observations μ X)
    {K γ H C c extra : ℝ} (hK : 0 < K) (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (hc : 0 < c) (hC : 0 ≤ C) (hExtra : 1 ≤ extra)
    (hH : dimensionLog (n * d) ≤ H) (A : ClosedRectangle d)
    (hSmall : orliczSelfNormalizedConstant K C c * orliczSelfNormalizedRate n γ H extra ≤ 1 / 8)
    (hAdd : orliczComparisonConstant K C c * orliczOrdinaryRate n γ H extra ≤ 1 / 8 →
      ∀ R : Rect d, rectangleError μ (ordinarySum X) h.gaussianFactor R ≤
        orliczComparisonConstant K C c * orliczOrdinaryRate n γ H extra) :
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      orliczSelfNormalizedConstant K C c * orliczSelfNormalizedRate n γ H extra := by
  let D := orliczComparisonConstant K C c
  let W := orliczOrdinaryConcentrationConstant K
  let V := orliczEmpiricalSecondMomentConstant K
  let C' := orliczSelfNormalizedConstant K C c
  let p := (dimensionLog n) ^ (1 / γ)
  let z := Real.sqrt H / Real.sqrt (n : ℝ)
  let a := H * Real.sqrt H / Real.sqrt (n : ℝ)
  let rW := orliczOrdinaryRate n γ H extra
  let rT := orliczSelfNormalizedRate n γ H extra
  let e := ((n : ℝ) ^ 2)⁻¹
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  have hℓ0 : 0 ≤ dimensionLog n := zero_le_one.trans hℓ
  have hH1 : 1 ≤ H := (hℓ.trans (orliczSampleDimensionLog_le hn h.dimension)).trans hH
  have hH0 := zero_le_one.trans hH1
  have hp : 1 ≤ p := Real.one_le_rpow hℓ (div_nonneg zero_le_one (zero_le_one.trans hγ))
  have hD : 0 ≤ D := (orliczComparisonConstant_pos hK.le hC hc).le
  have hW : 0 ≤ W := by dsimp [W, orliczOrdinaryConcentrationConstant]; positivity
  have hV : 0 ≤ V := by dsimp [V, orliczEmpiricalSecondMomentConstant]; positivity
  have hCpos : 0 ≤ C' := by dsimp only [C', orliczSelfNormalizedConstant]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hBasic : a * p ≤ rW := by
    have hLead := le_mul_of_one_le_right (mul_nonneg ha (zero_le_one.trans hp)) hExtra
    calc
      _ ≤ a * p * extra := hLead
      _ = H * Real.sqrt H * p * extra / Real.sqrt (n : ℝ) := by dsimp [a]; ring
      _ ≤ _ := le_add_of_nonneg_right he
  have har : a ≤ rW := (le_mul_of_one_le_right ha hp).trans hBasic
  have hzr : z ≤ rW := by
    have hh : z ≤ a := by
      dsimp [a, z]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hH1) (Real.sqrt_nonneg _)
    exact hh.trans har
  have heW : e ≤ rW := le_add_of_nonneg_left (by
    have hExtra0 := zero_le_one.trans hExtra
    positivity)
  have hWT : rW ≤ rT := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 ≤ rT := hz.trans (hzr.trans hWT)
  have hSmallBasic : H * Real.sqrt H * p / Real.sqrt (n : ℝ) ≤ 1 := by
    have hC1 : 1 ≤ C' := by
      change 1 ≤ D + 8 * W * V + 8 + V + 1
      exact le_add_of_nonneg_left (by positivity)
    have hr := (le_mul_of_one_le_left hR0 hC1).trans hSmall
    exact (show H * Real.sqrt H * p / Real.sqrt (n : ℝ) = a * p by dsimp [a]; ring).le.trans
      (hBasic.trans (hWT.trans (hr.trans (by norm_num))))
  have hOrdSmall : D * rW ≤ 1 / 8 := by
    have hDC : D ≤ C' := by
      change D ≤ D + 8 * W * V + 8 + V + 1
      linarith only [hV, show 0 ≤ 8 * W * V by positivity]
    exact (mul_le_mul hDC hWT (hz.trans hzr) hCpos).trans hSmall
  have hRadius : V * z ≤ 1 / 2 := by
    have hVC : V ≤ C' := by
      change V ≤ D + 8 * W * V + 8 + V + 1
      linarith only [hD, show 0 ≤ 8 * W * V by positivity]
    exact (mul_le_mul hVC (hzr.trans hWT) hz hCpos).trans (hSmall.trans (by norm_num))
  have hBad := orlicz_joint_concentration h hK hMom hγ hH hSmallBasic
  have hWidth : h.gaussianWidth ≤ 2 * Real.sqrt H := by
    have hh := gaussianMaximumMean_le_common_variance h.dimension h.gaussianFactor zero_lt_one
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j])
    have hDlog : dimensionLog d ≤ H := by
      have hLe : dimensionLog d ≤ dimensionLog (n * d) := by
        simpa only [Nat.mul_comm d n] using (orliczSampleDimensionLog_le h.dimension hn)
      exact hLe.trans hH
    exact (show h.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog d) by simpa only [one_mul] using hh).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDlog) (by norm_num))
  have hShell : 2 * (2 * (W * Real.sqrt H) * (V * z)) * h.gaussianWidth ≤ (8 * W * V) * rT := by
    calc
      _ ≤ 2 * (2 * (W * Real.sqrt H) * (V * z)) * (2 * Real.sqrt H) :=
        mul_le_mul_of_nonneg_left hWidth (by positivity)
      _ = (8 * W * V) * ((Real.sqrt H) ^ 2 * Real.sqrt H / Real.sqrt (n : ℝ)) := by dsimp [z]; ring
      _ = (8 * W * V) * a := by rw [Real.sq_sqrt hH0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (har.trans hWT) (by positivity)
  have hComp := orliczSelfNormalized_additive_of_goodEvent h (mul_nonneg hW (Real.sqrt_nonneg _))
    (mul_nonneg hV hz) hRadius A hBad (hAdd hOrdSmall)
  apply hComp.trans
  calc
    _ ≤ D * rT + (8 * W * V) * rT + 8 * rT :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hWT hD) hShell)
        (mul_le_mul_of_nonneg_left (heW.trans hWT) (by norm_num))
    _ = (D + 8 * W * V + 8) * rT := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hR0
      change D + 8 * W * V + 8 ≤ D + 8 * W * V + 8 + V + 1
      linarith only [hV]

private theorem orliczSelfNormalized_relative_from_additive (h : Observations μ X)
    {K γ α C c extra : ℝ} (hK : 0 < K) (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (hc : 0 < c) (hC : 0 ≤ C) (hExtra : 1 ≤ extra)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : orliczSelfNormalizedConstant K C c * orliczSelfNormalizedRate n γ (rectangleLogScale n d α) extra ≤ 1 / 8)
    (hAdd : ∀ (k : ℕ) (hk : 0 < k),
      let hRep := observations_copyArray (k := k) h hk
      let H := rectangleLogScale n d α
      dimensionLog (n * (k * d)) ≤ H → orliczComparisonConstant K C c * orliczOrdinaryRate n γ H extra ≤ 1 / 8 →
      ∀ R : Rect (k * d), rectangleError (copyMeasure k μ) (ordinarySum (copyArray (k := k) X))
        hRep.gaussianFactor R ≤ orliczComparisonConstant K C c * orliczOrdinaryRate n γ H extra) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (orliczSelfNormalizedConstant K C c * orliczSelfNormalizedRate n γ (rectangleLogScale n d α) extra) := by
  let p := gaussianExitProbability h.gaussianTarget A
  let s := exitProbability μ (selfNormalizedSum X) A
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hs₁ : s ≤ 1 := by
    simpa only [s, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := μ) (Set.subset_univ (selfNormalizedSum X ⁻¹' A.carrier)ᶜ))
  let k := replicationCount p
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hkBound : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  let hRep := observations_copyArray (k := k) h hk
  have hH := copied_sampleDimensionLog_le hn h.dimension hk hkBound
  have hCopies := orliczSelfNormalized_additive_at_logScale hRep hK
    (orliczMoment_copyArray (zero_le_one.trans hγ) hMom) hγ hc hC hExtra hH
      (copyRectangle (k := k) A) hSmall (hAdd k hk hH)
  rw [exitProbability_eq_one_sub _ _ hRep.measurable_selfNormalizedSum,
    gaussianExitProbability, exitProbability_eq_one_sub _ _ measurable_id, Set.preimage_id,
    selfNormalizedSum_copyArray_survival (k := k) h,
    gaussianTarget_copyArray_survival (k := k) h hk, sub_sub_sub_cancel_left, abs_sub_comm] at hCopies
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hCopies

/-- The general-γ self-normalized part of Theorem 2.5. -/
theorem orliczSelfNormalized_relative (h : Observations μ X) {K γ α : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hNorm : ∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : orliczSelfNormalizedConstant (K + 1) intrinsicUniversalConstant 1 *
      orliczSelfNormalizedRate n γ (rectangleLogScale n d α) (Real.sqrt (dimensionLog n)) ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (orliczSelfNormalizedConstant (K + 1) intrinsicUniversalConstant 1 *
        orliczSelfNormalizedRate n γ (rectangleLogScale n d α) (Real.sqrt (dimensionLog n))) := by
  have hKP : 0 < K + 1 := by positivity
  have hC := intrinsicUniversalConstant_pos.le
  have hMom (i : Fin n) (j : Fin d) : OrliczMomentBound μ (fun ω => X i ω j) (K + 1) γ :=
    OrliczMomentBound.of_orliczNorm_le ((measurable_pi_apply j).comp (h.measurable i)) hK
      (lt_add_of_pos_right K zero_lt_one) (zero_le_one.trans hγ) (hNorm i j)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hExtra := Real.one_le_sqrt.mpr (log_exp_mul_nat_ge_one hn)
  apply orliczSelfNormalized_relative_from_additive h hKP hMom hγ zero_lt_one hC hExtra A hα hTail hSmall
  intro k hk
  dsimp only
  intro hH hOrdSmall R
  let hRep := observations_copyArray (k := k) h hk
  have hH0 : 0 ≤ rectangleLogScale n d α :=
    (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hn hRep.dimension))).trans hH
  have hτ := orliczResidualDeviation_small_of_rate hn hKP.le hC hH0 (Real.sqrt_nonneg _) zero_lt_one hOrdSmall
  have hτ' : orliczResidualDeviation (K + 1) (orliczClipExponent n) ≤ 1 / 2 := by linarith
  have ha : 0 ≤ orliczClipExponent n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  exact (orliczOrdinary_additive hRep hKP (orliczMoment_copyArray (zero_le_one.trans hγ) hMom)
    hγ ha (orliczCouplingTailExponent_nonneg hn hRep.dimension) hτ' R).trans
      (orliczAdditiveRate_le hn hRep.dimension hKP.le hγ hH hExtra hC zero_lt_one)

/-- The self-normalized rectangle bound in Corollary 2.6. -/
theorem orliczSelfNormalized_relative_oneSidedGap (h : Observations μ X) {K γ α c : ℝ}
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hNorm : ∀ i j, orliczNorm μ (fun ω => X i ω j) γ ≤ ENNReal.ofReal K)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hGap : ∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : orliczSelfNormalizedConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
      orliczSelfNormalizedRate n γ (rectangleLogScale n d α) 1 ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (orliczSelfNormalizedConstant (K + 1) (oneSidedAdditiveConstant (c / 2)) c *
        orliczSelfNormalizedRate n γ (rectangleLogScale n d α) 1) := by
  have hKP : 0 < K + 1 := by positivity
  have hC := (oneSidedAdditiveConstant_pos (c / 2)).le
  have hMom (i : Fin n) (j : Fin d) : OrliczMomentBound μ (fun ω => X i ω j) (K + 1) γ :=
    OrliczMomentBound.of_orliczNorm_le ((measurable_pi_apply j).comp (h.measurable i)) hK
      (lt_add_of_pos_right K zero_lt_one) (zero_le_one.trans hγ) (hNorm i j)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  apply orliczSelfNormalized_relative_from_additive h hKP hMom hγ hc hC (le_refl (1 : ℝ)) A hα hTail hSmall
  intro k hk
  dsimp only
  intro hH hOrdSmall R
  let hRep := observations_copyArray (k := k) h hk
  have hH0 : 0 ≤ rectangleLogScale n d α :=
    (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hn hRep.dimension))).trans hH
  have hτ := orliczResidualDeviation_small_of_rate hn hKP.le hC hH0 zero_le_one hc hOrdSmall
  have ha : 0 ≤ orliczClipExponent n := mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hAdd := orliczOrdinary_additive_oneSidedGap hRep hKP (orliczMoment_copyArray (zero_le_one.trans hγ) hMom)
    hγ ha (orliczCouplingTailExponent_nonneg hn hRep.dimension) hc hc₁ hτ
    (correlation_copyArray_offDiagonal_le h hc₁ hGap) R
  exact hAdd.trans (by simpa only [mul_one] using
    orliczAdditiveRate_le hn hRep.dimension hKP.le hγ hH (le_refl (1 : ℝ)) hC hc)

end

end ModerateDeviations
