import ModerateDeviations.BoundedMultiplierRelative
import ModerateDeviations.MaximumAsymptotic
import ModerateDeviations.MultiplierMaximum

/-! Corollary 3.6, uniform over dimension. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped Topology

noncomputable section

private theorem multiplierMaximum_exception_le_rate {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    1 / (n : ℝ) ^ 2 ≤ maximaRate n b := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg hPos.le (sub_nonneg.mpr hnR)]
  have hN := ((Real.sqrt_le_left hPos.le).mpr hSq).trans hSq
  have hJ : 1 ≤ maximaLogScale n b :=
    (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b))
  have hJSq : 1 ≤ maximaLogScale n b * Real.sqrt (maximaLogScale n b) := by
    simpa only [one_mul] using mul_le_mul hJ (Real.one_le_sqrt.mpr hJ) zero_le_one (zero_le_one.trans hJ)
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hPos) hN).trans
    (div_le_div_of_nonneg_right hJSq (Real.sqrt_nonneg _))

/-- Constant for the printed multiplier rate at the dimension cutoff. -/
def multiplierMaximumRateCoefficient (c : ℝ) : ℝ :=
  Real.sqrt 3 * maximumRateCoefficient 1 c + 1

private theorem multiplierMaximumRateCoefficient_nonneg {c : ℝ} (hc : 0 < c) :
    0 ≤ multiplierMaximumRateCoefficient c := by
  have hCut : 0 ≤ maximumCutoffConstant c :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hc.le).trans (le_max_left _ _)
  have hLog : 0 ≤ maximumLogConstant c := by unfold maximumLogConstant; positivity
  unfold multiplierMaximumRateCoefficient maximumRateCoefficient
  positivity

/-- The dimension cutoff makes the printed conditional rectangle rate of
order J^(3/2)/√n at either eligibility level. -/
theorem multiplierOneSidedRate_le_at_maximumCutoff {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    {g b c α : ℝ} (hg : 0 ≤ g) (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hm : q ≤ maximumDimensionCutoff n b c)
    (hWidth : g ≤ 2 * Real.sqrt (dimensionLog q))
    (hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b) :
    multiplierOneSidedRate n q g α (2 * dimensionLog n) ≤
      multiplierMaximumRateCoefficient c * maximaRate n b := by
  let H := rectangleLogScale n q α
  let L := signedContrastLogScale q (2 * dimensionLog n)
  let gα := tailAdjustedWidth g α
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq)
  have hInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hα₁)
  have hQ : dimensionLog q ≤ H := by
    simpa only [Nat.one_mul] using copied_dimensionLog_le (k := 1) hn hq Nat.one_pos hα
      (by simpa only [Nat.cast_one] using hInv)
  have hN : dimensionLog n ≤ H := by
    unfold H dimensionLog rectangleLogScale
    apply Real.log_le_log (by positivity)
    have h := mul_le_mul_of_nonneg_left (hα₁.trans hqR)
      (by positivity : 0 ≤ Real.exp 1 * (n : ℝ))
    exact (le_div_iff₀ hα).mpr h
  have hH : 0 ≤ H := (zero_le_one.trans (log_exp_mul_nat_ge_one hq)).trans hQ
  have hL : L ≤ 3 * H := by
    change dimensionLog q + 2 * dimensionLog n ≤ 3 * H
    linarith only [hQ, hN]
  have hRoot : Real.sqrt (H * L / (n : ℝ)) ≤ Real.sqrt 3 * H / Real.sqrt (n : ℝ) := by
    calc
      _ ≤ Real.sqrt (H * (3 * H) / (n : ℝ)) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hH) hnPos.le)
      _ = _ := by
        rw [show H * (3 * H) = 3 * H ^ 2 by ring, Real.sqrt_div (by positivity : 0 ≤ 3 * H ^ 2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hH]
  have hProduct : gα * Real.sqrt (H * L / (n : ℝ)) ≤
      Real.sqrt 3 * boundedRelativeRate n q 1 g α := by
    calc
      _ ≤ gα * (Real.sqrt 3 * H / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hRoot (add_nonneg hg (Real.sqrt_nonneg _))
      _ = _ := by change _ = Real.sqrt 3 * (1 * gα * H / Real.sqrt (n : ℝ)); ring
  have hBound := boundedRelativeRate_le_at_maximumCutoff hn hq (by norm_num : (0 : ℝ) ≤ 1)
    hc hα hα₁ hm hWidth hTailCost
  calc
    _ ≤ Real.sqrt 3 * (maximumRateCoefficient 1 c * maximaRate n b) + maximaRate n b :=
      add_le_add (hProduct.trans (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)))
        (multiplierMaximum_exception_le_rate hn b)
    _ = _ := by unfold multiplierMaximumRateCoefficient; ring

/-- The finite maximum event at the printed rate follows from the corrected
unit-diagonal fixed-gap comparison. -/
theorem boundedMultiplierMaximum_relative_of_fixedGapSignedContrastComparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B b c C : ℝ} (hC : 0 ≤ C) (hInput : FixedGapSignedContrastGaussianInput c C)
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hSmall : (multiplierOneSidedConstant B c C * multiplierMaximumRateCoefficient c) * maximaRate n b
      ≤ 1 / 8) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 / (Real.exp 1 * (n : ℝ)) ^ 2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (kind : MaximumKind) (x : ℝ), x ≤ b →
        |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
          maximumExit kind h.gaussianTarget id x - 1| ≤
          2 * (1 + 16 * (multiplierOneSidedConstant B c C * multiplierMaximumRateCoefficient c)) *
            maximaRate n b := by
  let m := maximumDimensionCutoff n b c
  let u := 2 * dimensionLog n
  let Λ := multiplierOneSidedConstant B c C
  let K := multiplierMaximumRateCoefficient c
  let ρ := (Λ * K) * maximaRate n b
  let α := if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu : 1 ≤ u := by
    have h := log_exp_mul_nat_ge_one hn
    change 1 ≤ 2 * dimensionLog n
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hΛ : 0 ≤ Λ := by dsimp [Λ, multiplierOneSidedConstant]; positivity
  have hρ : 0 ≤ ρ := by
    have hK := multiplierMaximumRateCoefficient_nonneg hc
    have hJ : 0 ≤ maximaLogScale n b := zero_le_one.trans
      ((log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b)))
    unfold ρ maximaRate
    positivity
  obtain ⟨hc₁, hPair⟩ := (le_oneSidedGap_iff (correlation μ X) c).mp hGap
  have hα : 0 < α := by unfold α; split_ifs; exact standardUpperTail_pos hb; norm_num
  have hα₁ : α ≤ 1 := by unfold α; split_ifs; exact measureReal_le_one; norm_num
  have hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b := by
    unfold α
    split_ifs
    · exact (maximaLogScale_tail_cost hn hb).1
    · exact (maximaLogScale_tail_cost hn hb).2
  have hProbExp : 2 * Real.exp (-u) = 2 / (Real.exp 1 * (n : ℝ)) ^ 2 := by
    have hArg : 0 < Real.exp 1 * (n : ℝ) := by positivity
    have hPow : Real.exp u = (Real.exp 1 * (n : ℝ)) ^ 2 := by
      dsimp only [u, dimensionLog]
      simpa only [Nat.cast_ofNat, Real.exp_log hArg] using
        Real.exp_nat_mul (Real.log (Real.exp 1 * (n : ℝ))) 2
    rw [Real.exp_neg, hPow, div_eq_mul_inv]
  obtain ⟨E, hE, hProb, hOn⟩ := boundedMultiplierMaximum_relative_of_rectangleEvent h hb hc hGap
    (β := 2 * Real.exp (-u)) (ε := 16 * ρ) (by positivity) (by
      intro q hq hqd hqEq
      let hProj := h.firstObservations hq hqd
      have hqBound : q ≤ m := hqEq.trans_le (min_le_right _ _)
      have hProjGap : c ≤ oneSidedGap (correlation μ (firstObservationArray hqd X)) := by
        apply (le_oneSidedGap_iff (correlation μ (firstObservationArray hqd X)) c).mpr
        refine ⟨hc₁, fun j l hjl => ?_⟩
        rw [h.correlation_firstObservations hq hqd]
        exact hPair _ _ (fun he => hjl (Fin.castLE_injective hqd he))
      have hRate := multiplierOneSidedRate_le_at_maximumCutoff hn hq
        (gaussianMaximumMean_nonneg hProj.gaussianFactor) hc hα hα₁ hqBound
        hProj.gaussianWidth_le_dimension_cap hTailCost
      have hBound : Λ * multiplierOneSidedRate n q hProj.gaussianWidth α u ≤ ρ := by
        exact (mul_le_mul_of_nonneg_left hRate hΛ).trans_eq (by unfold ρ; ring)
      obtain ⟨E, hE, hProb, hOn⟩ := hProj.boundedMultiplier_relative_of_fixedGapSignedContrastComparison
        hC hInput hc hProjGap hu (Observations.firstObservations_bounded hqd hEnvelope)
      refine ⟨E, hE, hProb, ?_⟩
      intro ω hω centered standardized A hEligible
      exact (hOn ω hω centered standardized α hα hα₁ (hBound.trans hSmall) A hEligible).trans
        (by simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 16))))
  refine ⟨E, hE, by simpa only [hProbExp] using hProb, ?_⟩
  intro ω hω centered standardized kind x hxb
  refine (hOn ω hω centered standardized kind x hxb).trans ?_
  calc
    _ ≤ 2 * (maximaRate n b + 16 * ρ) := mul_le_mul_of_nonneg_left
      (add_le_add_right (multiplierMaximum_exception_le_rate hn b) _) (by norm_num)
    _ = _ := by unfold ρ Λ K; ring

/-- The original finite maximum result under an unrestricted signed
comparison. -/
theorem boundedMultiplierMaximum_relative_of_signedContrastComparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B b c C : ℝ} (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C)
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hSmall : (multiplierOneSidedConstant B c C * multiplierMaximumRateCoefficient c) * maximaRate n b
      ≤ 1 / 8) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 / (Real.exp 1 * (n : ℝ)) ^ 2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (kind : MaximumKind) (x : ℝ), x ≤ b →
        |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
          maximumExit kind h.gaussianTarget id x - 1| ≤
          2 * (1 + 16 * (multiplierOneSidedConstant B c C * multiplierMaximumRateCoefficient c)) *
            maximaRate n b :=
  boundedMultiplierMaximum_relative_of_fixedGapSignedContrastComparison h hC (hInput.fixedGap c)
    hb hc hGap hEnvelope hSmall

/-- Finite Corollary 3.6 for both maxima and all four multiplier variants. -/
theorem boundedMultiplierMaximum_relative_oneSidedGap
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hSmall : (multiplierOneSidedConstant B c (fixedGapSignedContrastGaussianConstant c) * multiplierMaximumRateCoefficient c) * maximaRate n b
      ≤ 1 / 8) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 / (Real.exp 1 * (n : ℝ)) ^ 2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (kind : MaximumKind) (x : ℝ), x ≤ b →
        |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
          maximumExit kind h.gaussianTarget id x - 1| ≤
          2 * (1 + 16 * (multiplierOneSidedConstant B c (fixedGapSignedContrastGaussianConstant c) * multiplierMaximumRateCoefficient c)) *
            maximaRate n b :=
  boundedMultiplierMaximum_relative_of_fixedGapSignedContrastComparison h
    (fixedGapSignedContrastGaussianConstant_nonneg c) (fixedGapSignedContrastGaussianComparison hc)
    hb hc hGap hEnvelope hSmall

/-- Corollary 3.6 conditional on the signed-contrast Gaussian comparison, at
all sufficiently large sample sizes with a dimension-independent threshold. -/
theorem eventually_boundedMultiplierMaximum_relative_of_signedContrastComparison
    {b : ℕ → ℝ} (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ))
    {B c C : ℝ} (hC : 0 ≤ C) (hInput : SignedContrastGaussianInput C) (hc : 0 < c) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        c ≤ oneSidedGap (correlation μ X) → (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 / (Real.exp 1 * (n : ℝ)) ^ 2 ≤ μ.real E ∧
          ∀ ω ∈ E, ∀ (centered standardized : Bool) (kind : MaximumKind) (x : ℝ),
            0 ≤ x → x ≤ b n →
            |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
              maximumExit kind h.gaussianTarget id x - 1| ≤
              2 * (1 + 16 * (multiplierOneSidedConstant B c C * multiplierMaximumRateCoefficient c)) *
                maximaRate n (b n) := by
  let K := multiplierOneSidedConstant B c C * multiplierMaximumRateCoefficient c
  have ht : Tendsto (fun n => K * maximaRate n (b n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (maximaRate_tendsto_zero hb).const_mul K
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)] with n hSmall
  intro d Ω _ μ _ X h hGap hEnvelope
  obtain ⟨E, hE, hProb, hOn⟩ := boundedMultiplierMaximum_relative_of_signedContrastComparison
    h hC hInput (hb₀ n) hc hGap hEnvelope hSmall
  exact ⟨E, hE, hProb, fun ω hω centered standardized kind x _ hxb => hOn ω hω centered standardized kind x hxb⟩

/-- Corollary 3.6 at all sufficiently large sample sizes, uniformly in
dimension under a fixed one-sided gap. -/
theorem eventually_boundedMultiplierMaximum_relative_oneSidedGap
    {b : ℕ → ℝ} (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ))
    {B c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        c ≤ oneSidedGap (correlation μ X) → (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - 2 / (Real.exp 1 * (n : ℝ)) ^ 2 ≤ μ.real E ∧
          ∀ ω ∈ E, ∀ (centered standardized : Bool) (kind : MaximumKind) (x : ℝ),
            0 ≤ x → x ≤ b n →
            |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
              maximumExit kind h.gaussianTarget id x - 1| ≤
              2 * (1 + 16 * (multiplierOneSidedConstant B c (fixedGapSignedContrastGaussianConstant c) * multiplierMaximumRateCoefficient c)) *
                maximaRate n (b n) := by
  let K := multiplierOneSidedConstant B c (fixedGapSignedContrastGaussianConstant c) * multiplierMaximumRateCoefficient c
  have ht : Tendsto (fun n => K * maximaRate n (b n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (maximaRate_tendsto_zero hb).const_mul K
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)] with n hSmall
  intro d Ω _ μ _ X h hGap hEnvelope
  obtain ⟨E, hE, hProb, hOn⟩ := boundedMultiplierMaximum_relative_oneSidedGap
    h (hb₀ n) hc hGap hEnvelope hSmall
  exact ⟨E, hE, hProb, fun ω hω centered standardized kind x _ hxb => hOn ω hω centered standardized kind x hxb⟩

end

end ModerateDeviations
