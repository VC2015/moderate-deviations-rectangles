import ModerateDeviations.OrliczBootstrapHazard
import ModerateDeviationsV2.OrliczBootstrapBridge

namespace ModerateDeviations.V2

open MeasureTheory RectangleCLT RectangleCLTArxivV1 ProbabilityTheory
open RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

theorem orliczHardClipped_rawMultiplier_relative_to_full {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {K γ : ℝ}
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (A : ClosedRectangle d) (lo hi : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    {α β B ε δ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ : δ ≤ 1 / 2) :
    let τ := orliczClipThreshold K γ (16 * dimensionLog n)
    let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
    let v := 16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹
    let r := Real.sqrt v * Real.sqrt (2 * rectangleLogScale n d α)
    let z := Real.exp (3 / 2) * (1 + B) * r
    let c := 2 / (Real.exp 1 * (n : ℝ))
    (v ≤ 1 / 2) →
    (∀ j, hi j + r ≤ B ∧ -lo j + r ≤ B) →
    (1 - δ ≤ (Real.exp z)⁻¹ - c) →
    (Real.exp z + c ≤ 1 + δ) →
    (μ.real {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2} ≤ β) →
    let H := rectangleLogScale n d (α / 2)
    μ.real {ω | ε * (1 + δ) + δ < |multiplierConditionalExit false false Y A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      768 * (16 * cltConstant * τ *
        (H * Real.sqrt H * Real.sqrt (1 : ℝ) / Real.sqrt (n : ℝ)) + β) / ε ^ 2 := by
  open RectangleCLTArxivV1 in
  classical
  dsimp only
  intro hSmall hThreshold hLower hUpper hBad
  let τ := orliczClipThreshold K γ (16 * dimensionLog n)
  let Y : Fin n → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
  let v := 16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹
  let r := Real.sqrt v * Real.sqrt (2 * rectangleLogScale n d α)
  let z := Real.exp (3 / 2) * (1 + B) * r
  let c := 2 / (Real.exp 1 * (n : ℝ))
  obtain ⟨F, hF, hGaussian⟩ := orliczHardClipped_gaussianExit_relative_at_log_cutoff h hX hK hγ hα hα₁
  let p := gaussianExitProbability h.gaussianTarget A
  let q := gaussianExitProbability (gaussianLaw F) A
  have hp : 0 < p := hα.trans_le hTail
  have hc : 0 ≤ c := by unfold c; positivity
  have hError : 2 * α / (Real.exp 1 * (n : ℝ)) ≤ c * p := by
    calc
      _ = c * α := by simp only [c, div_eq_mul_inv]; ring
      _ ≤ c * p := mul_le_mul_of_nonneg_left hTail hc
  have hPop := hGaussian A lo hi hLo hHi hB hThreshold
  change p / Real.exp z - 2 * α / (Real.exp 1 * (n : ℝ)) ≤ q ∧
    q ≤ Real.exp z * p + 2 * α / (Real.exp 1 * (n : ℝ)) at hPop
  have hQlow : (1 - δ) * p ≤ q := by
    calc
      _ ≤ ((Real.exp z)⁻¹ - c) * p := mul_le_mul_of_nonneg_right hLower hp.le
      _ = p / Real.exp z - c * p := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := by linarith only [hPop.1, hError]
  have hQhigh : q ≤ (1 + δ) * p := by
    calc
      _ ≤ Real.exp z * p + 2 * α / (Real.exp 1 * (n : ℝ)) := hPop.2
      _ ≤ (Real.exp z + c) * p := by rw [add_mul]; linarith only [hError]
      _ ≤ _ := mul_le_mul_of_nonneg_right hUpper hp.le
  have hHalf : α / 2 ≤ q := by
    calc
      _ = (1 / 2) * α := by ring
      _ ≤ (1 / 2) * p := mul_le_mul_of_nonneg_left hTail (by norm_num)
      _ ≤ (1 - δ) * p := mul_le_mul_of_nonneg_right (by linarith only [hδ]) hp.le
      _ ≤ _ := hQlow
  have hq : 0 < q := (half_pos hα).trans_le hHalf
  have hτ : 0 ≤ τ := orliczClipThreshold_nonneg hK
    (mul_nonneg (by norm_num) (zero_le_one.trans
      (log_exp_mul_nat_ge_one ((by decide : 1 ≤ 2).trans h.sampleSize))))
  have hFloor (j : Fin d) : (1 / 2 : ℝ) ≤ hardMultiplierClippedMoment μ τ X j j := by
    have hj := (hardMultiplierClippedMoment_diag_at_log_cutoff h hX hγ j).1
    change v ≤ 1 / 2 at hSmall
    exact (by linarith only [hSmall] : (1 / 2 : ℝ) ≤ 1 - v).trans hj
  refine (measureReal_mono ?_).trans (hardClipped_rawMultiplier_relative h hτ F hF hFloor A
    (half_pos hα) hHalf hε hε₁ hBad)
  intro ω hω
  change ε * (1 + δ) + δ <
    |multiplierConditionalExit false false Y A.carrier ω / p - 1| at hω
  change ε < |multiplierConditionalExit false false Y A.carrier ω / q - 1|
  by_contra! hBridge
  let x := multiplierConditionalExit false false Y A.carrier ω
  have hRatioHi : q / p ≤ 1 + δ := (div_le_iff₀ hp).mpr hQhigh
  have hRatioLo : 1 - δ ≤ q / p := (le_div_iff₀ hp).mpr hQlow
  have hRatio : |q / p - 1| ≤ δ := abs_le.mpr
    ⟨by linarith only [hRatioLo], by linarith only [hRatioHi]⟩
  have hCompose : x / p - 1 = (x / q - 1) * (q / p) + (q / p - 1) := by
    field_simp [hp.ne', hq.ne']
  apply (not_lt_of_ge ?_) hω
  change |x / p - 1| ≤ ε * (1 + δ) + δ
  rw [hCompose]
  calc
    _ ≤ |(x / q - 1) * (q / p)| + |q / p - 1| := abs_add_le _ _
    _ ≤ ε * (1 + δ) + δ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hq.le hp.le)]
      exact add_le_add (mul_le_mul hBridge hRatioHi (div_nonneg hq.le hp.le) hε.le) hRatio

end
end ModerateDeviations.V2
