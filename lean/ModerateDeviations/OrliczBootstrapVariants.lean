import ModerateDeviations.OrliczBootstrapRaw
import ModerateDeviations.OrliczBootstrapMean
import ModerateDeviations.BoundedBridgeVariants

/-! Conditional Gaussian transfer from the raw multiplier to its variants. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

/-- Empirical moment bounds move the centered and standardized conditional
Gaussian exits by a multiplicative hazard cost and an additive coupling error. -/
theorem multiplierVariant_exit_relative_of_empirical_bounds {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (sample : Fin n → Vector d) (c s : Bool)
    (A : ClosedRectangle d) (lo hi : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    {m v B t : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hSmall : m + v ≤ 1 / 2)
    (hMean : ∀ j, |multiplierSampleMean sample j| ≤ m)
    (hNorm : ∀ j, |rawMultiplierEmpiricalScale sample j - 1| ≤ v)
    (hThreshold : let r := (2 * m + v) * Real.sqrt (2 * t)
      ∀ j, hi j + r ≤ B / 2 ∧ -lo j + r ≤ B / 2) :
    let r := (2 * m + v) * Real.sqrt (2 * t)
    let z := Real.exp (3 / 2) * (1 + B) * (r / (1 / 2))
    let E := 2 * (d : ℝ) * Real.exp (-t)
    let p := (multiplierLaw false false sample).real A.carrierᶜ
    let q := (multiplierLaw c s sample).real A.carrierᶜ
    p / Real.exp z - E ≤ q ∧ q ≤ Real.exp z * p + E := by
  let κ := 2 * m + v
  let r := κ * Real.sqrt (2 * t)
  let z := Real.exp (3 / 2) * (1 + B) * (r / (1 / 2))
  let E := 2 * (d : ℝ) * Real.exp (-t)
  let σ := rawMultiplierEmpiricalScale sample
  let F := multiplierCoefficients false false sample
  let p := (multiplierLaw false false sample).real A.carrierᶜ
  let q := (multiplierLaw c s sample).real A.carrierᶜ
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hr : 0 ≤ r := mul_nonneg hκ (Real.sqrt_nonneg _)
  have hFloor (j : Fin d) : (1 / 2 : ℝ) ≤ σ j := by
    have hh := (abs_le.mp (hNorm j)).1
    change 1 / 2 ≤ rawMultiplierEmpiricalScale sample j
    linarith only [hSmall, hm, hh]
  have hGram (j : Fin d) : (F * F.transpose) j j = σ j ^ 2 := by
    change (F * F.transpose) j j =
      (multiplierDenominator false true sample j / Real.sqrt (n : ℝ)) ^ 2
    rw [← multiplierCoefficients_raw_row_norm false sample j,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [F, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have hRows (j : Fin d) : (∑ i, (multiplierCoefficients c s sample j i - F j i) ^ 2) ≤ κ ^ 2 := by
    apply (Real.sqrt_le_iff).mp ?_ |>.2
    exact multiplierCoefficients_each_dist_raw_le hn sample hm hv hSmall hMean
      (fun k => by rw [multiplierCoefficients_raw_row_norm]; exact hNorm k) c s j
  obtain ⟨Qminus, hMinus⟩ := A.exists_carrier_eq_shiftedRect hd (-r)
  obtain ⟨Qplus, hPlus⟩ := A.exists_carrier_eq_shiftedRect hd r
  have hCouple := boundedBridge_fixedSample_power_sandwich 1 sample c s A Qminus Qplus hκ ht hMinus hPlus hRows
  simp only [pow_one, Nat.cast_one, mul_one, one_mul, hMinus, hPlus] at hCouple
  change 1 - (multiplierLaw false false sample).real (A.shiftedRect (-r)).carrierᶜ - E ≤ 1 - q ∧
    1 - q ≤ 1 - (multiplierLaw false false sample).real (A.shiftedRect r).carrierᶜ + E at hCouple
  have hBracket : (multiplierLaw false false sample).real (A.shiftedRect r).carrierᶜ - E ≤ q ∧
      q ≤ (multiplierLaw false false sample).real (A.shiftedRect (-r)).carrierᶜ + E :=
    ⟨by linarith only [hCouple.2], by linarith only [hCouple.1]⟩
  have hFace {x : ℝ} (j : Fin d) (hx : x + r ≤ B / 2) : (x + r) / σ j ≤ B := by
    apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hFloor j))).mpr
    refine hx.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by norm_num at ⊢; exact hFloor j) hB
  have hFaceR (j : Fin d) : (hi j + r) / σ j ≤ B ∧ (-lo j + r) / σ j ≤ B :=
    ⟨hFace j (hThreshold j).1, hFace j (hThreshold j).2⟩
  have hFace0 (j : Fin d) : (hi j + 0) / σ j ≤ B ∧ (-lo j + 0) / σ j ≤ B :=
    ⟨(div_le_div_of_nonneg_right (add_le_add_left hr _)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hFloor j))).trans (hFaceR j).1,
    (div_le_div_of_nonneg_right (add_le_add_left hr _)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hFloor j))).trans (hFaceR j).2⟩
  have hZero : (A.shiftedRect 0).carrier = A.carrier := by
    ext x
    rw [A.mem_shiftedRect, A.mem_carrier]
    simp only [add_zero, sub_zero]
  have hExpand := rectangularGaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    F A lo hi σ hLo hHi (by norm_num : (0 : ℝ) < 1 / 2) hFloor hGram hB hr hFaceR
  have hContract := rectangularGaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    F A lo hi σ hLo hHi (by norm_num : (0 : ℝ) < 1 / 2) hFloor hGram hB (neg_nonpos.mpr hr) hFace0
  simp only [hZero, sub_zero, sub_neg_eq_add, zero_add] at hExpand hContract
  change p ≤ Real.exp z * (multiplierLaw false false sample).real (A.shiftedRect r).carrierᶜ at hExpand
  change (multiplierLaw false false sample).real (A.shiftedRect (-r)).carrierᶜ ≤ Real.exp z * p at hContract
  have hExpand' : p / Real.exp z ≤ (multiplierLaw false false sample).real (A.shiftedRect r).carrierᶜ :=
    (div_le_iff₀ (Real.exp_pos z)).mpr (by rw [mul_comm]; exact hExpand)
  exact ⟨(sub_le_sub_right hExpand' _).trans hBracket.1,
    hBracket.2.trans (add_le_add_right hContract _)⟩

private theorem rawMultiplierEmpiricalScale_abs_sub_one_le {n d : ℕ}
    (sample : Fin n → Vector d) (j : Fin d) :
    |rawMultiplierEmpiricalScale sample j - 1| ≤
      |(1 / (n : ℝ)) * (∑ i, sample i j ^ 2) - 1| := by
  let s := rawMultiplierEmpiricalScale sample j
  have hs : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs' : 1 ≤ s + 1 := by linarith only [hs]
  rw [← rawMultiplierEmpiricalScale_sq]
  calc
    _ ≤ |s - 1| * (s + 1) := le_mul_of_one_le_right (abs_nonneg _) hs'
    _ = _ := by
      rw [← abs_of_nonneg (zero_le_one.trans hs'), ← abs_mul]
      congr 1
      ring

/-- A raw probability bound transfers to any centered or standardized
multiplier using the actual sample means and empirical variances. -/
theorem orliczMultiplierVariant_relative_of_raw_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) {K γ a u : ℝ} (hK : 0 < K)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hu : 0 < u) (c s : Bool)
    (A : ClosedRectangle d) (lo hi : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    {α B t ε ε' β : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hRaw : μ.real {ω | ε < |multiplierConditionalExit false false X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤ β) :
    let m := orliczBootstrapMeanRadius n K γ a u
    let v := orliczEmpiricalSecondMomentRadius n K γ a u
    let r := (2 * m + v) * Real.sqrt (2 * t)
    let z := Real.exp (3 / 2) * (1 + B) * (r / (1 / 2))
    let E := 2 * (d : ℝ) * Real.exp (-t)
    (m + v ≤ 1 / 2) →
    (∀ j, hi j + r ≤ B / 2 ∧ -lo j + r ≤ B / 2) →
    (1 - ε' ≤ (1 - ε) / Real.exp z - E / α) →
    (Real.exp z * (1 + ε) + E / α ≤ 1 + ε') →
    μ.real {ω | ε' < |multiplierConditionalExit c s X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      β + (d : ℝ) * (6 + 2 * (n : ℝ)) * Real.exp (-u) := by
  classical
  dsimp only
  intro hSmall hThreshold hLower hUpper
  let m := orliczBootstrapMeanRadius n K γ a u
  let v := orliczEmpiricalSecondMomentRadius n K γ a u
  let r := (2 * m + v) * Real.sqrt (2 * t)
  let z := Real.exp (3 / 2) * (1 + B) * (r / (1 / 2))
  let E := 2 * (d : ℝ) * Real.exp (-t)
  let p := gaussianExitProbability h.gaussianTarget A
  let T : Set Ω := {ω | ε < |multiplierConditionalExit false false X A.carrier ω / p - 1|}
  let V : Set Ω := {ω | ∃ j, v < |empiricalSecondMoment X ω j - 1|}
  let M : Set Ω := {ω | ∃ j, m < |multiplierSampleMean (fun i => X i ω) j|}
  have hp : 0 < p := hα.trans_le hTail
  have hE : 0 ≤ E := by unfold E; positivity
  have hm : 0 ≤ m := by
    have hτ := orliczClipThreshold_nonneg (γ := γ) hK.le ha
    unfold m orliczBootstrapMeanRadius
    positivity
  have hv : 0 ≤ v := by
    have hτ := orliczClipThreshold_nonneg (γ := γ) hK.le ha
    have hU := orliczClipThreshold_nonneg (γ := γ) hK.le hu.le
    unfold v orliczEmpiricalSecondMomentRadius orliczClippedSquareRadius
    positivity
  have hM := orliczBootstrap_sampleMean_tail h hK hX hγ ha hu
  have hV := orliczEmpiricalSecondMoment_tail h hK hX hγ ha hu
  have hSet : {ω | ε' < |multiplierConditionalExit c s X A.carrier ω / p - 1|} ⊆ (T ∪ V) ∪ M := by
    intro ω hω
    by_contra hb
    let sample : Fin n → Vector d := fun i => X i ω
    let q := multiplierConditionalExit false false X A.carrier ω
    let q' := multiplierConditionalExit c s X A.carrier ω
    have hR : |q / p - 1| ≤ ε := le_of_not_gt (fun hω' => hb (Or.inl (Or.inl hω')))
    have hVar (j : Fin d) : |empiricalSecondMoment X ω j - 1| ≤ v :=
      le_of_not_gt (fun hω' => hb (Or.inl (Or.inr ⟨j, hω'⟩)))
    have hMean (j : Fin d) : |multiplierSampleMean sample j| ≤ m :=
      le_of_not_gt (fun hω' => hb (Or.inr ⟨j, hω'⟩))
    have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
    have hLocal := multiplierVariant_exit_relative_of_empirical_bounds hn h.dimension sample c s
      A lo hi hLo hHi hm hv hB ht hSmall hMean
      (fun j => (rawMultiplierEmpiricalScale_abs_sub_one_le sample j).trans (hVar j)) hThreshold
    change q / Real.exp z - E ≤ q' ∧ q' ≤ Real.exp z * q + E at hLocal
    have hE' : E ≤ (E / α) * p := by
      calc
        _ = (E / α) * α := (div_mul_cancel₀ _ hα.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hTail (div_nonneg hE hα.le)
    have hqLow : (1 - ε) * p ≤ q :=
      (le_div_iff₀ hp).mp (by linarith only [(abs_le.mp hR).1])
    have hqHigh : q ≤ (1 + ε) * p :=
      (div_le_iff₀ hp).mp (by linarith only [(abs_le.mp hR).2])
    have hLow : (1 - ε') * p ≤ q' := by
      calc
        _ ≤ ((1 - ε) / Real.exp z - E / α) * p := mul_le_mul_of_nonneg_right hLower hp.le
        _ = ((1 - ε) * p) / Real.exp z - (E / α) * p := by ring
        _ ≤ q / Real.exp z - E := sub_le_sub
          (div_le_div_of_nonneg_right hqLow (Real.exp_nonneg _)) hE'
        _ ≤ _ := hLocal.1
    have hHigh : q' ≤ (1 + ε') * p := by
      calc
        _ ≤ Real.exp z * q + E := hLocal.2
        _ ≤ Real.exp z * ((1 + ε) * p) + (E / α) * p :=
          add_le_add (mul_le_mul_of_nonneg_left hqHigh (Real.exp_nonneg _)) hE'
        _ = (Real.exp z * (1 + ε) + E / α) * p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hUpper hp.le
    have hRatioLow := (le_div_iff₀ hp).mpr hLow
    have hRatioHigh := (div_le_iff₀ hp).mpr hHigh
    have hClose : |q' / p - 1| ≤ ε' := abs_le.mpr
      ⟨by linarith only [hRatioLow], by linarith only [hRatioHigh]⟩
    exact (not_lt_of_ge hClose) hω
  calc
    _ ≤ μ.real ((T ∪ V) ∪ M) := measureReal_mono hSet
    _ ≤ μ.real T + μ.real V + μ.real M := (measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ _ := by
      have hRates := add_le_add (add_le_add hRaw hV) hM
      change μ.real T + μ.real V + μ.real M ≤ _
      change μ.real T + μ.real V + μ.real M ≤ _ at hRates
      linarith only [hRates]

end

end ModerateDeviations
