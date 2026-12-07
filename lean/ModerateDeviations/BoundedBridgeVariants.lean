import ModerateDeviations.BoundedBridgeRate
import ModerateDeviations.Boundary
import ModerateDeviations.GaussianCopyLaw
import ModerateDeviations.MultiplierNormalization
import ModerateDeviations.OppositeGaussianCoupling

/-! The same-sample bridge for centered and standardized bounded multipliers. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private theorem multiplier_noExit_eq_one_sub {n d : ℕ} (c s : Bool) (sample : Fin n → Vector d)
    {A : Set (Vector d)} (hA : MeasurableSet A) :
    (standardGaussian n).real (multiplierDraw c s sample ⁻¹' A) =
      1 - (multiplierLaw c s sample).real Aᶜ := by
  rw [← map_measureReal_apply (measurable_multiplierDraw_fixed c s sample) hA]
  change (multiplierLaw c s sample).real A = 1 - (multiplierLaw c s sample).real Aᶜ
  rw [measureReal_compl hA, measureReal_univ_eq_one, sub_sub_cancel]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The raw bridge moment at any fixed number of copies and any closed rectangle. -/
theorem bounded_rawMultiplier_power_moment (h : Observations μ X) {m : ℕ} (hm : 0 < m)
    {B β : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hBad : μ.real {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2} ≤ β) (A : ClosedRectangle d) :
    |(∫ ω, (1 - multiplierConditionalExit false false X A.carrier ω) ^ m ∂μ) -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      boundedBridgeConditionalRate n d m B + β + boundedBridgePopulationRate n d m B h.gaussianWidth := by
  have hAvg := sharedSampleNoExitProbability_sub_le_integral
    m μ (standardGaussian n) (copyMeasure n rademacherLaw) _ _
    (measurable_multiplierDraw false false X h.measurable)
    (measurable_multiplierDraw false false X h.measurable) A.measurableSet_carrier
  change |sharedMultiplierNoExitProbability m μ false false X A.carrier -
      sharedRademacherNoExitProbability m μ X A.carrier| ≤ _ at hAvg
  simp_rw [multiplier_noExit_eq_one_sub false false _ A.measurableSet_carrier] at hAvg
  have hSwap := hAvg.trans (sharedSample_raw_signedPower_integral_le h hm hBound hBad A)
  rw [sharedMultiplierNoExitProbability_eq_power_moment _ μ false false X h.measurable A.measurableSet_carrier]
    at hSwap
  have hPop := sharedRademacherNoExitProbability_additive_of_bounded hm h hBound A
  exact (abs_sub_le _ (sharedRademacherNoExitProbability m μ X A.carrier) _).trans (add_le_add hSwap hPop)

private theorem gaussianFactor_noExitPower_eq {n d : ℕ} (m : ℕ)
    (F : Matrix (Fin d) (Fin n) ℝ)
    (A : ClosedRectangle d) :
    (copyMeasure m (standardGaussian n)).real {e | ∀ r, F.mulVec (e r) ∈ A.carrier} =
      (1 - ((standardGaussian n).map F.mulVec).real A.carrierᶜ) ^ m := by
  have hF : Measurable F.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  rw [copy_survival_probability m (standardGaussian n) hF
    A.measurableSet_carrier, ← Set.preimage_compl, ← map_measureReal_apply hF
    A.measurableSet_carrier.compl]

/-- Couple two rectangular factors on each of the same Gaussian vectors. -/
theorem gaussianFactor_power_sandwich {n d : ℕ} (m : ℕ)
    (F G : Matrix (Fin d) (Fin n) ℝ)
    (A Qminus Qplus : ClosedRectangle d) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hMinus : Qminus.carrier = (A.shiftedRect (-(τ * Real.sqrt (2 * t)))).carrier)
    (hPlus : Qplus.carrier = (A.shiftedRect (τ * Real.sqrt (2 * t))).carrier)
    (hRows : ∀ j, (∑ i, (F j i - G j i) ^ 2) ≤ τ ^ 2) :
    let E := 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)
    let V := (1 - ((standardGaussian n).map F.mulVec).real A.carrierᶜ) ^ m
    (1 - ((standardGaussian n).map G.mulVec).real Qminus.carrierᶜ) ^ m - E ≤ V ∧
      V ≤ (1 - ((standardGaussian n).map G.mulVec).real Qplus.carrierᶜ) ^ m + E := by
  let η := τ * Real.sqrt (2 * t)
  let ν := copyMeasure m (standardGaussian n)
  let variant := F.mulVec
  let raw := G.mulVec
  let bad : Set (Fin m → Vector n) := {e | ∃ r, η < ‖variant (e r) - raw (e r)‖}
  let V : Set (Fin m → Vector n) := {e | ∀ r, variant (e r) ∈ A.carrier}
  let L : Set (Fin m → Vector n) := {e | ∀ r, raw (e r) ∈ Qminus.carrier}
  let U : Set (Fin m → Vector n) := {e | ∀ r, raw (e r) ∈ Qplus.carrier}
  have hBad : ν.real bad ≤ 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) :=
    replicated_gaussian_factor_coupling_tail m F G hτ ht hRows
  have hMove (e : Fin m → Vector n) (he : e ∉ bad) (r : Fin m) (j : Fin d) :
      |variant (e r) j - raw (e r) j| ≤ η := by
    have hj := norm_le_pi_norm (variant (e r) - raw (e r)) j
    rw [Real.norm_eq_abs, Pi.sub_apply] at hj
    exact hj.trans (le_of_not_gt (fun h => he ⟨r, h⟩))
  have hLower : L ⊆ V ∪ bad := by
    intro e he
    by_cases hb : e ∈ bad
    · exact Or.inr hb
    · exact Or.inl (fun r => A.mem_of_mem_contracted (hMove e hb r) (hMinus ▸ he r))
  have hUpper : V ⊆ U ∪ bad := by
    intro e he
    by_cases hb : e ∈ bad
    · exact Or.inr hb
    · exact Or.inl (fun r => hPlus.symm ▸ A.mem_expanded_of_mem (hMove e hb r) (he r))
  have hL := (measureReal_mono (μ := ν) hLower).trans (measureReal_union_le _ _)
  have hU := (measureReal_mono (μ := ν) hUpper).trans (measureReal_union_le _ _)
  have h := show ν.real L - 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) ≤ ν.real V ∧
      ν.real V ≤ ν.real U + 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) from
    ⟨by linarith only [hL, hBad], by linarith only [hU, hBad]⟩
  dsimp only [ν, L, V, U, raw, variant] at h
  rw [gaussianFactor_noExitPower_eq m G Qminus, gaussianFactor_noExitPower_eq m F A,
    gaussianFactor_noExitPower_eq m G Qplus] at h
  exact h

/-- Couple a multiplier variant and a raw reference on each of the same
Gaussian weight vectors. The coefficient arrays may come from different samples. -/
theorem multiplier_fixedSample_power_sandwich {n d : ℕ} (m : ℕ)
    (sample reference : Fin n → Vector d)
    (c s : Bool) (A Qminus Qplus : ClosedRectangle d) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hMinus : Qminus.carrier = (A.shiftedRect (-(τ * Real.sqrt (2 * t)))).carrier)
    (hPlus : Qplus.carrier = (A.shiftedRect (τ * Real.sqrt (2 * t))).carrier)
    (hRows : ∀ j, (∑ i, (multiplierCoefficients c s sample j i -
      multiplierCoefficients false false reference j i) ^ 2) ≤ τ ^ 2) :
    let E := 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)
    let V := (1 - (multiplierLaw c s sample).real A.carrierᶜ) ^ m
    (1 - (multiplierLaw false false reference).real Qminus.carrierᶜ) ^ m - E ≤ V ∧
      V ≤ (1 - (multiplierLaw false false reference).real Qplus.carrierᶜ) ^ m + E :=
  gaussianFactor_power_sandwich m (multiplierCoefficients c s sample)
    (multiplierCoefficients false false reference) A Qminus Qplus hτ ht hMinus hPlus hRows

/-- Couple the variant and raw draws on each of the same `m` Gaussian weight vectors. -/
theorem boundedBridge_fixedSample_power_sandwich {n d : ℕ} (m : ℕ) (sample : Fin n → Vector d)
    (c s : Bool) (A Qminus Qplus : ClosedRectangle d) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hMinus : Qminus.carrier = (A.shiftedRect (-(τ * Real.sqrt (2 * t)))).carrier)
    (hPlus : Qplus.carrier = (A.shiftedRect (τ * Real.sqrt (2 * t))).carrier)
    (hRows : ∀ j, (∑ i, (multiplierCoefficients c s sample j i -
      multiplierCoefficients false false sample j i) ^ 2) ≤ τ ^ 2) :
    let E := 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)
    let V := (1 - (multiplierLaw c s sample).real A.carrierᶜ) ^ m
    (1 - (multiplierLaw false false sample).real Qminus.carrierᶜ) ^ m - E ≤ V ∧
      V ≤ (1 - (multiplierLaw false false sample).real Qplus.carrierᶜ) ^ m + E :=
  multiplier_fixedSample_power_sandwich m sample sample c s A Qminus Qplus hτ ht hMinus hPlus hRows

/-- Copying the rectangle commutes with a common shift of all faces. -/
theorem boundedBridge_copyRectangle_eq_shift {d m : ℕ} (A Q : ClosedRectangle d) (t : ℝ)
    (hQ : Q.carrier = (A.shiftedRect t).carrier) :
    (copyRectangle (k := m) Q).carrier = ((copyRectangle (k := m) A).shiftedRect t).carrier := by
  ext z
  rw [mem_copyRectangle, (copyRectangle (k := m) A).mem_shiftedRect]
  simp_rw [hQ, A.mem_shiftedRect]
  constructor
  · intro hz i
    obtain ⟨⟨r, j⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective i
    simpa only [copyRectangle, Equiv.symm_apply_apply] using hz r j
  · intro hz r j
    simpa only [copyRectangle, Equiv.symm_apply_apply] using hz (finProdFinEquiv (r, j))

/-- The population Gaussian survival powers change by at most the copied shell mass. -/
theorem boundedBridge_population_shifted_power_sandwich (h : Observations μ X) {m : ℕ} (hm : 0 < m)
    (A Qminus Qplus : ClosedRectangle d) {η : ℝ} (hη : 0 ≤ η)
    (hMinus : Qminus.carrier = (A.shiftedRect (-η)).carrier)
    (hPlus : Qplus.carrier = (A.shiftedRect η).carrier) :
    let F := fun Q : ClosedRectangle d => (1 - gaussianExitProbability h.gaussianTarget Q) ^ m
    let cost := 2 * η * (observations_copyArray (k := m) h hm).gaussianWidth
    F Qplus - F A ≤ cost ∧ F A - F Qminus ≤ cost := by
  let hRep := observations_copyArray (k := m) h hm
  let Q := copyRectangle (k := m) A
  have hShell := gaussianRectangleShift_probability_sub_le hRep Q hη
  have hL : hRep.gaussianTarget.real (Q.shiftedRect (-η)).carrier ≤ hRep.gaussianTarget.real Q.carrier :=
    measureReal_mono (fun z hz => Q.mem_of_mem_contracted (fun j => by simpa only [sub_self, abs_zero] using hη) hz)
  have hU : hRep.gaussianTarget.real Q.carrier ≤ hRep.gaussianTarget.real (Q.shiftedRect η).carrier :=
    measureReal_mono (fun z hz => Q.mem_expanded_of_mem (fun j => by simpa only [sub_self, abs_zero] using hη) hz)
  dsimp only
  rw [← gaussianTarget_copyArray_survival h hm Qplus, ← gaussianTarget_copyArray_survival h hm A,
    ← gaussianTarget_copyArray_survival h hm Qminus,
    boundedBridge_copyRectangle_eq_shift A Qplus η hPlus,
    boundedBridge_copyRectangle_eq_shift A Qminus (-η) hMinus]
  exact ⟨by linarith only [hShell, hL], by linarith only [hShell, hU]⟩

omit [MeasurableSpace Ω] in
private theorem sampleMean_eq_ordinarySum_div_sqrt (ω : Ω) (j : Fin d) :
    multiplierSampleMean (fun i => X i ω) j = ordinarySum X ω j / Real.sqrt (n : ℝ) := by
  let a := Real.sqrt (n : ℝ)
  have ha : a ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  simp only [multiplierSampleMean, ordinarySum, RectangleCLT.Companion.normalizedObservationSum,
    RectangleCLT.sumVector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  change (n : ℝ)⁻¹ * (∑ i, X i ω j) = a⁻¹ * (∑ i, X i ω j) / a
  rw [← ha, ← inv_pow]
  ring

omit [MeasurableSpace Ω] in
private theorem rawMultiplier_row_norm_eq (ω : Ω) (j : Fin d) :
    Real.sqrt (∑ i, (multiplierCoefficients false false (fun i => X i ω) j i) ^ 2) =
      Real.sqrt (empiricalSecondMoment X ω j) := by
  rw [multiplierCoefficients_raw_row_norm]
  change Real.sqrt (∑ i, X i ω j ^ 2) / Real.sqrt (n : ℝ) =
    Real.sqrt ((1 / (n : ℝ)) * (∑ i, X i ω j ^ 2))
  rw [mul_comm (1 / (n : ℝ)), one_div, ← div_eq_mul_inv,
    Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

private theorem abs_sqrt_sub_one_le_abs_sub_one {v : ℝ} (hv : 0 ≤ v) :
    |Real.sqrt v - 1| ≤ |v - 1| := by
  have hSum : 0 ≤ Real.sqrt v + 1 := by positivity
  calc
    _ ≤ |Real.sqrt v - 1| * (Real.sqrt v + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    _ = |(Real.sqrt v - 1) * (Real.sqrt v + 1)| := by rw [abs_mul, abs_of_nonneg hSum]
    _ = _ := by
      have h : (Real.sqrt v - 1) * (Real.sqrt v + 1) = v - 1 := by
        nlinarith only [Real.sq_sqrt hv]
      rw [h]

/-- Every variant has the same fixed-count power moment bound up to the
explicit coupling and population shell costs. -/
theorem boundedMultiplier_variant_power_moment (h : Observations μ X) {m : ℕ} (hm : 0 < m)
    {B t : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (ht : 0 ≤ t)
    (hSmall :
      let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
      ordinarySumRadius B n u / Real.sqrt (n : ℝ) + empiricalSecondMomentRadius B n u ≤ 1 / 2)
    (c s : Bool) (A : ClosedRectangle d) :
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    let q := ordinarySumRadius B n u / Real.sqrt (n : ℝ)
    let v := empiricalSecondMomentRadius B n u
    let η := (2 * q + v) * Real.sqrt (2 * t)
    let shell := 2 * η * (observations_copyArray (k := m) h hm).gaussianWidth
    |(∫ ω, (1 - multiplierConditionalExit c s X A.carrier ω) ^ m ∂μ) -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      boundedBridgeConditionalRate n d m B + boundedBridgePopulationRate n d m B h.gaussianWidth +
        8 / (n : ℝ) ^ 2 + 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) + shell := by
  classical
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  let q := ordinarySumRadius B n u / Real.sqrt (n : ℝ)
  let v := empiricalSecondMomentRadius B n u
  let τ := 2 * q + v
  let η := τ * Real.sqrt (2 * t)
  let β := 4 / (n : ℝ) ^ 2
  let E := 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)
  let shell := 2 * η * (observations_copyArray (k := m) h hm).gaussianWidth
  let bad : Set Ω := {ω | (∃ j, ordinarySumRadius B n u < |ordinarySum X ω j|) ∨
    (∃ j, v < |empiricalSecondMoment X ω j - 1|)}
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast h.dimension
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hBound)
  have hu : 0 ≤ u := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn₁)) (Real.log_nonneg hd₁)
  have hq : 0 ≤ q := by dsimp [q, ordinarySumRadius]; positivity
  have hv : 0 ≤ v := by dsimp [v, empiricalSecondMomentRadius]; positivity
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hSmall' : q + v ≤ 1 / 2 := hSmall
  have hBad : μ.real bad ≤ β := h.ordinarySum_empiricalSecondMoment_log_tail hB hBound
  have hBadMeas : MeasurableSet bad := by
    simp only [bad, Set.setOf_or, Set.setOf_exists]
    exact (MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp h.measurable_ordinarySum).abs).union
      (MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
        (((measurable_pi_apply j).comp h.measurable_empiricalSecondMoment).sub_const 1).abs)
  have hBadVariance : μ.real {ω | ∃ j, empiricalSecondMoment X ω j < 1 / 2} ≤ β := by
    apply le_trans (measureReal_mono (μ := μ) ?_) hBad
    rintro ω ⟨j, hj⟩
    right
    refine ⟨j, ?_⟩
    have hv' : v ≤ 1 / 2 := (le_add_of_nonneg_left hq).trans hSmall'
    rw [abs_of_neg (by linarith only [hj])]
    linarith only [hj, hv']
  obtain ⟨Qminus, hMinus⟩ := A.exists_carrier_eq_shiftedRect h.dimension (-η)
  obtain ⟨Qplus, hPlus⟩ := A.exists_carrier_eq_shiftedRect h.dimension η
  let f (c s : Bool) (Q : ClosedRectangle d) : Ω → ℝ := fun ω =>
    (1 - multiplierConditionalExit c s X Q.carrier ω) ^ m
  let V := f c s A
  let L := f false false Qminus
  let U := f false false Qplus
  let g := bad.indicator (fun _ : Ω => (1 : ℝ))
  let penalty : Ω → ℝ := fun ω => E + g ω
  have hRange (c s : Bool) (Q : ClosedRectangle d) (ω : Ω) : 0 ≤ f c s Q ω ∧ f c s Q ω ≤ 1 := by
    have hp : 0 ≤ multiplierConditionalExit c s X Q.carrier ω := measureReal_nonneg
    have hp' : multiplierConditionalExit c s X Q.carrier ω ≤ 1 := measureReal_le_one
    have hr := sub_nonneg.mpr hp'
    exact ⟨pow_nonneg hr _, by simpa only [one_pow] using pow_le_pow_left₀ hr (sub_le_self _ hp) m⟩
  have hInt (c s : Bool) (Q : ClosedRectangle d) : Integrable (f c s Q) μ := by
    have hMeas : Measurable (f c s Q) := (measurable_const.sub
      (measurable_multiplierConditionalExit c s X h.measurable Q.measurableSet_carrier)).pow_const m
    exact (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable (ae_of_all μ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRange c s Q ω).1]
      exact (hRange c s Q ω).2))
  have hRows (ω : Ω) (hω : ω ∉ bad) (j : Fin d) :
      (∑ i, (multiplierCoefficients c s (fun l => X l ω) j i -
        multiplierCoefficients false false (fun l => X l ω) j i) ^ 2) ≤ τ ^ 2 := by
    have hMean (j : Fin d) : |multiplierSampleMean (fun i => X i ω) j| ≤ q := by
      have hh : |ordinarySum X ω j| ≤ ordinarySumRadius B n u := le_of_not_gt fun hj => hω (Or.inl ⟨j, hj⟩)
      rw [sampleMean_eq_ordinarySum_div_sqrt, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)
    have hNorm (j : Fin d) :
        |Real.sqrt (∑ i, (multiplierCoefficients false false (fun l => X l ω) j i) ^ 2) - 1| ≤ v := by
      rw [rawMultiplier_row_norm_eq]
      apply (abs_sqrt_sub_one_le_abs_sub_one (by unfold empiricalSecondMoment; positivity)).trans
      exact le_of_not_gt fun hj => hω (Or.inr ⟨j, hj⟩)
    have hd := multiplierCoefficients_each_dist_raw_le hn (fun i => X i ω) hq hv hSmall' hMean hNorm c s j
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hSq
    exact hSq
  have hSample (ω : Ω) : L ω - (E + g ω) ≤ V ω ∧ V ω ≤ U ω + (E + g ω) := by
    by_cases hω : ω ∈ bad
    · have hg : g ω = 1 := Set.indicator_of_mem hω _
      have hL := (hRange false false Qminus ω).2
      have hV := hRange c s A ω
      have hU := (hRange false false Qplus ω).1
      exact ⟨by linarith only [hg, hL, hV.1, hE], by linarith only [hg, hU, hV.2, hE]⟩
    · have hg : g ω = 0 := Set.indicator_of_not_mem hω _
      have hsand := boundedBridge_fixedSample_power_sandwich m (fun i => X i ω) c s A Qminus Qplus
        hτ ht hMinus hPlus (hRows ω hω)
      change L ω - E ≤ V ω ∧ V ω ≤ U ω + E at hsand
      simpa only [hg, add_zero] using hsand
  have hgInt : Integrable g μ := (integrable_const (1 : ℝ)).indicator hBadMeas
  have hPenalty : Integrable penalty μ := (integrable_const E).add hgInt
  have hPenaltyInt : (∫ ω, penalty ω ∂μ) = E + μ.real bad := by
    change (∫ ω, E + g ω ∂μ) = _
    rw [integral_add (integrable_const E) hgInt, integral_const, measureReal_univ_eq_one, one_smul]
    rw [show g = bad.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hBadMeas,
      setIntegral_const, smul_eq_mul, mul_one]
  have hLower := integral_mono ((hInt false false Qminus).sub hPenalty) (hInt c s A) (fun ω => (hSample ω).1)
  have hUpper := integral_mono (hInt c s A) ((hInt false false Qplus).add hPenalty) (fun ω => (hSample ω).2)
  change (∫ ω, L ω - penalty ω ∂μ) ≤ ∫ ω, V ω ∂μ at hLower
  change (∫ ω, V ω ∂μ) ≤ ∫ ω, U ω + penalty ω ∂μ at hUpper
  rw [integral_sub (show Integrable L μ from hInt false false Qminus) hPenalty, hPenaltyInt] at hLower
  rw [integral_add (show Integrable U μ from hInt false false Qplus) hPenalty, hPenaltyInt] at hUpper
  have hRawLower := bounded_rawMultiplier_power_moment h hm hBound hBadVariance Qminus
  have hRawUpper := bounded_rawMultiplier_power_moment h hm hBound hBadVariance Qplus
  have hShell := boundedBridge_population_shifted_power_sandwich h hm A Qminus Qplus hη hMinus hPlus
  let P := fun Q : ClosedRectangle d => (1 - gaussianExitProbability h.gaussianTarget Q) ^ m
  let R := boundedBridgeConditionalRate n d m B + β + boundedBridgePopulationRate n d m B h.gaussianWidth
  change |(∫ ω, L ω ∂μ) - P Qminus| ≤ R at hRawLower
  change |(∫ ω, U ω ∂μ) - P Qplus| ≤ R at hRawUpper
  change P Qplus - P A ≤ shell ∧ P A - P Qminus ≤ shell at hShell
  have hFinal : |(∫ ω, V ω ∂μ) - P A| ≤ R + E + β + shell := by
    apply abs_le.mpr
    constructor
    · linarith only [hLower, hBad, (abs_le.mp hRawLower).1, hShell.2]
    · linarith only [hUpper, hBad, (abs_le.mp hRawUpper).2, hShell.1]
  apply hFinal.trans_eq
  dsimp only [R, β, E, shell, η, τ]
  ring

/-- The prescribed-rectangle bounded bridge bound at the printed rate, for each
choice of centering and empirical coordinate standardization. -/
theorem boundedMultiplier_bridge_paper_rate (h : Observations μ X)
    {B α ε : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (c s : Bool) {A : ClosedRectangle d} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hSmall : boundedBridgeRate n d α ≤ 1 / (128 * (B + 1))) :
    μ.real {ω | ε < |multiplierConditionalExit c s X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      768 * ((12 * intrinsicUniversalConstant * B + 268 + 128 * B) * boundedBridgeRate n d α) / ε ^ 2 := by
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let H := rectangleLogScale n d α
  let L := H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)
  let R := boundedBridgeRate n d α
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  let z := Real.sqrt H / Real.sqrt (n : ℝ)
  let q := ordinarySumRadius B n u / Real.sqrt (n : ℝ)
  let v := empiricalSecondMomentRadius B n u
  let τ := 2 * q + v
  let t := 2 * H
  let K := 12 * intrinsicUniversalConstant * B + 268 + 128 * B
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hkBound : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hBound)
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns := Real.sqrt_pos.mpr hn0
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd
  have hOne : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa only [one_mul] using hα₁)
  have hLogs := replicated_log_confidence_bounds h.sampleSize h.dimension (k := 1) (by decide) hα hα₁
    (by simpa only [Nat.cast_one] using hOne)
  have hH : 1 ≤ H := hLogs.1
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hu : 0 < u := by simpa only [u, Nat.one_mul] using hLogs.2.1
  have huH : u ≤ 2 * H := by simpa only [u, Nat.one_mul] using hLogs.2.2
  have hℓ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  have hℓ0 : 0 ≤ dimensionLog n := zero_le_one.trans hℓ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLR : L ≤ R := le_add_of_nonneg_right (by positivity)
  have hInvR : 1 / (n : ℝ) ^ 2 ≤ R := le_add_of_nonneg_left hL
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hHz : H * z ≤ L := by
    dsimp only [z, L]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hns.le
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hℓ)
  have hzR : z ≤ R := (le_mul_of_one_le_left hz hH).trans (hHz.trans hLR)
  have hScaledSmall : (B + 1) * z ≤ 1 / 128 := by
    apply (mul_le_mul_of_nonneg_left (hzR.trans hSmall) (by positivity : 0 ≤ B + 1)).trans_eq
    field_simp [show B + 1 ≠ 0 by positivity]
    ring
  have hSqrtU : Real.sqrt u ≤ 2 * Real.sqrt H := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hH0]
    linarith only [huH, hH0]
  let x := B * Real.sqrt u / Real.sqrt (n : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 2 * B * z := by
    dsimp only [x, z]
    rw [← mul_div_assoc, show 2 * B * Real.sqrt H = B * (2 * Real.sqrt H) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtU hB) hns.le
  have hx1 : x ≤ 1 := by nlinarith only [hx, hScaledSmall, hz]
  have hq : q ≤ 8 * z := by
    dsimp only [q]
    rw [ordinarySumRadius_eq hn0 B hu.le]
    change 2 * Real.sqrt u * (1 + x) / Real.sqrt (n : ℝ) ≤ 8 * z
    apply (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hSqrtU (by norm_num : (0 : ℝ) ≤ 2))
      (show 1 + x ≤ 2 by linarith only [hx1]) (by positivity) (by positivity)) hns.le).trans_eq
    dsimp [z]
    ring
  have hv : v ≤ 8 * B * z := by
    rw [show v = empiricalSecondMomentRadius B n u by rfl, empiricalSecondMomentRadius_eq hn0 B hu.le]
    change 2 * x * (1 + x) ≤ 8 * B * z
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2))
      (show 1 + x ≤ 2 by linarith only [hx1]) (by positivity) (by positivity)).trans_eq
    ring
  have hSmallRadius : q + v ≤ 1 / 2 := by nlinarith only [hq, hv, hScaledSmall]
  have hτ : τ ≤ (16 + 8 * B) * z := by dsimp only [τ]; nlinarith only [hq, hv]
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hRoot : Real.sqrt (2 * t) = 2 * Real.sqrt H := by
    rw [show 2 * t = 4 * H by dsimp [t]; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hη : τ * Real.sqrt (2 * t) ≤ ((16 + 8 * B) * z) * (2 * Real.sqrt H) := by
    rw [hRoot]
    exact mul_le_mul_of_nonneg_right hτ (by positivity)
  have hWidth : h.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog d) := by
    simpa only [Observations.gaussianWidth, one_mul] using gaussianMaximumMean_le_of_diagonal_le
      h.dimension h.gaussianFactor zero_le_one
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal])
  have hLog (m : ℕ) (hm : 0 < m) (hM : (m : ℝ) ≤ 2 / α) : dimensionLog (m * d) ≤ H := by
    unfold dimensionLog H rectangleLogScale
    rw [Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ Real.exp 1 * (((n : ℝ) / α) * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hM.trans (div_le_div_of_nonneg_right hn₂ hα.le)) hd0.le) (Real.exp_nonneg _)
      _ = _ := by ring
  have hdH : dimensionLog d ≤ H := by
    have hTwo : (1 : ℝ) ≤ 2 / α := (le_div_iff₀ hα).2 (by linarith only [hα₁])
    simpa only [Nat.cast_one, Nat.one_mul] using hLog 1 (by decide) (by simpa only [Nat.cast_one] using hTwo)
  have hCaps (m : ℕ) (hm : 0 < m) (hM : (m : ℝ) ≤ 2 / α) :
      2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ)) ≤ 4 * Real.sqrt H := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hLogM : Real.log (m : ℝ) ≤ H := by
      apply le_trans _ (hLog m hm hM)
      unfold dimensionLog
      rw [Nat.cast_mul]
      apply Real.log_le_log hm0
      exact (le_mul_of_one_le_right hm0.le hd).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num)))
    have hM' : Real.sqrt (2 * Real.log (m : ℝ)) ≤ 2 * Real.sqrt H := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, Real.sq_sqrt hH0]
      linarith only [hLogM, hH0]
    linarith only [hM', Real.sqrt_le_sqrt hdH]
  have hMoment (m : ℕ) (hm : 0 < m) (hM : (m : ℝ) ≤ 2 / α) :
      |(∫ ω, (1 - multiplierConditionalExit c s X A.carrier ω) ^ m ∂μ) - (1 - p) ^ m| ≤ K * R := by
    have hmd := hLog m hm hM
    have hmd0 : 0 ≤ dimensionLog (m * d) :=
      zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm h.dimension))
    have hCap := hCaps m hm hM
    have hWidth' : h.gaussianWidth + Real.sqrt (2 * Real.log (m : ℝ)) ≤ 4 * Real.sqrt H :=
      (add_le_add_right hWidth _).trans hCap
    have hBoth {g b : ℝ} (hg : g ≤ 4 * Real.sqrt H) (hb : 0 ≤ b) :
        intrinsicUniversalConstant * ((b * g * dimensionLog (m * d) / Real.sqrt (n : ℝ)) *
          Real.sqrt (dimensionLog n)) ≤ 4 * intrinsicUniversalConstant * b * L := by
      calc
        _ ≤ intrinsicUniversalConstant * ((b * (4 * Real.sqrt H) * H / Real.sqrt (n : ℝ)) *
            Real.sqrt (dimensionLog n)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hg hb) hmd hmd0
            (by positivity)) hns.le) (Real.sqrt_nonneg _)) intrinsicUniversalConstant_pos.le
        _ = _ := by dsimp [L]; ring
    have hCond : boundedBridgeConditionalRate n d m B ≤ 8 * intrinsicUniversalConstant * B * L :=
      (hBoth hCap (div_nonneg hB (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq (by ring)
    have hPop : boundedBridgePopulationRate n d m B h.gaussianWidth ≤ 4 * intrinsicUniversalConstant * B * L :=
      hBoth hWidth' hB
    have hRep := observations_copyArray (k := m) h hm
    have hG : hRep.gaussianWidth ≤ 4 * Real.sqrt H := (gaussianWidth_copyArray_le h hm).trans hWidth'
    have hg0 : 0 ≤ hRep.gaussianWidth := gaussianMaximumMean_nonneg _
    have hτ0 : 0 ≤ τ := by
      dsimp [τ, q, v, ordinarySumRadius, empiricalSecondMomentRadius]
      positivity
    have hShell : 2 * (τ * Real.sqrt (2 * t)) * hRep.gaussianWidth ≤ (256 + 128 * B) * L := by
      calc
        _ ≤ (2 * (((16 + 8 * B) * z) * (2 * Real.sqrt H))) * (4 * Real.sqrt H) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hη (by norm_num)) hG hg0 (by positivity)
        _ = (256 + 128 * B) * (H * z) := by
          calc
            _ = (256 + 128 * B) * (((Real.sqrt H) ^ 2) * z) := by ring
            _ = _ := by rw [Real.sq_sqrt hH0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hHz (by positivity)
    let D := (d : ℝ) / α
    have hD : 1 ≤ D := (le_div_iff₀ hα).2 (by simpa only [one_mul] using hα₁.trans hd)
    have hD0 : 0 < D := zero_lt_one.trans_le hD
    have hExp : Real.exp (-t) ≤ (((n : ℝ) * D) ^ 2)⁻¹ := by
      have he : Real.exp H = Real.exp 1 * ((n : ℝ) * D) := by
        dsimp [H, rectangleLogScale, D]
        rw [Real.exp_log (by positivity)]
        ring
      dsimp only [t]
      rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, he]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))) 2)
    have hTailG : 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) ≤ 4 / (n : ℝ) ^ 2 := by
      have hProd : 2 * (m : ℝ) * (d : ℝ) ≤ 4 * D := by
        have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 2)) hd0.le
        exact hb.trans_eq (by dsimp [D]; ring)
      calc
        _ ≤ 4 * D * (((n : ℝ) * D) ^ 2)⁻¹ := mul_le_mul hProd hExp (Real.exp_nonneg _) (by positivity)
        _ = (4 / (n : ℝ) ^ 2) * D⁻¹ := by field_simp [hn0.ne', hD0.ne']; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hD)
    have hh := boundedMultiplier_variant_power_moment h hm hBound ht hSmallRadius c s A
    apply hh.trans
    dsimp only
    calc
      _ ≤ 8 * intrinsicUniversalConstant * B * L + 4 * intrinsicUniversalConstant * B * L +
          8 / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 + (256 + 128 * B) * L :=
        add_le_add (add_le_add (add_le_add_right (add_le_add hCond hPop) _) hTailG) hShell
      _ = (12 * intrinsicUniversalConstant * B + 256 + 128 * B) * L + 12 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ K * R := by
        rw [show K = (12 * intrinsicUniversalConstant * B + 256 + 128 * B) + 12 by dsimp [K]; ring,
          add_mul (12 * intrinsicUniversalConstant * B + 256 + 128 * B) 12 R]
        have hK : 0 ≤ 12 * intrinsicUniversalConstant * B + 256 + 128 * B := by
          have hC := intrinsicUniversalConstant_pos
          positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hLR hK)
          (mul_le_mul_of_nonneg_left hInvR (by norm_num : (0 : ℝ) ≤ 12))
  have hk₁ : (k : ℝ) ≤ 2 / α := hkBound.trans (div_le_div_of_nonneg_right (by norm_num) hα.le)
  have hk₂ : ((2 * k : ℕ) : ℝ) ≤ 2 / α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hkBound (by norm_num)
  exact bridge_relative_of_power_moments μ (measurable_multiplierConditionalExit c s X h.measurable A.measurableSet_carrier)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hp hp₁ hε hε₁
    (hMoment k hk hk₁) (hMoment (2 * k) (Nat.mul_pos (by decide) hk) hk₂)

end

end ModerateDeviations
