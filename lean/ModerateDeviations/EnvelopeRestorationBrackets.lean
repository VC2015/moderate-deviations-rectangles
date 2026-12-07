import ModerateDeviations.EnvelopeRestorationRelative
import ModerateDeviations.EnvelopeRetainedRates
import ModerateDeviations.HazardDisplacements
import ModerateDeviations.HazardSingular

/-! Signed threshold brackets for finite-envelope restoration. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

variable {d n : ℕ}

/-- The positive and negative signed faces of a coordinate vector. -/
def envelopeSignedCoordinates (x : Vector d) : Vector (d + d) := Fin.append x (-x)

/-- The same finite signed thresholds as an extended-real rectangle. -/
def envelopeSignedRectangle (b : Vector (d + d)) : ClosedRectangle d :=
  if h : ∀ j : Fin d, -b (Fin.natAdd d j) ≤ b (Fin.castAdd d j) then
    ⟨fun j => ((-b (Fin.natAdd d j) : ℝ) : EReal),
      fun j => (b (Fin.castAdd d j) : EReal), fun j => EReal.coe_le_coe_iff.mpr (h j)⟩
  else ⟨fun _ => ⊤, fun _ => ⊤, fun _ => le_rfl⟩

theorem mem_envelopeSignedRectangle (b : Vector (d + d)) (x : Vector d) :
    x ∈ (envelopeSignedRectangle b).carrier ↔ ∀ j, envelopeSignedCoordinates x j ≤ b j := by
  by_cases h : ∀ j : Fin d, -b (Fin.natAdd d j) ≤ b (Fin.castAdd d j)
  · rw [envelopeSignedRectangle, dif_pos h, ClosedRectangle.mem_carrier]
    simp only [EReal.coe_le_coe_iff]
    constructor
    · intro hx j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa only [envelopeSignedCoordinates, Fin.append_left] using (hx l).2
      · simpa only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply] using neg_le.mpr (hx l).1
    · intro hx j
      have h₁ := hx (Fin.natAdd d j)
      have h₂ := hx (Fin.castAdd d j)
      simp only [envelopeSignedCoordinates, Fin.append_right, Fin.append_left, Pi.neg_apply] at h₁ h₂
      exact ⟨neg_le.mp h₁, h₂⟩
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    have hFalse : ¬ ∀ j : Fin d, -b (Fin.natAdd d j) ≤ b (Fin.castAdd d j) :=
      fun h => (not_le_of_gt hj) (h j)
    rw [envelopeSignedRectangle, dif_neg hFalse, ClosedRectangle.mem_carrier]
    constructor
    · intro hx
      exact False.elim ((EReal.coe_ne_top (x j)) (top_le_iff.mp (hx j).1))
    · intro hx
      have h₁ := hx (Fin.natAdd d j)
      have h₂ := hx (Fin.castAdd d j)
      simp only [envelopeSignedCoordinates, Fin.append_right, Fin.append_left, Pi.neg_apply] at h₁ h₂
      exact False.elim ((not_le_of_gt hj) ((neg_le.mp h₁).trans h₂))

theorem preimage_compl_envelopeSignedRectangle {Ω : Type*} (X : Ω → Vector d) (b : Vector (d + d)) :
    (X ⁻¹' (envelopeSignedRectangle b).carrier)ᶜ = {ω | ∃ j, b j < envelopeSignedCoordinates (X ω) j} := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_preimage, mem_envelopeSignedRectangle,
    Set.mem_setOf_eq, not_forall, not_le]

private def envelopeSignedFactor (A : Matrix (Fin d) (Fin d) ℝ) : Fin (d + d) → Vector d :=
  Fin.append A (-A)

private theorem envelopeSignedFactor_dot (A : Matrix (Fin d) (Fin d) ℝ)
    (g : Vector d) (j : Fin (d + d)) :
    faceDot (envelopeSignedFactor A j) g = envelopeSignedCoordinates (A.mulVec g) j := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [envelopeSignedFactor, envelopeSignedCoordinates, Fin.append_left]
    rfl
  · simp only [envelopeSignedFactor, envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply,
      faceDot, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]

private theorem envelopeSignedFactor_unit (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (j : Fin (d + d)) :
    vectorNormSq (envelopeSignedFactor A j) = 1 := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simpa only [envelopeSignedFactor, Fin.append_left, vectorNormSq, Matrix.mul_apply,
      Matrix.transpose_apply, pow_two] using hA l
  · simpa only [envelopeSignedFactor, Fin.append_right, vectorNormSq, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.neg_apply, neg_sq, pow_two, neg_mul_neg] using hA l

private theorem gaussianExitProbability_envelopeSignedRectangle (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Vector (d + d)) :
    gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b) =
      gaussianFaceExit (envelopeSignedFactor A) b := by
  let E := (envelopeSignedRectangle b).carrierᶜ
  have hE : MeasurableSet E := (envelopeSignedRectangle b).measurableSet_carrier.compl
  change ((standardGaussian d).map A.mulVec).real E = _
  rw [map_measureReal_apply (measurable_mulVec A) hE]
  unfold gaussianFaceExit
  congr 1
  ext g
  simp only [E, Set.mem_preimage, Set.mem_compl_iff, mem_envelopeSignedRectangle,
    not_forall, not_le, Set.mem_setOf_eq, envelopeSignedFactor_dot]

/-- A single exponential parameter bounds both typical threshold shifts. -/
def envelopeRestorationHazardConstant : ℝ := 3 * Real.exp (3 / 2 : ℝ)

/-- Typical signed shifts preserve Gaussian exit probabilities up to an
exponential factor in the accumulated restoration cost. -/
theorem envelopeSigned_gaussian_typical_bounds (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (b : Vector (d + d))
    {v h : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h) (hb : ∀ j, |b j| ≤ v)
    (hTypical : (1 + v) * h ≤ 1 / 2) :
    let δ := 3 * h / 2
    let z := envelopeRestorationHazardConstant * ((1 + v) * h)
    let p := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b)
    Real.exp (-z) * p ≤ gaussianExitProbability (gaussianLaw A)
      (envelopeSignedRectangle (fun j => b j + δ)) ∧
    gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle (fun j => b j - δ)) ≤
      Real.exp z * p := by
  let δ := 3 * h / 2
  let z := envelopeRestorationHazardConstant * ((1 + v) * h)
  let f := envelopeSignedFactor A
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := by
    unfold δ
    nlinarith only [hTypical, mul_nonneg hv hh]
  change Real.exp (-z) * gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b) ≤ _ ∧ _
  simp only [gaussianExitProbability_envelopeSignedRectangle]
  by_cases hz : z = 0
  · have hZero : h = 0 := by
      have hc : 0 < envelopeRestorationHazardConstant := by unfold envelopeRestorationHazardConstant; positivity
      change envelopeRestorationHazardConstant * ((1 + v) * h) = 0 at hz
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc.ne')).resolve_left (by positivity))
    simp [hz, δ, hZero]
  have hzPos : 0 < z := lt_of_le_of_ne (by unfold z envelopeRestorationHazardConstant; positivity) (Ne.symm hz)
  have hBudUpper (j : Fin (d + d)) : normalCumulativeHazard (b j + δ) - normalCumulativeHazard (b j) ≤ z := by
    have hLe : b j ≤ b j + δ := le_add_of_nonneg_right hδ
    have hMax : max (b j + δ) 0 ≤ v + δ := max_le
      (add_le_add_right (abs_le.mp (hb j)).2 _) (add_nonneg hv hδ)
    calc
      _ ≤ Real.exp (3 / 2) * (1 + max (b j + δ) 0) * (b j + δ - b j) :=
        normalCumulativeHazard_diff_le_positivePart hLe
      _ = Real.exp (3 / 2) * (1 + max (b j + δ) 0) * δ := by ring
      _ ≤ Real.exp (3 / 2) * (2 * (1 + v)) * δ := by
        gcongr
        linarith only [hMax, hδ₁, hv]
      _ = _ := by unfold δ z envelopeRestorationHazardConstant; ring
  have hBudLower (j : Fin (d + d)) : normalCumulativeHazard (b j) - normalCumulativeHazard (b j - δ) ≤ z := by
    have hLe : b j - δ ≤ b j := sub_le_self _ hδ
    have hMax : max (b j) 0 ≤ v := max_le (abs_le.mp (hb j)).2 hv
    calc
      _ ≤ Real.exp (3 / 2) * (1 + max (b j) 0) * (b j - (b j - δ)) :=
        normalCumulativeHazard_diff_le_positivePart hLe
      _ = Real.exp (3 / 2) * (1 + max (b j) 0) * δ := by ring
      _ ≤ Real.exp (3 / 2) * (2 * (1 + v)) * δ := by
        gcongr
        linarith only [hMax, hv]
      _ = _ := by unfold δ z envelopeRestorationHazardConstant; ring
  have hOut := gaussianFaceExit_le_exp_mul_of_hazardBudget_singular f (envelopeSignedFactor_unit A hA)
    (fun j => b j + δ) b hzPos (fun j => le_add_of_nonneg_right hδ) hBudUpper
  have hIn := gaussianFaceExit_le_exp_mul_of_hazardBudget_singular f (envelopeSignedFactor_unit A hA)
    b (fun j => b j - δ) hzPos (fun j => sub_le_self _ hδ) hBudLower
  refine ⟨?_, hIn⟩
  calc
    _ ≤ Real.exp (-z) * (Real.exp z * gaussianFaceExit f (fun j => b j + δ)) :=
      mul_le_mul_of_nonneg_left hOut (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem envelopeSigned_exit_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vector d)
    {b b' : Vector (d + d)} (h : ∀ j, b' j ≤ b j) :
    exitProbability μ X (envelopeSignedRectangle b) ≤ exitProbability μ X (envelopeSignedRectangle b') := by
  unfold exitProbability
  rw [preimage_compl_envelopeSignedRectangle, preimage_compl_envelopeSignedRectangle]
  exact measureReal_mono (by
    rintro ω ⟨j, hj⟩
    exact ⟨j, (h j).trans_lt hj⟩) (measure_ne_top _ _)

/-- Sharp-threshold costs for the rare event when every face remains above
the squared contribution of the large observations. -/
theorem envelopeSigned_gaussian_rare_upper (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (b : Vector (d + d)) {v h : ℝ} {r : ℕ}
    (hv : 0 ≤ v) (hh : 0 ≤ h) (hb₀ : ∀ j, 0 ≤ b j) (hb : ∀ j, b j ≤ v)
    (hr : ∀ j, (r : ℝ) ≤ b j ^ 2) :
    let Δ := (r : ℝ) + (1 + v) * h
    gaussianExitProbability (gaussianLaw A)
      (envelopeSignedRectangle (fun j => Real.sqrt (b j ^ 2 - r) - h)) ≤
      Real.exp (envelopeRestorationHazardConstant * Δ) *
        gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b) := by
  let Δ := (r : ℝ) + (1 + v) * h
  let z := envelopeRestorationHazardConstant * Δ
  let s (j : Fin (d + d)) := Real.sqrt (b j ^ 2 - r)
  let f := envelopeSignedFactor A
  have hR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have hs (j : Fin (d + d)) : s j ≤ b j := by
    apply (Real.sqrt_le_left (hb₀ j)).2
    linarith only [hR]
  have hs' (j : Fin (d + d)) : s j - h ≤ b j := (sub_le_self _ hh).trans (hs j)
  change gaussianExitProbability _ (envelopeSignedRectangle (fun j => s j - h)) ≤
    Real.exp z * gaussianExitProbability _ (envelopeSignedRectangle b)
  simp only [gaussianExitProbability_envelopeSignedRectangle]
  by_cases hΔ₀ : Δ = 0
  · have hr₀ : r = 0 := by
      have hrR : (r : ℝ) = 0 := by
        change (r : ℝ) + (1 + v) * h = 0 at hΔ₀
        nlinarith only [hΔ₀, hR, hh, mul_nonneg hv hh]
      exact_mod_cast hrR
    have hh₀ : h = 0 := by
      change (r : ℝ) + (1 + v) * h = 0 at hΔ₀
      nlinarith only [hΔ₀, hR, hh, mul_nonneg hv hh]
    simp [z, hΔ₀, s, hr₀, hh₀, Real.sqrt_sq (hb₀ _)]
  have hz : 0 < z := mul_pos (by unfold envelopeRestorationHazardConstant; positivity)
    (lt_of_le_of_ne hΔ (Ne.symm hΔ₀))
  refine gaussianFaceExit_le_exp_mul_of_hazardBudget_singular f (envelopeSignedFactor_unit A hA)
    b (fun j => s j - h) hz hs' fun j => ?_
  have hm (j : Fin (d + d)) : max (s j) 0 ≤ v := max_le ((hs j).trans (hb j)) hv
  have h1 := normalCumulativeHazard_square_decrement_le (hb₀ j) (hr j)
  change normalCumulativeHazard (b j) - normalCumulativeHazard (s j) ≤ _ at h1
  have h2 := normalCumulativeHazard_diff_le_positivePart (sub_le_self (s j) hh)
  have h2' : normalCumulativeHazard (s j) - normalCumulativeHazard (s j - h) ≤
      Real.exp (3 / 2) * (1 + v) * h := by
    apply h2.trans
    rw [sub_sub_cancel]
    gcongr
    exact hm j
  have h3 := add_le_add h1 h2'
  unfold z envelopeRestorationHazardConstant Δ
  nlinarith only [h3, mul_nonneg (Real.exp_nonneg (3 / 2 : ℝ)) hR,
    mul_nonneg (Real.exp_nonneg (3 / 2 : ℝ)) (mul_nonneg (by positivity : 0 ≤ 1 + v) hh)]

/-- The typical numerator and denominator restoration yields the two
signed threshold implications on each good retained column. -/
theorem envelopeTypical_exceedance_sandwich {S Q Snew Qnew t v h : ℝ}
    (hQ : 0 < Q) (hQnew : 0 ≤ Qnew) (ht : |t| ≤ v)
    (hNum : |Snew / Real.sqrt Q| ≤ h) (hDen : Qnew / Q ≤ h ^ 2)
    (hTypical : (1 + v) * h ≤ 1 / 2) :
    (t + 3 * h / 2 < S / Real.sqrt Q → t < (S + Snew) / Real.sqrt (Q + Qnew)) ∧
    (t < (S + Snew) / Real.sqrt (Q + Qnew) → t - 3 * h / 2 < S / Real.sqrt Q) := by
  have hDisp := restoredEnvelope_threshold_displacement ht hNum (div_nonneg hQnew hQ.le) hDen hTypical
  have hSide := abs_le.mp hDisp
  rw [restoredEnvelope_exceedance_iff hQ hQnew]
  constructor <;> intro h' <;> linarith only [hSide.1, hSide.2, h']

/-- The actual retained relative comparison and the typical face sandwich
give the two conditional exponential brackets. -/
theorem envelopeSigned_typical_conditional_bounds
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U W : Ω → Vector d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (b : Vector (d + d))
    {v h ε β : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h) (hb : ∀ j, |b j| ≤ v)
    (hTypical : (1 + v) * h ≤ 1 / 2) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {bad : Set Ω} (hBad : ν.real bad ≤ β)
    (hLocal : ∀ ω, ω ∉ bad → ∀ j,
      (b j + 3 * h / 2 < envelopeSignedCoordinates (U ω) j → b j < envelopeSignedCoordinates (W ω) j) ∧
      (b j < envelopeSignedCoordinates (W ω) j → b j - 3 * h / 2 < envelopeSignedCoordinates (U ω) j))
    (hp : 0 < gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b))
    (hCompare : ∀ a : Vector (d + d), Real.exp (-envelopeRestorationHazardConstant / 2) *
        gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b) ≤
          gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle a) →
      |exitProbability ν U (envelopeSignedRectangle a) /
          gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle a) - 1| ≤ ε) :
    let p := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b)
    let z := envelopeRestorationHazardConstant * ((1 + v) * h)
    (1 - ε) * Real.exp (-z) * p - β ≤ exitProbability ν W (envelopeSignedRectangle b) ∧
    exitProbability ν W (envelopeSignedRectangle b) ≤ (1 + ε) * Real.exp z * p + β := by
  let p := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b)
  let δ := 3 * h / 2
  let z := envelopeRestorationHazardConstant * ((1 + v) * h)
  let bOut (j : Fin (d + d)) := b j + δ
  let bIn (j : Fin (d + d)) := b j - δ
  let pOut := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle bOut)
  let pIn := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle bIn)
  let POut := exitProbability ν U (envelopeSignedRectangle bOut)
  let PIn := exitProbability ν U (envelopeSignedRectangle bIn)
  let P := exitProbability ν W (envelopeSignedRectangle b)
  have hG : Real.exp (-z) * p ≤ pOut ∧ pIn ≤ Real.exp z * p :=
    envelopeSigned_gaussian_typical_bounds A hA b hv hh hb hTypical
  have hC : 0 ≤ envelopeRestorationHazardConstant := by unfold envelopeRestorationHazardConstant; positivity
  have hz : z ≤ envelopeRestorationHazardConstant / 2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hTypical hC
  have hp0 : 0 < Real.exp (-envelopeRestorationHazardConstant / 2) * p := mul_pos (Real.exp_pos _) hp
  have hpOut : Real.exp (-envelopeRestorationHazardConstant / 2) * p ≤ pOut :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hz])) hp.le).trans hG.1
  have hpIn : Real.exp (-envelopeRestorationHazardConstant / 2) * p ≤ pIn := by
    have hle : Real.exp (-envelopeRestorationHazardConstant / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [hC])
    refine (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hp.le : _ ≤ p).trans ?_
    apply envelopeSigned_exit_antitone
    intro j
    exact sub_le_self _ (by unfold δ; positivity)
  have hOut : (1 - ε) * pOut ≤ POut := by
    have h := (abs_le.mp (hCompare bOut hpOut)).1
    have h' : 1 - ε ≤ POut / pOut := by change -ε ≤ POut / pOut - 1 at h; linarith only [h]
    exact (le_div_iff₀ (hp0.trans_le hpOut)).mp h'
  have hIn : PIn ≤ (1 + ε) * pIn := by
    have h := (abs_le.mp (hCompare bIn hpIn)).2
    have h' : PIn / pIn ≤ 1 + ε := by change PIn / pIn - 1 ≤ ε at h; linarith only [h]
    exact (div_le_iff₀ (hp0.trans_le hpIn)).mp h'
  let EOut := {ω | ∃ j, bOut j < envelopeSignedCoordinates (U ω) j}
  let EIn := {ω | ∃ j, bIn j < envelopeSignedCoordinates (U ω) j}
  let E := {ω | ∃ j, b j < envelopeSignedCoordinates (W ω) j}
  have hEOut : ν.real EOut = POut := (congrArg (ν.real) (preimage_compl_envelopeSignedRectangle U bOut)).symm
  have hEIn : ν.real EIn = PIn := (congrArg (ν.real) (preimage_compl_envelopeSignedRectangle U bIn)).symm
  have hE : ν.real E = P := (congrArg (ν.real) (preimage_compl_envelopeSignedRectangle W b)).symm
  have hLo : EOut ⊆ E ∪ bad := by
    intro ω hω
    by_cases hBadω : ω ∈ bad
    · exact Or.inr hBadω
    obtain ⟨j, hj⟩ := hω
    exact Or.inl ⟨j, (hLocal ω hBadω j).1 hj⟩
  have hUp : E ⊆ EIn ∪ bad := by
    intro ω hω
    by_cases hBadω : ω ∈ bad
    · exact Or.inr hBadω
    obtain ⟨j, hj⟩ := hω
    exact Or.inl ⟨j, (hLocal ω hBadω j).2 hj⟩
  have hLower := (measureReal_mono (μ := ν) hLo).trans (measureReal_union_le _ _)
  have hUpper := (measureReal_mono (μ := ν) hUp).trans (measureReal_union_le _ _)
  rw [hEOut, hE] at hLower
  rw [hE, hEIn] at hUpper
  change (1 - ε) * Real.exp (-z) * p - β ≤ P ∧ P ≤ (1 + ε) * Real.exp z * p + β
  constructor
  · have hh := mul_le_mul_of_nonneg_left hG.1 (sub_nonneg.mpr hε₁)
    nlinarith only [hLower, hBad, hOut, hh]
  · have hh := mul_le_mul_of_nonneg_left hG.2 (by positivity : 0 ≤ 1 + ε)
    nlinarith only [hUpper, hBad, hIn, hh]

private theorem selfNormalizedSum_signed_column {Ω : Type*}
    (hn : 0 < n) (X : Fin n → Ω → Vector d) (ω : Ω) (j : Fin d) (s : ℝ) :
    s * selfNormalizedSum X ω j =
      (∑ i, s * X i ω j) / Real.sqrt (∑ i, X i ω j ^ 2) := by
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hc₀ : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hc : 1 / (n : ℝ) = c ^ 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment]
  change s * ((c * ∑ i, X i ω j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, X i ω j ^ 2)) = _
  rw [hc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc₀.le,
    mul_div_mul_left _ _ hc₀.ne', ← Finset.mul_sum, mul_div_assoc]

/-- Restoring the actual discarded rows yields the typical face sandwich
on the event with positive uncentered retained denominators. -/
theorem envelopeTypical_selectConditionalArrays_sandwich (hn : 0 < n)
    (mask : Fin n → Bool) (bad good : Fin n → Vector d) (b : Vector (d + d))
    {c v : ℝ} (hc : 0 < c) (hb : ∀ j, |b j| ≤ v)
    (hFloor : ∀ j, c * (n : ℝ) ≤ ∑ i, rawRetainedEnvelope mask i good j ^ 2)
    (hSmall : (1 + v) * ((∑ i, ‖maskedExceptionalArray mask bad i‖) / Real.sqrt (c * (n : ℝ))) ≤ 1 / 2) :
    let U := selfNormalizedSum (rawRetainedEnvelope mask) good
    let W := selfNormalizedSum (fun i (g : Fin n → Vector d) => selectConditionalArrays mask (bad, g) i) good
    let h := (∑ i, ‖maskedExceptionalArray mask bad i‖) / Real.sqrt (c * (n : ℝ))
    ∀ j,
      (b j + 3 * h / 2 < envelopeSignedCoordinates U j → b j < envelopeSignedCoordinates W j) ∧
      (b j < envelopeSignedCoordinates W j → b j - 3 * h / 2 < envelopeSignedCoordinates U j) := by
  let U := rawRetainedEnvelope (d := d) mask
  let W (i : Fin n) (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g) i
  let D := maskedExceptionalArray mask bad
  let B := ∑ i, ‖D i‖
  let h := B / Real.sqrt (c * (n : ℝ))
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCN : 0 < c * (n : ℝ) := mul_pos hc hN
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hCoord (j : Fin d) (s : ℝ) (hs : |s| = 1) (t : ℝ) (ht : |t| ≤ v) :
      (t + 3 * h / 2 < s * selfNormalizedSum U good j → t < s * selfNormalizedSum W good j) ∧
      (t < s * selfNormalizedSum W good j → t - 3 * h / 2 < s * selfNormalizedSum U good j) := by
    let Q := ∑ i, U i good j ^ 2
    let Qnew := ∑ i, D i j ^ 2
    let S := ∑ i, s * U i good j
    let Snew := ∑ i, s * D i j
    have hQ : 0 < Q := hCN.trans_le (hFloor j)
    have hQnew : 0 ≤ Qnew := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hQden : Real.sqrt (c * (n : ℝ)) ≤ Real.sqrt Q := Real.sqrt_le_sqrt (hFloor j)
    have hS : |Snew| ≤ B := by
      unfold Snew B
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, hs, one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (D i) j
    have hNew : Qnew ≤ B ^ 2 := by
      unfold Qnew
      calc
        _ ≤ ∑ i, B * ‖D i‖ := by
          apply Finset.sum_le_sum
          intro i _
          have hi : |D i j| ≤ ‖D i‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (D i) j
          have hiB : ‖D i‖ ≤ B := Finset.single_le_sum (fun k _ => norm_nonneg (D k)) (Finset.mem_univ _)
          rw [← sq_abs (D i j), pow_two]
          exact mul_le_mul (hi.trans hiB) hi (abs_nonneg _) hB
        _ = _ := by rw [← Finset.mul_sum]; exact (pow_two B).symm
    have hNumerator : |Snew / Real.sqrt Q| ≤ h := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div₀ hB hS (Real.sqrt_pos.mpr hCN) hQden
    have hDenominator : Qnew / Q ≤ h ^ 2 := by
      unfold h
      rw [div_pow, Real.sq_sqrt hCN.le]
      exact div_le_div₀ (sq_nonneg _) hNew hCN (hFloor j)
    have hValues (i : Fin n) : W i good j = U i good j + D i j := by
      unfold W U D selectConditionalArrays rawRetainedEnvelope maskedExceptionalArray
      split <;> simp only [Pi.zero_apply, add_zero, zero_add]
    have hSquares (i : Fin n) : W i good j ^ 2 = U i good j ^ 2 + D i j ^ 2 := by
      unfold W U D selectConditionalArrays rawRetainedEnvelope maskedExceptionalArray
      split <;> simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, zero_add]
    have hW : s * selfNormalizedSum W good j = (S + Snew) / Real.sqrt (Q + Qnew) := by
      rw [selfNormalizedSum_signed_column hn W good j s]
      have hSqSum : (∑ i, W i good j ^ 2) = Q + Qnew := by
        simp only [hSquares, Finset.sum_add_distrib, Q, Qnew]
      rw [hSqSum]
      simp only [hValues, mul_add, Finset.sum_add_distrib, S, Snew]
    rw [selfNormalizedSum_signed_column hn U good j s, hW]
    exact envelopeTypical_exceedance_sandwich hQ hQnew ht hNumerator hDenominator hSmall
  change ∀ j,
    (b j + 3 * h / 2 < envelopeSignedCoordinates (selfNormalizedSum U good) j →
      b j < envelopeSignedCoordinates (selfNormalizedSum W good) j) ∧
    (b j < envelopeSignedCoordinates (selfNormalizedSum W good) j →
      b j - 3 * h / 2 < envelopeSignedCoordinates (selfNormalizedSum U good) j)
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simpa only [envelopeSignedCoordinates, Fin.append_left, one_mul] using
      hCoord l 1 (by norm_num) (b (Fin.castAdd d l)) (hb _)
  · simpa only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply, neg_mul, one_mul] using
      hCoord l (-1) (by norm_num) (b (Fin.natAdd d l)) (hb _)

private theorem envelopeTypical_actual_radius {Ω : Type*} (hn : 0 < n)
    (X : Fin n → Ω → Vector d) (ω : Ω) (T : ℝ) {c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v)
    (hTypical : envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω ≤ 1 / 2) :
    let mask := observedTruncationMask T (fun i => X i ω)
    let bad := observedExceptionalArray T (fun i => X i ω)
    envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω =
      (1 + v) * ((∑ i, ‖maskedExceptionalArray mask bad i‖) / Real.sqrt (c * (n : ℝ))) := by
  let u := (1 + v) / Real.sqrt (n : ℝ)
  let mask := observedTruncationMask T (fun i => X i ω)
  let bad := observedExceptionalArray T (fun i => X i ω)
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu : 0 ≤ u := by unfold u; positivity
  have hWeight (i : Fin n) : 0 ≤ envelopeRestorationWeight T u c (X i ω) := by
    unfold envelopeRestorationWeight
    split_ifs <;> positivity
  have hEach (i : Fin n) : envelopeRestorationWeight T u c (X i ω) =
      u / Real.sqrt c * ‖maskedExceptionalArray mask bad i‖ := by
    by_cases hi : T < ‖X i ω‖
    · have hNoLarge : ¬ 1 < u * ‖X i ω‖ := by
        intro hLarge
        have hOne : envelopeRestorationWeight T u c (X i ω) = 1 := by
          simp only [envelopeRestorationWeight, hi, hLarge, if_true]
        have hLe : envelopeRestorationWeight T u c (X i ω) ≤ envelopeRestorationSize X T u c ω :=
          Finset.single_le_sum (fun j _ => hWeight j) (Finset.mem_univ i)
        linarith only [hOne, hLe, hTypical]
      simp only [envelopeRestorationWeight, hi, hNoLarge, if_true, if_false, mask, bad,
        maskedExceptionalArray, observedTruncationMask, observedExceptionalArray, not_le.mpr hi]
      ring
    · have hi' : ‖X i ω‖ ≤ T := le_of_not_gt hi
      simp [envelopeRestorationWeight, hi, mask, bad, maskedExceptionalArray,
        observedTruncationMask, observedExceptionalArray, hi']
  change ∑ i, envelopeRestorationWeight T u c (X i ω) = _
  simp_rw [hEach, ← Finset.mul_sum]
  unfold u
  rw [Real.sqrt_mul hc.le]
  ring

/-- The typical bracket on the actual reconstruction kernel at a fixed
discarded tag, with the actual retained measure and a conditional denominator bound. -/
theorem restoredEnvelopeConditionalExit_typical
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hObs : Observations μ X) (ω : Ω) (T : ℝ)
    (b : Vector (d + d)) {c v ε β : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (hb : ∀ j, |b j| ≤ v)
    (hTypical : envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω ≤ 1 / 2)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hp : 0 < gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle b))
    (hBad : let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hObs.measurable i).aemeasurable
      let mask := observedTruncationMask T (fun i => X i ω)
      (conditionalGoodProductLaw laws T).real {g | ∃ j, c * (n : ℝ) > ∑ i,
        rawRetainedEnvelope mask i g j ^ 2} ≤ β)
    (hCompare : let laws := fun i => μ.map (X i)
      letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hObs.measurable i).aemeasurable
      let mask := observedTruncationMask T (fun i => X i ω)
      ∀ a : Vector (d + d), Real.exp (-envelopeRestorationHazardConstant / 2) *
          gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle b) ≤
            gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle a) →
        |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask))
          (envelopeSignedRectangle a) / gaussianExitProbability hObs.gaussianTarget (envelopeSignedRectangle a) - 1| ≤ ε) :
    let Q := envelopeSignedRectangle b
    let p := gaussianExitProbability hObs.gaussianTarget Q
    let Δ := envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω
    let z := envelopeRestorationHazardConstant * Δ
    (1 - ε) * Real.exp (-z) * p - β ≤ restoredEnvelopeConditionalExit hObs T Q ω ∧
    restoredEnvelopeConditionalExit hObs T Q ω ≤ (1 + ε) * Real.exp z * p + β := by
  let laws := fun i => μ.map (X i)
  letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (hObs.measurable i).aemeasurable
  let ν := conditionalGoodProductLaw laws T
  let mask := observedTruncationMask T (fun i => X i ω)
  let bad := observedExceptionalArray T (fun i => X i ω)
  let U := selfNormalizedSum (rawRetainedEnvelope (d := d) mask)
  let Y (i : Fin n) (g : Fin n → Vector d) := g i
  let V := selfNormalizedSum (fun i (g : Fin n → Vector d) => selectConditionalArrays mask (bad, g) i)
  let h := (∑ i, ‖maskedExceptionalArray mask bad i‖) / Real.sqrt (c * (n : ℝ))
  let E : Set (Fin n → Vector d) := {g | ∃ j, c * (n : ℝ) > ∑ i, rawRetainedEnvelope mask i g j ^ 2}
  let Q := envelopeSignedRectangle b
  let p := gaussianExitProbability hObs.gaussianTarget Q
  let Δ := envelopeRestorationSize X T ((1 + v) / Real.sqrt (n : ℝ)) c ω
  have hn : 0 < n := (by decide : 0 < 2).trans_le hObs.sampleSize
  have hEq : Δ = (1 + v) * h := envelopeTypical_actual_radius hn X ω T hc hv hTypical
  have hSmall : (1 + v) * h ≤ 1 / 2 := hEq ▸ hTypical
  have hh : 0 ≤ h := by unfold h; positivity
  have hA (j : Fin d) : (hObs.gaussianFactor * hObs.gaussianFactor.transpose) j j = 1 := by
    rw [hObs.gaussianFactor_covariance, hObs.correlation_diagonal]
  have hLocal (g : Fin n → Vector d) (hg : g ∉ E) (j : Fin (d + d)) :
      (b j + 3 * h / 2 < envelopeSignedCoordinates (U g) j → b j < envelopeSignedCoordinates (V g) j) ∧
      (b j < envelopeSignedCoordinates (V g) j → b j - 3 * h / 2 < envelopeSignedCoordinates (U g) j) :=
    envelopeTypical_selectConditionalArrays_sandwich hn mask bad g b hc hb
      (fun l => le_of_not_gt (fun hl => hg ⟨l, hl⟩)) hSmall j
  have hBrackets := envelopeSigned_typical_conditional_bounds ν U V hObs.gaussianFactor hA b
    hv hh hb hSmall hε hε₁ (bad := E) hBad hLocal hp hCompare
  have hMeasure : restoredEnvelopeConditionalExit hObs T Q ω = exitProbability ν V Q := by
    let F := (selfNormalizedSum Y ⁻¹' Q.carrier)ᶜ
    have hmY : Measurable (selfNormalizedSum Y) := by
      have he : rawRetainedEnvelope (d := d) (fun _ => false : Fin n → Bool) = Y := by
        funext i x
        simp [rawRetainedEnvelope, Y]
      rw [← he]
      exact measurable_selfNormalizedSum_rawRetainedEnvelope _
    have hmF : MeasurableSet F := (Q.measurableSet_carrier.preimage hmY).compl
    let select (g : Fin n → Vector d) := selectConditionalArrays mask (bad, g)
    have hSelect : Measurable select := (measurable_selectConditionalArrays mask).comp
      (measurable_const.prodMk measurable_id)
    have hV : V = selfNormalizedSum Y ∘ select := by
      funext g j
      simp only [V, selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment, Function.comp_apply, Y, select]
    change (conditionalTruncationKernel laws T (mask, bad)).real F = _
    rw [conditionalTruncationKernel_apply, map_measureReal_apply hSelect hmF, exitProbability, hV]
    rfl
  change (1 - ε) * Real.exp (-(envelopeRestorationHazardConstant * Δ)) * p - β ≤
    restoredEnvelopeConditionalExit hObs T Q ω ∧ restoredEnvelopeConditionalExit hObs T Q ω ≤
      (1 + ε) * Real.exp (envelopeRestorationHazardConstant * Δ) * p + β
  rw [hMeasure, hEq]
  exact hBrackets

/-- When every face stays above the squared contribution of the large
observations, the one-sided conditional sample inclusion gives the rare bracket. -/
theorem envelopeSigned_rare_conditional_upper
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U W : Ω → Vector d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (b : Vector (d + d))
    {v h ε β : ℝ} {r : ℕ} (hv : 0 ≤ v) (hh : 0 ≤ h) (hb₀ : ∀ j, 0 ≤ b j)
    (hb : ∀ j, b j ≤ v) (hr : ∀ j, (r : ℝ) ≤ b j ^ 2) (hε : 0 ≤ ε)
    {bad : Set Ω} (hBad : ν.real bad ≤ β)
    (hLocal : ∀ ω, ω ∉ bad → ∀ j, b j < envelopeSignedCoordinates (W ω) j →
      Real.sqrt (b j ^ 2 - r) - h < envelopeSignedCoordinates (U ω) j)
    (hp : 0 < gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b))
    (hCompare : ∀ a : Vector (d + d), gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b) ≤
          gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle a) →
      |exitProbability ν U (envelopeSignedRectangle a) /
          gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle a) - 1| ≤ ε) :
    let p := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b)
    let z := envelopeRestorationHazardConstant * ((r : ℝ) + (1 + v) * h)
    exitProbability ν W (envelopeSignedRectangle b) ≤ (1 + ε) * Real.exp z * p + β := by
  let p := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle b)
  let z := envelopeRestorationHazardConstant * ((r : ℝ) + (1 + v) * h)
  let a (j : Fin (d + d)) := Real.sqrt (b j ^ 2 - r) - h
  let p' := gaussianExitProbability (gaussianLaw A) (envelopeSignedRectangle a)
  let P' := exitProbability ν U (envelopeSignedRectangle a)
  have hLower : p ≤ p' := by
    apply envelopeSigned_exit_antitone
    intro j
    unfold a
    refine (sub_le_self _ hh).trans ((Real.sqrt_le_left (hb₀ j)).2 ?_)
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hUpper : p' ≤ Real.exp z * p := envelopeSigned_gaussian_rare_upper A hA b hv hh hb₀ hb hr
  have hU : P' ≤ (1 + ε) * p' := by
    have h := (abs_le.mp (hCompare a hLower)).2
    have h' : P' / p' ≤ 1 + ε := by change P' / p' - 1 ≤ ε at h; linarith only [h]
    exact (div_le_iff₀ (hp.trans_le hLower)).mp h'
  let E' := {ω | ∃ j, a j < envelopeSignedCoordinates (U ω) j}
  let E := {ω | ∃ j, b j < envelopeSignedCoordinates (W ω) j}
  have hE' : ν.real E' = P' := (congrArg (ν.real) (preimage_compl_envelopeSignedRectangle U a)).symm
  have hE : ν.real E = exitProbability ν W (envelopeSignedRectangle b) :=
    (congrArg (ν.real) (preimage_compl_envelopeSignedRectangle W b)).symm
  have hSub : E ⊆ E' ∪ bad := by
    intro ω hω
    by_cases hBadω : ω ∈ bad
    · exact Or.inr hBadω
    obtain ⟨j, hj⟩ := hω
    exact Or.inl ⟨j, hLocal ω hBadω j hj⟩
  have hP := (measureReal_mono (μ := ν) hSub).trans (measureReal_union_le _ _)
  rw [hE, hE'] at hP
  have hh := mul_le_mul_of_nonneg_left hUpper (by positivity : 0 ≤ 1 + ε)
  change exitProbability ν W (envelopeSignedRectangle b) ≤ (1 + ε) * Real.exp z * p + β
  nlinarith only [hh, hP, hU, hBad]

/-- The rare-event face implication uses the positive-part square estimate
for appending the large observations and the numerator bound for the intermediate ones. -/
theorem envelopeRare_exceedance_of_appended_square {S Q SI QI SL QL t r h : ℝ}
    (hQ : 0 < Q) (hQI : 0 ≤ QI) (hQL : 0 ≤ QL)
    (ht : 0 ≤ t) (hr : r < t ^ 2)
    (hIntermediate : SI / Real.sqrt Q ≤ h)
    (hAppend : (max 0 (S + SI + SL)) ^ 2 / (Q + QI + QL) ≤ (max 0 (S + SI)) ^ 2 / (Q + QI) + r)
    (hExit : t < (S + SI + SL) / Real.sqrt (Q + QI + QL)) :
    Real.sqrt (t ^ 2 - r) - h < S / Real.sqrt Q := by
  have hOld : 0 < Q + QI := add_pos_of_pos_of_nonneg hQ hQI
  have hFull : 0 < Q + QI + QL := add_pos_of_pos_of_nonneg hOld hQL
  have hExitPos : 0 < (S + SI + SL) / Real.sqrt (Q + QI + QL) := ht.trans_lt hExit
  have hSPos : 0 < S + SI + SL := (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hFull)).mp hExitPos
  have hSqExit := pow_lt_pow_left₀ hExit ht (by decide : (2 : ℕ) ≠ 0)
  rw [div_pow, Real.sq_sqrt hFull.le] at hSqExit
  rw [max_eq_right hSPos.le] at hAppend
  have hReduced : t ^ 2 - r < (max 0 (S + SI)) ^ 2 / (Q + QI) := by
    linarith only [hSqExit, hAppend]
  have hSIP : 0 < S + SI := by
    apply lt_of_not_ge
    intro hNonpos
    rw [max_eq_left hNonpos, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div] at hReduced
    linarith only [hReduced, hr]
  have hRoot : Real.sqrt (t ^ 2 - r) < (S + SI) / Real.sqrt (Q + QI) := by
    apply (Real.sqrt_lt' (div_pos hSIP (Real.sqrt_pos.mpr hOld))).2
    rw [div_pow, Real.sq_sqrt hOld.le, ← max_eq_right hSIP.le]
    exact hReduced
  have hCompare : (S + SI) / Real.sqrt (Q + QI) ≤ (S + SI) / Real.sqrt Q :=
    div_le_div₀ hSIP.le le_rfl (Real.sqrt_pos.mpr hQ)
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hQI))
  have h := hRoot.trans_le hCompare
  rw [add_div] at h
  linarith only [h, hIntermediate]

/-- The copied conditional comparison is available on all signed brackets
whose Gaussian mass is large enough for the typical and rare transfers. -/
theorem retainedEnvelope_signed_comparison_for_restoration
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (ω : Ω) {B q L α : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hL : 0 ≤ L) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hMom : ∀ i, Integrable (fun a => ‖X i a‖ ^ q) μ)
    (hBudget : ∀ i, (∫ a, ‖X i a‖ ^ q ∂μ) ≤ B ^ q)
    (hCount : let T := envelopeTruncationCutoff (n : ℝ) (rectangleLogScale n d α) (dimensionLog n) q
      exceptionalCount (observedTruncationMask T (fun i => X i ω)) ≤ L * (n : ℝ) * T ^ (-q))
    (hScale : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤
        retainedEnvelopeSmallConstant B q L (Real.exp (-envelopeRestorationHazardConstant / 2)))
    (b : Vector (d + d)) (hTail : α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b)) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
    let C := retainedEnvelopeComparisonConstant B q L *
      retainedEnvelopeLevelFactor (Real.exp (-envelopeRestorationHazardConstant / 2)) ^ 2
    let mask := observedTruncationMask T (fun i => X i ω)
    ∀ a : Vector (d + d), Real.exp (-envelopeRestorationHazardConstant / 2) *
        gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) ≤
          gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle a) →
      |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask))
          (envelopeSignedRectangle a) / gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle a) - 1| ≤
        16 * (C * (Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)) + 6 / (n : ℝ) ^ 2) := by
  let H := rectangleLogScale n d α
  let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
  let mask := observedTruncationMask T (fun i => X i ω)
  let c₀ := Real.exp (-envelopeRestorationHazardConstant / 2)
  change ∀ a : Vector (d + d), c₀ * gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) ≤
    gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle a) → _
  intro a ha
  have hFloor := (mul_le_mul_of_nonneg_left hTail (Real.exp_nonneg _)).trans ha
  exact retainedEnvelope_relative_paper_cutoff h hB hq hL hα hα₁ (Real.exp_pos _)
    hMom hBudget mask hCount hScale (envelopeSignedRectangle a) hFloor

end

end ModerateDeviations
