import ModerateDeviations.Denominator
import ModerateDeviations.GaussianTiltFaces
import ModerateDeviations.HazardDisplacements
import ModerateDeviations.MultiplierNormalization
import ModerateDeviations.Multipliers
import ModerateDeviations.OrliczMultiplierTruncation

/-! Coupling the full and hard-truncated multipliers with the same Gaussian weights. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The hard-truncated sample retains each coordinate separately. -/
def hardTruncatedMultiplierSample {n d : ℕ} (τ : ℝ) (sample : Fin n → Vector d) : Fin n → Vector d :=
  fun i j => multiplierHardTruncate τ (sample i j)

/-- The sum of the discarded absolute observations in each sample column. -/
def multiplierDiscardedColumnMass {n d : ℕ} (τ : ℝ) (sample : Fin n → Vector d) : Vector d :=
  fun j => ∑ i, |multiplierHardResidual τ (sample i j)|

/-- With high probability the actual maximum discarded column mass satisfies the Chernoff bound. -/
theorem multiplierDiscardedColumnMass_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (X : Fin n → Ω → Vector d)
    {K γ a u : ℝ} (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 < a) (hu : 0 ≤ u)
    (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ) (hind : iIndepFun X μ) :
    let τ := orliczClipThreshold K γ a
    let s := multiplierTruncationTilt K γ τ
    let r := (u + (n : ℝ) * (2 * Real.exp (-(a / 2)))) / s
    μ.real {ω | r < ‖multiplierDiscardedColumnMass τ (fun i => X i ω)‖} ≤ (d : ℝ) * Real.exp (-u) := by
  let τ := orliczClipThreshold K γ a
  let s := multiplierTruncationTilt K γ τ
  let r := (u + (n : ℝ) * (2 * Real.exp (-(a / 2)))) / s
  have hs : 0 < s := multiplierTruncationTilt_pos hK (mul_pos hK (Real.rpow_pos_of_pos ha _))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hSet : {ω | r < ‖multiplierDiscardedColumnMass τ (fun i => X i ω)‖} ⊆
      {ω | ∃ j, r < ∑ i, |multiplierHardResidual τ (X i ω j)|} := by
    intro ω hω
    let mass := multiplierDiscardedColumnMass τ (fun i => X i ω)
    change r < ‖mass‖ at hω
    change ∃ j, r < mass j
    by_contra hj
    have hBound (j : Fin d) : mass j ≤ r := le_of_not_gt fun h => hj ⟨j, h⟩
    have hNorm : ‖mass‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).2 (fun j => by
      have hMass : 0 ≤ mass j := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hMass]
      exact hBound j)
    exact not_lt_of_ge hNorm hω
  exact (measureReal_mono (μ := μ) hSet).trans
    (multiplierHardResidual_columnSum_tail X hK hMom hind hγ ha u)

/-- With common weights, the coordinate displacement is the weighted sum of discarded entries. -/
theorem rawMultiplierDraw_sub_hardTruncate_apply {n d : ℕ} (τ : ℝ) (sample : Fin n → Vector d)
    (e : Vector n) (j : Fin d) :
    multiplierDraw false false sample e j - multiplierDraw false false (hardTruncatedMultiplierSample τ sample) e j =
      (∑ i, e i * multiplierHardResidual τ (sample i j)) / Real.sqrt (n : ℝ) := by
  simp only [multiplierDraw_apply, multiplierResidual, Bool.false_eq_true, if_false,
    multiplierDenominator, ← sub_div, ← Finset.sum_sub_distrib, ← mul_sub,
    hardTruncatedMultiplierSample, multiplierHardResidual]

/-- The fixed-sample, maximum-norm displacement is `n⁻¹ᐟ²` times the largest
absolute weight times the largest discarded column sum. -/
theorem rawMultiplierDraw_sub_hardTruncate_norm_le {n d : ℕ} (τ : ℝ) (sample : Fin n → Vector d)
    (e : Vector n) :
    ‖multiplierDraw false false sample e - multiplierDraw false false (hardTruncatedMultiplierSample τ sample) e‖ ≤
      ‖e‖ * ‖multiplierDiscardedColumnMass τ sample‖ / Real.sqrt (n : ℝ) := by
  have hr : 0 ≤ ‖e‖ * ‖multiplierDiscardedColumnMass τ sample‖ / Real.sqrt (n : ℝ) := by positivity
  apply (pi_norm_le_iff_of_nonneg hr).2
  intro j
  rw [Real.norm_eq_abs, Pi.sub_apply, rawMultiplierDraw_sub_hardTruncate_apply, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ i, |e i * multiplierHardResidual τ (sample i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖e‖ * |multiplierHardResidual τ (sample i j)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm e i) (abs_nonneg _)
    _ = ‖e‖ * multiplierDiscardedColumnMass τ sample j := by rw [multiplierDiscardedColumnMass, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (multiplierDiscardedColumnMass τ sample) j)) (norm_nonneg _)

/-- The event used for conditional control of large multipliers on an exit. -/
def largeMultiplierWeights (n : ℕ) (v : ℝ) : Set (Vector n) := {e | ∃ i, v < |e i|}

theorem norm_le_of_not_mem_largeMultiplierWeights {n : ℕ} {v : ℝ} (hv : 0 ≤ v)
    {e : Vector n} (he : e ∉ largeMultiplierWeights n v) : ‖e‖ ≤ v := by
  apply (pi_norm_le_iff_of_nonneg hv).2
  intro i
  rw [Real.norm_eq_abs]
  exact le_of_not_gt fun hi => he ⟨i, hi⟩

/-- Exit on the Gaussian weight space, before taking a conditional pushforward law. -/
def fixedMultiplierExit {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (R : Rect d) : Set (Vector n) :=
  (multiplierDraw centered standardized sample ⁻¹' R.carrier)ᶜ

theorem multiplierLaw_real_exit_eq {n d : ℕ} (centered standardized : Bool)
    (sample : Fin n → Vector d) (R : Rect d) :
    (multiplierLaw centered standardized sample).real R.carrierᶜ =
      (standardGaussian n).real (fixedMultiplierExit centered standardized sample R) := by
  rw [multiplierLaw, map_measureReal_apply (measurable_multiplierDraw_fixed centered standardized sample)
    R.measurableSet_carrier.compl, Set.preimage_compl]
  rfl

/-- A coupled exit needs exceptional mass only on the particular exit event
being transferred. This applies also to an empty contracted rectangle. -/
theorem coupledExit_shiftedRect_sandwich {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {d : ℕ} (A : ClosedRectangle d)
    (full clipped : Ω → Vector d) (bad : Set Ω) {η : ℝ}
    (hMove : ∀ e, e ∉ bad → ∀ j, |full e j - clipped e j| ≤ η) :
    let E := (full ⁻¹' A.carrier)ᶜ
    let EPlus := (clipped ⁻¹' (A.shiftedRect η).carrier)ᶜ
    let EMinus := (clipped ⁻¹' (A.shiftedRect (-η)).carrier)ᶜ
    ν.real EPlus - ν.real (EPlus ∩ bad) ≤ ν.real E ∧
      ν.real E ≤ ν.real EMinus + ν.real (E ∩ bad) := by
  let E := (full ⁻¹' A.carrier)ᶜ
  let EPlus := (clipped ⁻¹' (A.shiftedRect η).carrier)ᶜ
  let EMinus := (clipped ⁻¹' (A.shiftedRect (-η)).carrier)ᶜ
  have hPlus : EPlus ⊆ E ∪ (EPlus ∩ bad) := by
    intro e he
    by_cases hb : e ∈ bad
    · exact Or.inr ⟨he, hb⟩
    · exact Or.inl fun hFull => he (A.mem_expanded_of_mem (hMove e hb) hFull)
  have hMinus : E ⊆ EMinus ∪ (E ∩ bad) := by
    intro e he
    by_cases hb : e ∈ bad
    · exact Or.inr ⟨he, hb⟩
    · exact Or.inl fun hClip => he (A.mem_of_mem_contracted (hMove e hb) hClip)
  change ν.real EPlus - ν.real (EPlus ∩ bad) ≤ ν.real E ∧
    ν.real E ≤ ν.real EMinus + ν.real (E ∩ bad)
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono hPlus).trans (measureReal_union_le _ _)),
    (measureReal_mono hMinus).trans (measureReal_union_le _ _)⟩

/-- The hard-truncation displacement on the event where all weights are bounded by `v`. -/
def hardMultiplierShift {n d : ℕ} (τ v : ℝ) (sample : Fin n → Vector d) : ℝ :=
  v * ‖multiplierDiscardedColumnMass τ sample‖ / Real.sqrt (n : ℝ)

/-- The conditional comparison under relative exceptional-mass bounds for the
full exit and the expanded clipped exit. -/
theorem rawMultiplier_hardTruncate_relative_sandwich {n d : ℕ} (A : ClosedRectangle d)
    (τ : ℝ) (sample : Fin n → Vector d) {v δFull δClipped : ℝ} (hv : 0 ≤ v) (hδFull : δFull < 1)
    (hFull : let E := fixedMultiplierExit false false sample A.toRect
      (standardGaussian n).real (E ∩ largeMultiplierWeights n v) ≤ δFull * (standardGaussian n).real E)
    (hClipped :
      let R := A.shiftedRect (hardMultiplierShift τ v sample)
      let E := fixedMultiplierExit false false (hardTruncatedMultiplierSample τ sample) R
      (standardGaussian n).real (E ∩ largeMultiplierWeights n v) ≤ δClipped * (standardGaussian n).real E) :
    let η := hardMultiplierShift τ v sample
    let F := multiplierLaw false false sample
    let C := multiplierLaw false false (hardTruncatedMultiplierSample τ sample)
    (1 - δClipped) * C.real (A.shiftedRect η).carrierᶜ ≤ F.real A.carrierᶜ ∧
      F.real A.carrierᶜ ≤ C.real (A.shiftedRect (-η)).carrierᶜ / (1 - δFull) := by
  let η := hardMultiplierShift τ v sample
  let Y := hardTruncatedMultiplierSample τ sample
  let full := multiplierDraw false false sample
  let clipped := multiplierDraw false false Y
  let bad := largeMultiplierWeights n v
  let ν := standardGaussian n
  let E := fixedMultiplierExit false false sample A.toRect
  let EPlus := fixedMultiplierExit false false Y (A.shiftedRect η)
  let EMinus := fixedMultiplierExit false false Y (A.shiftedRect (-η))
  have hMove (e : Vector n) (he : e ∉ bad) (j : Fin d) : |full e j - clipped e j| ≤ η := by
    have h := rawMultiplierDraw_sub_hardTruncate_norm_le τ sample e
    have hRadius : ‖e‖ * ‖multiplierDiscardedColumnMass τ sample‖ / Real.sqrt (n : ℝ) ≤ η := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_le_of_not_mem_largeMultiplierWeights hv he) (norm_nonneg _))
        (Real.sqrt_nonneg (n : ℝ))
    have hCoord := norm_le_pi_norm (full e - clipped e) j
    exact (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hCoord :
      |full e j - clipped e j| ≤ ‖full e - clipped e‖).trans (h.trans hRadius)
  have h := coupledExit_shiftedRect_sandwich ν A full clipped bad hMove
  change ν.real EPlus - ν.real (EPlus ∩ bad) ≤ ν.real E ∧ ν.real E ≤ ν.real EMinus + ν.real (E ∩ bad) at h
  change ν.real (E ∩ bad) ≤ δFull * ν.real E at hFull
  change ν.real (EPlus ∩ bad) ≤ δClipped * ν.real EPlus at hClipped
  dsimp only
  change (1 - δClipped) * (multiplierLaw false false Y).real (A.shiftedRect η).carrierᶜ ≤
      (multiplierLaw false false sample).real A.toRect.carrierᶜ ∧
    (multiplierLaw false false sample).real A.toRect.carrierᶜ ≤
      (multiplierLaw false false Y).real (A.shiftedRect (-η)).carrierᶜ / (1 - δFull)
  rw [multiplierLaw_real_exit_eq, multiplierLaw_real_exit_eq, multiplierLaw_real_exit_eq]
  change (1 - δClipped) * ν.real EPlus ≤ ν.real E ∧ ν.real E ≤ ν.real EMinus / (1 - δFull)
  refine ⟨?_, (le_div_iff₀ (sub_pos.mpr hδFull)).2 ?_⟩
  · rw [sub_mul, one_mul]
    linarith only [h.1, hClipped]
  · rw [mul_sub, mul_one, mul_comm (ν.real E) δFull]
    linarith only [h.2, hFull]

/-- The relative exceptional mass from tilting at bounded signed thresholds. -/
def multiplierTiltFailure (n : ℕ) (v B M : ℝ) : ℝ :=
  2 * (n : ℝ) * Real.exp (-(3 / 8) * v ^ 2 +
    (1 + Real.exp (3 / 2) * (1 + B) * (v / 2 * M)))

/-- An upper bound on all signed thresholds supplies the hazard budget for the tilt. -/
theorem gaussianMultipliers_large_on_boundedFaceExit_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b : Vector m) {v B M : ℝ} (hv : 0 < v) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hThreshold : ∀ j, b j ≤ B) (hCoeff : ∀ j i, |u j i| ≤ M) :
    (standardGaussian (n + 1)).real
      ({g | ∃ j, b j < faceDot (u j) g} ∩ largeMultiplierWeights (n + 1) v) ≤
      multiplierTiltFailure (n + 1) v B M * gaussianFaceExit u b := by
  let s := v / 2 * M
  let z := 1 + Real.exp (3 / 2) * (1 + B) * s
  have hs : 0 ≤ s := mul_nonneg (half_pos hv).le hM
  have hz : 0 < z := by dsimp [z]; positivity
  have hBudget (j : Fin m) :
      normalCumulativeHazard (b j) - normalCumulativeHazard (b j - s) ≤ z := by
    have hh := normalCumulativeHazard_diff_le_positivePart (sub_le_self (b j) hs)
    rw [show b j - (b j - s) = s by ring] at hh
    calc
      _ ≤ Real.exp (3 / 2) * (1 + max (b j) 0) * s := hh
      _ ≤ Real.exp (3 / 2) * (1 + B) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_left (max_le (hThreshold j) hB) _) (Real.exp_nonneg _)) hs
      _ ≤ z := le_add_of_nonneg_left zero_le_one
  exact gaussianMultipliers_large_on_faceExit_le u hu b hv hM hCoeff hz hBudget

/-- The raw multiplier row scale in the original observation units. -/
def rawMultiplierEmpiricalScale {n d : ℕ} (sample : Fin n → Vector d) (j : Fin d) : ℝ :=
  multiplierDenominator false true sample j / Real.sqrt (n : ℝ)

private theorem rawMultiplierEmpiricalScale_pos {n d : ℕ} (hn : 0 < n) {sample : Fin n → Vector d}
    {j : Fin d} (hDenom : 0 < multiplierDenominator false true sample j) :
    0 < rawMultiplierEmpiricalScale sample j :=
  div_pos hDenom (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

private def rawMultiplierSignedNormals {n d : ℕ} (sample : Fin n → Vector d) : Fin (d + d) → Vector n :=
  Fin.append (multiplierCoefficients false true sample) (fun j => -multiplierCoefficients false true sample j)

private def rawMultiplierSignedThresholds {n d : ℕ} (sample : Fin n → Vector d)
    (lo hi : Vector d) (t : ℝ) : Vector (d + d) :=
  Fin.append (fun j => (hi j + t) / rawMultiplierEmpiricalScale sample j)
    (fun j => (-lo j + t) / rawMultiplierEmpiricalScale sample j)

private theorem rawMultiplierDraw_eq_scale_mul_faceDot {n d : ℕ} (hn : 0 < n) (sample : Fin n → Vector d)
    (e : Vector n) (j : Fin d) (hDenom : 0 < multiplierDenominator false true sample j) :
    multiplierDraw false false sample e j =
      rawMultiplierEmpiricalScale sample j * faceDot (multiplierCoefficients false true sample j) e := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  change multiplierDraw false false sample e j = rawMultiplierEmpiricalScale sample j * multiplierDraw false true sample e j
  rw [multiplierDraw_apply, multiplierDraw_apply]
  change (∑ i, e i * multiplierResidual false sample i j) / Real.sqrt (n : ℝ) =
    (multiplierDenominator false true sample j / Real.sqrt (n : ℝ)) *
      ((∑ i, e i * multiplierResidual false sample i j) / multiplierDenominator false true sample j)
  field_simp [hs.ne', hDenom.ne']
  ring

private theorem rawMultiplier_shiftedExit_eq_signed {n d : ℕ} (hn : 0 < n)
    (A : ClosedRectangle d) (lo hi : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    (sample : Fin n → Vector d) (hDenom : ∀ j, 0 < multiplierDenominator false true sample j) (t : ℝ) :
    fixedMultiplierExit false false sample (A.shiftedRect t) =
      {e | ∃ j, rawMultiplierSignedThresholds sample lo hi t j < faceDot (rawMultiplierSignedNormals sample j) e} := by
  classical
  ext e
  have hLeft (j : Fin d) :
      rawMultiplierSignedThresholds sample lo hi t (Fin.castAdd d j) <
          faceDot (rawMultiplierSignedNormals sample (Fin.castAdd d j)) e ↔
        hi j < multiplierDraw false false sample e j - t := by
    simp only [rawMultiplierSignedThresholds, rawMultiplierSignedNormals, Fin.append_left]
    rw [div_lt_iff₀ (rawMultiplierEmpiricalScale_pos hn (hDenom j)), mul_comm,
      ← rawMultiplierDraw_eq_scale_mul_faceDot hn sample e j (hDenom j)]
    constructor <;> intro hh <;> linarith only [hh]
  have hRight (j : Fin d) :
      rawMultiplierSignedThresholds sample lo hi t (Fin.natAdd d j) <
          faceDot (rawMultiplierSignedNormals sample (Fin.natAdd d j)) e ↔
        multiplierDraw false false sample e j + t < lo j := by
    simp only [rawMultiplierSignedThresholds, rawMultiplierSignedNormals, Fin.append_right]
    have hNeg : faceDot (-multiplierCoefficients false true sample j) e =
        -faceDot (multiplierCoefficients false true sample j) e := by
      simp only [faceDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hNeg, div_lt_iff₀ (rawMultiplierEmpiricalScale_pos hn (hDenom j)), neg_mul, mul_comm,
      ← rawMultiplierDraw_eq_scale_mul_faceDot hn sample e j (hDenom j)]
    constructor <;> intro hh <;> linarith only [hh]
  simp only [fixedMultiplierExit, Set.mem_compl_iff, Set.mem_preimage, A.mem_shiftedRect,
    hLo, hHi, EReal.coe_le_coe_iff, not_forall, not_and_or, not_le, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj | hj⟩
    · exact ⟨Fin.natAdd d j, (hRight j).2 hj⟩
    · exact ⟨Fin.castAdd d j, (hLeft j).2 hj⟩
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) j
    · exact ⟨i, Or.inr ((hLeft i).1 hi)⟩
    · exact ⟨i, Or.inl ((hRight i).1 hi)⟩

/-- On a finite shifted rectangle exit, the actual raw multiplier vector
has the conditional large-weight bound with standardized signed thresholds. -/
theorem rawMultiplier_large_on_finiteShiftedExit_le {n d : ℕ} (A : ClosedRectangle d)
    (lo hi : Vector d) (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    (sample : Fin (n + 1) → Vector d) (hDenom : ∀ j, 0 < multiplierDenominator false true sample j)
    (t : ℝ) {v B M : ℝ} (hv : 0 < v) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hThreshold : ∀ j, (hi j + t) / rawMultiplierEmpiricalScale sample j ≤ B ∧
      (-lo j + t) / rawMultiplierEmpiricalScale sample j ≤ B)
    (hCoeff : ∀ j i, |multiplierCoefficients false true sample j i| ≤ M) :
    let E := fixedMultiplierExit false false sample (A.shiftedRect t)
    (standardGaussian (n + 1)).real (E ∩ largeMultiplierWeights (n + 1) v) ≤
      multiplierTiltFailure (n + 1) v B M * (standardGaussian (n + 1)).real E := by
  let u := rawMultiplierSignedNormals sample
  let b := rawMultiplierSignedThresholds sample lo hi t
  have hRow (j : Fin d) : vectorNormSq (multiplierCoefficients false true sample j) = 1 := by
    simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      multiplierCoefficients_standardized_gram_diagonal false sample j (hDenom j)
  have hu (j : Fin (d + d)) : vectorNormSq (u j) = 1 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [u, rawMultiplierSignedNormals, Fin.append_left] using hRow i
    · simpa only [u, rawMultiplierSignedNormals, Fin.append_right, vectorNormSq, Pi.neg_apply, neg_sq] using hRow i
  have hb (j : Fin (d + d)) : b j ≤ B := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [b, rawMultiplierSignedThresholds, Fin.append_left] using (hThreshold i).1
    · simpa only [b, rawMultiplierSignedThresholds, Fin.append_right] using (hThreshold i).2
  have hc (j : Fin (d + d)) (i : Fin (n + 1)) : |u j i| ≤ M := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [u, rawMultiplierSignedNormals, Fin.append_left] using hCoeff l i
    · simpa only [u, rawMultiplierSignedNormals, Fin.append_right, Pi.neg_apply, abs_neg] using hCoeff l i
  dsimp only
  rw [rawMultiplier_shiftedExit_eq_signed (Nat.zero_lt_succ n) A lo hi hLo hHi sample hDenom t]
  exact gaussianMultipliers_large_on_boundedFaceExit_le u hu b hv hB hM hb hc

/-- The relative hard-truncation sandwich with both exceptional masses supplied
by the Gaussian tilt at the actual signed endpoints. -/
theorem rawMultiplier_hardTruncate_relative_sandwich_of_boundedThresholds {n d : ℕ} (A : ClosedRectangle d)
    (lo hi : Vector d) (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    (τ : ℝ) (sample : Fin (n + 1) → Vector d) {v B M : ℝ}
    (hv : 0 < v) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hDenom : ∀ j, 0 < multiplierDenominator false true sample j)
    (hClippedDenom : ∀ j, 0 < multiplierDenominator false true (hardTruncatedMultiplierSample τ sample) j)
    (hCoeff : ∀ j i, |multiplierCoefficients false true sample j i| ≤ M)
    (hClippedCoeff : ∀ j i, |multiplierCoefficients false true (hardTruncatedMultiplierSample τ sample) j i| ≤ M)
    (hThreshold : ∀ j, hi j / rawMultiplierEmpiricalScale sample j ≤ B ∧
      -lo j / rawMultiplierEmpiricalScale sample j ≤ B)
    (hClippedThreshold :
      let η := hardMultiplierShift τ v sample
      let s := rawMultiplierEmpiricalScale (hardTruncatedMultiplierSample τ sample)
      ∀ j, (hi j + η) / s j ≤ B ∧ (-lo j + η) / s j ≤ B)
    (hSmall : multiplierTiltFailure (n + 1) v B M < 1) :
    let η := hardMultiplierShift τ v sample
    let δ := multiplierTiltFailure (n + 1) v B M
    let F := multiplierLaw false false sample
    let C := multiplierLaw false false (hardTruncatedMultiplierSample τ sample)
    (1 - δ) * C.real (A.shiftedRect η).carrierᶜ ≤ F.real A.carrierᶜ ∧
      F.real A.carrierᶜ ≤ C.real (A.shiftedRect (-η)).carrierᶜ / (1 - δ) := by
  let η := hardMultiplierShift τ v sample
  let δ := multiplierTiltFailure (n + 1) v B M
  let Y := hardTruncatedMultiplierSample τ sample
  have hZero : (A.shiftedRect 0).carrier = A.carrier := by
    ext z
    rw [A.mem_shiftedRect, A.mem_carrier]
    simp only [add_zero, sub_zero]
  have hFull := rawMultiplier_large_on_finiteShiftedExit_le A lo hi hLo hHi sample hDenom 0 hv hB hM
    (fun j => by simpa only [add_zero] using hThreshold j) hCoeff
  have hClipped := rawMultiplier_large_on_finiteShiftedExit_le A lo hi hLo hHi Y hClippedDenom η hv hB hM
    hClippedThreshold hClippedCoeff
  have hFullEvent : fixedMultiplierExit false false sample (A.shiftedRect 0) =
      fixedMultiplierExit false false sample A.toRect := by
    simp only [fixedMultiplierExit, hZero]
    rfl
  dsimp only at hFull
  rw [hFullEvent] at hFull
  exact rawMultiplier_hardTruncate_relative_sandwich A τ sample (δFull := δ) (δClipped := δ)
    hv.le hSmall hFull hClipped

end

end ModerateDeviations
