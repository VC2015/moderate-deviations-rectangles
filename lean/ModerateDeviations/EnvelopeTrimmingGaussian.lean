import ModerateDeviations.EnvelopeRestorationBrackets
import ModerateDeviations.EnvelopeThresholdTrimming
import ModerateDeviations.EnvelopeTrimmingLevel

/-! Gaussian calibration for the signed threshold trimming box. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators NNReal

noncomputable section

/-- The signed upper thresholds of any rectangle, with infinite endpoints
retained in the corresponding signed coordinates. -/
def envelopeRectangleThresholds {d : ℕ} (A : ClosedRectangle d) : Fin (d + d) → EReal :=
  Fin.append A.upper (fun j => -A.lower j)

/-- The original rectangle event is precisely the intersection of its signed
extended-real upper constraints. -/
theorem mem_envelopeRectangleThresholds_iff {d : ℕ} (A : ClosedRectangle d) (x : Vector d) :
    x ∈ A.carrier ↔ ∀ j, (envelopeSignedCoordinates x j : EReal) ≤ envelopeRectangleThresholds A j := by
  rw [A.mem_carrier]
  constructor
  · intro hx j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [envelopeRectangleThresholds, envelopeSignedCoordinates, Fin.append_left] using (hx l).2
    · simpa only [envelopeRectangleThresholds, envelopeSignedCoordinates, Fin.append_right,
        Pi.neg_apply, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hx l).1
  · intro hx j
    have hUpper := hx (Fin.castAdd d j)
    have hLower := hx (Fin.natAdd d j)
    simp only [envelopeRectangleThresholds, envelopeSignedCoordinates, Fin.append_left] at hUpper
    simp only [envelopeRectangleThresholds, envelopeSignedCoordinates, Fin.append_right,
      Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff] at hLower
    exact ⟨hLower, hUpper⟩

/-- Arbitrary rectangle exits, including absent or infinite faces, are the
signed-threshold exit events used in trimming. -/
theorem signedThresholdExit_envelopeRectangleThresholds {Ω : Type*} {d : ℕ}
    (Y : Ω → Vector d) (A : ClosedRectangle d) :
    signedThresholdExit (fun ω => envelopeSignedCoordinates (Y ω)) (envelopeRectangleThresholds A) =
      (Y ⁻¹' A.carrier)ᶜ := by
  ext ω
  simp only [signedThresholdExit, mem_setOf_eq, mem_compl_iff, mem_preimage,
    mem_envelopeRectangleThresholds_iff, not_forall, not_le]

/-- The finite signed rectangles used for restoration match their signed exit
events, even when a pair of finite face constraints is inconsistent. -/
theorem signedThresholdExit_envelopeSignedRectangle {Ω : Type*} {d : ℕ}
    (Y : Ω → Vector d) (b : Vector (d + d)) :
    signedThresholdExit (fun ω => envelopeSignedCoordinates (Y ω)) (fun j => (b j : EReal)) =
      (Y ⁻¹' (envelopeSignedRectangle b).carrier)ᶜ := by
  rw [preimage_compl_envelopeSignedRectangle]
  simp only [signedThresholdExit, EReal.coe_lt_coe_iff]

/-- Each signed coordinate has its opposite in the same array, uniformly over
all evaluations of the underlying statistic. -/
theorem envelopeSignedCoordinates_exists_opposite {Ω : Type*} {d : ℕ} (Y : Ω → Vector d) :
    ∀ j, ∃ k, ∀ ω, envelopeSignedCoordinates (Y ω) k = -envelopeSignedCoordinates (Y ω) j := by
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · exact ⟨Fin.natAdd d l, fun ω => by
      simp only [envelopeSignedCoordinates, Fin.append_left, Fin.append_right, Pi.neg_apply]⟩
  · exact ⟨Fin.castAdd d l, fun ω => by
      simp only [envelopeSignedCoordinates, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_neg]⟩

/-- A common nonnegative threshold on the signed array gives the symmetric
box around the origin. -/
theorem signedThresholdExit_envelopeBox {Ω : Type*} {d : ℕ}
    (Y : Ω → Vector d) {v : ℝ} (hv : 0 ≤ v) :
    signedThresholdExit (fun ω => envelopeSignedCoordinates (Y ω)) (fun _ => (v : EReal)) =
      (Y ⁻¹' (absoluteMaximumRectangle d v).carrier)ᶜ := by
  have hThresholds : envelopeRectangleThresholds (absoluteMaximumRectangle d v) =
      fun _ => (v : EReal) := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [envelopeRectangleThresholds, Fin.append_left, absoluteMaximumRectangle, dif_pos hv]
    · simp only [envelopeRectangleThresholds, Fin.append_right, absoluteMaximumRectangle, dif_pos hv,
        EReal.coe_neg, neg_neg]
  rw [← hThresholds, signedThresholdExit_envelopeRectangleThresholds]

private theorem trimmingGaussian_map_neg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
  have hVar : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 := by
    apply NNReal.coe_injective
    norm_num
  simpa only [neg_one_mul, mul_zero, hVar] using
    (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))

/-- Every positive and negative signed face of a unit-diagonal Gaussian has
the same standard normal marginal. -/
theorem envelopeSigned_gaussian_marginal_tail {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (v : ℝ) (j : Fin (d + d)) :
    (gaussianLaw A).real {z | v < envelopeSignedCoordinates z j} =
      (gaussianReal 0 1).real (Ioi v) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [envelopeSignedCoordinates, Fin.append_left]
    rw [← gaussianLaw_map_eval_eq_standard A l (hA l)]
    exact (map_measureReal_apply (measurable_pi_apply l) measurableSet_Ioi).symm
  · simp only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply]
    have hm : Measurable (fun z : Vector d => -z l) := (measurable_pi_apply l).neg
    calc
      _ = ((gaussianLaw A).map (fun z : Vector d => -z l)).real (Ioi v) :=
        (map_measureReal_apply hm measurableSet_Ioi).symm
      _ = (((gaussianLaw A).map (fun z : Vector d => z l)).map (fun x : ℝ => -x)).real (Ioi v) := by
        exact congrArg (fun ν : Measure ℝ => ν.real (Ioi v))
          (Measure.map_map (μ := gaussianLaw A) measurable_neg (measurable_pi_apply l)).symm
      _ = _ := by rw [gaussianLaw_map_eval_eq_standard A l (hA l), trimmingGaussian_map_neg]

/-- The actual Gaussian box exit is at least one signed face's probability
and at most the sum over all signed faces. -/
theorem envelopeSigned_gaussian_box_tail {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A * A.transpose) j j = 1) (v : ℝ) :
    let p := (gaussianReal 0 1).real (Ioi v)
    let q := (gaussianLaw A).real (signedThresholdExit envelopeSignedCoordinates (fun _ => (v : EReal)))
    p ≤ q ∧ q ≤ 2 * (d : ℝ) * p := by
  let E (j : Fin (d + d)) : Set (Vector d) := {z | v < envelopeSignedCoordinates z j}
  let j₀ : Fin (d + d) := Fin.castAdd d ⟨0, hd⟩
  have hUnion : signedThresholdExit (envelopeSignedCoordinates (d := d)) (fun _ => (v : EReal)) = ⋃ j, E j := by
    ext z
    simp only [signedThresholdExit, E, mem_setOf_eq, mem_iUnion, EReal.coe_lt_coe_iff]
  rw [hUnion]
  constructor
  · rw [← envelopeSigned_gaussian_marginal_tail A hA v j₀]
    exact measureReal_mono (subset_iUnion E j₀)
  · calc
      _ ≤ ∑ j, (gaussianLaw A).real (E j) := measureReal_iUnion_fintype_le E
      _ = _ := by
        simp only [E, envelopeSigned_gaussian_marginal_tail A hA, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
        ring

/-- At the trimming threshold, the actual Gaussian box has positive exit
probability and contributes at most twice the one-sided coordinate budget. -/
theorem envelopeTrimming_gaussian_box_level {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A * A.transpose) j j = 1) :
    let H := rectangleLogScale n d α
    let v := Real.sqrt (8 * H)
    let p := (gaussianReal 0 1).real (Ioi v)
    let q := (gaussianLaw A).real (signedThresholdExit envelopeSignedCoordinates (fun _ => (v : EReal)))
    0 < q ∧ p ≤ q ∧ q ≤ 2 * (d : ℝ) * p ∧ q ≤ 2 * (α / (n : ℝ) ^ 2) := by
  let v := Real.sqrt (8 * rectangleLogScale n d α)
  obtain ⟨hp, _, hBudget, _, _⟩ := envelopeTrimming_oneFace_level hn hd hα hα₁
  obtain ⟨hLower, hUpper⟩ := envelopeSigned_gaussian_box_tail hd A hA v
  refine ⟨hp.trans_le hLower, hLower, hUpper, hUpper.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hBudget (by norm_num)

end

end ModerateDeviations
