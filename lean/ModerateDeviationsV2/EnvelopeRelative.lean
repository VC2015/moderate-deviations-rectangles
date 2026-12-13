import ModerateDeviations.EnvelopeRelative
import ModerateDeviationsV2.EnvelopeTrimmedRelative

namespace ModerateDeviations.V2

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The scale in the finite-envelope rectangle and maximum estimates. -/
def finiteEnvelopeRate (n : ℕ) (H q : ℝ) : ℝ :=
  (H ^ (3 * q - 2) / (n : ℝ) ^ (q - 2)) ^ (1 / (2 * q))

theorem finiteEnvelopeRate_eq_balance {n : ℕ} {H q : ℝ}
    (hn : 1 ≤ n) (hH : 0 < H) (hq : 0 < q) :
    finiteEnvelopeRate n H q =
      Real.sqrt ((n : ℝ) * H) * envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q ^ (1 - q) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ : 0 < (1 : ℝ) := zero_lt_one.trans_le (le_refl (1 : ℝ))
  have hPos : 0 ≤ Real.sqrt ((n : ℝ) * H) *
      envelopeTruncationCutoff (n : ℝ) H ((1 : ℝ)) q ^ (1 - q) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (envelopeTruncationCutoff_pos hN hH hℓ).le _)
  unfold finiteEnvelopeRate
  have hpow := envelopeTruncation_balance_power hN hH hℓ hq
  simp only [Real.one_rpow, mul_one] at hpow
  rw [← hpow, ← Real.rpow_mul hPos,
    mul_one_div_cancel (by positivity : (2 * q) ≠ 0), Real.rpow_one]

def finiteEnvelopeSmallConstant (B q : ℝ) : ℝ :=
  min (envelopeTrimmedSmallConstant B q) (1 / (1 + |envelopeTrimmedComparisonConstant B q|)) /
    envelopeTrimmingLogFactor ^ 2

theorem finiteEnvelopeSmallConstant_pos {B q : ℝ} (hB : 0 < B) :
    0 < finiteEnvelopeSmallConstant B q := by
  unfold finiteEnvelopeSmallConstant
  exact div_pos (lt_min (envelopeTrimmedSmallConstant_pos hB) (by positivity))
    (sq_pos_of_pos (zero_lt_one.trans_le envelopeTrimmingLogFactor_ge_one))

/-- A finite-envelope constant for arbitrary rectangles. -/
def finiteEnvelopeComparisonConstant (B q : ℝ) : ℝ :=
  55 * |envelopeTrimmedComparisonConstant B q| + 5500

theorem finiteEnvelope_relative_of_momentRoot
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q α : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : finiteEnvelopeRate n (rectangleLogScale n d α) q ≤ finiteEnvelopeSmallConstant B q)
    (Q : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability h.gaussianTarget Q) :
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      finiteEnvelopeComparisonConstant B q *
        (finiteEnvelopeRate n (rectangleLogScale n d α) q + 1 / (n : ℝ) ^ 2) := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hαInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa using hα₁)
  have hH : 0 < rectangleLogScale n d α := zero_lt_one.trans_le
    (replicated_log_confidence_bounds (k := 1) h.sampleSize h.dimension Nat.one_pos
      hα hα₁ (by simpa only [Nat.cast_one] using hαInv)).1
  have hq₀ : 0 < q := by linarith
  have hℓ := zero_lt_one.trans_le (le_refl (1 : ℝ))
  have hSmall' := hSmall
  rw [finiteEnvelopeRate_eq_balance hn hH hq₀] at hSmall' ⊢
  exact finiteEnvelope_relative_of_balanced_trimmed h hq₀ hα hα₁ hℓ
    (fun hβ hβ₁ => finiteEnvelope_trimmed_relative h hB hq hβ hβ₁ hMom hBudget) hSmall' Q hTail

/-- The manuscript's moment budget `K` gives constants uniform in the
sample size, dimension, observation laws, rectangle, and tail level. -/
theorem finiteEnvelope_relative {K q : ℝ} (hK : 0 ≤ K) (hq : 2 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {α : ℝ},
        0 < α → α ≤ 1 →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        (∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ K) →
        finiteEnvelopeRate n (rectangleLogScale n d α) q ≤ c →
        ∀ Q : ClosedRectangle d, α ≤ gaussianExitProbability h.gaussianTarget Q →
          |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
            C * (finiteEnvelopeRate n (rectangleLogScale n d α) q + 1 / (n : ℝ) ^ 2) := by
  let B := max 1 (K ^ (1 / q))
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hq₀ : 0 < q := by linarith
  have hPow : K ≤ B ^ q := by
    calc
      K = (K ^ (1 / q)) ^ q := by rw [← Real.rpow_mul hK, one_div_mul_cancel hq₀.ne', Real.rpow_one]
      _ ≤ B ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hK _) (le_max_right _ _) hq₀.le
  refine ⟨finiteEnvelopeSmallConstant B q, finiteEnvelopeComparisonConstant B q,
    finiteEnvelopeSmallConstant_pos hB₀, by unfold finiteEnvelopeComparisonConstant; positivity, ?_⟩
  intro Ω _ μ _ n d X h α hα hα₁ hMom hBudget hSmall Q hTail
  exact finiteEnvelope_relative_of_momentRoot h hB hq hα hα₁ hMom
    (fun i => (hBudget i).trans hPow) hSmall Q hTail

/-- The finite-envelope bound applies to the face-wise self-normalized
contrasts under an envelope moment bound for the standardized face array. -/
theorem finiteEnvelope_relative_polyhedron
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m : ℕ} {X : Fin n → Ω → Vector d} {a : Fin m → Vector d}
    (hcentered : ∀ i j, (∫ ω, X i ω j ∂μ) = 0)
    (hL2 : ∀ i j, MemLp (fun ω => X i ω j) 2 μ)
    (hVar : ∀ j, 0 < faceAggregateVariance μ X a j)
    (hFace : Observations μ (faceObservationArray μ X a))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = correlation μ X)
    (lower upper : Fin m → EReal) (horder : ∀ j, lower j ≤ upper j)
    {B q α : ℝ} (hB : 1 ≤ B) (hq : 2 < q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hMom : ∀ i, Integrable (fun ω => ‖faceObservationArray μ X a i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖faceObservationArray μ X a i ω‖ ^ q ∂μ) ≤ B ^ q)
    (hSmall : finiteEnvelopeRate n (rectangleLogScale n m α) q ≤ finiteEnvelopeSmallConstant B q)
    (hTail : α ≤ (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ) :
    let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
    let T := fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω))
    |μ.real (T ⁻¹' Q.carrier)ᶜ / (gaussianLaw F).real (facePolyhedron a lower upper)ᶜ - 1| ≤
      finiteEnvelopeComparisonConstant B q *
        (finiteEnvelopeRate n (rectangleLogScale n m α) q + 1 / (n : ℝ) ^ 2) := by
  dsimp only
  let Q := standardizedFaceRectangle _ (faceScale_pos hVar) lower upper horder
  have hGaussian := gaussianExitProbability_faceObservationArray hcentered hL2 hVar hFace
    F hF lower upper horder
  have hT : selfNormalizedSum (faceObservationArray μ X a) =
      fun ω j => columnSelfNormalized (fun i => faceDot (a j) (X i ω)) := by
    funext ω j
    exact selfNormalizedSum_faceObservationArray ((by decide : 0 < 2).trans_le hFace.sampleSize) hVar ω j
  rw [← hT, ← hGaussian]
  exact finiteEnvelope_relative_of_momentRoot hFace hB hq hα hα₁ hMom hBudget hSmall Q
    (hGaussian.symm ▸ hTail)

end
end ModerateDeviations.V2
