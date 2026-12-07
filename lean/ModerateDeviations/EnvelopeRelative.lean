import ModerateDeviations.EnvelopeTrimmedRelative
import ModerateDeviations.EnvelopeUntrimmedRelative
import ModerateDeviations.PolyhedralModel

/-! Relative rectangle probabilities with a finite envelope moment. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

universe u

/-- The scale in the finite-envelope rectangle and maximum estimates. -/
def finiteEnvelopeRate (n : ℕ) (H q : ℝ) : ℝ :=
  (H ^ (3 * q - 2) * (dimensionLog n) ^ (q - 1) / (n : ℝ) ^ (q - 2)) ^ (1 / (2 * q))

theorem finiteEnvelopeRate_eq_balance {n : ℕ} {H q : ℝ}
    (hn : 1 ≤ n) (hH : 0 < H) (hq : 0 < q) :
    finiteEnvelopeRate n H q =
      Real.sqrt ((n : ℝ) * H) * envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q ^ (1 - q) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
  have hPos : 0 ≤ Real.sqrt ((n : ℝ) * H) *
      envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q ^ (1 - q) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (envelopeTruncationCutoff_pos hN hH hℓ).le _)
  unfold finiteEnvelopeRate
  rw [← envelopeTruncation_balance_power hN hH hℓ hq, ← Real.rpow_mul hPos,
    mul_one_div_cancel (by positivity : (2 * q) ≠ 0), Real.rpow_one]

/-- A universal factor relating the logarithmic levels before and after
applying the trimmed theorem to the symmetric box. -/
def envelopeTrimmingLogFactor : ℝ :=
  19 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|

theorem envelopeTrimmingLogFactor_ge_one : 1 ≤ envelopeTrimmingLogFactor := by
  unfold envelopeTrimmingLogFactor
  linarith [abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)))]

/-- A sufficient smallness constant for the arbitrary-rectangle comparison. -/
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

/-- An arbitrary closed rectangle follows from the trimmed comparison at
both confidence levels for a chosen balanced cutoff. -/
theorem finiteEnvelope_relative_of_balanced_trimmed
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {q α ell S C : ℝ}
    (hq : 0 < q) (hα : 0 < α) (hα₁ : α ≤ 1) (hell : 0 < ell)
    (hTrimmed : ∀ {β : ℝ}, 0 < β → β ≤ 1 →
      let H := rectangleLogScale n d β
      let T := envelopeTruncationCutoff (n : ℝ) H ell q
      let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
      A ≤ S →
      ∀ b : Vector (d + d), (∀ j, |b j| ≤ Real.sqrt (8 * H)) →
        β ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) →
        |exitProbability μ (selfNormalizedSum X) (envelopeSignedRectangle b) /
          gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) - 1| ≤ C * A + 98 / (n : ℝ) ^ 2)
    (hSmall : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ell q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤
        min S (1 / (1 + |C|)) / envelopeTrimmingLogFactor ^ 2)
    (Q : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability h.gaussianTarget Q) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H ell q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    |exitProbability μ (selfNormalizedSum X) Q / gaussianExitProbability h.gaussianTarget Q - 1| ≤
      (55 * |C| + 5500) * (A + 1 / (n : ℝ) ^ 2) := by
  let H := rectangleLogScale n d α
  let v := Real.sqrt (8 * H)
  let p := (gaussianReal 0 1).real (Set.Ioi v)
  let H' := rectangleLogScale n d p
  let M := envelopeTrimmingLogFactor
  let C' := |C|
  let A := Real.sqrt ((n : ℝ) * H) * envelopeTruncationCutoff (n : ℝ) H ell q ^ (1 - q)
  let A' := Real.sqrt ((n : ℝ) * H') * envelopeTruncationCutoff (n : ℝ) H' ell q ^ (1 - q)
  let δ := C' * A + 98 / (n : ℝ) ^ 2
  let δBox := C' * A' + 98 / (n : ℝ) ^ 2
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hαInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa using hα₁)
  have hH : 0 < H := zero_lt_one.trans_le
    (replicated_log_confidence_bounds (k := 1) h.sampleSize h.dimension Nat.one_pos
      hα hα₁ (by simpa only [Nat.cast_one] using hαInv)).1
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  obtain ⟨hp, hpα, _, hHH', hH'M⟩ := envelopeTrimming_oneFace_level hn h.dimension hα hα₁
  have hp₁ : p ≤ 1 := hpα.trans hα₁
  have hH' : 0 < H' := hH.trans_le hHH'
  have hM : 1 ≤ M := envelopeTrimmingLogFactor_ge_one
  have hM₂ : 0 < M ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hM)
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (envelopeTruncationCutoff_pos hN hH hell).le _)
  have hA' : 0 ≤ A' := mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (envelopeTruncationCutoff_pos hN hH' hell).le _)
  have hC : 0 ≤ C' := abs_nonneg _
  have hAbound : A' ≤ M ^ 2 * A := by
    unfold A A'
    exact envelopeTruncation_balance_le_of_logScale hN hH hell hq hM hHH' hH'M
  have hSmall' : A * M ^ 2 ≤
      min S (1 / (1 + C')) :=
    (le_div_iff₀ hM₂).mp hSmall
  have hA_le : A ≤ S :=
    (le_mul_of_one_le_right hA (one_le_pow₀ hM)).trans (hSmall'.trans (min_le_left _ _))
  have hAB_le : A' ≤ min S (1 / (1 + C')) :=
    hAbound.trans (by simpa only [mul_comm] using hSmall')
  have hA_box : C' * A' ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 1 + C' by positivity)).mp (hAB_le.trans (min_le_right _ _))
    nlinarith only [h, hA']
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδBox : 0 ≤ δBox := by unfold δBox; positivity
  have hδBox_le : δBox ≤ 26 := by
    have hDiv : 98 / (n : ℝ) ^ 2 ≤ 98 / 4 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.mpr hN₂) (by linarith : 0 ≤ (n : ℝ) + 2)])
    dsimp only [δBox]
    linarith only [hA_box, hDiv]
  have hTrim (b : Vector (d + d)) (hb : ∀ j, |b j| ≤ v)
      (hFloor : α ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b)) :
      |exitProbability μ (selfNormalizedSum X) (envelopeSignedRectangle b) /
        gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle b) - 1| ≤ δ := by
    refine (hTrimmed hα hα₁ hA_le b hb hFloor).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) _
  have hBoxFloor : p ≤ gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle (fun _ => v)) := by
    have hBox := (envelopeTrimming_gaussian_box_level hn h.dimension hα hα₁ h.gaussianFactor hUnit).2.1
    rw [signedThresholdExit_envelopeSignedRectangle] at hBox
    exact hBox
  have hBox :
      |exitProbability μ (selfNormalizedSum X) (envelopeSignedRectangle (fun _ => v)) /
        gaussianExitProbability h.gaussianTarget (envelopeSignedRectangle (fun _ => v)) - 1| ≤ δBox := by
    have hb : ∀ j : Fin (d + d), |(fun _ : Fin (d + d) => v) j| ≤ Real.sqrt (8 * H') := by
      intro j
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHH' (by norm_num))
    refine (hTrimmed hp hp₁ (hAB_le.trans (min_le_left _ _)) _ hb hBoxFloor).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA') _
  have hRelative := finiteEnvelope_relative_of_trimmed h hα hα₁ hδ hδBox hTrim hBox Q hTail
  have hCharge : 2 * (1 + δBox) / (n : ℝ) ^ 2 ≤ 54 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hCharge' : 54 / (n : ℝ) ^ 2 ≤ 54 :=
    div_le_self (by norm_num) (one_le_pow₀ hN₁)
  refine hRelative.trans ?_
  change _ ≤ (55 * C' + 5500) * (A + 1 / (n : ℝ) ^ 2)
  calc
    _ ≤ 55 * δ + 54 / (n : ℝ) ^ 2 := add_le_add
      (by
        rw [mul_comm 55]
        exact mul_le_mul_of_nonneg_left (by linarith only [hCharge, hCharge']) hδ) hCharge
    _ ≤ _ := by
      have hBase : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
      change 55 * (C' * A + 98 / (n : ℝ) ^ 2) + 54 / (n : ℝ) ^ 2 ≤
        (55 * C' + 5500) * (A + 1 / (n : ℝ) ^ 2)
      have hExtra : 0 ≤ 5500 * A + (55 * C' + 56) * (1 / (n : ℝ) ^ 2) := by positivity
      calc
        _ ≤ 55 * (C' * A + 98 / (n : ℝ) ^ 2) + 54 / (n : ℝ) ^ 2 +
            (5500 * A + (55 * C' + 56) * (1 / (n : ℝ) ^ 2)) := le_add_of_nonneg_right hExtra
        _ = _ := by ring


/-- Finite-envelope relative exit comparison for the self-normalized sums,
including singular targets and rectangles with infinite endpoints. -/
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
  have hℓ := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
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

end ModerateDeviations
