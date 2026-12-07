import ModerateDeviations.BoundedRelative
import ModerateDeviations.BoundedContrastNorms
import ModerateDeviations.MultiplierNormalization
import ModerateDeviations.SignedContrastRelative
import RectangleCLTCompanion.SplitV4.UnrestrictedGaussianComparison

/-! The unrestricted entrywise covariance route to relative multiplier tails. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1

noncomputable section

/-- A uniform absolute covariance bound stays valid after replication.
The pinned Gaussian comparison and the root lemma give the relative rate. -/
theorem gaussian_relative_of_entrywise_covariance {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (population comparison : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (population * population.transpose) j j = 1)
    {Δ α : ℝ} (hΔ : 0 ≤ Δ) (hα : 0 < α)
    (hEntry : ∀ j k, |(comparison * comparison.transpose) j k -
      (population * population.transpose) j k| ≤ Δ)
    (hSmall : unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt Δ) ≤ 1 / 8)
    (A : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability (gaussianLaw population) A) :
    |gaussianExitProbability (gaussianLaw comparison) A /
      gaussianExitProbability (gaussianLaw population) A - 1| ≤
        16 * (unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt Δ)) := by
  let p := gaussianExitProbability (gaussianLaw population) A
  let s := gaussianExitProbability (gaussianLaw comparison) A
  let k := replicationCount p
  have hp : 0 < p := hα.trans_le hTail
  have hpOne : p ≤ 1 := measureReal_le_one
  have hs : 0 ≤ s := measureReal_nonneg
  have hsOne : s ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hpOne
  letI : NeZero k := ⟨hk.ne'⟩
  have hDim : 0 < k * d := Nat.mul_pos hk hd
  have hkInv : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hpOne
  let P := gaussianBlockFactor k population
  let S := gaussianBlockFactor k comparison
  have hBlockUnit (i : Fin (k * d)) : (P * P.transpose) i i = 1 := by
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    rw [show P = gaussianBlockFactor k population by rfl, gaussianBlockFactor_gram_apply]
    simpa only [blockDiagonal, if_pos rfl] using hUnit j
  have hBlockEntry (i j : Fin (k * d)) :
      |(S * S.transpose) i j - (P * P.transpose) i j| ≤ Δ := by
    obtain ⟨⟨r, a⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
    obtain ⟨⟨t, b⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective j
    dsimp only [P, S]
    rw [gaussianBlockFactor_gram_apply, gaussianBlockFactor_gram_apply]
    by_cases hrt : r = t
    · simpa only [blockDiagonal, if_pos hrt] using hEntry a b
    · simpa only [blockDiagonal, if_neg hrt, sub_self, abs_zero] using hΔ
  have hDisc : proxyCovarianceDiscrepancy (S * S.transpose) (P * P.transpose) ≤ Δ := by
    unfold proxyCovarianceDiscrepancy
    exact (Finset.fold_max_le _).mpr ⟨hΔ, fun ij _ => hBlockEntry ij.1 ij.2⟩
  have hLog := copied_dimensionLog_le hn hd hk hα hkInv
  have hCoeff : 0 ≤ unrestrictedGaussianComparisonConstant :=
    zero_le_one.trans one_le_unrestrictedGaussianComparisonConstant
  have hRate : dimensionLog (k * d) *
        Real.sqrt (proxyCovarianceDiscrepancy (S * S.transpose) (P * P.transpose)) ≤
      rectangleLogScale n d α * Real.sqrt Δ :=
    mul_le_mul hLog (Real.sqrt_le_sqrt hDisc) (Real.sqrt_nonneg _)
      (zero_le_one.trans ((log_exp_mul_nat_ge_one hDim).trans hLog))
  have hAdditive := (unrestrictedGaussianComparison hDim S P hBlockUnit).trans
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hRate) hCoeff)
  have hRect := rectangleError_le_rectangleDistance (gaussianLaw S) id P
    (copyRectangle (k := k) A).toRect
  have hCopies := hRect.trans hAdditive
  change |(gaussianLaw (gaussianBlockFactor k comparison)).real (copyRectangle (k := k) A).carrier -
    (gaussianLaw (gaussianBlockFactor k population)).real (copyRectangle (k := k) A).carrier| ≤ _ at hCopies
  rw [gaussianBlockFactor_survival, gaussianBlockFactor_survival] at hCopies
  exact root hp hpOne hs hsOne hSmall hCopies

/-- The entrywise relative comparison for the actual conditional law from
the observed data, for any of the four multiplier variants. -/
theorem multiplier_relative_of_entrywise_covariance {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (population : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (population * population.transpose) j j = 1)
    (centered standardized : Bool) (sample : Fin n → Vector d)
    {Δ α : ℝ} (hΔ : 0 ≤ Δ) (hα : 0 < α)
    (hEntry : ∀ j k, |covariance (multiplierLaw centered standardized sample) id j k -
      (population * population.transpose) j k| ≤ Δ)
    (hSmall : unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt Δ) ≤ 1 / 8)
    (A : ClosedRectangle d) (hTail : α ≤ gaussianExitProbability (gaussianLaw population) A) :
    |gaussianExitProbability (multiplierLaw centered standardized sample) A /
      gaussianExitProbability (gaussianLaw population) A - 1| ≤
        16 * (unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt Δ)) := by
  let B := multiplierCoefficients centered standardized sample
  have hPSD : (B * B.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  obtain ⟨comparison, hGram⟩ := gaussianComparison_factor_exists hPSD
  rw [multiplierLaw_eq_gaussianLaw_of_gram centered standardized sample comparison hGram]
  refine gaussian_relative_of_entrywise_covariance hn hd population comparison hUnit hΔ hα ?_ hSmall A hTail
  intro j k
  rw [hGram, ← multiplierLaw_covariance]
  exact hEntry j k

/-- Bounded coordinates give the entrywise relative comparison on one
event for both unstandardized multiplier laws and every eligible rectangle. -/
theorem Observations.multiplier_relative_rectangles_of_entrywise_bounded
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B u α : ℝ}
    (hB : 0 ≤ B) (hu : 1 ≤ u) (hL : signedContrastLogScale d u ≤ (n : ℝ)) (hα : 0 < α)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hSmall : let η := (8 * B + 304 * B ^ 2) * (2 * B + 1) *
      Real.sqrt (signedContrastLogScale d u / (n : ℝ))
      unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt η) ≤ 1 / 8) :
    let η := (8 * B + 304 * B ^ 2) * (2 * B + 1) * Real.sqrt (signedContrastLogScale d u / (n : ℝ))
    μ.real {ω | ¬ ∀ (centered : Bool) (A : ClosedRectangle d),
      α ≤ gaussianExitProbability h.gaussianTarget A →
      |gaussianExitProbability (multiplierLaw centered false (fun i => X i ω)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤
          16 * (unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt η))} ≤
      2 * Real.exp (-u) := by
  let η := (8 * B + 304 * B ^ 2) * (2 * B + 1) * Real.sqrt (signedContrastLogScale d u / (n : ℝ))
  have hη : 0 ≤ η := by unfold η; positivity
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  apply (measureReal_mono ?_).trans (h.multiplier_covariance_entrywise_tail_bounded hB hu hL hEnvelope)
  intro ω hBad hGood
  apply hBad
  intro centered A hTail
  exact multiplier_relative_of_entrywise_covariance hn h.dimension h.gaussianFactor hUnit
    centered false (fun i => X i ω) hη hα
    (fun j k => by rw [h.gaussianFactor_covariance]; exact hGood centered j k) hSmall A hTail

private theorem multiplier_standardized_covariance_eq
    {n d : ℕ} (hn : 0 < n) (centered : Bool) (sample : Fin n → Vector d) (j k : Fin d) :
    covariance (multiplierLaw centered true sample) id j k =
      covariance (multiplierLaw centered false sample) id j k /
        (Real.sqrt (covariance (multiplierLaw centered false sample) id j j) *
          Real.sqrt (covariance (multiplierLaw centered false sample) id k k)) := by
  let S := covariance (multiplierLaw centered false sample) id
  let a := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hScale (l : Fin d) : Real.sqrt (S l l) = multiplierDenominator centered true sample l / a := by
    unfold S
    rw [multiplierLaw_covariance]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact multiplierCoefficients_raw_row_norm centered sample l
  have hEntry (l : Fin d) (i : Fin n) : multiplierCoefficients centered true sample l i =
      multiplierCoefficients centered false sample l i / Real.sqrt (S l l) := by
    let b := multiplierDenominator centered true sample l
    rw [hScale]
    change multiplierResidual centered sample i l / b =
      multiplierResidual centered sample i l / a / (b / a)
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ ha.ne']
  change _ = S j k / (Real.sqrt (S j j) * Real.sqrt (S k k))
  rw [multiplierLaw_covariance, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hEntry, div_mul_div_comm, ← Finset.sum_div]
  congr 1
  rw [show S j k = covariance (multiplierLaw centered false sample) id j k by rfl,
    multiplierLaw_covariance, Matrix.mul_apply]
  rfl

/-- Absolute entrywise accuracy is preserved, up to a constant, by
standardizing the actual conditional Gaussian multiplier. -/
theorem multiplier_covariance_entrywise_standardized_bounded
    {n d : ℕ} (hn : 0 < n) (population : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (population * population.transpose) j j = 1)
    (centered standardized : Bool) (sample : Fin n → Vector d) {η : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1 / 2)
    (hEntry : ∀ j k, |covariance (multiplierLaw centered false sample) id j k -
      (population * population.transpose) j k| ≤ η) (j k : Fin d) :
    |covariance (multiplierLaw centered standardized sample) id j k -
      (population * population.transpose) j k| ≤ 4 * η := by
  cases standardized
  · exact (hEntry j k).trans (by linarith)
  let S := covariance (multiplierLaw centered false sample) id
  let R := population * population.transpose
  have hDiag (l : Fin d) : 1 - η ≤ S l l ∧ S l l ≤ 1 + η := by
    have hh := hEntry l l
    rw [hUnit] at hh
    exact ⟨by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩
  have hPos (l : Fin d) : 0 < S l l := (by linarith : 0 < 1 - η).trans_le (hDiag l).1
  let D := Real.sqrt (S j j) * Real.sqrt (S k k)
  have hLo₀ : 0 ≤ 1 - η := by linarith
  have hHi₀ : 0 ≤ 1 + η := by linarith
  have hLo : 1 - η ≤ D := by
    rw [show D = Real.sqrt (S j j * S k k) from (Real.sqrt_mul (hPos j).le _).symm,
      ← Real.sqrt_sq hLo₀]
    apply Real.sqrt_le_sqrt
    rw [pow_two]
    exact mul_le_mul (hDiag j).1 (hDiag k).1 hLo₀ (hPos j).le
  have hHi : D ≤ 1 + η := by
    rw [show D = Real.sqrt (S j j * S k k) from (Real.sqrt_mul (hPos j).le _).symm,
      ← Real.sqrt_sq hHi₀]
    apply Real.sqrt_le_sqrt
    rw [pow_two]
    exact mul_le_mul (hDiag j).2 (hDiag k).2 (hPos k).le hHi₀
  have hD : 0 < D := (by linarith : 0 < 1 - η).trans_le hLo
  have hDabs : |1 - D| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hR : |R j k| ≤ 1 := by
    have hRow (l : Fin d) : (∑ i, population l i ^ 2) = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hUnit l
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [R, Matrix.mul_apply, Matrix.transpose_apply, sq_abs, hRow, mul_one, one_pow] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (population j) (population k)
  rw [multiplier_standardized_covariance_eq hn centered sample]
  change |S j k / D - R j k| ≤ 4 * η
  rw [show S j k / D - R j k = (S j k - R j k * D) / D by
      field_simp [hD.ne']
      ring,
    abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ |S j k - R j k| + |R j k * (1 - D)| := by
      rw [show S j k - R j k * D = (S j k - R j k) + R j k * (1 - D) by ring]
      exact abs_add_le _ _
    _ ≤ η + η := add_le_add (hEntry j k) (by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hR hDabs (abs_nonneg _) zero_le_one)
    _ ≤ 4 * η * D := by
      nlinarith only [mul_nonneg hη (show 0 ≤ D - 1 / 2 by linarith)]

/-- One entrywise concentration event supplies the relative comparison for
raw, centered, and both standardized multipliers on eligible rectangles. -/
def boundedMultiplierEntrywiseRadius (B : ℝ) (n d : ℕ) (u : ℝ) : ℝ :=
  (8 * B + 304 * B ^ 2) * (2 * B + 1) * Real.sqrt (signedContrastLogScale d u / (n : ℝ))

/-- The entrywise bootstrap bound over all four variants on the same sample. -/
theorem Observations.multiplier_relative_rectangles_all_variants_of_entrywise_bounded
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) {B u α : ℝ}
    (hB : 0 ≤ B) (hu : 1 ≤ u) (hL : signedContrastLogScale d u ≤ (n : ℝ)) (hα : 0 < α)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hSmallVariance : boundedMultiplierEntrywiseRadius B n d u ≤ 1 / 2)
    (hSmall : unrestrictedGaussianComparisonConstant *
      (rectangleLogScale n d α * Real.sqrt (4 * boundedMultiplierEntrywiseRadius B n d u)) ≤ 1 / 8) :
    let η := boundedMultiplierEntrywiseRadius B n d u
    μ.real {ω | ¬ ∀ (centered standardized : Bool) (A : ClosedRectangle d),
      α ≤ gaussianExitProbability h.gaussianTarget A →
      |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤
          16 * (unrestrictedGaussianComparisonConstant * (rectangleLogScale n d α * Real.sqrt (4 * η)))} ≤
      2 * Real.exp (-u) := by
  let η := boundedMultiplierEntrywiseRadius B n d u
  have hη : 0 ≤ η := by unfold η boundedMultiplierEntrywiseRadius; positivity
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  apply (measureReal_mono ?_).trans (h.multiplier_covariance_entrywise_tail_bounded hB hu hL hEnvelope)
  intro ω hBad hGood
  apply hBad
  intro centered standardized A hTail
  exact multiplier_relative_of_entrywise_covariance hn h.dimension h.gaussianFactor hUnit
    centered standardized (fun i => X i ω) (by positivity : 0 ≤ 4 * η) hα
    (multiplier_covariance_entrywise_standardized_bounded hn h.gaussianFactor hUnit
      centered standardized (fun i => X i ω) hη hSmallVariance
      (fun j k => by rw [h.gaussianFactor_covariance]; exact hGood centered j k)) hSmall A hTail

end

end ModerateDeviations
