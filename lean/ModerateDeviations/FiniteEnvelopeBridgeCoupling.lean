import ModerateDeviations.BoundedBridgeVariants
import ModerateDeviations.FiniteEnvelopeBridgeConcentration
import RectangleCLTCompanion.SubexponentialGaussian

/-! Whole-row clipping for the Gaussian multipliers in Appendix E. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private def rowVector {n : ℕ} (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 _).symm f

private theorem rowVector_distance {n : ℕ} (f g : Fin n → ℝ) :
    ‖rowVector f - rowVector g‖ = Real.sqrt (∑ i, (f i - g i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [rowVector, Real.norm_eq_abs, sq_abs]

private theorem rowVector_norm {n : ℕ} (f : Fin n → ℝ) :
    ‖rowVector f‖ = Real.sqrt (∑ i, (f i) ^ 2) := by
  simpa only [show rowVector (fun _ : Fin n => 0) = 0 from rfl, sub_zero] using
    rowVector_distance f (fun _ => 0)

private theorem coefficientRowsSameCenter_distance_le {n d : ℕ} (hn : 0 < n)
    (centered : Bool) (sample reference : Fin n → Vector d) (j : Fin d) :
    ‖rowVector (multiplierCoefficients centered false sample j) -
      rowVector (multiplierCoefficients centered false reference j)‖ ≤
    ‖rowVector (multiplierCoefficients false false sample j) -
      rowVector (multiplierCoefficients false false reference j)‖ := by
  cases centered
  · exact le_rfl
  · let z : Fin n → ℝ := fun i => sample i j - reference i j
    let a := Real.sqrt (n : ℝ)
    have hMean : multiplierSampleMean sample j - multiplierSampleMean reference j = (n : ℝ)⁻¹ * ∑ i, z i := by
      simp only [multiplierSampleMean, z, Finset.sum_sub_distrib]
      ring
    let m := (n : ℝ)⁻¹ * ∑ i, z i
    have hSum : ∑ i, z i = (n : ℝ) * m := by
      have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp only [m]
      rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [rowVector_distance, rowVector_distance]
    change Real.sqrt (∑ i, ((sample i j - multiplierSampleMean sample j) / a -
        (reference i j - multiplierSampleMean reference j) / a) ^ 2) ≤
      Real.sqrt (∑ i, (sample i j / a - reference i j / a) ^ 2)
    simp only [← sub_div]
    have hDiff (i : Fin n) : sample i j - multiplierSampleMean sample j -
        (reference i j - multiplierSampleMean reference j) = z i - m := by
      dsimp only [m]
      rw [← hMean]
      dsimp only [z]
      ring
    simp_rw [hDiff, div_pow]
    change Real.sqrt (∑ i, (z i - m) ^ 2 / a ^ 2) ≤ Real.sqrt (∑ i, z i ^ 2 / a ^ 2)
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (sq_nonneg _))
    have hSquares : (∑ i, (z i - m) ^ 2) = (∑ i, z i ^ 2) - (n : ℝ) * m ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hSum]
      ring
    rw [hSquares]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

private theorem coefficientRowsClippedRaw_distance_le {n d : ℕ} (τ : ℝ)
    (sample : Fin n → Vector d) (j : Fin d) :
    ‖rowVector (multiplierCoefficients false false sample j) -
      rowVector (multiplierCoefficients false false (fun i => envelopeClippedObservation τ (sample i)) j)‖ ≤
    Real.sqrt (finiteEnvelopeBridgeResidual τ sample) := by
  rw [rowVector_distance]
  change Real.sqrt (∑ i, (sample i j / Real.sqrt (n : ℝ) -
      (envelopeClippedObservation τ (sample i)) j / Real.sqrt (n : ℝ)) ^ 2) ≤ _
  simp only [← sub_div]
  simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  apply Real.sqrt_le_sqrt
  rw [finiteEnvelopeBridgeResidual, mul_comm ((n : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : ‖sample i‖ ≤ τ
  · simp [envelopeClippedObservation, hx, not_lt_of_ge hx]
  · have hj := norm_le_pi_norm (sample i) j
    rw [Real.norm_eq_abs] at hj
    simpa [envelopeClippedObservation, hx, lt_of_not_ge hx, sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg _) hj 2)

private theorem coefficientRowsStandardized_distance_le {n d : ℕ} (hn : 0 < n)
    (c : Bool) (sample : Fin n → Vector d) (j : Fin d) (z : EuclideanSpace ℝ (Fin n)) :
    ‖rowVector (multiplierCoefficients c true sample j) - z‖ ≤
      2 * ‖rowVector (multiplierCoefficients c false sample j) - z‖ + |‖z‖ - 1| := by
  let a := rowVector (multiplierCoefficients c false sample j)
  let b := rowVector (multiplierCoefficients c true sample j)
  change ‖b - z‖ ≤ 2 * ‖a - z‖ + |‖z‖ - 1|
  have hDenom : 0 ≤ multiplierDenominator c true sample j := Real.sqrt_nonneg _
  rcases hDenom.eq_or_lt with hz | hp
  · have ha : a = 0 := by
      apply norm_eq_zero.mp
      dsimp only [a]
      rw [rowVector_norm, multiplierCoefficients_raw_row_norm, ← hz, zero_div]
    have hb : b = 0 := by
      change rowVector (fun i => multiplierResidual c sample i j /
        multiplierDenominator c true sample j) = 0
      simp only [← hz, div_zero]
      rfl
    rw [ha, hb]
    linarith only [norm_nonneg ((0 : EuclideanSpace ℝ (Fin n)) - z), abs_nonneg (‖z‖ - 1)]
  · have hRadial : ‖b - a‖ = |‖a‖ - 1| := by
      dsimp only [a, b]
      rw [norm_sub_rev, rowVector_distance, rowVector_norm]
      exact multiplierCoefficients_raw_standardized_row_distance hn c sample j hp
    have hTriangle : b - z = (b - a) + (a - z) := by abel
    calc
      ‖b - z‖ ≤ ‖b - a‖ + ‖a - z‖ := hTriangle ▸ norm_add_le _ _
      _ = |‖a‖ - 1| + ‖a - z‖ := by rw [hRadial]
      _ ≤ (|‖a‖ - ‖z‖| + |‖z‖ - 1|) + ‖a - z‖ :=
        add_le_add_right (abs_sub_le _ _ _) _
      _ ≤ _ := by linarith only [abs_norm_sub_norm_le a z]

/-- Centering contracts the discarded part of a column. Radial
standardization costs at most one further copy of that distance and the
empirical standard-deviation error of the retained column. -/
theorem multiplierCoefficients_envelopeClip_dist_le {n d : ℕ} (hn : 0 < n)
    (τ : ℝ) (sample : Fin n → Vector d) (c s : Bool) (j : Fin d) :
    let Y := fun i => envelopeClippedObservation τ (sample i)
    Real.sqrt (∑ i, (multiplierCoefficients c s sample j i -
      multiplierCoefficients false false Y j i) ^ 2) ≤
    2 * Real.sqrt (finiteEnvelopeBridgeResidual τ sample) + 2 * |multiplierSampleMean Y j| +
      |Real.sqrt (empiricalSecondMoment (fun i (_ : Unit) => Y i) () j) - 1| := by
  let Y := fun i => envelopeClippedObservation τ (sample i)
  let a := rowVector (multiplierCoefficients c false sample j)
  let y := rowVector (multiplierCoefficients c false Y j)
  let z := rowVector (multiplierCoefficients false false Y j)
  have hCenter : ‖y - z‖ ≤ |multiplierSampleMean Y j| := by
    cases c
    · simpa only [y, z, sub_self, norm_zero] using abs_nonneg (multiplierSampleMean Y j)
    · dsimp only [y, z]
      rw [rowVector_distance, multiplierCoefficients_centering_row_distance hn]
  have hClip : ‖a - y‖ ≤ Real.sqrt (finiteEnvelopeBridgeResidual τ sample) :=
    (coefficientRowsSameCenter_distance_le hn c sample Y j).trans
      (coefficientRowsClippedRaw_distance_le τ sample j)
  have hTriangle : a - z = (a - y) + (y - z) := by abel
  have ha : ‖a - z‖ ≤ Real.sqrt (finiteEnvelopeBridgeResidual τ sample) +
      |multiplierSampleMean Y j| :=
    (hTriangle ▸ norm_add_le _ _).trans (add_le_add hClip hCenter)
  have hNorm : ‖z‖ = Real.sqrt (empiricalSecondMoment (fun i (_ : Unit) => Y i) () j) := by
    dsimp only [z]
    rw [rowVector_norm, multiplierCoefficients_raw_row_norm]
    change Real.sqrt (∑ i, Y i j ^ 2) / Real.sqrt (n : ℝ) =
      Real.sqrt ((1 / (n : ℝ)) * (∑ i, Y i j ^ 2))
    rw [mul_comm (1 / (n : ℝ)), one_div, ← div_eq_mul_inv,
      Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  change Real.sqrt (∑ i, (multiplierCoefficients c s sample j i -
    multiplierCoefficients false false Y j i) ^ 2) ≤
    2 * Real.sqrt (finiteEnvelopeBridgeResidual τ sample) + 2 * |multiplierSampleMean Y j| +
      |Real.sqrt (empiricalSecondMoment (fun i (_ : Unit) => Y i) () j) - 1|
  rw [← rowVector_distance, ← hNorm]
  cases s
  · exact ha.trans (by
      linarith only [Real.sqrt_nonneg (finiteEnvelopeBridgeResidual τ sample),
        abs_nonneg (multiplierSampleMean Y j), abs_nonneg (‖z‖ - 1)])
  · exact (coefficientRowsStandardized_distance_le hn c sample j z).trans
      (by linarith only [ha])

private theorem gaussianRectangleShift_shell_of_floor {d : ℕ} (hd : 0 < d)
    (F : Matrix (Fin d) (Fin d) ℝ) (σ : Vector d) {b : ℝ} (hb : 0 < b)
    (hFloor : ∀ j, b ≤ σ j) (hScale : ∀ j, (F * F.transpose) j j = (σ j) ^ 2)
    (A : ClosedRectangle d) {η : ℝ} (hη : 0 ≤ η) :
    (gaussianLaw F).real ((A.shiftedRect η).carrier \ (A.shiftedRect (-η)).carrier) ≤
      4 * (η / b) * Real.sqrt (dimensionLog d) := by
  let G := scaledFactor (fun j => (σ j)⁻¹) F
  have hPos (j : Fin d) : 0 < σ j := hb.trans_le (hFloor j)
  have hUnit (j : Fin d) : (G * G.transpose) j j = 1 := by
    dsimp only [G]
    rw [scaledFactor_gram, hScale]
    field_simp [(hPos j).ne']
    ring
  have hMap : (gaussianLaw G).map (diagonalScale σ) = gaussianLaw F := by
    rw [gaussianLaw_map_diagonalScale, scaledFactor_inverse σ (fun j => (hPos j).ne')]
  let B := bridgeScaleRectangle A σ hPos
  let S := (A.shiftedRect η).carrier \ (A.shiftedRect (-η)).carrier
  have hPre : diagonalScale σ ⁻¹' S ⊆
      (B.shiftedRect (η / b)).carrier \ (B.shiftedRect (-(η / b))).carrier := by
    intro z hz
    have hUp := (A.mem_shiftedRect η _).mp hz.1
    have hMove (j : Fin d) : η ≤ (η / b) * σ j :=
      (div_mul_cancel₀ η hb.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hFloor j) (div_nonneg hη hb.le))
    refine ⟨(B.mem_shiftedRect (η / b) z).mpr (fun j => ?_), fun hLow => hz.2 ?_⟩
    · have hσ := EReal.coe_pos.mpr (hPos j)
      have hσT := EReal.coe_ne_top (σ j)
      have hj := hUp j
      change A.lower j / (σ j : EReal) ≤ ((z j + η / b : ℝ) : EReal) ∧
        ((z j - η / b : ℝ) : EReal) ≤ A.upper j / (σ j : EReal)
      rw [EReal.div_le_iff_le_mul hσ hσT, EReal.le_div_iff_mul_le hσ hσT, ← EReal.coe_mul, ← EReal.coe_mul]
      exact ⟨hj.1.trans (EReal.coe_le_coe_iff.mpr (by dsimp only [diagonalScale]; nlinarith only [hMove j])),
        (EReal.coe_le_coe_iff.mpr (by dsimp only [diagonalScale]; nlinarith only [hMove j])).trans hj.2⟩
    · apply (A.mem_shiftedRect (-η) _).mpr
      intro j
      have hσ := EReal.coe_pos.mpr (hPos j)
      have hσT := EReal.coe_ne_top (σ j)
      have hj := (B.mem_shiftedRect (-(η / b)) z).mp hLow j
      change A.lower j / (σ j : EReal) ≤ ((z j + -(η / b) : ℝ) : EReal) ∧
        ((z j - -(η / b) : ℝ) : EReal) ≤ A.upper j / (σ j : EReal) at hj
      rw [EReal.div_le_iff_le_mul hσ hσT, EReal.le_div_iff_mul_le hσ hσT, ← EReal.coe_mul, ← EReal.coe_mul] at hj
      exact ⟨hj.1.trans (EReal.coe_le_coe_iff.mpr (by dsimp only [diagonalScale]; nlinarith only [hMove j])),
        (EReal.coe_le_coe_iff.mpr (by dsimp only [diagonalScale]; nlinarith only [hMove j])).trans hj.2⟩
  have hSM : MeasurableSet S :=
    (A.shiftedRect η).measurableSet_carrier.diff (A.shiftedRect (-η)).measurableSet_carrier
  have hWidth : gaussianMaximumMean G ≤ 2 * Real.sqrt (dimensionLog d) := by
    simpa only [one_mul] using
      gaussianMaximumMean_le_of_diagonal_le hd G zero_le_one (fun j => (hUnit j).le)
  change (gaussianLaw F).real S ≤ _
  rw [← hMap, map_measureReal_apply (measurable_diagonalScale σ) hSM]
  calc
    _ ≤ (gaussianLaw G).real ((B.shiftedRect (η / b)).carrier \ (B.shiftedRect (-(η / b))).carrier) :=
      measureReal_mono hPre
    _ ≤ 2 * (η / b) * gaussianMaximumMean G :=
      gaussianRectangleShift_boundary_le_of_unit_diagonal G hUnit B (div_nonneg hη hb.le)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hWidth (show 0 ≤ 2 * (η / b) by positivity)
      linarith only [hh]

private theorem rawMultiplier_gram_diagonal {n d : ℕ}
    (sample : Fin n → Vector d) (j : Fin d) :
    let C := multiplierCoefficients false false sample
    (C * C.transpose) j j = empiricalSecondMoment (fun i (_ : Unit) => sample i) () j := by
  dsimp only
  rw [Matrix.mul_apply]
  change (∑ i, (sample i j / Real.sqrt (n : ℝ)) * (sample i j / Real.sqrt (n : ℝ))) =
    (1 / (n : ℝ)) * (∑ i, sample i j ^ 2)
  simp_rw [← pow_two, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← Finset.sum_div, div_eq_inv_mul, one_div]

private theorem multiplier_fixedSample_shifted_power_shell {n d m : ℕ} (hm : 0 < m)
    (hd : 0 < d) (sample : Fin n → Vector d)
    (hFloor : ∀ j, (1 / 2 : ℝ) ≤ empiricalSecondMoment (fun i (_ : Unit) => sample i) () j)
    (A Qminus Qplus : ClosedRectangle d) {η : ℝ} (hη : 0 ≤ η)
    (hMinus : Qminus.carrier = (A.shiftedRect (-η)).carrier)
    (hPlus : Qplus.carrier = (A.shiftedRect η).carrier) :
    ((1 - (multiplierLaw false false sample).real Qplus.carrierᶜ) ^ m -
      (1 - (multiplierLaw false false sample).real Qminus.carrierᶜ) ^ m) ≤
      8 * η * Real.sqrt (dimensionLog (m * d)) := by
  let C := multiplierCoefficients false false sample
  have hPSD : (C * C.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose C
  obtain ⟨F, hF⟩ := gaussianComparison_factor_exists hPSD
  have hLaw : multiplierLaw false false sample = gaussianLaw F :=
    rectangularGaussianLaw_eq_gaussianLaw C F hF.symm
  let G := gaussianBlockFactor m F
  let σ : Vector (m * d) := fun j => Real.sqrt ((G * G.transpose) j j)
  have hGram (j : Fin (m * d)) : (1 / 2 : ℝ) ≤ (G * G.transpose) j j := by
    obtain ⟨⟨r, k⟩, rfl⟩ := blockIndex.surjective j
    rw [gaussianBlockFactor_gram_apply, blockDiagonal, if_pos rfl, hF, rawMultiplier_gram_diagonal]
    exact hFloor k
  have hσ (j : Fin (m * d)) : (1 / 2 : ℝ) ≤ σ j :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans (hGram j))
  have hσSq (j : Fin (m * d)) : (G * G.transpose) j j = (σ j) ^ 2 :=
    (Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hGram j))).symm
  let B := copyRectangle (k := m) A
  have hShell := gaussianRectangleShift_shell_of_floor (Nat.mul_pos hm hd) G σ (by norm_num) hσ hσSq B hη
  rw [measureReal_diff (B.shiftedRect_mono (neg_le_self hη)) (B.shiftedRect (-η)).measurableSet_carrier,
    ← boundedBridge_copyRectangle_eq_shift A Qplus η hPlus,
    ← boundedBridge_copyRectangle_eq_shift A Qminus (-η) hMinus] at hShell
  dsimp only [G] at hShell
  rw [gaussianBlockFactor_survival F Qplus, gaussianBlockFactor_survival F Qminus] at hShell
  rw [hLaw]
  simp only [gaussianExitProbability, exitProbability, Set.preimage_id] at hShell
  exact hShell.trans_eq (by ring)

private theorem abs_sqrt_sub_one_le {v : ℝ} (hv : 0 ≤ v) :
    |Real.sqrt v - 1| ≤ |v - 1| := by
  have hs : Real.sqrt v + 1 ≥ 1 := by linarith only [Real.sqrt_nonneg v]
  calc
    _ ≤ |Real.sqrt v - 1| * (Real.sqrt v + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) hs
    _ = |(Real.sqrt v - 1) * (Real.sqrt v + 1)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt v + 1 by linarith only [hs])]
    _ = _ := by
      congr 1
      nlinarith only [Real.sq_sqrt hv]

/-- The expected sample-coupling error on the replicated rectangle. -/
def finiteEnvelopeEmpiricalCouplingRate (n d m : ℕ) (τ u t a₁ a₂ : ℝ) : ℝ :=
  8 * Real.sqrt (dimensionLog (m * d)) * Real.sqrt (2 * t) *
    (2 * Real.sqrt a₂ + 2 * (ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ) + a₁) +
      (empiricalSecondMomentRadius τ n u + a₂)) +
    2 * (m : ℝ) * (d : ℝ) * Real.exp (-t) + 4 * (d : ℝ) * Real.exp (-u)

/-- The actual full multiplier survival power and its whole-row clipped raw
analogue are close in mean, for each centering and standardization choice. -/
theorem finiteEnvelopeBridge_multiplierPower_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hm : 0 < m)
    {τ u t q : ℝ} (hτ : 0 < τ) (hu : 0 < u) (ht : 0 ≤ t) (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hSmall : empiricalSecondMomentRadius τ n u + envelopeTailMoment μ X τ 2 ≤ 1 / 2)
    (c s : Bool) (A : ClosedRectangle d) :
    let Y := fun i ω => envelopeClippedObservation τ (X i ω)
    (∫ ω, |(1 - multiplierConditionalExit c s X A.carrier ω) ^ m -
      (1 - multiplierConditionalExit false false Y A.carrier ω) ^ m| ∂μ) ≤
      finiteEnvelopeEmpiricalCouplingRate n d m τ u t
        (envelopeTailMoment μ X τ 1) (envelopeTailMoment μ X τ 2) := by
  let Y := fun i ω => envelopeClippedObservation τ (X i ω)
  let a₁ := envelopeTailMoment μ X τ 1
  let a₂ := envelopeTailMoment μ X τ 2
  let P := ordinarySumRadius (2 * τ) n u / Real.sqrt (n : ℝ) + a₁
  let V := empiricalSecondMomentRadius τ n u + a₂
  let R := fun ω => Real.sqrt (finiteEnvelopeBridgeResidual τ (fun i => X i ω))
  let ρ := fun ω => 2 * R ω + 2 * P + V
  let C := 8 * Real.sqrt (dimensionLog (m * d)) * Real.sqrt (2 * t)
  let E := 2 * (m : ℝ) * (d : ℝ) * Real.exp (-t)
  let D := finiteEnvelopeBridgeBad μ X τ u
  let f := fun ω => |(1 - multiplierConditionalExit c s X A.carrier ω) ^ m -
    (1 - multiplierConditionalExit false false Y A.carrier ω) ^ m|
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hY (i : Fin n) : Measurable (Y i) :=
    (measurable_envelopeClippedObservation τ).comp (h.measurable i)
  have hf : Measurable f := ((measurable_const.sub
    (measurable_multiplierConditionalExit c s X h.measurable A.measurableSet_carrier)).pow_const m |>.sub
    ((measurable_const.sub
      (measurable_multiplierConditionalExit false false Y hY A.measurableSet_carrier)).pow_const m)).abs
  have hf₁ (ω : Ω) : f ω ≤ 1 := by
    have hUnit (c' s' : Bool) (Z : Fin n → Ω → Vector d) :
        0 ≤ (1 - multiplierConditionalExit c' s' Z A.carrier ω) ^ m ∧
          (1 - multiplierConditionalExit c' s' Z A.carrier ω) ^ m ≤ 1 := by
      have h0 : 0 ≤ multiplierConditionalExit c' s' Z A.carrier ω := measureReal_nonneg
      have h1 : multiplierConditionalExit c' s' Z A.carrier ω ≤ 1 := measureReal_le_one
      exact ⟨pow_nonneg (sub_nonneg.mpr h1) _, pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0)⟩
    have hFull := hUnit c s X
    have hClip := hUnit false false Y
    dsimp only [f]
    exact abs_le.mpr ⟨by linarith only [hFull.1, hClip.2], by linarith only [hFull.2, hClip.1]⟩
  have hfI : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hf₁ ω)
  have hR0 (ω : Ω) : 0 ≤ R ω := Real.sqrt_nonneg _
  have ha₁ : 0 ≤ a₁ := envelopeTailMoment_nonneg μ X τ 1
  have ha₂ : 0 ≤ a₂ := envelopeTailMoment_nonneg μ X τ 2
  have hP : 0 ≤ P := by dsimp only [P, ordinarySumRadius]; positivity
  have hV : 0 ≤ V := by dsimp only [V, empiricalSecondMomentRadius]; positivity
  have hSmall' : V ≤ 1 / 2 := hSmall
  have hρ (ω : Ω) : 0 ≤ ρ ω := by dsimp only [ρ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hGood (ω : Ω) (hω : ω ∉ D) : f ω ≤ C * ρ ω + E := by
    have hMean (j : Fin d) : |multiplierSampleMean (fun i => Y i ω) j| ≤ P :=
      le_of_not_gt (fun hj => hω (Or.inl ⟨j, hj⟩))
    have hSecond (j : Fin d) : |empiricalSecondMoment Y ω j - 1| ≤ V :=
      le_of_not_gt (fun hj => hω (Or.inr ⟨j, hj⟩))
    have hFloor (j : Fin d) :
        (1 / 2 : ℝ) ≤ empiricalSecondMoment (fun i (_ : Unit) => Y i ω) () j := by
      change (1 / 2 : ℝ) ≤ empiricalSecondMoment Y ω j
      have hj : -V ≤ empiricalSecondMoment Y ω j - 1 := (abs_le.mp (hSecond j)).1
      calc
        _ ≤ 1 - V := by linarith only [hSmall']
        _ ≤ _ := by linarith only [hj]
    let η := ρ ω * Real.sqrt (2 * t)
    have hη : 0 ≤ η := mul_nonneg (hρ ω) (Real.sqrt_nonneg _)
    obtain ⟨Qminus, hMinus⟩ := A.exists_carrier_eq_shiftedRect h.dimension (-η)
    obtain ⟨Qplus, hPlus⟩ := A.exists_carrier_eq_shiftedRect h.dimension η
    have hRows (j : Fin d) : (∑ i,
        (multiplierCoefficients c s (fun k => X k ω) j i -
          multiplierCoefficients false false (fun k => Y k ω) j i) ^ 2) ≤ (ρ ω) ^ 2 := by
      let v := empiricalSecondMoment Y ω j
      have hv : 0 ≤ v :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg (Y i ω j))
      have hS := (abs_sqrt_sub_one_le hv).trans (hSecond j)
      have hDist := multiplierCoefficients_envelopeClip_dist_le hn τ (fun k => X k ω) c s j
      have hRdist : Real.sqrt (∑ i,
          (multiplierCoefficients c s (fun k => X k ω) j i -
            multiplierCoefficients false false (fun k => Y k ω) j i) ^ 2) ≤ ρ ω :=
        hDist.trans (add_le_add (add_le_add_left
          (mul_le_mul_of_nonneg_left (hMean j) (by norm_num)) (2 * R ω)) hS)
      have hNonneg : 0 ≤ ∑ i,
          (multiplierCoefficients c s (fun k => X k ω) j i -
            multiplierCoefficients false false (fun k => Y k ω) j i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      exact (Real.sq_sqrt hNonneg).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hRdist 2)
    obtain ⟨hLower, hUpper⟩ := multiplier_fixedSample_power_sandwich m
      (fun i => X i ω) (fun i => Y i ω) c s A Qminus Qplus (hρ ω) ht hMinus hPlus hRows
    have hShell := multiplier_fixedSample_shifted_power_shell hm h.dimension (fun i => Y i ω)
      hFloor A Qminus Qplus hη hMinus hPlus
    let g (Q : ClosedRectangle d) := (1 - (multiplierLaw false false (fun i => Y i ω)).real Q.carrierᶜ) ^ m
    have hMono (Q Q' : ClosedRectangle d) (hQQ : Q.carrier ⊆ Q'.carrier) : g Q ≤ g Q' := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
        (sub_le_sub_left (measureReal_mono (Set.compl_subset_compl.mpr hQQ)) 1) m
    have hML : g Qminus ≤ g A := hMono Qminus A (by
      rw [hMinus]
      intro z hz
      exact A.mem_of_mem_contracted (fun _ => by simpa using hη) hz)
    have hMU : g A ≤ g Qplus := hMono A Qplus (by
      rw [hPlus]
      intro z hz
      exact A.mem_expanded_of_mem (fun _ => by simpa using hη) hz)
    have hCost : 8 * η * Real.sqrt (dimensionLog (m * d)) = C * ρ ω := by
      dsimp only [η, C]
      ring
    rw [hCost] at hShell
    change g Qplus - g Qminus ≤ C * ρ ω at hShell
    dsimp only [f, multiplierConditionalExit]
    change |(1 - (multiplierLaw c s (fun i => X i ω)).real A.carrierᶜ) ^ m - g A| ≤ _
    change g Qminus - E ≤ (1 - (multiplierLaw c s (fun i => X i ω)).real A.carrierᶜ) ^ m at hLower
    change (1 - (multiplierLaw c s (fun i => X i ω)).real A.carrierᶜ) ^ m ≤ g Qplus + E at hUpper
    exact abs_le.mpr ⟨by linarith only [hLower, hShell, hMU], by linarith only [hUpper, hShell, hML]⟩
  have hD : MeasurableSet D := measurableSet_finiteEnvelopeBridgeBad h
  have hRI : Integrable R μ := integrable_sqrt_finiteEnvelopeBridgeResidual h.measurable hτ hq hMom
  have hρI : Integrable ρ μ :=
    ((hRI.const_mul 2).add (integrable_const (2 * P))).add (integrable_const V)
  have hPenalty (ω : Ω) : f ω ≤ (C * ρ ω + E) + D.indicator (fun _ => (1 : ℝ)) ω := by
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]
      exact (hf₁ ω).trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg hC (hρ ω)) hE))
    · rw [Set.indicator_of_not_mem hω, add_zero]
      exact hGood ω hω
  have hCostI := (hρI.const_mul C).add (integrable_const E)
  have hIndI := (integrable_const (μ := μ) (1 : ℝ)).indicator hD
  have hI := integral_mono hfI (hCostI.add hIndI) hPenalty
  change (∫ ω, f ω ∂μ) ≤ ∫ ω, C * ρ ω + E + D.indicator (fun _ => (1 : ℝ)) ω ∂μ at hI
  have hSplit := integral_add hCostI hIndI
  have hSplitCost := integral_add (hρI.const_mul C) (integrable_const E)
  simp only [Pi.add_apply] at hSplit
  rw [hSplit, hSplitCost, integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul,
    integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one] at hI
  have hρMean : (∫ ω, ρ ω ∂μ) ≤ 2 * Real.sqrt a₂ + 2 * P + V := by
    dsimp only [ρ]
    have hSplit₁ := integral_add ((hRI.const_mul 2).add (integrable_const (2 * P))) (integrable_const V)
    have hSplit₂ := integral_add (hRI.const_mul 2) (integrable_const (2 * P))
    simp only [Pi.add_apply] at hSplit₁
    rw [hSplit₁, hSplit₂, integral_const_mul, integral_const, integral_const,
      measureReal_univ_eq_one, one_smul, one_smul]
    have hRMean := integral_sqrt_finiteEnvelopeBridgeResidual_le h.measurable hτ hq hMom
    exact add_le_add_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hRMean (by norm_num)) _) _
  have hBad := envelopeClippedBernstein h hτ hu hq hMom
  exact hI.trans (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left hρMean hC) _) hBad)

end

end ModerateDeviations
