import ModerateDeviations.OrliczBootstrapBridge
import ModerateDeviations.HazardSingular

/-! Relative changes of Gaussian rectangle exits under bounded face displacements. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1 ProbabilityTheory
open RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

private def shiftSignedRows {d q : ℕ} (L : Matrix (Fin d) (Fin q) ℝ) (σ : Vector d) :
    Fin (d + d) → Vector q :=
  Fin.append (fun j k => L j k / σ j) (fun j k => -(L j k / σ j))

private def shiftSignedThresholds {d : ℕ} (lo hi σ : Vector d) (t : ℝ) : Vector (d + d) :=
  Fin.append (fun j => (hi j + t) / σ j) (fun j => (-lo j + t) / σ j)

private theorem matrix_shiftedExit_eq_signed {d q : ℕ} (A : ClosedRectangle d)
    (lo hi σ : Vector d) (hLo : ∀ j, A.lower j = (lo j : EReal))
    (hHi : ∀ j, A.upper j = (hi j : EReal)) (hσ : ∀ j, 0 < σ j)
    (L : Matrix (Fin d) (Fin q) ℝ) (t : ℝ) :
    L.mulVec ⁻¹' (A.shiftedRect t).carrierᶜ =
      {z | ∃ j, shiftSignedThresholds lo hi σ t j < faceDot (shiftSignedRows L σ j) z} := by
  ext z
  have hLeft (j : Fin d) : faceDot (shiftSignedRows L σ (Fin.castAdd d j)) z =
      L.mulVec z j / σ j := by
    simp only [shiftSignedRows, Fin.append_left, faceDot, Matrix.mulVec, dotProduct,
      div_mul_eq_mul_div, Finset.sum_div]
  have hRight (j : Fin d) : faceDot (shiftSignedRows L σ (Fin.natAdd d j)) z =
      -L.mulVec z j / σ j := by
    simp only [shiftSignedRows, Fin.append_right, faceDot, Matrix.mulVec, dotProduct, neg_div,
      neg_mul, div_mul_eq_mul_div, Finset.sum_neg_distrib, Finset.sum_div]
  simp only [Set.mem_preimage, Set.mem_compl_iff, A.mem_shiftedRect, hLo, hHi, EReal.coe_le_coe_iff,
    not_forall, not_and_or, not_le, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj | hj⟩
    · refine ⟨Fin.natAdd d j, ?_⟩
      rw [hRight, shiftSignedThresholds, Fin.append_right, div_lt_div_iff_of_pos_right (hσ j)]
      linarith only [hj]
    · refine ⟨Fin.castAdd d j, ?_⟩
      rw [hLeft, shiftSignedThresholds, Fin.append_left, div_lt_div_iff_of_pos_right (hσ j)]
      linarith only [hj]
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.addCases (fun i hi' => ?_) (fun i hi' => ?_) j
    · rw [hLeft, shiftSignedThresholds, Fin.append_left, div_lt_div_iff_of_pos_right (hσ i)] at hi'
      exact ⟨i, Or.inr (by linarith only [hi'])⟩
    · rw [hRight, shiftSignedThresholds, Fin.append_right, div_lt_div_iff_of_pos_right (hσ i)] at hi'
      exact ⟨i, Or.inl (by linarith only [hi'])⟩

/-- Moving each finite signed face of a Gaussian rectangle inwards has
multiplicative cost controlled by the standardized displacement. -/
theorem rectangularGaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds {d q : ℕ}
    (F : Matrix (Fin d) (Fin q) ℝ) (A : ClosedRectangle d) (lo hi σ : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    {b B t t' : ℝ} (hb : 0 < b) (hσ : ∀ j, b ≤ σ j)
    (hDiag : ∀ j, (F * F.transpose) j j = (σ j) ^ 2)
    (hB : 0 ≤ B) (hShift : t' ≤ t)
    (hThreshold : ∀ j, (hi j + t) / σ j ≤ B ∧ (-lo j + t) / σ j ≤ B) :
    (rectangularGaussianLaw F).real (A.shiftedRect t').carrierᶜ ≤
      Real.exp (Real.exp (3 / 2) * (1 + B) * ((t - t') / b)) *
        (rectangularGaussianLaw F).real (A.shiftedRect t).carrierᶜ := by
  rcases hShift.eq_or_lt with rfl | hStrict
  · simp
  let u := shiftSignedRows F σ
  let v := shiftSignedThresholds lo hi σ t
  let v' := shiftSignedThresholds lo hi σ t'
  let C := Real.exp (3 / 2) * (1 + B) * ((t - t') / b)
  have hPos (j : Fin d) : 0 < σ j := hb.trans_le (hσ j)
  have hRow (j : Fin d) : (∑ k, (F j k / σ j) ^ 2) = 1 := by
    simp only [div_pow, ← Finset.sum_div]
    rw [show (∑ k, F j k ^ 2) = (F * F.transpose) j j from by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two], hDiag j]
    exact div_self (pow_ne_zero _ (hPos j).ne')
  have hu (j : Fin (d + d)) : vectorNormSq (u j) = 1 := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [u, shiftSignedRows, Fin.append_left, vectorNormSq] using hRow l
    · simpa only [u, shiftSignedRows, Fin.append_right, vectorNormSq, neg_sq] using hRow l
  have hUpper (j : Fin (d + d)) : v j ≤ B := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [v, shiftSignedThresholds, Fin.append_left] using (hThreshold l).1
    · simpa only [v, shiftSignedThresholds, Fin.append_right] using (hThreshold l).2
  have hDelta (j : Fin (d + d)) : 0 ≤ v j - v' j ∧ v j - v' j ≤ (t - t') / b := by
    have hDiff (x : ℝ) (l : Fin d) :
        0 ≤ (x + t) / σ l - (x + t') / σ l ∧
        (x + t) / σ l - (x + t') / σ l ≤ (t - t') / b := by
      rw [← sub_div, show x + t - (x + t') = t - t' by ring]
      exact ⟨div_nonneg (sub_nonneg.mpr hStrict.le) (hPos l).le,
        div_le_div_of_nonneg_left (sub_nonneg.mpr hStrict.le) hb (hσ l)⟩
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [v, v', shiftSignedThresholds, Fin.append_left] using hDiff (hi l) l
    · simpa only [v, v', shiftSignedThresholds, Fin.append_right] using hDiff (-lo l) l
  have hv (j : Fin (d + d)) : v' j ≤ v j := sub_nonneg.mp (hDelta j).1
  have hBudget (j : Fin (d + d)) : normalCumulativeHazard (v j) -
      normalCumulativeHazard (v' j) ≤ C := by
    apply (normalCumulativeHazard_diff_le_positivePart (hv j)).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left (max_le (hUpper j) hB) _)
      (Real.exp_nonneg _)) (hDelta j).2 (hDelta j).1
    positivity
  have hC : 0 < C := by
    exact mul_pos (mul_pos (Real.exp_pos _) (by linarith only [hB])) (div_pos (sub_pos.mpr hStrict) hb)
  have hExit (s : ℝ) : (rectangularGaussianLaw F).real (A.shiftedRect s).carrierᶜ =
      gaussianFaceExit u (shiftSignedThresholds lo hi σ s) := by
    unfold rectangularGaussianLaw
    rw [map_measureReal_apply (measurable_rectangular_mulVec F) (A.shiftedRect s).measurableSet_carrier.compl,
      matrix_shiftedExit_eq_signed A lo hi σ hLo hHi hPos F s]
    rfl
  rw [hExit t', hExit t]
  exact gaussianFaceExit_le_exp_mul_of_hazardBudget_singular u hu v v' hC hv hBudget

theorem gaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (A : ClosedRectangle d) (lo hi σ : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    {b B t t' : ℝ} (hb : 0 < b) (hσ : ∀ j, b ≤ σ j)
    (hDiag : ∀ j, (F * F.transpose) j j = (σ j) ^ 2)
    (hB : 0 ≤ B) (hShift : t' ≤ t)
    (hThreshold : ∀ j, (hi j + t) / σ j ≤ B ∧ (-lo j + t) / σ j ≤ B) :
    (gaussianLaw F).real (A.shiftedRect t').carrierᶜ ≤
      Real.exp (Real.exp (3 / 2) * (1 + B) * ((t - t') / b)) *
        (gaussianLaw F).real (A.shiftedRect t).carrierᶜ :=
  rectangularGaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    F A lo hi σ hLo hHi hb hσ hDiag hB hShift hThreshold

/-- The clipped population exit compares to the original Gaussian at the
same rectangle. The additive term is the exceptional mass of the coupling. -/
theorem orliczHardClipped_gaussianExit_relative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {K γ a : ℝ}
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) {σ : ℝ} (hσ : 0 ≤ σ)
    (hBudget : ∀ j, hardMultiplierResidualMoment μ (orliczClipThreshold K γ a) X j ≤ σ ^ 2) :
    ∃ AT : Matrix (Fin d) (Fin d) ℝ,
      AT * AT.transpose = hardMultiplierClippedMoment μ (orliczClipThreshold K γ a) X ∧
      ∀ (A : ClosedRectangle d) (lo hi : Vector d)
        (_ : ∀ j, A.lower j = (lo j : EReal)) (_ : ∀ j, A.upper j = (hi j : EReal))
        {s B : ℝ} (_ : 0 ≤ s) (_ : 0 ≤ B),
        let r := σ * Real.sqrt (2 * s)
        (∀ j, hi j + r ≤ B ∧ -lo j + r ≤ B) →
        let E := 2 * (d : ℝ) * Real.exp (-s)
        let z := Real.exp (3 / 2) * (1 + B) * r
        h.gaussianTarget.real A.carrierᶜ / Real.exp z - E ≤ (gaussianLaw AT).real A.carrierᶜ ∧
          (gaussianLaw AT).real A.carrierᶜ ≤ Real.exp z * h.gaussianTarget.real A.carrierᶜ + E := by
  obtain ⟨AT, hAT, hCouple⟩ := orliczHardClipped_gaussianExit_sandwich h hX hK hγ ha hσ hBudget
  refine ⟨AT, hAT, fun A lo hi hLo hHi s B hs hB => ?_⟩
  let r := σ * Real.sqrt (2 * s)
  let z := Real.exp (3 / 2) * (1 + B) * r
  dsimp only
  intro hThreshold
  have hr : 0 ≤ r := mul_nonneg hσ (Real.sqrt_nonneg _)
  let F := h.gaussianFactor
  have hDiag (j : Fin d) : (F * F.transpose) j j = (1 : ℝ) ^ 2 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal j, one_pow]
  have hZero : (A.shiftedRect 0).carrier = A.carrier := by
    ext x
    rw [A.mem_shiftedRect, A.mem_carrier]
    simp only [add_zero, sub_zero]
  have hExpand := gaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    F A lo hi (fun _ => 1) hLo hHi (show (0 : ℝ) < 1 by norm_num) (fun _ => le_rfl) hDiag hB hr
    (fun j => by simpa only [div_one] using hThreshold j)
  have hContract := gaussianLaw_shiftedRect_exit_le_exp_mul_of_boundedThresholds
    F A lo hi (fun _ => 1) hLo hHi (show (0 : ℝ) < 1 by norm_num) (fun _ => le_rfl) hDiag hB
    (neg_nonpos.mpr hr) (fun j => by
      simp only [div_one, add_zero]
      exact ⟨(le_add_of_nonneg_right hr).trans (hThreshold j).1,
        (le_add_of_nonneg_right hr).trans (hThreshold j).2⟩)
  simp only [hZero, sub_zero, sub_neg_eq_add, zero_add, div_one] at hExpand hContract
  have hExpand' : (gaussianLaw F).real A.carrierᶜ / Real.exp z ≤
      (gaussianLaw F).real (A.shiftedRect r).carrierᶜ :=
    (div_le_iff₀ (Real.exp_pos z)).mpr (by rw [mul_comm]; exact hExpand)
  exact ⟨(sub_le_sub_right hExpand' _).trans (hCouple A s hs).2.1,
    (hCouple A s hs).2.2.trans (add_le_add_right hContract _)⟩

/-- At the logarithmic cutoff, an exponent of `rectangleLogScale n d α`
makes the Gaussian coupling exception at most a constant times `α / n`. -/
theorem orliczHardClipped_gaussianExit_relative_at_log_cutoff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {K γ : ℝ}
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 ≤ K) (hγ : 1 ≤ γ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    let τ := orliczClipThreshold K γ (16 * dimensionLog n)
    let σ := Real.sqrt (16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹)
    let H := rectangleLogScale n d α
    let r := σ * Real.sqrt (2 * H)
    let E := 2 * α / (Real.exp 1 * (n : ℝ))
    ∃ AT : Matrix (Fin d) (Fin d) ℝ, AT * AT.transpose = hardMultiplierClippedMoment μ τ X ∧
      ∀ (A : ClosedRectangle d) (lo hi : Vector d)
        (_ : ∀ j, A.lower j = (lo j : EReal)) (_ : ∀ j, A.upper j = (hi j : EReal))
        {B : ℝ} (_ : 0 ≤ B) (_ : ∀ j, hi j + r ≤ B ∧ -lo j + r ≤ B),
        let z := Real.exp (3 / 2) * (1 + B) * r
        h.gaussianTarget.real A.carrierᶜ / Real.exp z - E ≤ (gaussianLaw AT).real A.carrierᶜ ∧
          (gaussianLaw AT).real A.carrierᶜ ≤ Real.exp z * h.gaussianTarget.real A.carrierᶜ + E := by
  let H := rectangleLogScale n d α
  let v := 16 * Real.exp (1 / 2) * K ^ 2 * ((n : ℝ) ^ 8)⁻¹
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have hnP : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hdP : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have ha : 0 ≤ 16 * dimensionLog n :=
    mul_nonneg (by norm_num) (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
  have hσBudget (j : Fin d) : hardMultiplierResidualMoment μ
      (orliczClipThreshold K γ (16 * dimensionLog n)) X j ≤ (Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (by unfold v; positivity)]
    exact hardMultiplierResidualMoment_le_at_log_cutoff hn hX hγ j
  have hH : 0 ≤ H := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hα).mpr
    rw [one_mul]
    have he : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
    exact hα₁.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he hnR) hdR)
  have hException : 2 * (d : ℝ) * Real.exp (-H) = 2 * α / (Real.exp 1 * (n : ℝ)) := by
    unfold H rectangleLogScale
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hnP.ne', hdP.ne', hα.ne', (Real.exp_pos 1).ne']
    ring
  obtain ⟨AT, hAT, hRelative⟩ := orliczHardClipped_gaussianExit_relative h hX hK hγ ha
    (Real.sqrt_nonneg v) hσBudget
  refine ⟨AT, hAT, fun A lo hi hLo hHi B hB hBound => ?_⟩
  simpa only [hException] using hRelative A lo hi hLo hHi hH hB hBound

/-- The clipped conditional raw exit estimates the original population
exit at the logarithmic cutoff. Both Gaussian coupling errors are
expressed relative to the prescribed lower probability bound. -/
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
      768 * (16 * intrinsicUniversalConstant * τ *
        (H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) + β) / ε ^ 2 := by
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

end ModerateDeviations
