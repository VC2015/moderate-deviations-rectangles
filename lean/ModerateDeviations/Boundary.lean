import ModerateDeviations.Denominator
import RectangleCLTArxivV1.GaussianRectangleIntrinsic

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- Use one signed face for each finite endpoint. The bandwidth does not
enter the boundary layer and is fixed at one. -/
private def rectangleFaceSmoother {d : ℕ} (A : ClosedRectangle d) : FaceSmoother d := by
  classical
  exact {
    faces := Finset.univ.filter fun f =>
      if f.2 then A.upper f.1 ≠ ⊤ else A.lower f.1 ≠ ⊥
    offsets := fun f => if f.2 then (A.upper f.1).toReal else -(A.lower f.1).toReal
    bandwidth := 1
    bandwidth_pos := zero_lt_one }

private theorem shiftedRect_eq_outerSet {d : ℕ} (A : ClosedRectangle d)
    (hLower : ∀ j, A.lower j ≠ ⊤) (hUpper : ∀ j, A.upper j ≠ ⊥) (η : ℝ) :
    (A.shiftedRect η).carrier = (rectangleFaceSmoother A).outerSet η := by
  classical
  ext z
  rw [A.mem_shiftedRect]
  change (∀ j, A.lower j ≤ ((z j + η : ℝ) : EReal) ∧
      ((z j - η : ℝ) : EReal) ≤ A.upper j) ↔
    ∀ f ∈ (rectangleFaceSmoother A).faces,
      FaceSmoother.normalDot f z ≤ (rectangleFaceSmoother A).offsets f + η
  constructor
  · intro hz f hf
    rcases f with ⟨j, side⟩
    cases side
    · have hfinite : A.lower j ≠ ⊥ := by simpa [rectangleFaceSmoother] using hf
      have hle : (A.lower j).toReal ≤ z j + η := by
        apply EReal.coe_le_coe_iff.mp
        rw [EReal.coe_toReal (hLower j) hfinite]
        exact (hz j).1
      change -z j ≤ -(A.lower j).toReal + η
      linarith
    · have hfinite : A.upper j ≠ ⊤ := by simpa [rectangleFaceSmoother] using hf
      have hle : z j - η ≤ (A.upper j).toReal := by
        apply EReal.coe_le_coe_iff.mp
        rw [EReal.coe_toReal hfinite (hUpper j)]
        exact (hz j).2
      change z j ≤ (A.upper j).toReal + η
      linarith
  · intro hz j
    constructor
    · by_cases hj : A.lower j = ⊥
      · rw [hj]
        exact bot_le
      · have hf : (j, false) ∈ (rectangleFaceSmoother A).faces := by
          simpa [rectangleFaceSmoother] using hj
        have hf' := hz (j, false) hf
        change -z j ≤ -(A.lower j).toReal + η at hf'
        rw [← EReal.coe_toReal (hLower j) hj]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    · by_cases hj : A.upper j = ⊤
      · rw [hj]
        exact le_top
      · have hf : (j, true) ∈ (rectangleFaceSmoother A).faces := by
          simpa [rectangleFaceSmoother] using hj
        have hf' := hz (j, true) hf
        change z j ≤ (A.upper j).toReal + η at hf'
        rw [← EReal.coe_toReal hj (hUpper j)]
        exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem ClosedRectangle.shiftedRect_mono {d : ℕ} (A : ClosedRectangle d) {ξ η : ℝ}
    (h : ξ ≤ η) : (A.shiftedRect ξ).carrier ⊆ (A.shiftedRect η).carrier := by
  intro z hz
  rw [A.mem_shiftedRect] at hz ⊢
  intro j
  exact ⟨(hz j).1.trans (EReal.coe_le_coe_iff.mpr (add_le_add_left h (z j))),
    (EReal.coe_le_coe_iff.mpr (sub_le_sub_left h (z j))).trans (hz j).2⟩

/-- The Gaussian shell between the actual expanded and contracted
rectangles, including unbounded endpoints and crossed inner faces. -/
theorem gaussianRectangleShift_boundary_le_of_unit_diagonal
    {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (hDiag : ∀ j, (F * F.transpose) j j = 1)
    (A : ClosedRectangle d) {η : ℝ} (hη : 0 ≤ η) :
    (gaussianLaw F).real ((A.shiftedRect η).carrier \ (A.shiftedRect (-η)).carrier) ≤
      2 * η * gaussianMaximumMean F := by
  by_cases hZero : η = 0
  · simp [hZero]
  have hηPos : 0 < η := lt_of_le_of_ne hη (Ne.symm hZero)
  have hWidth : 0 ≤ gaussianMaximumMean F := gaussianMaximumMean_nonneg F
  have hNonneg : 0 ≤ 2 * η * gaussianMaximumMean F :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη) hWidth
  have hEmpty (he : (A.shiftedRect η).carrier = ∅) :
      (gaussianLaw F).real ((A.shiftedRect η).carrier \ (A.shiftedRect (-η)).carrier) ≤
        2 * η * gaussianMaximumMean F := by
    simpa [he] using hNonneg
  by_cases hLower : ∀ j, A.lower j ≠ ⊤
  · by_cases hUpper : ∀ j, A.upper j ≠ ⊥
    · rw [shiftedRect_eq_outerSet A hLower hUpper η,
        shiftedRect_eq_outerSet A hLower hUpper (-η)]
      have hBound := gaussianRectangleBoundary_intrinsic_fixed_shift (rectangleFaceSmoother A)
        F (0 : Vector d) zero_lt_one hηPos hDiag
      change (gaussianLaw F).real ((rectangleFaceSmoother A).boundaryLayer η) ≤
        2 * η * gaussianMaximumMean F
      simpa only [add_zero, Set.setOf_mem_eq, div_one] using hBound
    · push_neg at hUpper
      obtain ⟨j, hj⟩ := hUpper
      apply hEmpty
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro z hz
      have hc := ((A.mem_shiftedRect η z).mp hz j).2
      rw [hj] at hc
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hc)
  · push_neg at hLower
    obtain ⟨j, hj⟩ := hLower
    apply hEmpty
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    have hc := ((A.mem_shiftedRect η z).mp hz j).1
    rw [hj] at hc
    exact EReal.coe_ne_top _ (top_le_iff.mp hc)

/-- The Gaussian shell for the population target of variance-normalized observations. -/
theorem gaussianRectangleShift_boundary_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (A : ClosedRectangle d) {η : ℝ} (hη : 0 ≤ η) :
    h.gaussianTarget.real ((A.shiftedRect η).carrier \ (A.shiftedRect (-η)).carrier) ≤
      2 * η * h.gaussianWidth :=
  gaussianRectangleShift_boundary_le_of_unit_diagonal h.gaussianFactor
    (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal]) A hη

/-- The same layer estimate in the probability difference form used by
the self-normalized rectangle sandwich. -/
theorem gaussianRectangleShift_probability_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (A : ClosedRectangle d) {η : ℝ} (hη : 0 ≤ η) :
    h.gaussianTarget.real (A.shiftedRect η).carrier -
      h.gaussianTarget.real (A.shiftedRect (-η)).carrier ≤ 2 * η * h.gaussianWidth := by
  rw [← measureReal_diff (A.shiftedRect_mono (neg_le_self hη))
      (A.shiftedRect (-η)).measurableSet_carrier]
  exact gaussianRectangleShift_boundary_le h A hη

end

end ModerateDeviations
