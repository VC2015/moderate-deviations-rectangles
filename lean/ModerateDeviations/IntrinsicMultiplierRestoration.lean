import ModerateDeviations.Boundary
import ModerateDeviations.BoundedRelative
import ModerateDeviations.IntrinsicMultiplierClustering
import ModerateDeviations.OppositeGaussianCoupling

/-! Restore discarded signed coordinates of fixed-sample Gaussian multipliers. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The retained population coordinates, enumerated once for all blocks. -/
def signedRetainedSelect {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Fin d → E} {τ : ℝ} (reps : SignedRepresentatives g τ) :
    Fin (Fintype.card {j // j ∈ reps.retained}) → Fin d :=
  fun l => ((Fintype.equivFin {j // j ∈ reps.retained}).symm l).val

/-- The original coordinate's representative index in the retained array. -/
def signedRetainedIndex {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Fin d → E} {τ : ℝ} (reps : SignedRepresentatives g τ) (j : Fin d) :
    Fin (Fintype.card {l // l ∈ reps.retained}) :=
  Fintype.equivFin {l // l ∈ reps.retained} (reps.representative j)

/-- Enumerating a representative and selecting its original coordinate cancel. -/
theorem signedRetainedSelect_index {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Fin d → E} {τ : ℝ} (reps : SignedRepresentatives g τ) (j : Fin d) :
    signedRetainedSelect reps (signedRetainedIndex reps j) = (reps.representative j).val := by
  simp only [signedRetainedSelect, signedRetainedIndex, Equiv.symm_apply_apply]

/-- Evaluate only the retained coordinates using the original Gaussian noise. -/
def retainedGaussianCoordinates {n d m : ℕ} (select : Fin m → Fin d)
    (F : Matrix (Fin d) (Fin n) ℝ) (e : Vector n) : Vector m :=
  fun l => F.mulVec e (select l)

private theorem signedRestoration_shift_add {d : ℕ} (A : ClosedRectangle d)
    {x y : Vector d} {a b : ℝ} (hDistance : ∀ j, |x j - y j| ≤ b)
    (hx : x ∈ (A.shiftedRect a).carrier) : y ∈ (A.shiftedRect (a + b)).carrier := by
  rw [A.mem_shiftedRect] at hx ⊢
  intro j
  have hj := abs_le.mp (hDistance j)
  exact ⟨(hx j).1.trans (EReal.coe_le_coe_iff.mpr (by linarith [hj.2])),
    (EReal.coe_le_coe_iff.mpr (by linarith [hj.1])).trans (hx j).2⟩

private theorem signedRestoration_probability_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {bad L U E : Set Ω}
    (hLower : L \ bad ⊆ E) (hUpper : E ⊆ U ∪ bad) :
    μ.real L - μ.real bad ≤ μ.real E ∧ μ.real E ≤ μ.real U + μ.real bad := by
  have hL : L ⊆ E ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    · exact Or.inl (hLower ⟨hx, hb⟩)
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono hL).trans (measureReal_union_le _ _)),
    (measureReal_mono hUpper).trans (measureReal_union_le _ _)⟩

private def signedExpandedFactor {n d m : ℕ} (select : Fin m → Fin d)
    (rep : Fin d → Fin m) (negative : Fin d → Bool) (F : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ := fun j i => representativeValue (negative j) (F (select (rep j)) i)

private theorem signedExpandedFactor_mulVec {n d m : ℕ} (select : Fin m → Fin d)
    (rep : Fin d → Fin m) (negative : Fin d → Bool) (F : Matrix (Fin d) (Fin n) ℝ)
    (z : Vector n) : (signedExpandedFactor select rep negative F).mulVec z =
      signedExpandNetVector rep negative (retainedGaussianCoordinates select F z) := by
  funext j
  cases h : negative j <;> simp only [signedExpandedFactor, signedExpandNetVector, retainedGaussianCoordinates,
    Matrix.mulVec, dotProduct, h, representativeValue, Bool.false_eq_true, if_false, if_true,
    neg_mul, Finset.sum_neg_distrib]

private theorem signedExpandedFactor_row_difference_sq {n d m : ℕ} (select : Fin m → Fin d)
    (rep : Fin d → Fin m) (negative : Fin d → Bool) (F : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    (∑ i, (F j i - signedExpandedFactor select rep negative F j i) ^ 2) =
      ‖clusterGaussianRow F j - representativeValue (negative j) (clusterGaussianRow F (select (rep j)))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  cases h : negative j <;> simp only [signedExpandedFactor, h, representativeValue,
    Bool.false_eq_true, if_false, if_true, clusterGaussianRow, WithLp.equiv_symm_pi_apply,
    PiLp.sub_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]

/-- The original and signed-expanded vectors use the same standard Gaussian
draw in each block. This tail bound uses a finite union over the coordinates. -/
theorem replicated_signedRepresentative_coupling_tail {n d m : ℕ} (k : ℕ)
    (select : Fin m → Fin d) (rep : Fin d → Fin m) (negative : Fin d → Bool)
    (F : Matrix (Fin d) (Fin n) ℝ) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hRows : ∀ j, ‖clusterGaussianRow F j -
      representativeValue (negative j) (clusterGaussianRow F (select (rep j)))‖ ≤ τ) :
    (copyMeasure k (standardGaussian n)).real {e | ∃ r,
      τ * Real.sqrt (2 * s) < ‖F.mulVec (e r) -
        signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖} ≤
      2 * (k : ℝ) * (d : ℝ) * Real.exp (-s) := by
  have hSq (j : Fin d) : (∑ i, (F j i - signedExpandedFactor select rep negative F j i) ^ 2) ≤ τ ^ 2 := by
    rw [signedExpandedFactor_row_difference_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hRows j) 2
  simpa only [signedExpandedFactor_mulVec] using
    replicated_gaussian_factor_coupling_tail k F (signedExpandedFactor select rep negative F) hτ hs hSq

/-- The additive comparison of all retained product rectangles, on the actual
fixed-sample and population Gaussian laws. -/
def RetainedReplicaComparison {n d m : ℕ} (k : ℕ) (select : Fin m → Fin d)
    (F : Matrix (Fin d) (Fin n) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) : Prop :=
  ∀ A : Rect m,
    |(copyMeasure k (standardGaussian n)).real
      {e | ∀ r, retainedGaussianCoordinates select F (e r) ∈ A.carrier} -
    (copyMeasure k (standardGaussian d)).real
      {e | ∀ r, retainedGaussianCoordinates select P (e r) ∈ A.carrier}| ≤ δ

private theorem signedRestoration_shiftedPopulation_probability
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hk : 0 < k)
    (A : ClosedRectangle d) (t : ℝ) :
    (copyMeasure k (standardGaussian d)).real {e | ∀ r, h.gaussianFactor.mulVec (e r) ∈ (A.shiftedRect t).carrier} =
      (observations_copyArray (k := k) h hk).gaussianTarget.real
        ((copyRectangle (k := k) A).shiftedRect t).carrier := by
  obtain ⟨Q, hQ⟩ := A.exists_carrier_eq_shiftedRect h.dimension t
  have hCopy : (copyRectangle (k := k) Q).carrier = ((copyRectangle (k := k) A).shiftedRect t).carrier := by
    ext z
    rw [mem_copyRectangle, (copyRectangle (k := k) A).mem_shiftedRect]
    simp_rw [hQ, A.mem_shiftedRect]
    constructor
    · intro hz i
      obtain ⟨⟨r, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective i
      simpa only [copyRectangle, Equiv.symm_apply_apply] using hz r j
    · intro hz r j
      simpa only [copyRectangle, Equiv.symm_apply_apply] using hz (finProdFinEquiv (r, j))
  have hm : Measurable h.gaussianFactor.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  have hGaussian : (standardGaussian d).real (h.gaussianFactor.mulVec ⁻¹' Q.carrier)ᶜ =
      gaussianExitProbability h.gaussianTarget Q := by
    change (standardGaussian d).real (h.gaussianFactor.mulVec ⁻¹' Q.carrier)ᶜ =
      ((standardGaussian d).map h.gaussianFactor.mulVec).real Q.carrierᶜ
    simp only [Measure.real, Measure.map_apply hm Q.measurableSet_carrier.compl, Set.preimage_compl]
  rw [← hQ, ← hCopy, copy_survival_probability k (standardGaussian d) hm Q.measurableSet_carrier,
    hGaussian, gaussianTarget_copyArray_survival h hk Q]

/-- Restore signed coordinates from a retained comparison and coupling tails
for the sample and population Gaussian draws. -/
theorem Observations.signedRestoration_additive_of_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hk : 0 < k)
    (F : Matrix (Fin d) (Fin n) ℝ) (select : Fin m → Fin d) (rep : Fin d → Fin m)
    (negative : Fin d → Bool) (A : ClosedRectangle d) {ηS ηG bS bG δ : ℝ}
    (hηS : 0 ≤ ηS) (hηG : 0 ≤ ηG)
    (hBadS : (copyMeasure k (standardGaussian n)).real {e | ∃ r, ηS < ‖F.mulVec (e r) -
      signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖} ≤ bS)
    (hBadG : (copyMeasure k (standardGaussian d)).real {e | ∃ r, ηG < ‖h.gaussianFactor.mulVec (e r) -
      signedExpandNetVector rep negative (retainedGaussianCoordinates select h.gaussianFactor (e r))‖} ≤ bG)
    (hComparison : RetainedReplicaComparison k select F h.gaussianFactor δ) :
    let η := ηS + ηG
    |(copyMeasure k (standardGaussian n)).real {e | ∀ r, F.mulVec (e r) ∈ A.carrier} -
      (observations_copyArray (k := k) h hk).gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤
      δ + bS + bG + 2 * η * (observations_copyArray (k := k) h hk).gaussianWidth := by
  let P := h.gaussianFactor
  let νS := copyMeasure k (standardGaussian n)
  let νG := copyMeasure k (standardGaussian d)
  let η := ηS + ηG
  let hRep := observations_copyArray (k := k) h hk
  let Q := copyRectangle (k := k) A
  let N (t : ℝ) := signedNetPreimageRect rep negative (A.shiftedRect t)
  let S (t : ℝ) : Set (Fin k → Vector n) := {e | ∀ r, retainedGaussianCoordinates select F (e r) ∈ (N t).carrier}
  let G (t : ℝ) : Set (Fin k → Vector d) := {e | ∀ r, retainedGaussianCoordinates select P (e r) ∈ (N t).carrier}
  let Gfull (t : ℝ) : Set (Fin k → Vector d) := {e | ∀ r, P.mulVec (e r) ∈ (A.shiftedRect t).carrier}
  let accept : Set (Fin k → Vector n) := {e | ∀ r, F.mulVec (e r) ∈ A.carrier}
  let badS : Set (Fin k → Vector n) := {e | ∃ r, ηS < ‖F.mulVec (e r) -
    signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r))‖}
  let badG : Set (Fin k → Vector d) := {e | ∃ r, ηG < ‖P.mulVec (e r) -
    signedExpandNetVector rep negative (retainedGaussianCoordinates select P (e r))‖}
  change νS.real badS ≤ bS at hBadS
  change νG.real badG ≤ bG at hBadG
  have hCoord {l : ℕ} (H : Matrix (Fin d) (Fin l) ℝ) (z : Vector l) {t : ℝ}
      (ht : ‖H.mulVec z - signedExpandNetVector rep negative (retainedGaussianCoordinates select H z)‖ ≤ t)
      (j : Fin d) : |H.mulVec z j - signedExpandNetVector rep negative (retainedGaussianCoordinates select H z) j| ≤ t :=
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      norm_le_pi_norm (H.mulVec z - signedExpandNetVector rep negative (retainedGaussianCoordinates select H z)) j :
      |H.mulVec z j - signedExpandNetVector rep negative (retainedGaussianCoordinates select H z) j| ≤ _).trans ht
  have hMoveS (e : Fin k → Vector n) (he : e ∉ badS) (r : Fin k) (j : Fin d) :
      |F.mulVec (e r) j - signedExpandNetVector rep negative (retainedGaussianCoordinates select F (e r)) j| ≤ ηS :=
    hCoord F (e r) (le_of_not_gt (fun hz => he ⟨r, hz⟩)) j
  have hMoveG (e : Fin k → Vector d) (he : e ∉ badG) (r : Fin k) (j : Fin d) :
      |P.mulVec (e r) j - signedExpandNetVector rep negative (retainedGaussianCoordinates select P (e r)) j| ≤ ηG :=
    hCoord P (e r) (le_of_not_gt (fun hz => he ⟨r, hz⟩)) j
  have hLowerS : S (-ηS) \ badS ⊆ accept := fun e he r =>
    (signedNet_rectangle_sandwich rep negative A (hMoveS e he.2 r)).1 (he.1 r)
  have hUpperS : accept ⊆ S ηS ∪ badS := by
    intro e he
    by_cases hb : e ∈ badS
    · exact Or.inr hb
    · exact Or.inl (fun r => (signedNet_rectangle_sandwich rep negative A (hMoveS e hb r)).2 (he r))
  have hLowerG : Gfull (-η) \ badG ⊆ G (-ηS) := by
    intro e he r
    apply (mem_signedNetPreimageRect_iff _ _ _ _).mpr
    have hShift := signedRestoration_shift_add A (a := -η) (b := ηG) (hMoveG e he.2 r) (he.1 r)
    rw [show -η + ηG = -ηS by dsimp only [η]; ring] at hShift
    exact hShift
  have hUpperG : G ηS ⊆ Gfull η ∪ badG := by
    intro e he
    by_cases hb : e ∈ badG
    · exact Or.inr hb
    · apply Or.inl
      intro r
      have hAt := (mem_signedNetPreimageRect_iff _ _ _ _).mp (he r)
      apply signedRestoration_shift_add A (a := ηS) (b := ηG) ?_ hAt
      intro j
      rw [abs_sub_comm]
      exact hMoveG e hb r j
  have hSandwichS := signedRestoration_probability_bounds νS hLowerS hUpperS
  have hSandwichGl := (signedRestoration_probability_bounds νG (U := G (-ηS))
    hLowerG (fun _ hz => Or.inl hz)).1
  have hSandwichGu := (signedRestoration_probability_bounds νG (L := G ηS)
    (fun _ hz => hz.1) hUpperG).2
  have hComparisonAt (t : ℝ) : |νS.real (S t) - νG.real (G t)| ≤ δ := hComparison (N t)
  have hPopulation (t : ℝ) : νG.real (Gfull t) = hRep.gaussianTarget.real (Q.shiftedRect t).carrier :=
    signedRestoration_shiftedPopulation_probability h hk A t
  rw [hPopulation] at hSandwichGl hSandwichGu
  have hη : 0 ≤ η := add_nonneg hηS hηG
  have hShell := gaussianRectangleShift_probability_sub_le hRep Q hη
  have hShiftLower : hRep.gaussianTarget.real (Q.shiftedRect (-η)).carrier ≤ hRep.gaussianTarget.real Q.carrier :=
    measureReal_mono (fun z hz => Q.mem_of_mem_contracted (fun j => by simpa using hη) hz)
  have hShiftUpper : hRep.gaussianTarget.real Q.carrier ≤ hRep.gaussianTarget.real (Q.shiftedRect η).carrier :=
    measureReal_mono (fun z hz => Q.mem_expanded_of_mem (fun j => by simpa using hη) hz)
  change |νS.real accept - hRep.gaussianTarget.real Q.carrier| ≤
    δ + bS + bG + 2 * η * hRep.gaussianWidth
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hSandwichS.1, hSandwichGl, (abs_le.mp (hComparisonAt (-ηS))).1,
      hShell, hShiftUpper, hBadS, hBadG]
  · linarith only [hSandwichS.2, hSandwichGu, (abs_le.mp (hComparisonAt ηS)).2,
      hShell, hShiftLower, hBadS, hBadG]

/-- Restore every signed coordinate in every block at the price of the two
Gaussian coupling exceptions and one population shell. -/
theorem Observations.signedRestoration_additive_of_retained_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hk : 0 < k)
    (F : Matrix (Fin d) (Fin n) ℝ) (select : Fin m → Fin d) (rep : Fin d → Fin m)
    (negative : Fin d → Bool) (A : ClosedRectangle d) {τS τG s δ : ℝ}
    (hτS : 0 ≤ τS) (hτG : 0 ≤ τG) (hs : 0 ≤ s)
    (hRowsS : ∀ j, ‖clusterGaussianRow F j -
      representativeValue (negative j) (clusterGaussianRow F (select (rep j)))‖ ≤ τS)
    (hRowsG : ∀ j, ‖clusterGaussianRow h.gaussianFactor j -
      representativeValue (negative j) (clusterGaussianRow h.gaussianFactor (select (rep j)))‖ ≤ τG)
    (hComparison : RetainedReplicaComparison k select F h.gaussianFactor δ) :
    let η := τS * Real.sqrt (2 * s) + τG * Real.sqrt (2 * s)
    |(copyMeasure k (standardGaussian n)).real {e | ∀ r, F.mulVec (e r) ∈ A.carrier} -
      (observations_copyArray (k := k) h hk).gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤
      δ + 4 * (k : ℝ) * (d : ℝ) * Real.exp (-s) +
        2 * η * (observations_copyArray (k := k) h hk).gaussianWidth := by
  have hRestore := h.signedRestoration_additive_of_coupling hk F select rep negative A
    (mul_nonneg hτS (Real.sqrt_nonneg (2 * s))) (mul_nonneg hτG (Real.sqrt_nonneg (2 * s)))
    (replicated_signedRepresentative_coupling_tail k select rep negative F hτS hs hRowsS)
    (replicated_signedRepresentative_coupling_tail k select rep negative h.gaussianFactor hτG hs hRowsG)
    hComparison
  simpa only [show δ + 2 * (k : ℝ) * (d : ℝ) * Real.exp (-s) +
      2 * (k : ℝ) * (d : ℝ) * Real.exp (-s) = δ + 4 * (k : ℝ) * (d : ℝ) * Real.exp (-s) by ring]
    using hRestore

/-- An additive bound on the replicated rectangles transfers to relative
accuracy for the actual raw or centered multiplier law. -/
theorem Observations.multiplier_relative_of_replicated_rectangle_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (sample : Fin n → Vector d) (centered : Bool) {η ε α : ℝ}
    (hη : 0 ≤ η) (hα : 0 < α) (A : ClosedRectangle d)
    (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hAdd : let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      ∀ hk : 0 < k,
        |(copyMeasure k (standardGaussian n)).real
            {e | ∀ r, (multiplierCoefficients centered false sample).mulVec (e r) ∈ A.carrier} -
          (observations_copyArray (k := k) h hk).gaussianTarget.real (copyRectangle (k := k) A).carrier| ≤
          ε + 2 * η * (observations_copyArray (k := k) h hk).gaussianWidth)
    (hSmall : ε + 2 * η * tailAdjustedWidth h.gaussianWidth α ≤ 1 / 8) :
    |gaussianExitProbability (multiplierLaw centered false sample) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (ε + 2 * η * tailAdjustedWidth h.gaussianWidth α) := by
  let p := gaussianExitProbability h.gaussianTarget A
  let k := replicationCount p
  let F := multiplierCoefficients centered false sample
  have hp : 0 < p := hα.trans_le hEligible
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hk : 0 < k := replicationCount_pos hp hp₁
  let hRep := observations_copyArray (k := k) h hk
  have hAdd := hAdd hk
  have hWidth : hRep.gaussianWidth ≤ tailAdjustedWidth h.gaussianWidth α := by
    have hLog : Real.log (k : ℝ) ≤ Real.log (1 / α) := Real.log_le_log (Nat.cast_pos.mpr hk)
      (replicationCount_le_inv hα hEligible hp₁)
    exact (gaussianWidth_copyArray_le h hk).trans (add_le_add_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog (by norm_num))) _)
  have hf : Measurable F.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  have hFExit : (standardGaussian n).real (F.mulVec ⁻¹' A.carrier)ᶜ =
      gaussianExitProbability (multiplierLaw centered false sample) A := by
    change (standardGaussian n).real (F.mulVec ⁻¹' A.carrier)ᶜ =
      ((standardGaussian n).map F.mulVec).real A.carrierᶜ
    simp only [Measure.real, Measure.map_apply hf A.measurableSet_carrier.compl, Set.preimage_compl]
  rw [copy_survival_probability k (standardGaussian n) hf A.measurableSet_carrier,
    hFExit, gaussianTarget_copyArray_survival h hk A] at hAdd
  refine root hp hp₁ measureReal_nonneg measureReal_le_one hSmall ?_
  exact hAdd.trans (add_le_add_left (mul_le_mul_of_nonneg_left hWidth (by positivity : 0 ≤ 2 * η)) _)

/-- The retained comparison extends to the actual raw or centered multiplier
law on a fixed sample. The finite-union coupling cost is explicit. -/
theorem Observations.multiplier_relative_of_signedRepresentatives
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (sample : Fin n → Vector d) (centered : Bool) {τS τG s δ α : ℝ}
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τG)
    (hτS : 0 ≤ τS) (hτG : 0 ≤ τG) (hs : 0 ≤ s) (hα : 0 < α)
    (hRows : ∀ j, ‖clusterGaussianRow (multiplierCoefficients centered false sample) j -
      representativeValue (reps.negative j)
        (clusterGaussianRow (multiplierCoefficients centered false sample) (reps.representative j).val)‖ ≤ τS)
    (A : ClosedRectangle d) (hEligible : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hComparison : RetainedReplicaComparison (replicationCount (gaussianExitProbability h.gaussianTarget A))
      (signedRetainedSelect reps) (multiplierCoefficients centered false sample) h.gaussianFactor δ)
    (hSmall :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      let η := τS * Real.sqrt (2 * s) + τG * Real.sqrt (2 * s)
      δ + 4 * (k : ℝ) * (d : ℝ) * Real.exp (-s) + 2 * η * tailAdjustedWidth h.gaussianWidth α ≤ 1 / 8) :
    let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
    let η := τS * Real.sqrt (2 * s) + τG * Real.sqrt (2 * s)
    |gaussianExitProbability (multiplierLaw centered false sample) A /
      gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (δ + 4 * (k : ℝ) * (d : ℝ) * Real.exp (-s) + 2 * η * tailAdjustedWidth h.gaussianWidth α) := by
  let η := τS * Real.sqrt (2 * s) + τG * Real.sqrt (2 * s)
  have hη : 0 ≤ η := add_nonneg (mul_nonneg hτS (Real.sqrt_nonneg _)) (mul_nonneg hτG (Real.sqrt_nonneg _))
  refine h.multiplier_relative_of_replicated_rectangle_bound sample centered hη hα A hEligible ?_ hSmall
  intro k hk
  exact h.signedRestoration_additive_of_retained_comparison hk (multiplierCoefficients centered false sample)
    (signedRetainedSelect reps) (signedRetainedIndex reps) reps.negative A hτS hτG hs
    (fun j => by simpa only [signedRetainedSelect_index] using hRows j)
    (fun j => by simpa only [signedRetainedSelect_index] using reps.close j) hComparison

end

end ModerateDeviations
