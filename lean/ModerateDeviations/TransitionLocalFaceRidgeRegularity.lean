import ModerateDeviations.TransitionLocalFaceRidgeDerivative

/-! Residual local regularity from the actual signed coordinate geometry. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

/-- Slack at every retained inequality follows from strict feasibility
and separate witnesses for the retained nonzero inequalities. -/
theorem localFace_finiteRegularity_of_witnesses {m r : ℕ}
    (S : Finset (Fin m)) (u : Fin m → Vector r) (b : Vector m)
    (hInterior : ∃ z, ∀ k ∈ S, faceDot (u k) z < b k)
    (hWitness : ∀ k ∈ S, u k ≠ 0 → ∃ z, (∀ h ∈ S, h ≠ k → faceDot (u h) z ≤ b h)
      ∧ b k < faceDot (u k) z) :
    LocalFiniteThresholdRegularity S u b := by
  obtain ⟨z, hz⟩ := hInterior
  have hZero (k : Fin m) (hk : k ∈ S) (h : u k = 0) : 0 < b k := by
    simpa only [h, faceDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using hz k hk
  intro j hj
  refine ⟨?_, ?_⟩
  · by_cases h : u j = 0
    · exact Or.inr (hZero j hj h).ne'
    · exact Or.inl h
  change ∀ l ∈ S.erase j, _
  intro l hl
  have hls := (Finset.mem_erase.mp hl).2
  have hlj := (Finset.mem_erase.mp hl).1
  by_cases hProj : gaussianNormalProjection (localFiniteThresholdDirection u j) (u l) = 0
  · right
    by_cases huj : u j = 0
    · have hDir : localFiniteThresholdDirection u j = 0 := by simp [localFiniteThresholdDirection, huj]
      have hul : u l = 0 := by
        simpa only [hDir, gaussianNormalProjection, smul_zero, sub_zero] using hProj
      rw [hDir]
      simp only [faceDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      exact (hZero l hls hul).ne'
    · let σ := localFiniteThresholdScale u j
      let D := localFiniteThresholdDirection u j
      let a := faceDot (u l) D * σ⁻¹
      have hσ : 0 < σ := Real.sqrt_pos.mpr (vectorNormSq_pos huj)
      have hN : u l = a • u j := by
        have h := sub_eq_zero.mp hProj
        change u l = faceDot (u l) D • (σ⁻¹ • u j) at h
        simpa only [smul_smul] using h
      intro hCoincide
      have hB : b l = a * b j := by
        have h := sub_eq_zero.mp hCoincide
        change b l = (b j / σ) * faceDot (u l) D at h
        rw [h]
        dsimp only [a]
        ring
      have hSlack (x : Vector r) : b l - faceDot (u l) x = a * (b j - faceDot (u j) x) := by
        rw [hB, hN, threshold_faceDot_smul_left]
        ring
      have hL : 0 < a * (b j - faceDot (u j) z) := hSlack z ▸ sub_pos.mpr (hz l hls)
      have hA : 0 < a := (mul_pos_iff.mp hL).resolve_right (fun h => (not_lt_of_ge
        (sub_pos.mpr (hz j hj)).le) h.2) |>.1
      have hul : u l ≠ 0 := by rw [hN]; exact smul_ne_zero hA.ne' huj
      obtain ⟨y, hy, hyL⟩ := hWitness l hls hul
      have hPos : 0 ≤ a * (b j - faceDot (u j) y) :=
        mul_nonneg hA.le (sub_nonneg.mpr (hy j hj (Ne.symm hlj)))
      rw [← hSlack] at hPos
      exact (not_lt_of_ge hPos) (sub_neg.mpr hyL)
  · exact Or.inl hProj

private theorem localFace_faceDot_add_left {r : ℕ} (u v z : Vector r) :
    faceDot (u + v) z = faceDot u z + faceDot v z := by
  rw [faceDot_comm (u + v), threshold_faceDot_add_right, faceDot_comm z u, faceDot_comm z v]

/-- A point on both supporting planes is unchanged by the actual
two-normal section map. -/
theorem localFace_gaussianPairBase_fixed {m r : ℕ}
    (u : Fin m → Vector r) (b : Vector m) (j l : Fin m) (z : Vector r)
    (hu : vectorNormSq (u j) = 1) (hv : vectorNormSq (u l) = 1)
    (hj : faceDot (u j) z = b j) (hl : faceDot (u l) z = b l) :
    gaussianPairBase u b j l z = z := by
  let e := thresholdPairBisector u j l
  let f := thresholdPairDifference u j l
  have hE : faceDot e z = thresholdPairFirstLevel u b j l := by
    change faceDot (‖projectionEuclideanVector (u j) + projectionEuclideanVector (u l)‖⁻¹ •
      (u j + u l)) z = _
    rw [threshold_faceDot_smul_left, localFace_faceDot_add_left, hj, hl, thresholdPairFirstLevel]
    ring
  have hF : faceDot f z = thresholdPairSecondLevel u b j l := by
    change faceDot (‖projectionEuclideanVector (u j) - projectionEuclideanVector (u l)‖⁻¹ •
      (u j - u l)) z = _
    rw [threshold_faceDot_smul_left, threshold_faceDot_sub_left, hj, hl, thresholdPairSecondLevel]
    ring
  rw [gaussianPairBase, gaussianPairSectionPoint_orthogonal_formula _ _
    (thresholdPair_frame_orthogonal u j l hu hv)]
  change thresholdPairFirstLevel u b j l • e + thresholdPairSecondLevel u b j l • f +
    z - faceDot e z • e - faceDot f z • f = z
  rw [hE, hF]
  abel

/-- Projecting out the orthonormal pair kills every linear combination
of the two selected directions. -/
theorem localFace_hardPairResidualNormal_span_zero {r : ℕ} (e f : Vector r)
    (he : vectorNormSq e = 1) (hf : vectorNormSq f = 1) (hef : faceDot e f = 0)
    (a d : ℝ) : hardPairResidualNormal e f (a • e + d • f) = 0 := by
  have hEE : faceDot e e = 1 := by simpa only [faceDot, vectorNormSq, pow_two] using he
  have hFF : faceDot f f = 1 := by simpa only [faceDot, vectorNormSq, pow_two] using hf
  have hFE : faceDot f e = 0 := (faceDot_comm f e).trans hef
  rw [hardPairResidualNormal_eq_sub _ _ _ hef]
  simp only [localFace_faceDot_add_left, threshold_faceDot_smul_left, hEE, hFF, hFE, hef, mul_one,
    mul_zero, add_zero, zero_add]
  abel

set_option maxHeartbeats 650000 in
/-- The conditioned residual rectangle for a compatible pair has the
local regularity needed to differentiate its actual Gaussian law again. -/
theorem localFace_coordinate_pair_residualRegularity {d m r : ℕ}
    (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ) (b : Vector m)
    (honto : Function.Surjective (fun z : Vector r => fun j => faceDot (U j) z))
    (hUnit : ∀ k, vectorNormSq (U k) = 1) (hs : ∀ k, |s k| = 1)
    (hi : Function.Injective (fun k => (i k, s k))) (hb : ∀ k, 0 < b k)
    (j l : Fin m) (hij : i j ≠ i l) :
    let u := fun k => s k • U (i k)
    let e := thresholdPairBisector u j l
    let f := thresholdPairDifference u j l
    LocalFiniteThresholdRegularity ((Finset.univ.erase j).erase l)
      (hardPairResidualNormals u e f)
      (hardPairResidualLevels u b e f (thresholdPairFirstLevel u b j l) (thresholdPairSecondLevel u b j l)) := by
  intro u e f
  let S := (Finset.univ.erase j).erase l
  let a := thresholdPairFirstLevel u b j l
  let c := thresholdPairSecondLevel u b j l
  let V := hardPairResidualNormals u e f
  let B := hardPairResidualLevels u b e f a c
  have hu (k : Fin m) : vectorNormSq (u k) = 1 := by
    change vectorNormSq (s k • U (i k)) = 1
    simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change s k ^ 2 * vectorNormSq (U (i k)) = 1
    rw [hUnit, ← sq_abs, hs, one_pow, mul_one]
  have hOp (k t : Fin m) (hkt : k ≠ t) (h : i k = i t) : s k = -s t := by
    rcases abs_eq_abs.mp ((hs k).trans (hs t).symm) with he | he
    · exact False.elim (hkt (hi (Prod.ext h he)))
    · exact he
  have hUOp (k t : Fin m) (hkt : k ≠ t) (h : i k = i t) : u k = -u t := by
    change s k • U (i k) = -(s t • U (i t))
    rw [hOp k t hkt h, h, neg_smul]
  have hProjPair (h : u j = u l ∨ u j = -u l) : False := by
    obtain ⟨z, hz⟩ := honto (Pi.single (i j) 1)
    have hzj : faceDot (U (i j)) z = 1 := by
      simpa only [Pi.single_eq_same] using congrFun hz (i j)
    have hzl : faceDot (U (i l)) z = 0 := by
      simpa only [Pi.single_eq_of_ne (Ne.symm hij)] using congrFun hz (i l)
    have hej : faceDot (u j) z = s j := by
      rw [show u j = s j • U (i j) from rfl, threshold_faceDot_smul_left, hzj, mul_one]
    have hel : faceDot (u l) z = 0 := by
      rw [show u l = s l • U (i l) from rfl, threshold_faceDot_smul_left, hzl, mul_zero]
    have hs0 : s j ≠ 0 := by
      intro h0
      simpa [h0] using hs j
    rcases h with h | h
    · exact hs0 (hej.symm.trans (h ▸ hel))
    · rw [h, show (-u l) = (-1 : ℝ) • u l by simp, threshold_faceDot_smul_left, hel, mul_zero] at hej
      exact hs0 hej.symm
  have hp : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0 := by
    intro h
    apply hProjPair
    right
    ext k
    have hAt := congrArg (fun z : EuclideanSpace ℝ (Fin r) => z k) h
    change u j k + u l k = 0 at hAt
    change u j k = -u l k
    linarith
  have hm : projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0 := by
    intro h
    apply hProjPair
    left
    ext k
    exact congrArg (fun z : EuclideanSpace ℝ (Fin r) => z k) (sub_eq_zero.mp h)
  have he : vectorNormSq e = 1 := thresholdPairBisector_unit u j l hp
  have hf : vectorNormSq f = 1 := thresholdPairDifference_unit u j l hm
  have hef : faceDot e f = 0 := thresholdPair_frame_orthogonal u j l (hu j) (hu l)
  have hMem (k : Fin m) (hk : k ∈ S) : k ≠ j ∧ k ≠ l :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
  have hFace (z : Vector r) (k : Fin m) :
      faceDot (u k) z = s k * faceDot (U (i k)) z := threshold_faceDot_smul_left _ _ _
  have hSections (w : Vector d) :
      ∃ z, faceDot (u j) z = b j ∧ faceDot (u l) z = b l ∧
        ∀ k, i k ≠ i j → i k ≠ i l → faceDot (u k) z = s k * w (i k) := by
    let w' (k : Fin d) := if k = i j then s j * b j
      else if k = i l then s l * b l else w k
    obtain ⟨z, hz⟩ := honto w'
    have hv (k : Fin m) : faceDot (U (i k)) z = w' (i k) := congrFun hz (i k)
    have hSq (k : Fin m) : s k * s k = 1 := by rw [← pow_two, ← sq_abs, hs, one_pow]
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [hFace, hv, show w' (i j) = s j * b j by simp [w'], ← mul_assoc, hSq, one_mul]
    · rw [hFace, hv, show w' (i l) = s l * b l by simp [w', Ne.symm hij], ← mul_assoc, hSq, one_mul]
    · intro k h₁ h₂
      rw [hFace, hv, show w' (i k) = w (i k) by simp [w', h₁, h₂]]
  have hSlack (z : Vector r) (hjz : faceDot (u j) z = b j) (hlz : faceDot (u l) z = b l)
      (k : Fin m) : faceDot (V k) z - B k = faceDot (u k) z - b k := by
    have hFix := localFace_gaussianPairBase_fixed u b j l z (hu j) (hu l) hjz hlz
    have hDot := gaussianPairSectionPoint_faceDot_residual e f (u k) a c z hef
    change faceDot (u k) (gaussianPairBase u b j l z) =
      a * faceDot (u k) e + c * faceDot (u k) f + faceDot (V k) z at hDot
    rw [hFix] at hDot
    change faceDot (V k) z - (b k - a * faceDot (u k) e - c * faceDot (u k) f) =
      faceDot (u k) z - b k
    linarith only [hDot]
  have hBoundSelected (z : Vector r) (hjz : faceDot (u j) z = b j) (hlz : faceDot (u l) z = b l)
      (k : Fin m) (hk : k ∈ S) (h : i k = i j ∨ i k = i l) : faceDot (u k) z < b k := by
    rcases h with h | h
    · rw [hUOp k j (hMem k hk).1 h, show (-u j) = (-1 : ℝ) • u j by simp,
        threshold_faceDot_smul_left, hjz]
      linarith only [hb j, hb k]
    · rw [hUOp k l (hMem k hk).2 h, show (-u l) = (-1 : ℝ) • u l by simp,
        threshold_faceDot_smul_left, hlz]
      linarith only [hb l, hb k]
  have hResidualNonzero (k : Fin m) (hk : k ∈ S) (hv : V k ≠ 0) :
      i k ≠ i j ∧ i k ≠ i l := by
    constructor
    · intro h
      apply hv
      change hardPairResidualNormal e f (u k) = 0
      rw [hUOp k j (hMem k hk).1 h, thresholdPair_left_expansion u j l hp hm]
      rw [neg_add, ← neg_smul, ← neg_smul]
      exact localFace_hardPairResidualNormal_span_zero e f he hf hef _ _
    · intro h
      apply hv
      change hardPairResidualNormal e f (u k) = 0
      rw [hUOp k l (hMem k hk).2 h, thresholdPair_right_expansion u j l hp hm]
      rw [neg_sub, sub_eq_add_neg, ← neg_smul, add_comm]
      exact localFace_hardPairResidualNormal_span_zero e f he hf hef _ _
  apply localFace_finiteRegularity_of_witnesses S V B
  · obtain ⟨z, hjz, hlz, hFree⟩ := hSections 0
    refine ⟨z, ?_⟩
    intro k hk
    have h := hSlack z hjz hlz k
    have hOrig : faceDot (u k) z < b k := by
      by_cases hs' : i k = i j ∨ i k = i l
      · exact hBoundSelected z hjz hlz k hk hs'
      · rw [hFree k (fun h => hs' (Or.inl h)) (fun h => hs' (Or.inr h)), Pi.zero_apply, mul_zero]
        exact hb k
    linarith only [h, hOrig]
  · intro k hk hv
    obtain ⟨h₁, h₂⟩ := hResidualNonzero k hk hv
    let w : Vector d := Pi.single (i k) (s k * (b k + 1))
    obtain ⟨z, hjz, hlz, hFree⟩ := hSections w
    have hSq : s k * s k = 1 := by rw [← pow_two, ← sq_abs, hs, one_pow]
    refine ⟨z, ?_, ?_⟩
    · intro t ht htk
      have h := hSlack z hjz hlz t
      have hOrig : faceDot (u t) z ≤ b t := by
        by_cases hs' : i t = i j ∨ i t = i l
        · exact (hBoundSelected z hjz hlz t ht hs').le
        · rw [hFree t (fun h => hs' (Or.inl h)) (fun h => hs' (Or.inr h))]
          by_cases hEq : i t = i k
          · rw [show w (i t) = s k * (b k + 1) by simp [w, hEq], hOp t k htk hEq,
              ← mul_assoc, neg_mul, hSq, neg_one_mul]
            linarith only [hb t, hb k]
          · rw [show w (i t) = 0 by simp [w, Pi.single_eq_of_ne hEq], mul_zero]
            exact (hb t).le
      linarith only [h, hOrig]
    · have h := hSlack z hjz hlz k
      rw [hFree k h₁ h₂, show w (i k) = s k * (b k + 1) by simp [w], ← mul_assoc, hSq, one_mul] at h
      linarith only [h]

/-- Every nonparallel signed coordinate pair satisfies the genuine
double-residual regularity, without exceptional thresholds. -/
theorem localFace_signed_pairResidualRegularity {d m r : ℕ}
    (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ) (b : Vector m)
    (honto : Function.Surjective (fun z : Vector r => fun j => faceDot (U j) z))
    (hUnit : ∀ k, vectorNormSq (U k) = 1) (hs : ∀ k, |s k| = 1)
    (hi : Function.Injective (fun k => (i k, s k))) (hb : ∀ k, 0 < b k) :
    LocalFacePairResidualRegularity (fun k => s k • U (i k)) b := by
  intro j l hp hm
  apply localFace_coordinate_pair_residualRegularity U i s b honto hUnit hs hi hb j l
  intro h
  let u := fun k => s k • U (i k)
  change projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0 at hp
  change projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0 at hm
  rcases abs_eq_abs.mp ((hs j).trans (hs l).symm) with hEq | hOpp
  · have he : u j = u l := by
      change s j • U (i j) = s l • U (i l)
      rw [h, hEq]
    exact hm (by rw [he, sub_self])
  · have he : u j = -u l := by
      change s j • U (i j) = -(s l • U (i l))
      rw [h, hOpp, neg_smul]
    apply hp
    rw [he]
    ext k
    change -(u l k) + u l k = 0
    exact neg_add_cancel _

end

end ModerateDeviations
