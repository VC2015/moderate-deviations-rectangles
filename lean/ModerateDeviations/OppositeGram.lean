import ModerateDeviations.OppositeCorrection
import ModerateDeviations.OppositePairs
import ModerateDeviations.SignedContrasts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The corrected Gram matrix for the disjoint pairs of Appendix B. -/

namespace ModerateDeviations

open scoped BigOperators InnerProductSpace

noncomputable section

/-- Correct all the disjoint pairs at once, retaining the empirical vector
with the smaller index, and leaving unmatched vectors fixed. -/
theorem exists_nearlyOpposite_gram_correction {ι E F : Type*} [LinearOrder ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (population : ι → E) (empirical : ι → F) {c ε : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hPopulation : ∀ i, ‖population i‖ = 1) (hEmpirical : ∀ i, ‖empirical i‖ = 1)
    (hGap : ∀ i j, i ≠ j → ⟪population i, population j⟫_ℝ ≤ 1 - c)
    (hPerp : ∀ i, ∃ z : F, ‖z‖ = 1 ∧ ⟪empirical i, z⟫_ℝ = 0)
    (hChord : ∀ i j, NearlyOpposite population c i j →
      |Real.sqrt (2 * (1 + ⟪population i, population j⟫_ℝ)) - ‖empirical i + empirical j‖| ≤ ε) :
    ∃ w : ι → F, (∀ i, ‖w i‖ = 1) ∧ (∀ i, ‖w i - empirical i‖ ≤ 3 * ε) ∧
      (∀ i j, NearlyOpposite population c i j → ⟪w i, w j⟫_ℝ = ⟪population i, population j⟫_ℝ) ∧
      (∀ j, (¬ ∃ i, i < j ∧ NearlyOpposite population c i j) → w j = empirical j) := by
  classical
  have hAt (j : ι) : ∃ w : F, ‖w‖ = 1 ∧ ‖w - empirical j‖ ≤ 3 * ε ∧
      (∀ i, i < j → NearlyOpposite population c i j →
        ⟪empirical i, w⟫_ℝ = ⟪population i, population j⟫_ℝ) ∧
      ((¬ ∃ i, i < j ∧ NearlyOpposite population c i j) → w = empirical j) := by
    by_cases hPartner : ∃ i, i < j ∧ NearlyOpposite population c i j
    · obtain ⟨i, hi, hij⟩ := hPartner
      let r := ⟪population i, population j⟫_ℝ
      have hr : -1 ≤ r := by
        have hsq := sq_nonneg ‖population i + population j‖
        rw [norm_add_sq_real, hPopulation, hPopulation] at hsq
        change -1 ≤ ⟪population i, population j⟫_ℝ
        linarith
      have hChordHalf : Real.sqrt (2 * (1 + r)) ≤ 1 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by dsimp only [r]; linarith only [hij.2, hc₁]⟩
      have hError := hChord i j hij
      change |Real.sqrt (2 * (1 + r)) - ‖empirical i + empirical j‖| ≤ ε at hError
      have hNear : ‖empirical i + empirical j‖ ≤ 1 := by
        linarith only [hChordHalf, hε₁, (abs_le.mp hError).1]
      obtain ⟨w, hUnit, hInner, hClose⟩ :=
        exists_nearby_unit_with_prescribed_inner (hEmpirical i) (hEmpirical j)
          hNear (hPerp i) hr (hChordHalf.trans (by norm_num))
      refine ⟨w, hUnit, hClose.trans (mul_le_mul_of_nonneg_left hError (by norm_num)), ?_, ?_⟩
      · intro k _ hkj
        have heq : i = k := nearly_opposite_partner_unique population hc hPopulation hGap
          (nearly_opposite_symmetric population c hij) (nearly_opposite_symmetric population c hkj)
        subst k
        exact hInner
      · intro hNo
        exact (hNo ⟨i, hi, hij⟩).elim
    · refine ⟨empirical j, hEmpirical j, ?_, ?_, fun _ => rfl⟩
      · rw [sub_self, norm_zero]
        positivity
      · intro i hi hij
        exact (hPartner ⟨i, hi, hij⟩).elim
  let w (j : ι) := Classical.choose (hAt j)
  have hW (j : ι) := Classical.choose_spec (hAt j)
  have hKeep (j : ι) : (¬ ∃ i, i < j ∧ NearlyOpposite population c i j) → w j = empirical j :=
    (hW j).2.2.2
  have hExact {i j : ι} (hij : i < j) (hPair : NearlyOpposite population c i j) :
      ⟪w i, w j⟫_ℝ = ⟪population i, population j⟫_ℝ := by
    have hFirst : w i = empirical i := hKeep i (by
      rintro ⟨k, hki, hkiPair⟩
      have hEq : k = j := nearly_opposite_partner_unique population hc hPopulation hGap
        (nearly_opposite_symmetric population c hkiPair) hPair
      subst k
      exact lt_asymm hki hij)
    rw [hFirst]
    exact (hW j).2.2.1 i hij hPair
  refine ⟨w, fun i => (hW i).1, fun i => (hW i).2.1, ?_, hKeep⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij.1 with hlt | hgt
  · exact hExact hlt hij
  · rw [real_inner_comm (w j) (w i), real_inner_comm (population j) (population i)]
    exact hExact hgt (nearly_opposite_symmetric population c hij)

/-- The correction controls the relative variance error for every signed
contrast. An exactly matched variance can be zero. -/
theorem signedContrastError_of_corrected_gram {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (population : ι → E) (empirical corrected : ι → F) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hPopulation : ∀ i, ‖population i‖ = 1) (hEmpirical : ∀ i, ‖empirical i‖ = 1)
    (hUnit : ∀ i, ‖corrected i‖ = 1)
    (hGap : ∀ i j, i ≠ j → ⟪population i, population j⟫_ℝ ≤ 1 - c)
    (hEntry : ∀ i j, |⟪empirical i, empirical j⟫_ℝ - ⟪population i, population j⟫_ℝ| ≤ ε)
    (hCorrection : ∀ i, ‖corrected i - empirical i‖ ≤ 3 * ε)
    (hMatch : ∀ i j, NearlyOpposite population c i j →
      ⟪corrected i, corrected j⟫_ℝ = ⟪population i, population j⟫_ℝ) :
    SignedContrastError (fun i j => ⟪corrected i, corrected j⟫_ℝ)
      (fun i j => ⟪population i, population j⟫_ℝ) (56 * ε / c) := by
  have hShift (i j : ι) :
      |⟪corrected i, corrected j⟫_ℝ - ⟪empirical i, empirical j⟫_ℝ| ≤ 6 * ε := by
    rw [show ⟪corrected i, corrected j⟫_ℝ - ⟪empirical i, empirical j⟫_ℝ =
      ⟪corrected i - empirical i, corrected j⟫_ℝ +
        ⟪empirical i, corrected j - empirical j⟫_ℝ by
          rw [inner_sub_left, inner_sub_right]
          ring]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)) ?_)
    rw [hUnit j, hEmpirical i, mul_one, one_mul]
    linarith only [hCorrection i, hCorrection j]
  have hNewEntry (i j : ι) :
      |⟪corrected i, corrected j⟫_ℝ - ⟪population i, population j⟫_ℝ| ≤ 7 * ε := by
    rw [show ⟪corrected i, corrected j⟫_ℝ - ⟪population i, population j⟫_ℝ =
      (⟪corrected i, corrected j⟫_ℝ - ⟪empirical i, empirical j⟫_ℝ) +
        (⟪empirical i, empirical j⟫_ℝ - ⟪population i, population j⟫_ℝ) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hShift i j) (hEntry i j)).trans_eq (by ring))
  have hCoeff : 0 ≤ 56 * ε / c := by positivity
  constructor
  · intro i
    simp only [real_inner_self_eq_norm_sq, hUnit, hPopulation, one_pow, sub_self, abs_zero, mul_one]
    exact hCoeff
  · intro i j hij s hs
    simp only [signedPairVariance, real_inner_self_eq_norm_sq, hUnit, hPopulation, one_pow,
      real_inner_comm (corrected i) (corrected j), real_inner_comm (population i) (population j)]
    let a := ⟪corrected i, corrected j⟫_ℝ
    let r := ⟪population i, population j⟫_ℝ
    change |(1 + 1 + s * (a + a)) - (1 + 1 + s * (r + r))| ≤
      (56 * ε / c) * (1 + 1 + s * (r + r))
    have hAbsSign : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [show (1 + 1 + s * (a + a)) - (1 + 1 + s * (r + r)) = (2 * s) * (a - r) by ring,
      abs_mul, abs_mul, hAbsSign, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one]
    have hRight : r ≤ 1 - c := hGap i j hij
    by_cases hPair : NearlyOpposite population c i j
    · have hEq : a = r := hMatch i j hPair
      rw [hEq, sub_self, abs_zero, mul_zero]
      have hAbs : |r| ≤ 1 := by
        simpa only [hPopulation, mul_one] using abs_real_inner_le_norm (population i) (population j)
      refine mul_nonneg hCoeff ?_
      rcases hs with rfl | rfl <;> linarith only [(abs_le.mp hAbs).1, (abs_le.mp hAbs).2]
    · have hLeft : c / 8 ≤ 1 + r := le_of_not_gt (fun hlt => hPair ⟨hij, hlt⟩)
      have hBase : c / 4 ≤ 1 + 1 + s * (r + r) := by
        rcases hs with rfl | rfl <;> linarith only [hLeft, hRight, hc]
      calc
        _ ≤ 2 * (7 * ε) := mul_le_mul_of_nonneg_left (hNewEntry i j) (by norm_num)
        _ = (56 * ε / c) * (c / 4) := by field_simp [hc.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hBase hCoeff

private theorem exists_perpendicular_unit {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hDim : 1 < Module.finrank ℝ F) {u : F} (hu : ‖u‖ = 1) :
    ∃ z : F, ‖z‖ = 1 ∧ ⟪u, z⟫_ℝ = 0 := by
  let K : Submodule ℝ F := ℝ ∙ u
  have hu₀ : u ≠ 0 := by rintro rfl; norm_num at hu
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton hu₀
  have hKc : 0 < Module.finrank ℝ Kᗮ := by
    have h := K.finrank_add_finrank_orthogonal (𝕜 := ℝ)
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hKc
  have hv₀ : (v : F) ≠ 0 := fun h => hv (Subtype.ext h)
  have hvNorm : 0 < ‖(v : F)‖ := norm_pos_iff.mpr hv₀
  have hvPerp : ⟪u, (v : F)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  refine ⟨‖(v : F)‖⁻¹ • (v : F), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvNorm), inv_mul_cancel₀ hvNorm.ne']
  · rw [real_inner_smul_right, hvPerp, mul_zero]

private def euclideanRow {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) :
    EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm (A i)

private theorem euclideanRow_inner {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (i j : Fin d) :
    ⟪euclideanRow A i, euclideanRow A j⟫_ℝ = (A * A.transpose) i j := by
  rw [real_inner_comm (euclideanRow A j) (euclideanRow A i)]
  simpa only [euclideanRow, Matrix.conjTranspose_eq_transpose_of_trivial] using
    inner_matrix_row_row A A j i

private theorem euclideanRow_unit {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hUnit : ∀ i, (A * A.transpose) i i = 1) (i : Fin d) :
    ‖euclideanRow A i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← real_inner_self_eq_norm_sq, euclideanRow_inner, hUnit]

private theorem euclideanRow_add_norm {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hUnit : ∀ i, (A * A.transpose) i i = 1) (i j : Fin d) :
    ‖euclideanRow A i + euclideanRow A j‖ =
      Real.sqrt (2 * (1 + (A * A.transpose) i j)) := by
  have hSq : ‖euclideanRow A i + euclideanRow A j‖ ^ 2 =
      2 * (1 + (A * A.transpose) i j) := by
    rw [norm_add_sq_real, euclideanRow_unit A hUnit i, euclideanRow_unit A hUnit j, euclideanRow_inner]
    ring
  rw [← hSq, Real.sqrt_sq (norm_nonneg _)]

/-- Appendix B's corrected multiplier factor in the original observation
space, including a perpendicular direction when a sample pair is exactly
opposite. All row distances and signed variances are uniform. -/
theorem exists_corrected_multiplier_factor {d n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ)
    {c ε : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hA : ∀ i, (A * A.transpose) i i = 1) (hB : ∀ i, (B * B.transpose) i i = 1)
    (hGap : ∀ i j, i ≠ j → (A * A.transpose) i j ≤ 1 - c)
    (hEntry : ∀ i j, |(B * B.transpose) i j - (A * A.transpose) i j| ≤ ε)
    (hChord : ∀ i j, i ≠ j → 1 + (A * A.transpose) i j < c / 8 →
      |Real.sqrt (2 * (1 + (A * A.transpose) i j)) -
        Real.sqrt (2 * (1 + (B * B.transpose) i j))| ≤ ε) :
    ∃ C : Matrix (Fin d) (Fin n) ℝ, (∀ i, (C * C.transpose) i i = 1) ∧
      (∀ i, Real.sqrt (∑ l, (C i l - B i l) ^ 2) ≤ 3 * ε) ∧
      (∀ i j, i ≠ j → 1 + (A * A.transpose) i j < c / 8 →
        (C * C.transpose) i j = (A * A.transpose) i j) ∧
      SignedContrastError (C * C.transpose) (A * A.transpose) (56 * ε / c) := by
  let population := euclideanRow A
  let empirical := euclideanRow B
  have hPop := euclideanRow_unit A hA
  have hEmp := euclideanRow_unit B hB
  have hDim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact hn
  have hPopGap (i j) (hij : i ≠ j) : ⟪population i, population j⟫_ℝ ≤ 1 - c := by
    simpa only [population, euclideanRow_inner] using hGap i j hij
  have hEmpChord (i j) (h : NearlyOpposite population c i j) :
      |Real.sqrt (2 * (1 + ⟪population i, population j⟫_ℝ)) -
        ‖empirical i + empirical j‖| ≤ ε := by
    simp only [population, empirical, euclideanRow_inner, euclideanRow_add_norm B hB]
    exact hChord i j h.1 (by simpa only [population, euclideanRow_inner] using h.2)
  obtain ⟨w, hUnit, hClose, hMatch, _⟩ :=
    exists_nearlyOpposite_gram_correction population empirical hc hc₁ hε hε₁ hPop hEmp hPopGap
      (fun i => exists_perpendicular_unit hDim (hEmp i)) hEmpChord
  let C : Matrix (Fin d) (Fin n) ℝ := fun i => WithLp.equiv 2 _ (w i)
  have hCRow (i) : euclideanRow C i = w i := (WithLp.equiv 2 _).symm_apply_apply (w i)
  have hCGram (i j) : ⟪w i, w j⟫_ℝ = (C * C.transpose) i j := by
    rw [← hCRow i, ← hCRow j, euclideanRow_inner]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hCGram i i, real_inner_self_eq_norm_sq, hUnit, one_pow]
  · intro i
    have hdist := hClose i
    rw [← hCRow i] at hdist
    change ‖euclideanRow C i - euclideanRow B i‖ ≤ _ at hdist
    rw [EuclideanSpace.norm_eq] at hdist
    simpa [euclideanRow, Real.norm_eq_abs, sq_abs] using hdist
  · intro i j hij hNear
    rw [← hCGram, ← euclideanRow_inner]
    exact hMatch i j ⟨hij, by simpa only [population, euclideanRow_inner] using hNear⟩
  · have hErr := signedContrastError_of_corrected_gram population empirical w hc hε hPop hEmp
      hUnit hPopGap (fun i j => by simpa only [population, empirical, euclideanRow_inner] using hEntry i j)
      hClose hMatch
    simpa only [hCGram, population, euclideanRow_inner] using hErr

end

end ModerateDeviations
