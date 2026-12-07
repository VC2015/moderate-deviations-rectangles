import ModerateDeviations.TransitionLocalFaceSingularFactor

/-! Relative bounds on finite exit differences pass to the original singular factor. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory
open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped Topology BigOperators

/-- Passing to the singular limit preserves any relative bound on a finite
linear combination of exit probabilities, with the same endpoint and
constant. The full-rank bound needs only the signed thresholds used in the
finite difference. -/
theorem localFace_signedExit_finiteCombination_le_of_surjective {d m r : ℕ}
    {κ : Type*} (T : Finset κ) (coefficient : κ → ℝ) (b : κ → Vector m) (base : Vector m) (C : ℝ)
    (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ)
    (hU : ∀ j, vectorNormSq (U j) = 1) (hs : ∀ j, |s j| = 1) {c : ℝ}
    (hGap : ∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c)
    (hFull : ∀ {n : ℕ} (V : Fin d → Vector (n + 1)),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (V j) z) →
      (∀ j, vectorNormSq (V j) = 1) →
      (∀ j l, j ≠ l → |faceDot (V j) (V l)| ≤ 1 - c) →
      let v := fun j => s j • V (i j)
      |∑ k ∈ T, coefficient k * gaussianFaceExit v (b k)| ≤ C * gaussianFaceExit v base) :
    let u := fun j => s j • U (i j)
    |∑ k ∈ T, coefficient k * gaussianFaceExit u (b k)| ≤ C * gaussianFaceExit u base := by
  intro u
  cases d with
  | zero =>
    have hm : m = 0 := by
      by_contra hm
      exact (i ⟨0, Nat.pos_of_ne_zero hm⟩).elim0
    subst m
    simp [gaussianFaceExit]
  | succ d =>
    let p (N : ℕ) := 1 / ((N : ℝ) + 2)
    let V (N : ℕ) := logisticPaddedNormals U (p N)
    let v (N : ℕ) (j : Fin m) := s j • V N (i j)
    have hp₀ (N : ℕ) : 0 < p N := by dsimp only [p]; positivity
    have hp₁ (N : ℕ) : p N < 1 := by
      dsimp only [p]
      exact (div_lt_one (by positivity : 0 < (N : ℝ) + 2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hplim : Tendsto p atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [p, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    have hLim (b₀ : Vector m) : Tendsto (fun N => gaussianFaceExit (v N) b₀) atTop
        (𝓝 (gaussianFaceExit u b₀)) :=
      tendsto_localFace_signedExit_padded U i s b₀ hU hs p hplim
    have hLimL := (tendsto_finset_sum T (fun k _ => (hLim (b k)).const_mul (coefficient k))).abs
    apply le_of_tendsto_of_tendsto' hLimL ((hLim base).const_mul C)
    intro N
    have hOnto := localFace_paddedNormals_surjective U (hp₀ N).ne'
    have hUnit := logisticPaddedNormals_unit U hU (hp₀ N).le (hp₁ N)
    have hAbs := localFace_paddedNormals_gap U (hp₀ N).le (hp₁ N) hGap
    exact hFull (n := r + d) (V N) hOnto hUnit hAbs

end ModerateDeviations
