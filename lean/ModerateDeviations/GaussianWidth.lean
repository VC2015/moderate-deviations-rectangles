import RectangleCLTArxivV1.GaussianCalibration
import RectangleCLTCompanion.SplitV4.GaussianExtremeMoments
import GenericChaining.GaussianComparison

namespace ModerateDeviations

open MeasureTheory GenericChaining RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

private theorem iSup_prod_add {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (f : I → ℝ) (g : J → ℝ) :
    (⨆ z : I × J, f z.1 + g z.2) = (⨆ i, f i) + (⨆ j, g j) := by
  apply le_antisymm
  · apply ciSup_le
    intro z
    exact add_le_add (le_ciSup (Finite.bddAbove_range f) z.1)
      (le_ciSup (Finite.bddAbove_range g) z.2)
  · obtain ⟨i, hi⟩ : ∃ i, f i = ⨆ i, f i := exists_eq_ciSup_of_finite
    obtain ⟨j, hj⟩ : ∃ j, g j = ⨆ j, g j := exists_eq_ciSup_of_finite
    rw [← hi, ← hj]
    exact le_ciSup (Finite.bddAbove_range (fun z : I × J => f z.1 + g z.2)) (i, j)

private theorem gaussianWidth_append_separable {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {d k : ℕ}
    (a : I → EuclideanSpace ℝ (Fin d)) (b : J → EuclideanSpace ℝ (Fin k)) :
    gaussianWidth (fun z : J × I => appendEuclidean (a z.2) (b z.1)) =
      gaussianWidth a + gaussianWidth b := by
  let left := fun i => padLeft k (a i)
  let right := fun j => padRight d (b j)
  have hrows (i : I) (j : J) :
      appendEuclidean (a i) (b j) = left i + right j := by
    ext r
    refine Fin.addCases (fun l => ?_) (fun s => ?_) r <;>
      simp [left, right, padLeft, padRight, PiLp.add_apply]
  have hmax (g : Fin (d + k) → ℝ) :
      gaussianMaximum (fun z : J × I => appendEuclidean (a z.2) (b z.1)) g =
        gaussianMaximum left g + gaussianMaximum right g := by
    unfold gaussianMaximum
    simp only [hrows, gaussianLinear_add]
    calc
      (⨆ z : J × I, gaussianLinear (left z.2) g + gaussianLinear (right z.1) g) =
          (⨆ z : J × I, gaussianLinear (right z.1) g + gaussianLinear (left z.2) g) :=
        congrArg (fun f : J × I → ℝ => ⨆ z, f z) (funext (fun _ => add_comm _ _))
      _ = _ :=
        (iSup_prod_add (fun j => gaussianLinear (right j) g)
          (fun i => gaussianLinear (left i) g)).trans (add_comm _ _)
  change (∫ g, gaussianMaximum (fun z : J × I => appendEuclidean (a z.2) (b z.1)) g
      ∂GenericChaining.standardGaussian (d + k)) = _
  simp_rw [hmax]
  rw [integral_add (gaussianMaximum_integrable left) (gaussianMaximum_integrable right)]
  change gaussianWidth left + gaussianWidth right = _
  simp [left, right]

private def independentRows (k : ℕ) (r : Fin k) : EuclideanSpace ℝ (Fin k) :=
  RectangleCLTArxivV1.factorRows (1 : Matrix (Fin k) (Fin k) ℝ) r

private theorem independentRows_sub_norm_sq {k : ℕ} {r s : Fin k} (hrs : r ≠ s) :
    ‖independentRows k r - independentRows k s‖ ^ 2 = 2 := by
  have hnorm (i : Fin k) : ‖independentRows k i‖ ^ 2 = 1 := by
    rw [independentRows, RectangleCLTArxivV1.factorRows_norm_sq]
    simp [Matrix.one_apply]
  have horth : inner (𝕜 := ℝ) (independentRows k r) (independentRows k s) = 0 := by
    change (∑ i, independentRows k s i * independentRows k r i) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hri : r = i
    · have hsi : s ≠ i := fun h => hrs (hri.trans h.symm)
      simp [independentRows, RectangleCLTArxivV1.factorRows, Matrix.one_apply, hri, hsi]
    · simp [independentRows, RectangleCLTArxivV1.factorRows, Matrix.one_apply, hri]
  have hsq := norm_sub_sq_real (independentRows k r) (independentRows k s)
  rw [hnorm r, hnorm s, horth] at hsq
  linarith

private theorem gaussianWidth_independentRows_le (k : ℕ) [NeZero k] :
    gaussianWidth (independentRows k) ≤ Real.sqrt (2 * Real.log (k : ℝ)) := by
  by_cases hk : 2 ≤ k
  · have hmax (g : Fin k → ℝ) : gaussianMaximum (independentRows k) g = finiteMaximum g := by
      have hlin (r : Fin k) :
          gaussianLinear (independentRows k r) g = g r := by
        rw [independentRows, RectangleCLTArxivV1.gaussianLinear_factorRows]
        simp
      unfold gaussianMaximum
      simp only [hlin]
      apply le_antisymm (ciSup_le (le_finiteMaximum g))
      obtain ⟨r, hr⟩ := finiteMaximum_attains g
      rw [← hr]
      exact le_ciSup (Finite.bddAbove_range g) r
    unfold gaussianWidth
    simp_rw [hmax]
    exact integral_finiteGaussianMaximum_le_sqrt_log hk
  · have hk0 := NeZero.ne k
    have hk1 : k = 1 := by omega
    subst k
    letI : Unique (Fin 1) := uniqueOfSubsingleton 0
    rw [gaussianWidth_singleton (independentRows 1)]
    positivity

/-- Gaussian widths of independent copies increase by at most the expected
maximum of independent scalar standard normals. The increment hypotheses
also permit a zero row in the index set of signed coordinates. -/
theorem gaussianWidth_le_of_block_increments {I : Type*} [Fintype I] [Nonempty I]
    {k d D : ℕ} [NeZero k]
    (a : I → EuclideanSpace ℝ (Fin d)) (b : Fin k × I → EuclideanSpace ℝ (Fin D))
    (hSame : ∀ r i j, ‖b (r, i) - b (r, j)‖ ^ 2 ≤ ‖a i - a j‖ ^ 2)
    (hCross : ∀ r s i j, r ≠ s → ‖b (r, i) - b (s, j)‖ ^ 2 ≤ 2) :
    gaussianWidth b ≤ gaussianWidth a + Real.sqrt (2 * Real.log (k : ℝ)) := by
  calc
    gaussianWidth b ≤
        gaussianWidth (fun z : Fin k × I => appendEuclidean (a z.2) (independentRows k z.1)) := by
      apply gaussianWidth_mono_of_increment_le
      rintro ⟨r, i⟩ ⟨s, j⟩
      rw [appendEuclidean_sub, appendEuclidean_norm_sq]
      by_cases hrs : r = s
      · subst s
        simpa using hSame r i j
      · rw [independentRows_sub_norm_sq hrs]
        exact (hCross r s i j hrs).trans (le_add_of_nonneg_left (sq_nonneg _))
    _ = gaussianWidth a + gaussianWidth (independentRows k) :=
      gaussianWidth_append_separable a (independentRows k)
    _ ≤ _ := add_le_add_left (gaussianWidth_independentRows_le k) _

end

end ModerateDeviations
