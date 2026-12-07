import ModerateDeviations.GaussianTilt
import ModerateDeviations.HazardSingular

/-! Joint signed multiplier tails on a rare Gaussian rectangle exit. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The joint tilted-coordinate bound for a finite face system with unit
normals, including singular Gaussian laws. The hypothesis `hBudget` is the
hazard cost of the maximum displacement of any face under the tilt. -/
theorem gaussianCoordinateTilt_faceExit_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b : Vector m) (i : Fin (n + 1)) (s a M : ℝ) (hM : 0 ≤ M)
    (hCoeff : ∀ j, |u j i| ≤ M)
    {z : ℝ} (hz : 0 < z)
    (hBudget : ∀ j,
      normalCumulativeHazard (b j) - normalCumulativeHazard (b j - |s| * M) ≤ z) :
    (standardGaussian (n + 1)).real
      ({g | ∃ j, b j < faceDot (u j) g} ∩ {g | a < s * g i}) ≤
      Real.exp (-a + s ^ 2 / 2 + z) * gaussianFaceExit u b := by
  let E : Set (Vector (n + 1)) := {g | ∃ j, b j < faceDot (u j) g}
  let b' : Vector m := fun j => b j - |s| * M
  have hE : MeasurableSet E := by
    change MeasurableSet {g | ∃ j, b j < faceDot (u j) g}
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun j =>
      measurableSet_lt measurable_const (continuous_faceDot_left (u j)).measurable)
  have hShift : shiftGaussianCoordinate i s ⁻¹' E ⊆ {g | ∃ j, b' j < faceDot (u j) g} := by
    intro g hg
    obtain ⟨j, hj⟩ := hg
    have hId : faceDot (u j) (shiftGaussianCoordinate i s g) = faceDot (u j) g + s * u j i :=
      dotProduct_shiftGaussianCoordinate i s (u j) g
    rw [hId] at hj
    have hUpper : s * u j i ≤ |s| * M := by
      calc
        s * u j i ≤ |s * u j i| := le_abs_self _
        _ = |s| * |u j i| := abs_mul _ _
        _ ≤ |s| * M := mul_le_mul_of_nonneg_left (hCoeff j) (abs_nonneg _)
    exact ⟨j, show b j - |s| * M < faceDot (u j) g by linarith only [hj, hUpper]⟩
  have hLower : ∀ j, b' j ≤ b j := fun _ => sub_le_self _ (mul_nonneg (abs_nonneg _) hM)
  have hTilt : (standardGaussian (n + 1)).real (shiftGaussianCoordinate i s ⁻¹' E) ≤
      Real.exp z * gaussianFaceExit u b :=
    (measureReal_mono hShift (measure_ne_top _ _)).trans
      (gaussianFaceExit_le_exp_mul_of_hazardBudget_singular u hu b b' hz hLower hBudget)
  calc
    _ ≤ Real.exp (-a + s ^ 2 / 2) *
          (standardGaussian (n + 1)).real (shiftGaussianCoordinate i s ⁻¹' E) :=
      gaussianCoordinateTilt_joint_le i s a hE
    _ ≤ Real.exp (-a + s ^ 2 / 2) * (Real.exp z * gaussianFaceExit u b) :=
      mul_le_mul_of_nonneg_left hTilt (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]

/-- Union over both signs and all multipliers in the tilted tail bound.
This is a relative bound in the mass of the original rectangle exit. -/
theorem gaussianMultipliers_large_on_faceExit_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b : Vector m) {v M z : ℝ} (hv : 0 < v) (hM : 0 ≤ M)
    (hCoeff : ∀ j i, |u j i| ≤ M) (hz : 0 < z)
    (hBudget : ∀ j,
      normalCumulativeHazard (b j) - normalCumulativeHazard (b j - (v / 2) * M) ≤ z) :
    (standardGaussian (n + 1)).real
      ({g | ∃ j, b j < faceDot (u j) g} ∩ {g | ∃ i, v < |g i|}) ≤
        2 * (n + 1 : ℕ) * Real.exp (-(3 / 8) * v ^ 2 + z) * gaussianFaceExit u b := by
  let E : Set (Vector (n + 1)) := {g | ∃ j, b j < faceDot (u j) g}
  let s : Bool → ℝ := fun neg => if neg then -(v / 2) else v / 2
  let U : Fin (n + 1) × Bool → Set (Vector (n + 1)) :=
    fun p => E ∩ {g | v ^ 2 / 2 < s p.2 * g p.1}
  have hContain : E ∩ {g | ∃ i, v < |g i|} ⊆ ⋃ p, U p := by
    rintro g ⟨hg, i, hi⟩
    by_cases hPos : 0 ≤ g i
    · have hSmall : v < g i := by simpa only [abs_of_nonneg hPos] using hi
      have h := mul_lt_mul_of_pos_left hSmall (half_pos hv)
      refine Set.mem_iUnion.mpr ⟨(i, false), hg, ?_⟩
      change v ^ 2 / 2 < v / 2 * g i
      nlinarith only [h]
    · have hSmall : v < -(g i) := by simpa only [abs_of_neg (lt_of_not_ge hPos)] using hi
      have h := mul_lt_mul_of_pos_left hSmall (half_pos hv)
      refine Set.mem_iUnion.mpr ⟨(i, true), hg, ?_⟩
      change v ^ 2 / 2 < -(v / 2) * g i
      nlinarith only [h]
  have hAt : ∀ p, (standardGaussian (n + 1)).real (U p) ≤
      Real.exp (-(3 / 8) * v ^ 2 + z) * gaussianFaceExit u b := by
    rintro ⟨i, neg⟩
    have hAbs : |s neg| = v / 2 := by
      cases neg <;> simp [s, abs_of_pos (half_pos hv)]
    have hPow : s neg ^ 2 = (v / 2) ^ 2 := by
      cases neg <;> simp [s]
    have hId : -(v ^ 2 / 2) + s neg ^ 2 / 2 + z = -(3 / 8) * v ^ 2 + z := by
      rw [hPow]
      ring
    have h := gaussianCoordinateTilt_faceExit_le u hu b i (s neg) (v ^ 2 / 2) M hM
      (fun j => hCoeff j i) hz (by simpa only [hAbs] using hBudget)
    simpa only [U, hId] using h
  calc
    _ ≤ (standardGaussian (n + 1)).real (⋃ p, U p) :=
      measureReal_mono hContain (measure_ne_top _ _)
    _ ≤ ∑ p, (standardGaussian (n + 1)).real (U p) :=
      measureReal_iUnion_fintype_le U
    _ ≤ ∑ _p : Fin (n + 1) × Bool, Real.exp (-(3 / 8) * v ^ 2 + z) * gaussianFaceExit u b :=
      Finset.sum_le_sum (fun p _ => hAt p)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

end

end ModerateDeviations
