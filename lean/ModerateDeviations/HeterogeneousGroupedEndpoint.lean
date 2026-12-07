import ModerateDeviations.HeterogeneousGaussianEndpoint
import ModerateDeviations.HeterogeneousGroupedScores

/-!
# Gaussian endpoint comparison for the grouped rectangle tests

A normalized log-sum-exp is 1-Lipschitz in the maximum norm. Applying
that bound at both levels transfers the Gaussian score estimate to the
same smooth tests used in the Taylor replacement.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

private def finiteLogSumExp {I : Type*} [Fintype I] (β : ℝ) (v : I → ℝ) : ℝ :=
  Real.log (∑ j, Real.exp (β * v j)) / β

private theorem finiteLogSumExp_sub_le {I : Type*} [Fintype I] [Nonempty I] {β r : ℝ}
    (hβ : 0 < β) {v w : I → ℝ} (hw : ∀ j, v j ≤ w j + r) :
    finiteLogSumExp β v ≤ finiteLogSumExp β w + r := by
  let A := ∑ j, Real.exp (β * v j)
  let B := ∑ j, Real.exp (β * w j)
  have hA : 0 < A := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hB : 0 < B := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hSum : A ≤ Real.exp (β * r) * B := by
    dsimp [A, B]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [mul_add, add_comm] using mul_le_mul_of_nonneg_left (hw j) hβ.le
  have hLog := Real.log_le_log hA hSum
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at hLog
  have h := div_le_div_of_nonneg_right hLog hβ.le
  rw [add_div, mul_div_cancel_left₀ _ hβ.ne', add_comm] at h
  exact h

private theorem finiteLogSumExp_abs_sub_le {I : Type*} [Fintype I] [Nonempty I] {β r : ℝ}
    (hβ : 0 < β) {v w : I → ℝ} (hw : ∀ j, |v j - w j| ≤ r) :
    |finiteLogSumExp β v - finiteLogSumExp β w| ≤ r := by
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [add_comm r]
    exact finiteLogSumExp_sub_le (v := v) (w := w) hβ (fun j => by
      linarith only [(abs_sub_le_iff.mp (hw j)).1])
  · apply sub_le_iff_le_add.mpr
    rw [add_comm r]
    exact finiteLogSumExp_sub_le (v := w) (w := v) hβ (fun j => by
      linarith only [(abs_sub_le_iff.mp (hw j)).2])

private theorem groupedSmoothMaximum_abs_sub_le {C : Type*} [Fintype C] [Nonempty C] {τ r : ℝ}
    (hτ : 0 < τ) {v w : C → ℝ} (hw : ∀ j, |v j - w j| ≤ r) :
    |groupedSmoothMaximum τ v - groupedSmoothMaximum τ w| ≤ r := by
  have heq (v : C → ℝ) : groupedSmoothMaximum τ v = finiteLogSumExp τ⁻¹ v := by
    rw [groupedSmoothMaximum, finiteLogSumExp, div_inv_eq_mul, mul_comm]
    simp only [div_eq_mul_inv, mul_comm]
  simp only [heq]
  exact finiteLogSumExp_abs_sub_le (inv_pos.mpr hτ) hw

/-- The grouped outer test applied directly to the shifted score of every
face. The dependent index keeps the upper and lower faces distinct. -/
def groupedFaceScoreTest {C : Type*} [Fintype C] {d : ℕ} (group : C → Finset (Fin d))
    (τ lam offset first second : ℝ) (χ : ℝ → ℝ) (z : (Σ c, ↥(group c)) → ℝ) : ℝ :=
  χ (offset + (first * groupedSmoothMaximum τ
      (fun c => finiteLogSumExp lam (fun j : ↥(group c) => z ⟨c, j⟩)) +
    second * groupedSmoothMaximum τ
      (fun c => finiteLogSumExp (2 * lam) (fun j : ↥(group c) => z ⟨c, j⟩))) / τ)

/-- Evaluating the grouped face-score test gives the signed coordinate test
used at every replacement step. -/
theorem groupedFaceScoreTest_eq_groupedScoreTest {C : Type*} [Fintype C] {d : ℕ}
    (group : C → Finset (Fin d)) (sign bound : C → Vector d)
    (τ lam offset first second : ℝ) (χ : ℝ → ℝ) (x : Vector d) :
    groupedFaceScoreTest group τ lam offset first second χ
      (fun j => replacementScore (sign j.1 j.2 * x j.2) - replacementScore (bound j.1 j.2)) =
      groupedScoreTest group sign bound τ lam offset first second χ x := by
  unfold groupedFaceScoreTest groupedScoreTest finiteLogSumExp groupedInnerScore groupedScoreSum
  have hSum (c : C) (β : ℝ) :
      (∑ j : ↥(group c), Real.exp (β * (replacementScore (sign c j * x j) - replacementScore (bound c j)))) =
        ∑ j ∈ group c, Real.exp (β * (replacementScore (sign c j * x j) - replacementScore (bound c j))) :=
    Finset.sum_coe_sort (group c)
      (fun j => Real.exp (β * (replacementScore (sign c j * x j) - replacementScore (bound c j))))
  simp_rw [hSum]

/-- A Lipschitz bound for each grouped score test. Neither group sizes nor
the inner smoothing temperature enter the constant. -/
theorem groupedFaceScoreTest_lipschitz {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (offset first second : ℝ)
    {χ : ℝ → ℝ} {K : NNReal} (hχ : LipschitzWith K χ) :
    LipschitzWith ⟨(K : ℝ) * (|first| + |second|) / τ, by positivity⟩
      (groupedFaceScoreTest group τ lam offset first second χ) := by
  letI (c : C) : Nonempty ↥(group c) := (hgroup c).to_subtype
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let r := ‖x - y‖
  have hr : 0 ≤ r := norm_nonneg _
  have hcoord (j : Σ c, ↥(group c)) : |x j - y j| ≤ r := by
    simpa only [r, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) j
  let A (x : (Σ c, ↥(group c)) → ℝ) := groupedSmoothMaximum τ
    (fun c => finiteLogSumExp lam (fun j : ↥(group c) => x ⟨c, j⟩))
  let B (x : (Σ c, ↥(group c)) → ℝ) := groupedSmoothMaximum τ
    (fun c => finiteLogSumExp (2 * lam) (fun j : ↥(group c) => x ⟨c, j⟩))
  have hA : |A x - A y| ≤ r := groupedSmoothMaximum_abs_sub_le hτ
    (fun c => finiteLogSumExp_abs_sub_le hlam (fun j => hcoord ⟨c, j⟩))
  have hB : |B x - B y| ≤ r := groupedSmoothMaximum_abs_sub_le hτ
    (fun c => finiteLogSumExp_abs_sub_le (by positivity : 0 < 2 * lam) (fun j => hcoord ⟨c, j⟩))
  let T (x : (Σ c, ↥(group c)) → ℝ) := offset + (first * A x + second * B x) / τ
  have hT : |T x - T y| ≤ (|first| + |second|) * r / τ := by
    have heq : T x - T y = (first * (A x - A y) + second * (B x - B y)) / τ := by
      dsimp [T]
      ring
    rw [heq, abs_div, abs_of_pos hτ]
    apply div_le_div_of_nonneg_right _ hτ.le
    calc
      _ ≤ |first| * |A x - A y| + |second| * |B x - B y| := by
        simpa only [abs_mul] using abs_add (first * (A x - A y)) (second * (B x - B y))
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
  calc
    dist _ _ = dist (χ (T x)) (χ (T y)) := rfl
    _ ≤ (K : ℝ) * dist (T x) (T y) := hχ.dist_le_mul _ _
    _ ≤ (K : ℝ) * ((|first| + |second|) * r / τ) := by
      rw [Real.dist_eq]
      exact mul_le_mul_of_nonneg_left hT K.coe_nonneg
    _ = _ := by rw [dist_eq_norm]; dsimp only [r, NNReal.coe_mk]; ring

namespace Observations

/-- The Gaussian replacement endpoint bound for the actual grouped tests,
with the Lipschitz constant stated in the outer smoothing scale. -/
theorem matchedRowHybrid_integral_groupedScoreTest_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 < K)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hr : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n
      (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2)
    {C : Type*} [Fintype C] [Nonempty C] (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, |sign c j| = 1)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (offset first second : ℝ)
    {χ : ℝ → ℝ} {Kχ : NNReal} (hχ : LipschitzWith Kχ χ) (hχBound : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    let F := groupedScoreTest group sign bound τ lam offset first second χ
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    |(∫ a, F (selfNormalizedSum (fun i (a : Fin n → Vector d) => a i) a) ∂h.matchedRowHybrid n) -
      ∫ x, F x ∂h.gaussianTarget| ≤
      (Kχ : ℝ) * (|first| + |second|) / τ * gaussianEndpointScoreRadius (K ^ (2 / q)) n u + 4 / (n : ℝ) ^ 2 := by
  letI (c : C) : Nonempty ↥(group c) := (hgroup c).to_subtype
  have hBound (z : (Σ c, ↥(group c)) → ℝ) :
      groupedFaceScoreTest group τ lam offset first second χ z ∈ Set.Icc (0 : ℝ) 1 := hχBound _
  simpa only [groupedFaceScoreTest_eq_groupedScoreTest, NNReal.coe_mk] using
    h.matchedRowHybrid_integral_faceScore_test_sub_le hq hK hInt hMoment hr
      (fun j : Σ c, ↥(group c) => (j.2 : Fin d)) (fun j => sign j.1 j.2) (fun j => bound j.1 j.2)
      (fun j => hSign j.1 j.2) (groupedFaceScoreTest group τ lam offset first second χ)
      (groupedFaceScoreTest_lipschitz group hgroup hτ hlam offset first second hχ) hBound

end Observations

end ModerateDeviations
