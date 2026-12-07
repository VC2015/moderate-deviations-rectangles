import ModerateDeviations.HeterogeneousManyGroupContDiff
import ModerateDeviations.HeterogeneousScoreDerivatives

/-! The beta-smoothed test evaluated on the retained row and its score factors. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

/-- The actual beta-smoothed cutoff as a function of the incoming score
factors of the two inner-temperature families. -/
def manyGroupOuterTestValue {C C' : Type*} [Fintype C] [Fintype C']
    (p : OuterTestParameters C C') (v : (C → ℝ) × (C' → ℝ)) : ℝ :=
  p.cutoff (p.offset + (p.firstCoefficient * manyGroupSmoothMaximum p.scale
      (fun c => p.firstCenter c + p.firstGain c * Real.log (v.1 c)) +
    p.secondCoefficient * manyGroupSmoothMaximum p.scale
      (fun c => p.secondCenter c + p.secondGain c * Real.log (v.2 c))) / p.scale)

theorem manyGroupOuterTestValue_contDiffAt {C C' : Type*} [Fintype C] [Fintype C']
    [Nonempty C] [Nonempty C'] (p : OuterTestParameters C C')
    {v : (C → ℝ) × (C' → ℝ)} {m : ℕ∞} (hχ : ContDiff ℝ m p.cutoff)
    (hF : ∀ c, v.1 c ≠ 0) (hG : ∀ c, v.2 c ≠ 0) :
    ContDiffAt ℝ m (manyGroupOuterTestValue p) v := by
  let U := (C → ℝ) × (C' → ℝ)
  have h₁ : ContDiffAt ℝ m (fun z : U => fun c => p.firstCenter c + p.firstGain c * Real.log (z.1 c)) v := by
    apply contDiffAt_pi.mpr
    intro c
    have hCoord : ContDiffAt ℝ m (fun z : U => z.1 c) v :=
      ((contDiff_apply ℝ ℝ c).comp contDiff_fst).contDiffAt
    exact contDiffAt_const.add (contDiffAt_const.mul (hCoord.log (hF c)))
  have h₂ : ContDiffAt ℝ m (fun z : U => fun c => p.secondCenter c + p.secondGain c * Real.log (z.2 c)) v := by
    apply contDiffAt_pi.mpr
    intro c
    have hCoord : ContDiffAt ℝ m (fun z : U => z.2 c) v :=
      ((contDiff_apply ℝ ℝ c).comp contDiff_snd).contDiffAt
    exact contDiffAt_const.add (contDiffAt_const.mul (hCoord.log (hG c)))
  have hA := (manyGroupSmoothMaximum_contDiff p.scale).contDiffAt.comp v h₁
  have hB := (manyGroupSmoothMaximum_contDiff p.scale).contDiffAt.comp v h₂
  exact hχ.contDiffAt.comp v (contDiffAt_const.add
    (((contDiffAt_const.mul hA).add (contDiffAt_const.mul hB)).div_const p.scale))

/-- The beta-smoothed rectangle score test is measurable. -/
theorem measurable_manyGroupScoreTest {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (sign bound : C → Vector d)
    (τ lam offset first second : ℝ) {χ : ℝ → ℝ} (hχ : Measurable χ) :
    Measurable (manyGroupScoreTest group sign bound τ lam offset first second χ) := by
  have hScore : Measurable replacementScore := by unfold replacementScore; fun_prop
  have hInner (β : ℝ) (c : C) : Measurable (fun x : Vector d =>
      groupedInnerScore (group c) (sign c) (bound c) x β) := by
    unfold groupedInnerScore groupedScoreSum
    refine (Finset.measurable_sum _ (fun j _ => ?_)).log.div_const _
    exact (measurable_const.mul
      ((hScore.comp (measurable_const.mul (measurable_pi_apply j))).sub_const _)).exp
  have hOuter (β : ℝ) : Measurable (fun x : Vector d => manyGroupSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x β)) :=
    (manyGroupSmoothMaximum_contDiff (n := 0) τ).continuous.measurable.comp (measurable_pi_lambda _ (hInner β))
  exact hχ.comp (measurable_const.add
    (((measurable_const.mul (hOuter lam)).add (measurable_const.mul (hOuter (2 * lam)))).div_const τ))

namespace RetainedReplacementStep

/-- The beta-smoothed test at the actual exponential scores after
inserting one observation. -/
def manyGroupUpdatedTest {C C' ι : Type*} [Fintype C] [Fintype C'] [Fintype ι]
    (R : RetainedReplacementStep C C' ι) (y : ι → ℝ) : ℝ :=
  manyGroupOuterTestValue R.parameters
    ((R.first.withIncomingRow R.firstScale y).updated R.temperature,
      (R.second.withIncomingRow R.secondScale y).updated R.temperature)

/-- The actual beta outer ray polynomial uses the same first two row
moments as the original grouped replacement. -/
theorem manyGroupRayPolynomial_eq_quadratic {C C' ι : Type*} [Fintype C] [Fintype C'] [Fintype ι]
    [Nonempty C] [Nonempty C'] [DecidableEq ι] (R : RetainedReplacementStep C C' ι)
    (hχ : ContDiff ℝ 2 R.parameters.cutoff) (y : ι → ℝ) :
    let F := manyGroupOuterTestValue R.parameters
    replacementRayPolynomial F (1, 1) (R.linearDirection y) (R.quadraticDirection y) =
      replacementTaylorPolynomial (F (1, 1)) 0 1
        (replacementRayLinearCoefficient F (1, 1) R.linearDirections)
        (replacementRayHessianCoefficient F (1, 1) R.linearDirections R.quadraticDirections) y := by
  have hlin : R.linearDirection y = ∑ j, y j • R.linearDirections j := by
    unfold linearDirection
    rw [ReplacementScoreFamily.linear_withIncomingRow, ReplacementScoreFamily.linear_withIncomingRow]
    apply Prod.ext <;> simp [linearDirections, Prod.fst_sum, Prod.snd_sum]
  have hquad : R.quadraticDirection y = ∑ j, (y j ^ 2) • R.quadraticDirections j := by
    unfold quadraticDirection
    rw [ReplacementScoreFamily.quadratic_withIncomingRow, ReplacementScoreFamily.quadratic_withIncomingRow]
    apply Prod.ext <;> simp [quadraticDirections, Prod.fst_sum, Prod.snd_sum]
  rw [hlin, hquad]
  exact replacementRayPolynomial_eq_quadratic (manyGroupOuterTestValue_contDiffAt R.parameters
    (m := 2) hχ (fun _ => one_ne_zero) (fun _ => one_ne_zero)) _ _ y

end RetainedReplacementStep

/-- The actual beta-smoothed vector test and the updated retained test
agree whenever all retained denominators are positive. -/
theorem manyGroupScoreTest_insertNth_eq {C : Type*} [Fintype C] {n d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    (τ lam offset first second : ℝ) (χ : ℝ → ℝ)
    (i : Fin (n + 1)) (a : Fin n → Vector d) (y : Vector d) (hQ : ∀ j, 0 < ∑ l, a l j ^ 2) :
    manyGroupScoreTest group sign bound τ lam offset first second χ
      (selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k) (i.insertNth y a)) =
      (groupedScoreReplacementStep group sign bound τ lam offset first second χ a).manyGroupUpdatedTest y := by
  unfold manyGroupScoreTest RetainedReplacementStep.manyGroupUpdatedTest manyGroupOuterTestValue
    groupedScoreReplacementStep
  have h₁ (c : C) := groupedInnerScore_insertNth_eq group hgroup sign bound hsign i a y hQ 1 lam c
  have h₂ (c : C) := groupedInnerScore_insertNth_eq group hgroup sign bound hsign i a y hQ 2 lam c
  simp only [one_mul] at h₁
  simp_rw [h₁, h₂]

end ModerateDeviations
