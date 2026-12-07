import ModerateDeviations.CoveringGenericChaining
import ModerateDeviations.CoveringPsiTwoNorm
import ModerateDeviations.CoveringSelfNormalizedComparison

/-! Relative rectangle comparison with the local chaining radius of Remark 2.14. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set RectangleCLT RectangleCLTArxivV1 GenericChaining
open scoped NNReal BigOperators

noncomputable section

/-- A local chaining radius at the logarithmic scale of the prescribed net. -/
def coveringLocalGamma2Radius (n m : ℕ) (α ε Γ : ℝ) : ℝ :=
  36 * Γ + 42 * ε * Real.sqrt (2 * rectangleLogScale n m α)

private theorem rectangleLogScale_ge_one_local {n m : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hα : 0 < α) (hα₁ : α ≤ 1) :
    1 ≤ rectangleLogScale n m α := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rectangleLogScale
  have hA : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) * (m : ℝ) / α := by
    apply (le_div_iff₀ hα).mpr
    calc
      _ ≤ Real.exp 1 := by simpa using mul_le_mul_of_nonneg_left hα₁ (Real.exp_nonneg 1)
      _ ≤ Real.exp 1 * (n : ℝ) := le_mul_of_one_le_right (Real.exp_nonneg 1) hn'
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hm'
  simpa using Real.log_le_log (Real.exp_pos 1) hA

private theorem copied_exp_localGamma2_budget {n m k : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hα : 0 < α) (hα₁ : α ≤ 1) (hk : (k : ℝ) ≤ 1 / α) :
    (k : ℝ) * (m : ℝ) * Real.exp (-(2 * rectangleLogScale n m α)) ≤ 1 / (n : ℝ) ^ 2 := by
  let a := Real.exp 1 * (n : ℝ) * (m : ℝ) / α
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hExp : Real.exp (-(2 * rectangleLogScale n m α)) =
      (α / (Real.exp 1 * (n : ℝ) * (m : ℝ))) ^ 2 := by
    change Real.exp (-(2 * Real.log a)) = _
    rw [Real.exp_neg, show (2 : ℝ) * Real.log a = (2 : ℕ) * Real.log a by norm_num,
      Real.exp_nat_mul, Real.exp_log ha, ← inv_pow]
    congr 1
    exact inv_div _ _
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  rw [hExp]
  calc
    _ ≤ (1 / α) * (m : ℝ) * (α / (Real.exp 1 * (n : ℝ) * (m : ℝ))) ^ 2 := by
      gcongr
    _ = α / (Real.exp 1 ^ 2 * (n : ℝ)^2 * (m : ℝ)) := by
      field_simp [hα.ne', hn'.ne', hm₀.ne', Real.exp_ne_zero 1]
      rw [← show Real.exp 1 ^ 2 = Real.exp 2 by rw [← Real.exp_nat_mul]; norm_num]
      ring
    _ ≤ 1 / (n : ℝ) ^ 2 := by
      apply div_le_div₀ zero_le_one hα₁ (by positivity)
      calc
        _ ≤ (Real.exp 1 ^ 2) * (n : ℝ)^2 :=
          le_mul_of_one_le_left (sq_nonneg _) (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one he 2)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hm'

private theorem copied_localGamma2_oscillation_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d k : ℕ} (Z : Ω → Vector d) (hZ : Measurable Z)
    (P : Matrix (Fin d) (Fin d) ℝ) (M : ℝ≥0) (S : Finset (Fin d)) (rep : Fin d → Fin d)
    {α ε Γ : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ S.card) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hk : (k : ℝ) ≤ 1 / α) (hε : 0 < ε)
    (hClose : ∀ j, rep j ∈ S ∧ gaussianCoordinateDistance P j (rep j) ≤ ε)
    (hCost : ∀ s ∈ S, coordinateBallGamma2 (canonicalDist (factorRows P)) s ε ≤ Γ)
    (hMGF : ∀ j l, HasSubgaussianMGF (fun ω => Z ω j - Z ω l)
      ((M * canonicalDist (factorRows P) j l) ^ 2) μ) :
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j,
      (M : ℝ) * coveringLocalGamma2Radius n S.card α ε Γ < |Z (x b) j - Z (x b) (rep j)|} ≤
      1 / (n : ℝ) ^ 2 := by
  have hU : 1 ≤ 2 * rectangleLogScale n S.card α := by
    linarith only [rectangleLogScale_ge_one_local hn hm hα hα₁]
  have h := copied_coordinate_oscillation_le_of_local_gamma2 k Z hZ (canonicalDist (factorRows P)) M S rep
    hε hU (canonicalDist_self _) (canonicalDist_symm _) (canonicalDist_triangle _)
    hClose hCost hMGF
  exact h.trans (copied_exp_localGamma2_budget hn hm hα hα₁ hk)

section Observations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

private theorem copiedSelect_project_apply {k m : ℕ} (select : Fin m → Fin d)
    (repr : Fin d → Fin m) (b : Fin k) (j : Fin d) :
    copiedNetSelect (k := k) select (copiedNetRepresentative repr (finProdFinEquiv (b,j))) =
      finProdFinEquiv (b, select (repr j)) := by
  simp only [copiedNetSelect, copiedNetRepresentative, Equiv.symm_apply_apply]

private theorem localGamma2_relative_of_sample_displacement (h : Observations μ X)
    (S : Finset (Fin d)) (rep : Fin d → Fin d) {α ε Γ δ η β : ℝ}
    (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (hClose : ∀ j, rep j ∈ S ∧ gaussianCoordinateDistance h.gaussianFactor j (rep j) ≤ ε)
    (hCost : ∀ s ∈ S, coordinateBallGamma2 (canonicalDist (factorRows h.gaussianFactor)) s ε ≤ Γ)
    (Y : Ω → Vector d) (hY : Measurable Y) (A : ClosedRectangle d)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ))
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hη : 0 ≤ η) (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n S.card (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      β + 1 / (n : ℝ) ^ 2 +
        2 * (η + coveringLocalGamma2Radius n S.card α ε Γ) * tailAdjustedWidth h.gaussianWidth α ≤ δ)
    (hSample : ∀ k : ℕ, (k : ℝ) ≤ 1 / α →
      (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j,
        η < |Y (x b) j - ordinarySum X (x b) (rep j)|} ≤ β) :
    |exitProbability μ Y A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ := by
  classical
  let m := S.card
  let f : S ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let select (l : Fin m) : Fin d := (f.symm l).val
  let repr (j : Fin d) : Fin m := f ⟨rep j, (hClose j).1⟩
  have hRep (j : Fin d) : select (repr j) = rep j := by simp [select, repr]
  have hm : 0 < m := Finset.card_pos.mpr ⟨rep ⟨0, h.dimension⟩, (hClose _).1⟩
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hp : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  have hU : 0 ≤ coveringLocalGamma2Radius n m α ε Γ := by
    unfold coveringLocalGamma2Radius
    positivity
  apply coordinateNet_relative h hm select repr Y hY A hEnvelope hα hTail hη hU hSmall hRate
  intro k hk
  have hk' := replicationCount_le_inv hα hTail hp
  have hS := hSample k hk'
  have hG := copied_localGamma2_oscillation_le (k := k) id measurable_id h.gaussianFactor 1 S rep
    hn hm hα (hTail.trans hp) hk' hε hClose hCost (fun j l => by
      have hg := gaussianLaw_coordinateIncrement_hasSubgaussianMGF h.gaussianFactor j l
      convert hg using 1
      apply NNReal.coe_injective
      simp only [one_mul, NNReal.coe_pow, Real.coe_toNNReal _ (sq_nonneg _), canonicalDist, coe_nnnorm,
        gaussianCoordinateDistance])
  constructor
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hS
    rintro x ⟨i, hi⟩
    obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).surjective i
    exact ⟨b, j, by simpa only [copiedSelect_project_apply, copiedNetStatistic_apply,
      ordinarySum_copyArray_apply, hRep] using hi⟩
  · let E : Set (Fin k → Vector d) := {x | ∃ b : Fin k, ∃ j,
      coveringLocalGamma2Radius n m α ε Γ < |x b j - x b (rep j)|}
    have hmE : MeasurableSet E := by
      simp only [E, setOf_exists]
      refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun j => ?_
      have hEval (l : Fin d) : Measurable (fun x : Fin k → Vector d => x b l) :=
        (measurable_pi_apply l).comp (measurable_pi_apply b)
      exact measurableSet_lt measurable_const ((hEval j).sub (hEval _)).abs
    have hPush : (copyMeasure k h.gaussianTarget).real E =
        (gaussianLaw (gaussianBlockFactor k h.gaussianFactor)).real ((@splitGaussianSample k d) ⁻¹' E) := by
      change (copyMeasure k (gaussianLaw h.gaussianFactor)).real E = _
      rw [← map_splitGaussianLaw_blockFactor h.gaussianFactor,
        map_measureReal_apply measurable_splitGaussianSample hmE]
    rw [gaussianTarget_copyArray h hk]
    refine (measureReal_mono (s₂ := (@splitGaussianSample k d) ⁻¹' E) ?_ (measure_ne_top _ _)).trans ?_
    · rintro g ⟨i, hi⟩
      obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).surjective i
      exact ⟨b, j, by simpa only [copiedSelect_project_apply, splitGaussianSample, blockIndex, hRep] using hi⟩
    · rw [← hPush]
      simpa only [NNReal.coe_one, one_mul, id_eq, E] using hG

private theorem ordinarySum_localGamma2MGF (h : Observations μ X) {K : ℝ} (hK : 0 ≤ K)
    (hPsi : CoveringPsiTwo h K) (j l : Fin d) :
    HasSubgaussianMGF (fun ω => ordinarySum X ω j - ordinarySum X ω l)
      (((Real.sqrt 8 * K).toNNReal * canonicalDist (factorRows h.gaussianFactor) j l)^2) μ := by
  obtain ⟨q, hq, hBudget⟩ := hPsi j l
  have h := h.ordinarySum_dyadicMGF q hq hBudget
  convert h using 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_pow, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg 8) hK),
    Real.coe_toNNReal _ (sq_nonneg _), canonicalDist, coe_nnnorm, gaussianCoordinateDistance]
  ring

/-- The actual ordinary sum admits the covering rectangle comparison with
local Gaussian chaining cost in place of a Dudley entropy integral. -/
theorem Observations.ordinary_covering_relative_of_local_gamma2 (h : Observations μ X)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε Γ δ : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (S : Finset (Fin d)) (rep : Fin d → Fin d)
    (hMinimal : S.card = gaussianCoordinateCoveringNumber h.gaussianFactor ε)
    (hClose : ∀ j, rep j ∈ S ∧ gaussianCoordinateDistance h.gaussianFactor j (rep j) ≤ ε)
    (hCost : ∀ s ∈ S, coordinateBallGamma2 (canonicalDist (factorRows h.gaussianFactor)) s ε ≤ Γ)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n (gaussianCoordinateCoveringNumber h.gaussianFactor ε)
          (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      2 / (n : ℝ)^2 + 2 * ((Real.sqrt 8 * K) * coveringLocalGamma2Radius n S.card α ε Γ +
        coveringLocalGamma2Radius n S.card α ε Γ) * tailAdjustedWidth h.gaussianWidth α ≤ δ) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hm : 1 ≤ S.card := by rw [hMinimal]; exact gaussianCoordinateCoveringNumber_pos _ h.dimension _
  have hp : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  have hη : 0 ≤ (Real.sqrt 8 * K) * coveringLocalGamma2Radius n S.card α ε Γ := by
    unfold coveringLocalGamma2Radius
    positivity
  refine localGamma2_relative_of_sample_displacement h S rep hε hΓ hClose hCost
    (ordinarySum X) h.measurable_ordinarySum A hEnvelope hα hTail hη hSmall (β := 1 / (n : ℝ)^2) ?_ ?_
  · convert hRate using 1
    simp only [hMinimal]
    ring
  · intro k hk
    have h := copied_localGamma2_oscillation_le (k := k) (ordinarySum X) h.measurable_ordinarySum
      h.gaussianFactor (Real.sqrt 8 * K).toNNReal S rep hn hm hα (hTail.trans hp) hk hε hClose hCost
      (ordinarySum_localGamma2MGF h hK.le hPsi)
    simpa only [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg 8) hK.le)] using h

private theorem empiricalSecondMoment_localGamma2MGF (h : Observations μ X)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (hPsi : CoveringPsiTwo h K) (j l : Fin d) :
    HasSubgaussianMGF (fun ω => empiricalSecondMoment X ω j - empiricalSecondMoment X ω l)
      (((Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K).toNNReal *
        canonicalDist (factorRows h.gaussianFactor) j l) ^ 2) μ := by
  obtain ⟨q, hq, hBudget⟩ := hPsi j l
  have h := h.empiricalSecondMoment_dyadicMGF hEnvelope q hq hBudget
  convert h using 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_pow, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity :
    0 ≤ Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K),
    Real.coe_toNNReal _ (sq_nonneg _), canonicalDist, coe_nnnorm, gaussianCoordinateDistance]
  ring

private theorem copied_netMoment_le_localGamma2_budget (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) (S : Finset (Fin d)) {α : ℝ} {k : ℕ}
    (hS : 1 ≤ S.card) (hα : 0 < α) (hα₁ : α ≤ 1) (hk : (k : ℝ) ≤ 1 / α) :
    let u := 2 * rectangleLogScale n S.card α
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j ∈ S,
      ordinarySumRadius (B : ℝ) n u < |ordinarySum X (x b) j| ∨
        empiricalSecondMomentRadius (B : ℝ) n u < |empiricalSecondMoment X (x b) j - 1|} ≤
      4 / (n : ℝ)^2 := by
  let u := 2 * rectangleLogScale n S.card α
  let E (j : Fin d) : Set Ω := {ω | ordinarySumRadius (B : ℝ) n u < |ordinarySum X ω j| ∨
    empiricalSecondMomentRadius (B : ℝ) n u < |empiricalSecondMoment X ω j - 1|}
  let F := ⋃ j ∈ S, E j
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hu : 0 < u := by dsimp [u]; linarith only [rectangleLogScale_ge_one_local hn hS hα hα₁]
  have hE (j : Fin d) : E j = {ω | ordinarySumRadius (B : ℝ) n u < |ordinarySum X ω j|} ∪
      {ω | empiricalSecondMomentRadius (B : ℝ) n u < |empiricalSecondMoment X ω j - 1|} := rfl
  have hF : MeasurableSet F := by
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro _
    rw [hE]
    have hW := (measurable_pi_apply j).comp h.measurable_ordinarySum
    have hV := (measurable_pi_apply j).comp h.measurable_empiricalSecondMoment
    exact (measurableSet_lt measurable_const hW.abs).union
      (measurableSet_lt measurable_const (hV.sub_const 1).abs)
  have hBase : μ.real F ≤ 4 * ((S.card : ℝ) * Real.exp (-u)) := by
    refine (measureReal_biUnion_finset_le S E).trans ?_
    calc
      _ ≤ ∑ _j ∈ S, 4 * Real.exp (-u) := Finset.sum_le_sum (fun j _ => by
        rw [hE]
        have hW := h.ordinarySum_coordinate_tail (NNReal.coe_nonneg B) hEnvelope hu j
        have hV := h.empiricalSecondMoment_coordinate_tail (NNReal.coe_nonneg B) hEnvelope hu j
        exact (measureReal_union_le _ _).trans (by linarith only [hW, hV]))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  let event (b : Fin k) := (fun x : Fin k → Ω => x b) ⁻¹' F
  have hEval (b : Fin k) : (copyMeasure k μ).real (event b) = μ.real F := by
    change (copyMeasure k μ).real ((fun x => x b) ⁻¹' F) = _
    rw [← map_measureReal_apply (measurable_pi_apply b) hF, map_copy_eval]
  have hEq : {x : Fin k → Ω | ∃ b : Fin k, ∃ j ∈ S,
      ordinarySumRadius (B : ℝ) n u < |ordinarySum X (x b) j| ∨
        empiricalSecondMomentRadius (B : ℝ) n u < |empiricalSecondMoment X (x b) j - 1|} = ⋃ b, event b := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, event, mem_preimage, F, E, exists_prop]
  change (copyMeasure k μ).real _ ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ b : Fin k, (copyMeasure k μ).real (event b) := measureReal_iUnion_fintype_le event
    _ = (k : ℝ) * μ.real F := by simp [hEval]
    _ ≤ (k : ℝ) * (4 * ((S.card : ℝ) * Real.exp (-u))) :=
      mul_le_mul_of_nonneg_left hBase (Nat.cast_nonneg k)
    _ = 4 * ((k : ℝ) * (S.card : ℝ) * Real.exp (-u)) := by ring
    _ ≤ _ := by
      rw [show 4 / (n : ℝ)^2 = 4 * (1 / (n : ℝ)^2) by ring]
      exact mul_le_mul_of_nonneg_left (copied_exp_localGamma2_budget hn hS hα hα₁ hk) (by norm_num)

/-- The radius for restoring the self-normalized coordinates from the
ordinary sum on their representatives. -/
def coveringLocalGamma2SelfNormalizedRadius (n m : ℕ) (B K α ε Γ : ℝ) : ℝ :=
  let u := 2 * rectangleLogScale n m α
  let R := coveringLocalGamma2Radius n m α ε Γ
  let w := Real.sqrt 8 * K * R
  let v := Real.sqrt 128 * B / Real.sqrt (n : ℝ) * K * R
  2 * w + 2 * ordinarySumRadius B n u * (empiricalSecondMomentRadius B n u + v)

/-- The actual self-normalized sum admits the same local chaining substitution.
Its denominator remains positive on the copied displacement event under the
stated net variance and local oscillation bound. -/
theorem Observations.selfNormalized_covering_relative_of_local_gamma2 (h : Observations μ X)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε Γ δ : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (S : Finset (Fin d)) (rep : Fin d → Fin d)
    (hMinimal : S.card = gaussianCoordinateCoveringNumber h.gaussianFactor ε)
    (hClose : ∀ j, rep j ∈ S ∧ gaussianCoordinateDistance h.gaussianFactor j (rep j) ≤ ε)
    (hCost : ∀ s ∈ S, coordinateBallGamma2 (canonicalDist (factorRows h.gaussianFactor)) s ε ≤ Γ)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hFloor : empiricalSecondMomentRadius (B : ℝ) n (2 * rectangleLogScale n S.card α) +
      Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K * coveringLocalGamma2Radius n S.card α ε Γ ≤ 1 / 2)
    (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n (gaussianCoordinateCoveringNumber h.gaussianFactor ε)
          (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      7 / (n : ℝ)^2 + 2 * (coveringLocalGamma2SelfNormalizedRadius n S.card (B : ℝ) K α ε Γ +
        coveringLocalGamma2Radius n S.card α ε Γ) * tailAdjustedWidth h.gaussianWidth α ≤ δ) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ := by
  classical
  let u := 2 * rectangleLogScale n S.card α
  let R := coveringLocalGamma2Radius n S.card α ε Γ
  let w := Real.sqrt 8 * K * R
  let v := Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K * R
  let q := ordinarySumRadius (B : ℝ) n u
  let r := empiricalSecondMomentRadius (B : ℝ) n u
  let η := coveringLocalGamma2SelfNormalizedRadius n S.card (B : ℝ) K α ε Γ
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hm : 1 ≤ S.card := by rw [hMinimal]; exact gaussianCoordinateCoveringNumber_pos _ h.dimension _
  have hp : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
  have hα₁ : α ≤ 1 := hTail.trans hp
  have hu : 0 ≤ u := by dsimp [u]; linarith only [rectangleLogScale_ge_one_local hn hm hα hα₁]
  have hη : 0 ≤ η := by
    dsimp only [η, coveringLocalGamma2SelfNormalizedRadius, ordinarySumRadius, empiricalSecondMomentRadius,
      coveringLocalGamma2Radius]
    positivity
  refine localGamma2_relative_of_sample_displacement h S rep hε hΓ hClose hCost
    (selfNormalizedSum X) h.measurable_selfNormalizedSum A hEnvelope hα hTail hη hSmall
      (β := 6 / (n : ℝ)^2) ?_ ?_
  · convert hRate using 1
    dsimp only [η]
    simp only [hMinimal]
    ring
  · intro k hk
    let badW : Set (Fin k → Ω) := {x | ∃ b : Fin k, ∃ j,
      w < |ordinarySum X (x b) j - ordinarySum X (x b) (rep j)|}
    let badV : Set (Fin k → Ω) := {x | ∃ b : Fin k, ∃ j,
      v < |empiricalSecondMoment X (x b) j - empiricalSecondMoment X (x b) (rep j)|}
    let badNet : Set (Fin k → Ω) := {x | ∃ b : Fin k, ∃ j ∈ S,
      q < |ordinarySum X (x b) j| ∨ r < |empiricalSecondMoment X (x b) j - 1|}
    have hW : (copyMeasure k μ).real badW ≤ 1 / (n : ℝ)^2 := by
      have h := copied_localGamma2_oscillation_le (k := k) (ordinarySum X) h.measurable_ordinarySum
        h.gaussianFactor (Real.sqrt 8 * K).toNNReal S rep hn hm hα hα₁ hk hε hClose hCost
        (ordinarySum_localGamma2MGF h hK.le hPsi)
      simpa only [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg 8) hK.le)] using h
    have hV : (copyMeasure k μ).real badV ≤ 1 / (n : ℝ)^2 := by
      have h := copied_localGamma2_oscillation_le (k := k) (empiricalSecondMoment X) h.measurable_empiricalSecondMoment
        h.gaussianFactor (Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K).toNNReal S rep
        hn hm hα hα₁ hk hε hClose hCost (empiricalSecondMoment_localGamma2MGF h hEnvelope hK.le hPsi)
      simpa only [Real.coe_toNNReal _ (by positivity :
        0 ≤ Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K)] using h
    have hNet : (copyMeasure k μ).real badNet ≤ 4 / (n : ℝ)^2 :=
      copied_netMoment_le_localGamma2_budget h hEnvelope S hm hα hα₁ hk
    have hSub : {x : Fin k → Ω | ∃ b : Fin k, ∃ j,
        η < |selfNormalizedSum X (x b) j - ordinarySum X (x b) (rep j)|} ⊆
        (badW ∪ badV) ∪ badNet := by
      rintro x ⟨b, j, hj⟩
      by_contra hb
      have hw : |ordinarySum X (x b) j - ordinarySum X (x b) (rep j)| ≤ w :=
        le_of_not_gt fun hh => hb (Or.inl (Or.inl ⟨b,j,hh⟩))
      have hv : |empiricalSecondMoment X (x b) j - empiricalSecondMoment X (x b) (rep j)| ≤ v :=
        le_of_not_gt fun hh => hb (Or.inl (Or.inr ⟨b,j,hh⟩))
      have hNetGood : ¬ (q < |ordinarySum X (x b) (rep j)| ∨
          r < |empiricalSecondMoment X (x b) (rep j) - 1|) :=
        fun hh => hb (Or.inr ⟨b, rep j, (hClose j).1, hh⟩)
      exact (not_lt_of_ge (selfNormalized_net_displacement X (x b) j (rep j)
        (le_of_not_gt (not_or.mp hNetGood).1) (le_of_not_gt (not_or.mp hNetGood).2) hw hv hFloor)) hj
    change (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j,
      η < |selfNormalizedSum X (x b) j - ordinarySum X (x b) (rep j)|} ≤ 6 / (n : ℝ)^2
    calc
      _ ≤ (copyMeasure k μ).real ((badW ∪ badV) ∪ badNet) := measureReal_mono hSub (measure_ne_top _ _)
      _ ≤ ((copyMeasure k μ).real badW + (copyMeasure k μ).real badV) + (copyMeasure k μ).real badNet :=
        (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      _ ≤ 1 / (n : ℝ)^2 + 1 / (n : ℝ)^2 + 4 / (n : ℝ)^2 := add_le_add (add_le_add hW hV) hNet
      _ = _ := by ring


/-- The local chaining comparison for the ordinary sum with the infimum
definition of the ψ₂ norm. -/
theorem Observations.ordinary_covering_relative_of_local_gamma2_of_orliczNorm (h : Observations μ X)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε Γ δ : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwoNorm h K) (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (S : Finset (Fin d)) (rep : Fin d → Fin d)
    (hMinimal : S.card = gaussianCoordinateCoveringNumber h.gaussianFactor ε)
    (hClose : ∀ j, rep j ∈ S ∧ gaussianCoordinateDistance h.gaussianFactor j (rep j) ≤ ε)
    (hCost : ∀ s ∈ S, coordinateBallGamma2 (canonicalDist (factorRows h.gaussianFactor)) s ε ≤ Γ)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n (gaussianCoordinateCoveringNumber h.gaussianFactor ε)
          (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      2 / (n : ℝ)^2 + 2 * ((Real.sqrt 8 * K) * coveringLocalGamma2Radius n S.card α ε Γ +
        coveringLocalGamma2Radius n S.card α ε Γ) * tailAdjustedWidth h.gaussianWidth α ≤ δ) :
    |exitProbability μ (ordinarySum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ :=
  h.ordinary_covering_relative_of_local_gamma2 hEnvelope hK (
    (coveringPsiTwo_iff_orliczNorm h hK.le).2 hPsi) hε hΓ S rep hMinimal hClose hCost A hα hTail
    hSmall hRate


/-- The local chaining comparison for the self-normalized sum with the
infimum definition of the ψ₂ norm. -/
theorem Observations.selfNormalized_covering_relative_of_local_gamma2_of_orliczNorm (h : Observations μ X)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε Γ δ : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwoNorm h K) (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (S : Finset (Fin d)) (rep : Fin d → Fin d)
    (hMinimal : S.card = gaussianCoordinateCoveringNumber h.gaussianFactor ε)
    (hClose : ∀ j, rep j ∈ S ∧ gaussianCoordinateDistance h.gaussianFactor j (rep j) ≤ ε)
    (hCost : ∀ s ∈ S, coordinateBallGamma2 (canonicalDist (factorRows h.gaussianFactor)) s ε ≤ Γ)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hFloor : empiricalSecondMomentRadius (B : ℝ) n (2 * rectangleLogScale n S.card α) +
      Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K * coveringLocalGamma2Radius n S.card α ε Γ ≤ 1 / 2)
    (hSmall : δ ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
        (boundedRelativeRate n (gaussianCoordinateCoveringNumber h.gaussianFactor ε)
          (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      7 / (n : ℝ)^2 + 2 * (coveringLocalGamma2SelfNormalizedRadius n S.card (B : ℝ) K α ε Γ +
        coveringLocalGamma2Radius n S.card α ε Γ) * tailAdjustedWidth h.gaussianWidth α ≤ δ) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ :=
  h.selfNormalized_covering_relative_of_local_gamma2 hEnvelope hK (
    (coveringPsiTwo_iff_orliczNorm h hK.le).2 hPsi) hε hΓ S rep hMinimal hClose hCost A hα hTail
    hFloor hSmall hRate

end Observations

end

end ModerateDeviations
