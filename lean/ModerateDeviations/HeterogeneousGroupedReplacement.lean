import ModerateDeviations.HeterogeneousGroupMoment
import ModerateDeviations.HeterogeneousReplacementMoments

/-!
# The replacement cost for a grouped smooth test

The actual mixed rows control the retained scale of each group. The
matched incoming moments and the good/bad telescope then give a single
bound for the smooth test throughout the product path.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

namespace Observations

set_option maxHeartbeats 1000000 in
/-- A uniform row-error bound in terms of the two retained weighted
moments gives the grouped good-state replacement cost, together with the
same total probability of small retained denominators. -/
theorem integral_sub_matchedGaussianProduct_le_grouped_of_rowErrors
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    {C C' : Type*} [Fintype C] [Nonempty C] [Fintype C'] [Nonempty C']
    {J : C → Type*} [∀ c, Fintype (J c)] [∀ c, Nonempty (J c)]
    {J' : C' → Type*} [∀ c, Fintype (J' c)] [∀ c, Nonempty (J' c)]
    (group : ∀ c, J c → Fin d) (group' : ∀ c, J' c → Fin d)
    (test : (Fin (n + 1) → Vector d) → ℝ) (hTest : Measurable test) (hTestBound : ∀ a, |test a| ≤ 1)
    (R : Fin (n + 1) → (Fin n → Vector d) → RetainedReplacementStep C C' (Fin d))
    {q K B M : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hB : 0 < B) (hM : 0 ≤ M)
    (hXq : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    let N := (n : ℝ) + 1
    let E := {a : Fin n → Vector d | ∀ j, N / 2 ≤ ∑ l, a l j ^ 2}
    let D := M * (4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * N ^ (-(q / 2)))
    let L :=
      (∑ c, 2000 * (Real.log (Real.exp 1 * (Fintype.card (J c) : ℝ))) ^ (q / 2) * (2 * Real.exp 1)) +
      (∑ c, 2000 * (Real.log (Real.exp 1 * (Fintype.card (J' c) : ℝ))) ^ (q / 2) * (2 * Real.exp 1))
    (∀ i s, s ∈ E → (R i s).first.Valid) →
    (∀ i s, s ∈ E → (R i s).second.Valid) →
    (∀ i s, s ∈ E → ∀ c, (R i s).first.groupScale c = retainedGroupScale (group c) s) →
    (∀ i s, s ∈ E → ∀ c, (R i s).second.groupScale c = retainedGroupScale (group' c) s) →
    (∀ i s, s ∈ E → ∀ c j, |(R i s).firstScale c j| ≤ (R i s).first.groupScale c / Real.sqrt (N / 2)) →
    (∀ i s, s ∈ E → ∀ c j, |(R i s).secondScale c j| ≤ (R i s).second.groupScale c / Real.sqrt (N / 2)) →
    (∀ i s, s ∈ E →
      |(∫ ω, test (i.insertNth (X i ω) s) ∂μ) -
        ∫ z, test (i.insertNth z s) ∂gaussianLaw (h.matchedRowGaussianFactor i)| ≤
        M * ((∫ ω, (R i s).weightedMoment q (X i ω) ∂μ) +
          ∫ z, (R i s).weightedMoment q z ∂gaussianLaw (h.matchedRowGaussianFactor i))) →
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
        ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤
      N * (D * L + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) := by
  intro N E D L hValidFirst hValidSecond hGroup hGroup' hScale hScale' hRowError
  let g (s : Fin n → Vector d) :=
    (∑ c, retainedGroupScale (group c) s ^ q) + (∑ c, retainedGroupScale (group' c) s ^ q)
  have hN : 0 < N := by dsimp [N]; positivity
  have hq₀ : 0 ≤ q := by linarith
  have hE : MeasurableSet E := measurableSet_matchedRetained_good_denominator _
  have hRemoved' (i : Fin (n + 1)) (j : Fin d) : (∫ ω, X i ω j ^ 2 ∂μ) < N :=
    (hRemoved i j).trans_lt (div_lt_self hN (by norm_num))
  have hGood (i : Fin (n + 1)) := h.integral_matchedRetained_sum_groupScale_rpow_le i group hq₀ hq₃ hE
    (fun _ hs => hs) (hRemoved' i)
  have hGood' (i : Fin (n + 1)) := h.integral_matchedRetained_sum_groupScale_rpow_le i group' hq₀ hq₃ hE
    (fun _ hs => hs) (hRemoved' i)
  have hgInt (i : Fin (n + 1)) : IntegrableOn g E (h.matchedRowRetainedLaw i) :=
    (hGood i).1.add (hGood' i).1
  have hg (i : Fin (n + 1)) : (∫ s in E, g s ∂h.matchedRowRetainedLaw i) ≤ L := by
    have h₁ := (hGood i).1
    have h₂ := (hGood' i).1
    change Integrable _ ((h.matchedRowRetainedLaw i).restrict E) at h₁ h₂
    rw [show g = _ from rfl, integral_add h₁ h₂]
    exact add_le_add (hGood i).2 (hGood' i).2
  have hGauss : 0 ≤ ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1 :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hTel := h.integral_sub_matchedGaussianProduct_le_good_bad_of_rowErrors test hTest hTestBound
    (fun _ => E) (fun _ => hE) (fun _ s => D * g s) (fun i => (hgInt i).const_mul D)
  apply (hTel ?_).trans
  · calc
      _ ≤ ∑ _i : Fin (n + 1), (D * L + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hg i) hD)
          (mul_le_mul_of_nonneg_left
            (h.matchedRetained_bad_denominator_probability_le i hB hq₂ hK hXq hMom (hRemoved i) hLoss)
            (by norm_num))
      _ = _ := by
        simp [N, nsmul_eq_mul, Nat.cast_add]
        ring
  · intro i s hs
    have hMoments := (R i s).integral_weightedMoment_add_rowGaussian_le_good_denominators h i
      (h.matchedRowGaussianFactor i) (h.matchedRowGaussianFactor_covariance i)
      (hValidFirst i s hs) (hValidSecond i s hs) hq₂ hq₃ hK (by simpa [N, Nat.cast_add] using hScale i s hs)
      (by simpa [N, Nat.cast_add] using hScale' i s hs) (hXq i) (hMom i)
    simp_rw [hGroup i s hs, hGroup' i s hs] at hMoments
    exact (hRowError i s hs).trans
      ((mul_le_mul_of_nonneg_left hMoments hM).trans_eq (by dsimp [D, g, N]; push_cast; ring))

set_option maxHeartbeats 1000000 in
/-- The grouped Taylor telescope under rowwise covariance matching. The
first term is the good-state weighted Taylor error and the second term
bounds the total probability of small retained denominators. -/
theorem integral_sub_matchedGaussianProduct_le_grouped
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    {C C' : Type*} [Fintype C] [Nonempty C] [Fintype C'] [Nonempty C']
    {J : C → Type*} [∀ c, Fintype (J c)] [∀ c, Nonempty (J c)]
    {J' : C' → Type*} [∀ c, Fintype (J' c)] [∀ c, Nonempty (J' c)]
    (group : ∀ c, J c → Fin d) (group' : ∀ c, J' c → Fin d)
    (test : (Fin (n + 1) → Vector d) → ℝ) (hTest : Measurable test) (hTestBound : ∀ a, |test a| ≤ 1)
    (R : Fin (n + 1) → (Fin n → Vector d) → RetainedReplacementStep C C' (Fin d))
    {q K B τ lam K₁ K₂ K₃ : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hB : 0 < B)
    (hτ : 0 < τ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hXq : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    let N := (n : ℝ) + 1
    let E := {a : Fin n → Vector d | ∀ j, N / 2 ≤ ∑ l, a l j ^ 2}
    let D := (20480 * (4927 : ℝ) ^ 3 * (replacementCutoffConstant K₁ K₂ K₃ / τ ^ 3) *
      Real.exp (18 * lam)) * (4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * N ^ (-(q / 2)))
    let L :=
      (∑ c, 2000 * (Real.log (Real.exp 1 * (Fintype.card (J c) : ℝ))) ^ (q / 2) * (2 * Real.exp 1)) +
      (∑ c, 2000 * (Real.log (Real.exp 1 * (Fintype.card (J' c) : ℝ))) ^ (q / 2) * (2 * Real.exp 1))
    (∀ i s, s ∈ E → (R i s).SmoothBounds K₁ K₂ K₃) →
    (∀ i s, s ∈ E → ∀ y, |(R i s).parameters.cutoff y| ≤ 1) →
    (∀ i s, s ∈ E → ∀ y, test (i.insertNth y s) = (R i s).updatedTest y) →
    (∀ i s, s ∈ E → (R i s).parameters.scale = τ) →
    (∀ i s, s ∈ E → (R i s).temperature = lam) →
    (∀ i s, s ∈ E → ∀ c, (R i s).first.groupScale c = retainedGroupScale (group c) s) →
    (∀ i s, s ∈ E → ∀ c, (R i s).second.groupScale c = retainedGroupScale (group' c) s) →
    (∀ i s, s ∈ E → ∀ c j, |(R i s).firstScale c j| ≤ (R i s).first.groupScale c / Real.sqrt (N / 2)) →
    (∀ i s, s ∈ E → ∀ c j, |(R i s).secondScale c j| ≤ (R i s).second.groupScale c / Real.sqrt (N / 2)) →
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
        ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤
      N * (D * L + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) := by
  intro N E D L hSmooth hCutoff hTestOnGood hTau hLambda hGroup hGroup' hScale hScale'
  let M := 20480 * (4927 : ℝ)^3 * (replacementCutoffConstant K₁ K₂ K₃ / τ^3) * Real.exp (18 * lam)
  have hM : 0 ≤ M := by unfold M replacementCutoffConstant; positivity
  apply h.integral_sub_matchedGaussianProduct_le_grouped_of_rowErrors group group' test hTest hTestBound R
    hq₂ hq₃ hK hB hM hXq hMom hRemoved hLoss (fun i s hs => (hSmooth i s hs).validFirst)
    (fun i s hs => (hSmooth i s hs).validSecond) hGroup hGroup' hScale hScale'
  intro i s hs
  let A := h.matchedRowGaussianFactor i
  have hFibre : (∫ ω, test (i.insertNth (X i ω) s) ∂μ) =
      ∫ ω, (R i s).updatedTest (X i ω) ∂μ :=
    integral_congr_ae (ae_of_all μ fun ω => hTestOnGood i s hs (X i ω))
  have hGFibre : (∫ z, test (i.insertNth z s) ∂gaussianLaw A) =
      ∫ z, (R i s).updatedTest z ∂gaussianLaw A :=
    integral_congr_ae (ae_of_all _ fun z => hTestOnGood i s hs z)
  rw [hFibre, hGFibre]
  have hS := hSmooth i s hs
  have hBound := (R i s).integral_updatedTest_sub_rowGaussian_le h i A
    (h.matchedRowGaussianFactor_covariance i) hS.validFirst hS.validSecond
    hq₂ hq₃ hS.temperature_nonneg hS.scale_pos hS.scale_le_one
    hS.firstCoefficient_le hS.secondCoefficient_le hS.firstGain_range hS.secondGain_range
    hS.contDiff_cutoff (hCutoff i s hs) hS.cutoff_deriv_bound hS.cutoff_second_bound hS.cutoff_third_bound
    (hXq i)
  rw [RetainedReplacementStep.remainderConstant, hTau i s hs, hLambda i s hs] at hBound
  exact hBound

end Observations

end ModerateDeviations
