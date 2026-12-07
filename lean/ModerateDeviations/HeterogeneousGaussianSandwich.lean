import ModerateDeviations.HeterogeneousScoreSandwich

/-! Turning the grouped cutoff estimates into an actual rectangle error. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- Both grouped cutoff expectations control the actual rectangle exit.
The Gaussian smoothing loss and the two expectation comparisons enter with
their respective additive errors. -/
theorem groupedScoreTest_exit_le_of_integral_comparison
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ} (hC : Fintype.card C ≤ 2)
    (group : C → Finset (Fin d)) (hGroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (P G : Measure (Vector d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (A : ClosedRectangle d)
    (hA : A.carrier = {x | groupedScoreMaximum group hGroup sign bound x ≤ 0})
    {τ lam δ₁ δ₂ η₁ η₂ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hCmp₁ : |(∫ x, groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ∂P) -
      (∫ x, groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ∂G)| ≤ δ₁)
    (hCmp₂ : |(∫ x, groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x ∂P) -
      (∫ x, groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x ∂G)| ≤ δ₂)
    (hLoss₁ : G.real A.carrier -
      (∫ x, groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ∂G) ≤ η₁)
    (hLoss₂ : (∫ x, groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x ∂G) -
      G.real A.carrier ≤ η₂) :
    |P.real A.carrierᶜ - G.real A.carrierᶜ| ≤ max (δ₁ + η₁) (δ₂ + η₂) := by
  let lower := groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff
  let upper := groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff
  let cutoff := A.carrier.indicator (fun _ => (1 : ℝ))
  have h01 (o f s : ℝ) :
      ∀ x, 0 ≤ groupedScoreTest group sign bound τ lam o f s heterogeneousCutoff x ∧
        groupedScoreTest group sign bound τ lam o f s heterogeneousCutoff x ≤ 1 :=
    fun x => ⟨heterogeneousCutoff_nonneg _, heterogeneousCutoff_le_one _⟩
  have hI (o f s : ℝ) :
      Integrable (groupedScoreTest group sign bound τ lam o f s heterogeneousCutoff) P := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_groupedScoreTest group sign bound τ lam
      o f s heterogeneousCutoff_contDiff.continuous.measurable).aestronglyMeasurable
    exact ae_of_all P (fun x => by
      rw [Real.norm_of_nonneg (h01 o f s x).1]
      exact (h01 o f s x).2)
  have hCut : Integrable cutoff P := (integrable_const _).indicator A.measurableSet_carrier
  have hCutEq : (∫ x, cutoff x ∂P) = P.real A.carrier := by
    rw [show cutoff = A.carrier.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator A.measurableSet_carrier, setIntegral_const, smul_eq_mul, mul_one]
  have hL (x) : lower x ≤ cutoff x ∧ cutoff x ≤ upper x := by
    have h := groupedScoreTest_sandwich hC group hGroup sign bound x hτ hlam
    by_cases hx : groupedScoreMaximum group hGroup sign bound x ≤ 0
    · have hx' : x ∈ A.carrier := hA ▸ hx
      simpa only [lower, upper, cutoff, hx, if_true, Set.indicator_of_mem hx'] using h
    · have hx' : x ∉ A.carrier := hA ▸ hx
      simpa only [lower, upper, cutoff, hx, if_false, Set.indicator_of_not_mem hx'] using h
  have hLower : (∫ x, lower x ∂P) ≤ P.real A.carrier :=
    (integral_mono (hI 1 1 0) hCut (fun x => (hL x).1)).trans_eq hCutEq
  have hUpper : P.real A.carrier ≤ ∫ x, upper x ∂P :=
    hCutEq.symm.trans_le (integral_mono hCut (hI (-2) (-1) 2) (fun x => (hL x).2))
  change |(∫ x, lower x ∂P) - (∫ x, lower x ∂G)| ≤ δ₁ at hCmp₁
  change |(∫ x, upper x ∂P) - (∫ x, upper x ∂G)| ≤ δ₂ at hCmp₂
  change G.real A.carrier - (∫ x, lower x ∂G) ≤ η₁ at hLoss₁
  change (∫ x, upper x ∂G) - G.real A.carrier ≤ η₂ at hLoss₂
  rw [measureReal_compl A.measurableSet_carrier, measureReal_compl A.measurableSet_carrier,
    measureReal_univ_eq_one, measureReal_univ_eq_one]
  have hOne := le_max_left (δ₁ + η₁) (δ₂ + η₂)
  have hTwo := le_max_right (δ₁ + η₁) (δ₂ + η₂)
  exact abs_le.mpr ⟨by linarith only [hUpper, (abs_le.mp hCmp₂).2, hLoss₂, hTwo],
    by linarith only [hLower, (abs_le.mp hCmp₁).1, hLoss₁, hOne]⟩

end

end ModerateDeviations
