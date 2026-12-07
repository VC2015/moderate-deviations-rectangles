import ModerateDeviations.HeterogeneousGaussianSandwich
import ModerateDeviations.HeterogeneousGaussianSmoothing
import ModerateDeviations.HeterogeneousGroupedEndpoint

/-! The actual sample and Gaussian rectangle errors from the grouped comparisons. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The finite grouped replacement and Gaussian endpoint estimates combine
at the actual sampling rectangle. The near-face count is the explicit
Gaussian input for the smoothing loss. -/
theorem Observations.groupedExit_comparison_of_band_count
    {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [Nonempty C]
    {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    (hC : Fintype.card C ≤ 2) (group : C → Finset (Fin d)) (hGroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, |sign c j| = 1)
    (A : ClosedRectangle d)
    (hA : A.carrier = {x | groupedScoreMaximum group hGroup sign bound x ≤ 0})
    {q K B τ lam a K₁ K₂ K₃ : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 < K)
    (hB : 0 < B) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlam : 1 ≤ lam) (ha : 0 < a)
    (hTemp : 2 * a ≤ lam) (hK₁ : 0 ≤ K₁)
    (hχ₁ : ∀ t, |deriv heterogeneousCutoff t| ≤ K₁)
    (hχ₂ : ∀ t, |iteratedDeriv 2 heterogeneousCutoff t| ≤ K₂)
    (hχ₃ : ∀ t, |iteratedDeriv 3 heterogeneousCutoff t| ≤ K₃)
    (hBand : HeterogeneousGaussianBandCount h.gaussianFactor group hGroup sign bound a)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8)
    (hRadius : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) (n + 1)
      (2 * Real.log ((n + 1 : ℕ) : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2) :
    let N := (n : ℝ) + 1
    let u := 2 * Real.log ((n + 1 : ℕ) : ℝ) + Real.log (d : ℝ)
    let D := (20480 * (4927 : ℝ) ^ 3 * (replacementCutoffConstant K₁ K₂ K₃ / τ ^ 3) *
      Real.exp (18 * lam)) * (4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * N ^ (-(q / 2)))
    let L := ∑ c, 2000 * (Real.log (Real.exp 1 * ((group c).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)
    let r := N * (D * (L + L) + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2))))
    let g := K₁ / τ * gaussianEndpointScoreRadius (K ^ (2 / q)) (n + 1) u
    let e := 4 / ((n + 1 : ℕ) : ℝ) ^ 2
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      max (r + (g + e) + (3 * replacementScoreHazardConstant * τ + (1 + 4 * a) / (lam * τ)))
        (r + (3 * g + e) + (5 * replacementScoreHazardConstant * τ + 6 * (1 + 4 * a) / (lam * τ))) := by
  intro N u D L r g e
  let F (o f s : ℝ) := groupedScoreTest group sign bound τ lam o f s heterogeneousCutoff
  let P := μ.map (selfNormalizedSum X)
  let G := h.gaussianTarget
  let J := h.matchedRowHybrid (n + 1)
  let T : (Fin (n + 1) → Vector d) → Vector d :=
    selfNormalizedSum (fun i (v : Fin (n + 1) → Vector d) => v i)
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map h.measurable_selfNormalizedSum.aemeasurable
  have hlam₀ : 0 < lam := zero_lt_one.trans_le hlam
  have hχabs (t : ℝ) : |heterogeneousCutoff t| ≤ 1 := by
    rw [abs_of_nonneg (heterogeneousCutoff_nonneg t)]
    exact heterogeneousCutoff_le_one t
  let C₁ : NNReal := ⟨K₁, hK₁⟩
  have hχLip : LipschitzWith C₁ heterogeneousCutoff := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (heterogeneousCutoff_contDiff.differentiable (by decide))
    intro x
    exact_mod_cast (by simpa only [Real.norm_eq_abs] using hχ₁ x)
  have hχ01 (t : ℝ) : heterogeneousCutoff t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨heterogeneousCutoff_nonneg t, heterogeneousCutoff_le_one t⟩
  have hMeasF (o f s : ℝ) : Measurable (F o f s) :=
    measurable_groupedScoreTest group sign bound τ lam o f s heterogeneousCutoff_contDiff.continuous.measurable
  have hRep (o f s : ℝ) (hf : |f| ≤ 1) (hs : |s| ≤ 2) :
      |(∫ x, F o f s x ∂P) - (∫ v, F o f s (T v) ∂J)| ≤ r := by
    have hComp := h.integral_groupedScoreTest_sub_matchedGaussianProduct_le
      (offset := o) group hGroup sign bound
      hSign hτ hτ₁ hlam hf hs heterogeneousCutoff_contDiff hχabs hχ₁ hχ₂ hχ₃
      hq₂ hq₃ hK.le hB hInt hMom hRemoved hLoss
    rw [show (∫ x, F o f s x ∂P) = ∫ ω, F o f s (selfNormalizedSum X ω) ∂μ by
      exact integral_map h.measurable_selfNormalizedSum.aemeasurable (hMeasF o f s).aestronglyMeasurable]
    dsimp only [J]
    rw [h.matchedRowHybrid_all]
    exact hComp
  have hEnd (o f s : ℝ) :
      |(∫ v, F o f s (T v) ∂J) - (∫ x, F o f s x ∂G)| ≤ (|f| + |s|) * g + e := by
    have hComp := h.matchedRowHybrid_integral_groupedScoreTest_sub_le hq₂ hK hInt hMom hRadius
      group hGroup sign bound hSign hτ hlam₀ o f s hχLip hχ01
    refine hComp.trans_eq ?_
    dsimp only [C₁, NNReal.coe_mk, g, u, e]
    ring
  have hCₗ := (abs_sub_le _ (∫ v, F 1 1 0 (T v) ∂J) _).trans
    (add_le_add (hRep 1 1 0 (by norm_num) (by norm_num)) (hEnd 1 1 0))
  have hCᵤ := (abs_sub_le _ (∫ v, F (-2) (-1) 2 (T v) ∂J) _).trans
    (add_le_add (hRep (-2) (-1) 2 (by norm_num) (by norm_num)) (hEnd (-2) (-1) 2))
  have hDiag (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hSmooth := gaussianGroupedScoreTest_expectation_losses_of_band_count hC h.gaussianFactor
    hDiag group hGroup sign bound (fun c j _ => hSign c j) ha hTemp hτ hBand
  have hSmooth' : G.real A.carrier - (∫ x, F 1 1 0 x ∂G) ≤
        3 * replacementScoreHazardConstant * τ + (1 + 4 * a) / (lam * τ) ∧
      (∫ x, F (-2) (-1) 2 x ∂G) - G.real A.carrier ≤
        5 * replacementScoreHazardConstant * τ + 6 * (1 + 4 * a) / (lam * τ) := by
    rw [hA]
    exact hSmooth
  have hP : P.real A.carrierᶜ = exitProbability μ (selfNormalizedSum X) A := by
    rw [Measure.real, Measure.map_apply h.measurable_selfNormalizedSum A.measurableSet_carrier.compl]
    rfl
  rw [← hP]
  have hThree : |(-1 : ℝ)| + |(2 : ℝ)| = 3 := by norm_num
  exact groupedScoreTest_exit_le_of_integral_comparison hC group hGroup sign bound P G A hA hτ hlam₀
    (by simpa only [abs_one, abs_zero, add_zero, one_mul] using hCₗ)
    (by simpa only [hThree] using hCᵤ)
    hSmooth'.1 hSmooth'.2

end

end ModerateDeviations
