import ModerateDeviations.HeterogeneousManyGroupRetainedTest

/-! The finite exit comparison for arbitrary prescribed groups. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT ProbabilityTheory

noncomputable section

/-- The two many-group test expectation bounds imply the rectangle
exit bound when the signed correlations have a gap within each group. -/
theorem Observations.manyGroupExit_comparison_of_withinGroupGap
    {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [Nonempty C]
    {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (group : C → Finset (Fin d)) (hGroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, |sign c j| = 1)
    (A : ClosedRectangle d)
    (hA : A.carrier = {x | groupedScoreMaximum group hGroup sign bound x ≤ 0})
    {q K τ lam a K₁ R : ℝ} (hq₂ : 2 ≤ q) (hK : 0 < K)
    (hτ : 0 < τ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hGap : ∀ c j, j ∈ group c → ∀ l, l ∈ group c → j ≠ l →
      sign c j * sign c l * correlation μ X j l ≤ 1 - a)
    (hTemp : 2 * (2 * gaussianFaceCountingConstant / a) ≤ lam)
    (hK₁ : 0 ≤ K₁) (hχ₁ : ∀ t, |deriv heterogeneousCutoff t| ≤ K₁)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRadius : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n
      (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2)
    (hRepLower :
      let F := manyGroupScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff
      |(∫ ω, F (selfNormalizedSum X ω) ∂μ) -
        (∫ v, F (selfNormalizedSum (fun i (v : Fin n → Vector d) => v i) v)
          ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i)))| ≤ R)
    (hRepUpper :
      let F := manyGroupScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff
      |(∫ ω, F (selfNormalizedSum X ω) ∂μ) -
        (∫ v, F (selfNormalizedSum (fun i (v : Fin n → Vector d) => v i) v)
          ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i)))| ≤ R) :
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    let g := K₁ / τ * gaussianEndpointScoreRadius (K ^ (2 / q)) n u
    let e := 4 / (n : ℝ) ^ 2
    let M := 1 + 4 * (2 * gaussianFaceCountingConstant / a)
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      R + (3 * g + e) + (5 * replacementScoreHazardConstant * τ + 6 * M / (lam * τ)) := by
  intro u g e M
  let F (o f s : ℝ) := manyGroupScoreTest group sign bound τ lam o f s heterogeneousCutoff
  let Y := selfNormalizedSum X
  let G := h.gaussianTarget
  let J := h.matchedRowHybrid n
  let T := selfNormalizedSum (fun i (v : Fin n → Vector d) => v i)
  let U := Y ⁻¹' A.carrier
  have hCount : 0 < gaussianFaceCountingConstant := zero_lt_one.trans_le gaussianFaceCountingConstant_ge_one
  have hTemp₀ : 0 < 2 * gaussianFaceCountingConstant / a := by positivity
  have hlam : 0 < lam := by linarith only [hTemp₀, hTemp]
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hg : 0 ≤ g := by
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) h.sampleSize)
    have hd : 1 ≤ (d : ℝ) := by exact_mod_cast h.dimension
    have hu : 0 ≤ u := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn)) (Real.log_nonneg hd)
    dsimp only [g, gaussianEndpointScoreRadius, gaussianEmpiricalSecondMomentRadius]
    positivity
  let C₁ : NNReal := ⟨K₁, hK₁⟩
  have hχLip : LipschitzWith C₁ heterogeneousCutoff := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (heterogeneousCutoff_contDiff.differentiable (by decide))
    intro x
    exact_mod_cast (by simpa only [Real.norm_eq_abs] using hχ₁ x)
  have hχ01 (t : ℝ) : heterogeneousCutoff t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨heterogeneousCutoff_nonneg t, heterogeneousCutoff_le_one t⟩
  have hEnd (o f s : ℝ) : |(∫ v, F o f s (T v) ∂J) - (∫ x, F o f s x ∂G)| ≤
      (|f| + |s|) * g + e := by
    have hComp := h.matchedRowHybrid_integral_manyGroupScoreTest_sub_le hq₂ hK hInt hMom hRadius
      group hGroup sign bound hSign hτ hlam o f s hχLip hχ01
    refine hComp.trans_eq ?_
    dsimp only [C₁, NNReal.coe_mk, g, u, e]
    ring
  have hRepₗ : |(∫ ω, F 1 1 0 (Y ω) ∂μ) - (∫ v, F 1 1 0 (T v) ∂J)| ≤ R := by
    simpa only [J, h.matchedRowHybrid_all] using hRepLower
  have hRepᵤ : |(∫ ω, F (-2) (-1) 2 (Y ω) ∂μ) - (∫ v, F (-2) (-1) 2 (T v) ∂J)| ≤ R := by
    simpa only [J, h.matchedRowHybrid_all] using hRepUpper
  have hCompₗ : |(∫ ω, F 1 1 0 (Y ω) ∂μ) - (∫ x, F 1 1 0 x ∂G)| ≤ R + (g + e) := by
    have h := (abs_sub_le _ (∫ v, F 1 1 0 (T v) ∂J) _).trans
      (add_le_add hRepₗ (hEnd 1 1 0))
    simpa only [abs_one, abs_zero, add_zero, one_mul] using h
  have hCompᵤ : |(∫ ω, F (-2) (-1) 2 (Y ω) ∂μ) - (∫ x, F (-2) (-1) 2 x ∂G)| ≤
      R + (3 * g + e) := by
    have h := (abs_sub_le _ (∫ v, F (-2) (-1) 2 (T v) ∂J) _).trans
      (add_le_add hRepᵤ (hEnd (-2) (-1) 2))
    have hThree : |(-1 : ℝ)| + |(2 : ℝ)| = 3 := by norm_num
    simpa only [hThree] using h
  have hDiag (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hGap' : ∀ c j, j ∈ group c → ∀ l, l ∈ group c → j ≠ l →
      sign c j * sign c l * (h.gaussianFactor * h.gaussianFactor.transpose) j l ≤ 1 - a := by
    rw [h.gaussianFactor_covariance]
    exact hGap
  have hSmooth : G.real A.carrier - (∫ x, F 1 1 0 x ∂G) ≤
        3 * replacementScoreHazardConstant * τ + M / (lam * τ) ∧
      (∫ x, F (-2) (-1) 2 x ∂G) - G.real A.carrier ≤
        5 * replacementScoreHazardConstant * τ + 6 * M / (lam * τ) := by
    rw [hA]
    exact gaussianManyGroupScoreTest_expectation_losses h.gaussianFactor hDiag
      group hGroup sign bound (fun c j _ => hSign c j) ha ha₁ hτ hGap' hTemp
  have hU : MeasurableSet U := A.measurableSet_carrier.preimage h.measurable_selfNormalizedSum
  let I := U.indicator (fun _ => (1 : ℝ))
  have hI : Integrable I μ := (integrable_const _).indicator hU
  have hIeq : (∫ ω, I ω ∂μ) = μ.real U := by
    rw [show I = U.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one]
  have hTest (o f s : ℝ) : Integrable (F o f s ∘ Y) μ := by
    have hMeas := measurable_manyGroupScoreTest group sign bound τ lam o f s
      heterogeneousCutoff_contDiff.continuous.measurable
    refine (integrable_const (1 : ℝ)).mono' (hMeas.comp h.measurable_selfNormalizedSum).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    change ‖heterogeneousCutoff _‖ ≤ 1
    rw [Real.norm_of_nonneg (heterogeneousCutoff_nonneg _)]
    exact heterogeneousCutoff_le_one _
  have hBounds (ω : Ω) : F 1 1 0 (Y ω) ≤ I ω ∧ I ω ≤ F (-2) (-1) 2 (Y ω) := by
    have hSand := manyGroupScoreTest_sandwich group hGroup sign bound (Y ω) hτ hlam
    have hSet : ω ∈ U ↔ groupedScoreMaximum group hGroup sign bound (Y ω) ≤ 0 := by
      change Y ω ∈ A.carrier ↔ _
      rw [hA]
      rfl
    by_cases hw : ω ∈ U
    · simpa only [I, Set.indicator_of_mem hw, hSet.mp hw, if_true] using hSand
    · have hNo : ¬groupedScoreMaximum group hGroup sign bound (Y ω) ≤ 0 := hSet.not.mp hw
      simpa only [I, Set.indicator_of_not_mem hw, hNo, if_false] using hSand
  have hLower : (∫ ω, F 1 1 0 (Y ω) ∂μ) ≤ μ.real U :=
    (integral_mono (hTest 1 1 0) hI (fun ω => (hBounds ω).1)).trans_eq hIeq
  have hUpper : μ.real U ≤ ∫ ω, F (-2) (-1) 2 (Y ω) ∂μ :=
    hIeq.symm.trans_le (integral_mono hI (hTest (-2) (-1) 2) (fun ω => (hBounds ω).2))
  rw [exitProbability_eq_one_sub μ (selfNormalizedSum X) h.measurable_selfNormalizedSum,
    gaussianExitProbability, exitProbability_eq_one_sub _ id measurable_id]
  change |(1 - μ.real U) - (1 - G.real A.carrier)| ≤ _
  have hGapTerm : 0 ≤ M / (lam * τ) := div_nonneg hM (mul_nonneg hlam.le hτ.le)
  have hDterm : 0 ≤ replacementScoreHazardConstant * τ := by
    unfold replacementScoreHazardConstant
    positivity
  have hSmoothₗ : G.real A.carrier - (∫ x, F 1 1 0 x ∂G) ≤
      5 * replacementScoreHazardConstant * τ + 6 * M / (lam * τ) := by
    calc
      _ ≤ 3 * replacementScoreHazardConstant * τ + M / (lam * τ) := hSmooth.1
      _ ≤ _ := by
        rw [mul_div_assoc]
        nlinarith only [hGapTerm, hDterm]
  exact abs_le.mpr ⟨by linarith only [hUpper, (abs_le.mp hCompᵤ).2, hSmooth.2],
    by linarith only [hLower, (abs_le.mp hCompₗ).1, hSmoothₗ, hg]⟩

end

end ModerateDeviations
