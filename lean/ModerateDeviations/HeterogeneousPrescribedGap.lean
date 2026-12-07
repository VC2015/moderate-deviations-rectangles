import ModerateDeviations.HeterogeneousGroupedRateSetup
import ModerateDeviations.HeterogeneousGroupedMaximum
import ModerateDeviations.HeterogeneousManyGroupExit
import ModerateDeviations.HeterogeneousManyGroupReplacement
import ModerateDeviations.HeterogeneousPrescribedFaces
import ModerateDeviations.HeterogeneousSingleGapSetup

/-! The prescribed-partition comparison in Theorem 2.8. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Topology

universe u

noncomputable section

/-- The uniform many-group replacement cost for the actual smoothed tests
at fixed bandwidth and temperature. -/
def HeterogeneousManyGroupProductInput (q K τ lam C : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    {G : Type} [Fintype G] [Nonempty G] (group : G → Finset (Fin d)),
    (∀ g, (group g).Nonempty) →
    ∀ (sign bound : G → Vector d), (∀ g j, |sign g j| = 1) →
    ∀ {B : ℝ}, 0 < B →
    (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
    (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
    (∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8) →
    B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8 →
    ∀ (offset first second : ℝ), |first| ≤ 1 → |second| ≤ 2 →
    let F := manyGroupScoreTest group sign bound τ lam offset first second heterogeneousCutoff
    let N := (n : ℝ) + 1
    let S := ∑ g, (Real.log (Real.exp 1 * ((group g).card : ℝ))) ^ (q / 2)
    |(∫ ω, F (selfNormalizedSum X ω) ∂μ) -
      (∫ v, F (selfNormalizedSum (fun i (v : Fin (n + 1) → Vector d) => v i) v)
        ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i)))| ≤
      C * (N ^ (1 - q / 2) * S) + 2 * (N * (d : ℝ) * Real.exp (-N / (40 * B ^ 2)))

private theorem exists_prescribedSmoothingParameters {a D M ε : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ τ lam : ℝ, 0 < τ ∧ τ ≤ 1 ∧ max 1 (2 * a) ≤ lam ∧
      5 * D * τ ≤ ε / 4 ∧ 6 * M / (lam * τ) ≤ ε / 4 := by
  let τ := min 1 (ε / (20 * (D + 1)))
  have hDen : 0 < 20 * (D + 1) := by positivity
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hε hDen)
  have hτu : τ ≤ ε / (20 * (D + 1)) := min_le_right _ _
  let lam := max (max 1 (2 * a)) (24 * M / (ε * τ))
  have hlam : 0 < lam := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hT := (le_div_iff₀ hDen).mp hτu
  have hL := (div_le_iff₀ (mul_pos hε hτ)).mp
    (show 24 * M / (ε * τ) ≤ lam from le_max_right _ _)
  refine ⟨τ, lam, hτ, min_le_left _ _, le_max_left _ _, ?_, ?_⟩
  · nlinarith only [hT, hτ]
  · apply (div_le_iff₀ (mul_pos hlam hτ)).mpr
    nlinarith only [hL]

/-- Fixed-parameter many-group replacement implies the uniform grouped
additive comparison by sending first the bandwidth and then the inverse
temperature to zero. -/
theorem heterogeneousGroupedAdditiveInput_of_manyGroupProduct {q K c : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hProduct : ∀ {τ lam : ℝ}, 0 < τ → τ ≤ 1 → 1 ≤ lam →
      ∃ C ≥ 0, HeterogeneousManyGroupProductInput.{u} q (max K 1) τ lam C) :
    HeterogeneousGroupedAdditiveInput.{u} q K c := by
  classical
  intro ε hε
  let K' := max K 1
  let a := 2 * gaussianFaceCountingConstant / c
  let M := 1 + 4 * a
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_right _ _)
  have ha : 0 < a := by
    have h := zero_lt_one.trans_le gaussianFaceCountingConstant_ge_one
    dsimp only [a]
    positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ replacementScoreHazardConstant := by unfold replacementScoreHazardConstant; positivity
  obtain ⟨τ, lam, hτ, hτ₁, hlam, hHeat, hSpread⟩ :=
    exists_prescribedSmoothingParameters (a := a) (M := M) hD hε
  obtain ⟨C, hC, hReplace⟩ := hProduct hτ hτ₁ ((le_max_left _ _).trans hlam)
  obtain ⟨B, δ, Cg, hB, hδ, hCg, hLoss, hδrate, hSetup⟩ := exists_heterogeneousSingleGap_setup hq hq₃ hK'
  obtain ⟨K₁, K₂, K₃, hK₁, _, _, hχ₁, _, _⟩ := heterogeneousCutoff_deriv_bounds
  let E := 4 * (40 * B ^ 2) + 3 * (K₁ / τ * Cg) + 4
  have hE : 0 ≤ E := by unfold E; positivity
  let η₀ := min δ (ε / (4 * (E + 1)))
  have hη₀ : 0 < η₀ := lt_min hδ (by positivity)
  obtain ⟨η, hη, hThreshold⟩ := exists_groupedMomentRate_smallness hq hη₀ 1
  let θ := min η (ε / (4 * (2 * C + 1)))
  have hθ : 0 < θ := lt_min hη (by positivity)
  refine ⟨θ, hθ, ?_⟩
  intro N d groups Ω _ μ _ X h partition hPartition hGap hInt hMom hRate A
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN : 0 < N := Nat.zero_lt_one.trans_le hN₁
  have hq₀ : 0 ≤ q := zero_le_two.trans hq.le
  let r := heterogeneousMomentRate N q (heterogeneousAdditiveLogScale N d)
  let t := groupedMomentRate N q 1 partition
  have hRateη : t ≤ η := hRate.trans (min_le_left _ _)
  have hr : r ≤ η₀ := (hThreshold hN h.dimension hPartition hRateη).2
  have hrδ : r ≤ δ := hr.trans (min_le_left _ _)
  have hrε : r ≤ ε / (4 * (E + 1)) := hr.trans (min_le_right _ _)
  have htε : t ≤ ε / (4 * (2 * C + 1)) := hRate.trans (min_le_right _ _)
  have hr₀ : 0 ≤ r := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hBig : (2 : ℝ) ≤ 2 * Real.exp 1 * (N : ℝ) * (d : ℝ) := by
      have hSmall : (2 : ℝ) ≤ 2 * Real.exp 1 :=
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
      exact (hSmall.trans (le_mul_of_one_le_right (by positivity) hn)).trans
        (le_mul_of_one_le_right (by positivity) hd)
    exact (heterogeneousMomentRate_pos (q := q) hN
      (Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hBig))).le
  have ht₀ : 0 ≤ t := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans
    (sampleSize_power_le_groupedMomentRate h.dimension hPartition hq₀)
  have hSmallGlobal : E * r ≤ ε / 4 := by
    have hProduct := (le_div_iff₀ (by positivity : 0 < 4 * (E + 1))).mp hrε
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ ((E + 1) * r) * 4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr₀) (by norm_num)
      _ = r * (4 * (E + 1)) := by ring
      _ ≤ ε := hProduct
  have hSmallGroup : 2 * C * t ≤ ε / 4 := by
    have hProduct := (le_div_iff₀ (by positivity : 0 < 4 * (2 * C + 1))).mp htε
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ ((2 * C + 1) * t) * 4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht₀) (by norm_num)
      _ = t * (4 * (2 * C + 1)) := by ring
      _ ≤ ε := hProduct
  by_cases hImpossible : (∃ j, A.lower j = ⊤) ∨ (∃ j, A.upper j = ⊥)
  · simpa [exitProbability, gaussianExitProbability, A.carrier_empty_of_impossibleFace hImpossible] using hε.le
  by_cases hGroups : (A.prescribedFaceGroups partition).Nonempty
  · letI : Nonempty ↥(A.prescribedFaceGroups partition) := hGroups.to_subtype
    have hLower (j : Fin d) : A.lower j ≠ ⊤ := fun hj => hImpossible (Or.inl ⟨j, hj⟩)
    have hUpper (j : Fin d) : A.upper j ≠ ⊥ := fun hj => hImpossible (Or.inr ⟨j, hj⟩)
    let group (g : ↥(A.prescribedFaceGroups partition)) := A.prescribedFaceGroup partition g.val
    let sign (g : ↥(A.prescribedFaceGroups partition)) := A.prescribedFaceSign g.val
    let bound (g : ↥(A.prescribedFaceGroups partition)) := A.prescribedFaceBound g.val
    have hSign (g : ↥(A.prescribedFaceGroups partition)) (j : Fin d) : |sign g j| = 1 :=
      A.abs_prescribedFaceSign g.val j
    have hGap' (g : ↥(A.prescribedFaceGroups partition)) (j : Fin d) (hj : j ∈ group g)
        (k : Fin d) (hk : k ∈ group g) (hjk : j ≠ k) :
        sign g j * sign g k * correlation μ X j k ≤ 1 - c :=
      A.prescribedFaceGap partition (correlation μ X) hGap g hj hk hjk
    have hMom' i j : (∫ ω, |X i ω j| ^ q ∂μ) ≤ K' := (hMom i j).trans (le_max_left _ _)
    obtain ⟨hRemoved, hRadius, hScore⟩ := hSetup h hInt hMom' hrδ
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
    have hTerms := heterogeneous_error_terms_le_rate hNR hdR hq.le hq₃
      (c := 1 / (40 * B ^ 2)) (by positivity)
      (by simpa only [r, heterogeneousMomentRate, heterogeneousAdditiveLogScale]
        using hrδ.trans hδrate)
    have hFail : 2 * ((N : ℝ) * (d : ℝ) * Real.exp (-(N : ℝ) / (40 * B ^ 2))) ≤
        (4 * (40 * B ^ 2)) * r := by
      have hBad := hTerms.2.2.1
      change (N : ℝ) * (d : ℝ) * Real.exp (-(1 / (40 * B ^ 2) * (N : ℝ))) ≤
        (2 / (1 / (40 * B ^ 2))) * r at hBad
      rw [div_div_eq_mul_div, div_one,
        show -(1 / (40 * B ^ 2) * (N : ℝ)) = -(N : ℝ) / (40 * B ^ 2) by ring] at hBad
      nlinarith only [hBad]
    have hPoly : 4 / (N : ℝ) ^ 2 ≤ 4 * r := by
      simpa only [div_eq_mul_inv, inv_pow] using
        mul_le_mul_of_nonneg_left hTerms.2.2.2 (by norm_num : (0 : ℝ) ≤ 4)
    let u := 2 * Real.log (N : ℝ) + Real.log (d : ℝ)
    let G := K₁ / τ * gaussianEndpointScoreRadius (K' ^ (2 / q)) N u
    have hg : G ≤ (K₁ / τ * Cg) * r :=
      (mul_le_mul_of_nonneg_left hScore (by positivity : 0 ≤ K₁ / τ)).trans_eq (by ring)
    let R := 2 * C * t + (4 * (40 * B ^ 2)) * r
    have hRep (o f s : ℝ) (hf : |f| ≤ 1) (hs : |s| ≤ 2) :
        let F := manyGroupScoreTest group sign bound τ lam o f s heterogeneousCutoff
        |(∫ ω, F (selfNormalizedSum X ω) ∂μ) -
          (∫ v, F (selfNormalizedSum (fun i (v : Fin N → Vector d) => v i) v)
            ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i)))| ≤ R := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have hObs := hReplace h group (A.prescribedFaceGroup_nonempty partition) sign bound hSign
        hB hInt hMom' (by simpa only [Nat.cast_succ] using hRemoved) hLoss o f s hf hs
      have hSum : (∑ g, (Real.log (Real.exp 1 * ((group g).card : ℝ))) ^ (q / 2)) ≤
          2 * groupedMomentLogSum q 1 partition := A.prescribedFaceLogSum_le partition hPartition hq₀
      have hTaylor : C * (((n : ℝ) + 1) ^ (1 - q / 2) *
          (∑ g, (Real.log (Real.exp 1 * ((group g).card : ℝ))) ^ (q / 2))) ≤ 2 * C * t := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum
          (Real.rpow_nonneg (by positivity) _)) hC).trans_eq ?_
        simp only [t, groupedMomentRate, Nat.cast_succ]
        ring
      exact hObs.trans (add_le_add hTaylor (by simpa only [Nat.cast_succ] using hFail))
    have hCompare := h.manyGroupExit_comparison_of_withinGroupGap group
      (A.prescribedFaceGroup_nonempty partition) sign bound hSign A
      (A.carrier_eq_prescribedFaceEvent partition hLower hUpper) hq.le hK' hτ hc hc₁ hGap'
      ((le_max_right _ _).trans hlam) hK₁ hχ₁ hInt hMom' hRadius
      (hRep 1 1 0 (by norm_num) (by norm_num)) (hRep (-2) (-1) 2 (by norm_num) (by norm_num))
    have hCompare' : |exitProbability μ (selfNormalizedSum X) A -
        gaussianExitProbability h.gaussianTarget A| ≤
        R + (3 * G + 4 / (N : ℝ) ^ 2) +
          (5 * replacementScoreHazardConstant * τ + 6 * M / (lam * τ)) := hCompare
    refine hCompare'.trans ?_
    have hTotal : R + (3 * G + 4 / (N : ℝ) ^ 2) ≤ 2 * C * t + E * r := by
      unfold R E
      nlinarith only [hg, hPoly]
    linarith only [hTotal, hSmallGlobal, hSmallGroup, hHeat, hSpread]
  · simpa [exitProbability, gaussianExitProbability,
      A.carrier_univ_of_no_prescribedFaces partition hGroups] using hε.le

/-- The actual smoothed tests have a uniform replacement cost at fixed
temperature and bandwidth, independently of the number of groups. -/
theorem heterogeneousManyGroupProductInput_proved {q K τ lam : ℝ}
    (hq : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlam : 1 ≤ lam) :
    ∃ C ≥ 0, HeterogeneousManyGroupProductInput.{u} q K τ lam C := by
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hχ₁, hχ₂, hχ₃⟩ := heterogeneousCutoff_deriv_bounds
  let G := ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1
  let M := 20480 * manyGroupOuterTaylorConstant τ K₁ K₂ K₃ * replacementScalarEnvelope lam ^ 3
  have hM : 0 ≤ M := by
    have hT := zero_le_one.trans (manyGroupOuterTaylorConstant_ge_one hτ hK₁ hK₂ hK₃)
    have hLam : 0 ≤ lam := zero_le_one.trans hlam
    unfold M replacementScalarEnvelope
    positivity
  have hG : 0 ≤ G := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨M * (4 * K * (1 + G)) * (8000 * Real.exp 1), by positivity, ?_⟩
  intro Ω _ n d μ _ X h C _ _ group hGroup sign bound hSign B hB hInt hMom hRemoved hLoss
    o f s hf hs F N S
  have hχ₀ (t : ℝ) : |heterogeneousCutoff t| ≤ 1 := by
    rw [abs_of_nonneg (heterogeneousCutoff_nonneg t)]
    exact heterogeneousCutoff_le_one t
  have hReplace := h.integral_manyGroupScoreTest_sub_matchedGaussianProduct_le
    (offset := o) group hGroup sign bound hSign hτ hτ₁ hlam hf hs heterogeneousCutoff_contDiff
    hχ₀ hχ₁ hχ₂ hχ₃ hq hq₃ hK hB hInt hMom hRemoved hLoss
  refine hReplace.trans_eq ?_
  let L := ∑ g, 2000 * (Real.log (Real.exp 1 * ((group g).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)
  change N * ((M * (4 * K * (1 + G) * N ^ (-(q / 2)))) * (L + L) +
    2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) = _
  have hL : L = 4000 * Real.exp 1 * S := by
    unfold L S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hN : 0 < N := by unfold N; positivity
  have hPow : N * N ^ (-(q / 2)) = N ^ (1 - q / 2) := by
    rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
  rw [hL, ← hPow]
  ring

/-- The prescribed-group additive comparison in Appendix C.3 holds
uniformly over row laws, dimensions, nonempty prescribed groups and rectangles. -/
theorem heterogeneousGroupedAdditiveInput_proved {q K c : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) :
    HeterogeneousGroupedAdditiveInput.{u} q K c :=
  heterogeneousGroupedAdditiveInput_of_manyGroupProduct hq hq₃ hc hc₁
    (heterogeneousManyGroupProductInput_proved hq.le hq₃ (zero_le_one.trans (le_max_right _ _)))

/-- Relative rectangle convergence at the prescribed-group rate in Theorem 2.8. -/
theorem eventually_heterogeneousGrouped_rectangle_relative
    {d groups : ℕ → ℕ} (group : ∀ n, Fin (d n) → Fin (groups n))
    (hGroup : ∀ n, Function.Surjective (group n))
    {α : ℕ → ℝ} {q K c : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hα : ∀ᶠ n in atTop, 0 < α n)
    (hScale : (fun n => groupedMomentLogSum q (α n) (group n)) =o[atTop]
      fun n => (n : ℝ) ^ ((q - 2) / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ j l, j ≠ l → group n j = group n l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
          |exitProbability μ (selfNormalizedSum X) A /
            gaussianExitProbability h.gaussianTarget A - 1| ≤ ε :=
  eventually_heterogeneousGrouped_rectangle_relative_of_additive group hGroup
    (zero_le_two.trans hq.le) hc₁ (heterogeneousGroupedAdditiveInput_proved hq hq₃ hc hc₁) hα hScale hε

/-- The dimension-uniform threshold comparison for both maxima when the
number of groups in Theorem 2.8 is bounded. -/
theorem eventually_heterogeneousGrouped_maximum_relative {b : ℕ → ℝ} {S : ℕ}
    (hS : 1 ≤ S) {q K c ε : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    ∀ᶠ n in atTop,
      ∀ (d G : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X) (group : Fin d → Fin G),
        G ≤ S → Function.Surjective group →
        (∀ j l, j ≠ l → group j = group l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) (x : ℝ), x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε :=
  eventually_heterogeneousGrouped_maximum_relative_of_additive hS hq hc hc₁ hε
    (heterogeneousGroupedAdditiveInput_proved hq hq₃ hc hc₁) hb₀ hb

end

end ModerateDeviations
