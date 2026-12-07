import ModerateDeviations.HeterogeneousBandSmoothing
import ModerateDeviations.HeterogeneousScoreHazard
import ModerateDeviations.HeterogeneousScoreSandwich

/-!
# The Gaussian smoothing estimates from the near-face entropy input

The remaining input is the near-face count on Gaussian factor space,
with an energy function satisfying the conditional entropy identity.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

private theorem nonempty_groupFaces {C : Type*} [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty) :
    Nonempty (Σ c, ↥(group c)) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨j, hj⟩ := hgroup c
  exact ⟨⟨c, ⟨j, hj⟩⟩⟩

/-- The grouped maximum is the maximum over its finite indexed list of faces. -/
theorem groupedScoreMaximum_eq_iSup_faces
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (x : Vector d) :
    groupedScoreMaximum group hgroup sign bound x =
      ⨆ a : (Σ c, ↥(group c)),
        replacementScore (sign a.1 a.2 * x a.2) - replacementScore (bound a.1 a.2) := by
  let z (c : C) (j : Fin d) := replacementScore (sign c j * x j) - replacementScore (bound c j)
  let score (a : Σ c, ↥(group c)) := z a.1 a.2
  letI := nonempty_groupFaces group hgroup
  change Finset.univ.sup' Finset.univ_nonempty (fun c => (group c).sup' (hgroup c) (z c)) =
    ⨆ a, score a
  have hb : BddAbove (Set.range score) := Finite.bddAbove_range score
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ ?_) (ciSup_le ?_)
  · intro c _
    exact Finset.sup'_le (hgroup c) _ (fun j hj => le_ciSup hb ⟨c, ⟨j, hj⟩⟩)
  · intro a
    exact (Finset.le_sup' (z a.1) a.2.2).trans
      (Finset.le_sup' (fun c => (group c).sup' (hgroup c) (z c)) (Finset.mem_univ a.1))

private theorem measurable_gaussianFaceScore {d : ℕ} (j : Fin d) (sign bound : ℝ) :
    Measurable (fun x : Vector d => replacementScore (sign * x j) - replacementScore bound) := by
  have h : Measurable replacementScore := by unfold replacementScore; fun_prop
  exact (h.comp (measurable_const.mul (measurable_pi_apply j))).sub_const _

/-- The grouped score event is measurable, including for singular Gaussian laws. -/
theorem measurable_groupedScoreMaximum {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty) (sign bound : C → Vector d) :
    Measurable (groupedScoreMaximum group hgroup sign bound) := by
  let z (c : C) (j : Fin d) (x : Vector d) :=
    replacementScore (sign c j * x j) - replacementScore (bound c j)
  have hm (c : C) : Measurable (fun x => (group c).sup' (hgroup c) (fun j => z c j x)) := by
    simpa only [← Finset.sup'_apply] using
      Finset.measurable_sup' (hgroup c) (fun j _ => measurable_gaussianFaceScore j (sign c j) (bound c j))
  have h := Finset.measurable_sup' Finset.univ_nonempty (fun (c : C) _ => hm c)
  convert h using 1
  funext x
  change Finset.univ.sup' Finset.univ_nonempty (fun c => (group c).sup' (hgroup c) (fun j => z c j x)) = _
  rw [Finset.sup'_apply]

private theorem measurable_groupedInnerScore_value {d : ℕ} (group : Finset (Fin d))
    (sign bound : Vector d) (temp : ℝ) :
    Measurable (fun x => groupedInnerScore group sign bound x temp) :=
  ((Finset.measurable_sum _ (fun j _ =>
    (measurable_const.mul (measurable_gaussianFaceScore j (sign j) (bound j))).exp)).log).div_const _

/-- The per-level entropy and near-face count from Appendix C.3. The energy is
defined on standard Gaussian factor space and is required only for positive
probability score sublevel sets. -/
def HeterogeneousGaussianBandCount {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (group : C → Finset (Fin d))
    (hgroup : ∀ c, (group c).Nonempty) (sign bound : C → Vector d) (A : ℝ) : Prop :=
  ∀ s : ℝ,
    let K := {ω : Vector d | groupedScoreMaximum group hgroup sign bound (F.mulVec ω) ≤ s}
    let p := (standardGaussian d).real K
    0 < p →
      ∃ v : Vector d → ℝ, IntegrableOn v K (standardGaussian d) ∧
        (∀ ω ∈ K, 0 ≤ v ω) ∧
        (∫ ω in K, v ω ∂standardGaussian d) = 2 * p * Real.log (1 / p) ∧
        ∀ ω ∈ K, ∀ c r, 0 ≤ r →
          (((group c).filter (fun j => s - (replacementScore (sign c j * F.mulVec ω j) -
            replacementScore (bound c j)) ≤ r)).card : ℝ) ≤
              Real.exp (A * (1 + r + v ω + Real.log (1 / p)))

/-- The factor-space entropy assumption implies the Gaussian overshoot
bound on the observed vector. A null score sublevel needs no energy estimate. -/
theorem gaussianGroupedInnerScore_overshoot_measure_le_of_band_count
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (group : C → Finset (Fin d))
    (hgroup : ∀ c, (group c).Nonempty) (sign bound : C → Vector d)
    {A temp s u : ℝ} (hA : 0 < A) (htemp : 2 * A ≤ temp) (hu : 0 < u)
    (hBand : HeterogeneousGaussianBandCount F group hgroup sign bound A) :
    (gaussianLaw F).real {x | groupedScoreMaximum group hgroup sign bound x ≤ s ∧
      ∃ c, s + u < groupedInnerScore (group c) (sign c) (bound c) x temp} ≤ (1 + 4 * A) / (temp * u) := by
  let Y := groupedScoreMaximum group hgroup sign bound
  let K := {ω : Vector d | Y (F.mulVec ω) ≤ s}
  let E := {x : Vector d | Y x ≤ s ∧ ∃ c, s + u < groupedInnerScore (group c) (sign c) (bound c) x temp}
  have hY : Measurable Y := measurable_groupedScoreMaximum group hgroup sign bound
  have hK : MeasurableSet K := measurableSet_le (hY.comp (measurable_mulVec F)) measurable_const
  have hE : MeasurableSet E := by
    apply (measurableSet_le hY measurable_const).inter
    have hUnion (c : C) : MeasurableSet
        {x | s + u < groupedInnerScore (group c) (sign c) (bound c) x temp} :=
      measurableSet_lt measurable_const (measurable_groupedInnerScore_value _ _ _ _)
    convert MeasurableSet.iUnion hUnion using 1
    ext x
    change (∃ c, s + u < groupedInnerScore (group c) (sign c) (bound c) x temp) ↔
      x ∈ ⋃ c, {x | s + u < groupedInnerScore (group c) (sign c) (bound c) x temp}
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  change (gaussianLaw F).real E ≤ _
  rw [gaussianLaw, map_measureReal_apply (measurable_mulVec F) hE]
  have htemp₀ : 0 < temp := by linarith only [hA, htemp]
  by_cases hp : 0 < (standardGaussian d).real K
  · obtain ⟨v, hV, hV₀, hEnergy, hCount⟩ := hBand s hp
    have hDef (ω : Vector d) (hω : ω ∈ K) (c : C) (j : Fin d) (hj : j ∈ group c) :
        replacementScore (sign c j * F.mulVec ω j) - replacementScore (bound c j) ≤ s := by
      let score (a : Σ c, ↥(group c)) :=
        replacementScore (sign a.1 a.2 * F.mulVec ω a.2) - replacementScore (bound a.1 a.2)
      have hsup : (⨆ a, score a) ≤ s := by
        simpa only [K, Y, Set.mem_setOf_eq, groupedScoreMaximum_eq_iSup_faces, score] using hω
      exact (le_ciSup (Finite.bddAbove_range score) ⟨c, ⟨j, hj⟩⟩).trans hsup
    exact groupedInnerScore_overshoot_measure_le_of_band_count group hgroup sign bound F.mulVec hK
      v hV hV₀ hA htemp hu hDef hEnergy.le hCount
  · have hμK : (standardGaussian d).real K = 0 :=
      le_antisymm (le_of_not_gt hp) measureReal_nonneg
    have hSub : F.mulVec ⁻¹' E ⊆ K := fun _ h => h.1
    calc
      _ ≤ (standardGaussian d).real K := measureReal_mono hSub
      _ = 0 := hμK
      _ ≤ _ := by positivity

/-- For the Gaussian endpoint, the near-face entropy input controls both
expectation losses of the actual grouped smoothing tests. -/
theorem gaussianGroupedScoreTest_expectation_losses_of_band_count
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (hC : Fintype.card C ≤ 2) (F : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, j ∈ group c → |sign c j| = 1)
    {A temp τ : ℝ} (hA : 0 < A) (htemp : 2 * A ≤ temp) (hτ : 0 < τ)
    (hBand : HeterogeneousGaussianBandCount F group hgroup sign bound A) :
    let p := (gaussianLaw F).real {x | groupedScoreMaximum group hgroup sign bound x ≤ 0}
    p - (∫ x, groupedScoreTest group sign bound τ temp 1 1 0 heterogeneousCutoff x ∂gaussianLaw F) ≤
        3 * replacementScoreHazardConstant * τ + (1 + 4 * A) / (temp * τ) ∧
      (∫ x, groupedScoreTest group sign bound τ temp (-2) (-1) 2 heterogeneousCutoff x ∂gaussianLaw F) - p ≤
        5 * replacementScoreHazardConstant * τ + 6 * (1 + 4 * A) / (temp * τ) := by
  have htemp₀ : 0 < temp := by linarith only [hA, htemp]
  have hM : (0 : ℝ) ≤ 1 + 4 * A := by linarith only [hA]
  refine groupedScoreTest_expectation_losses hC group hgroup sign bound (gaussianLaw F)
    hτ htemp₀ hM ?_ (fun s u hu => gaussianGroupedInnerScore_overshoot_measure_le_of_band_count
      F group hgroup sign bound hA htemp hu hBand)
  intro a b hab
  letI := nonempty_groupFaces group hgroup
  rw [show {x | groupedScoreMaximum group hgroup sign bound x ∈ Set.Icc a b} =
      {x | (⨆ j : (Σ c, ↥(group c)), replacementScore (sign j.1 j.2 * x j.2) -
        replacementScore (bound j.1 j.2)) ∈ Set.Icc a b} by
    ext x
    simp only [Set.mem_setOf_eq, groupedScoreMaximum_eq_iSup_faces]]
  exact gaussianSignedReplacementScoreMaximum_interval_le F hUnit
    (fun j : (Σ c, ↥(group c)) => j.2.1) (fun j => sign j.1 j.2) (fun j => bound j.1 j.2)
    (fun j => hSign j.1 j.2 j.2.2) hab

/-- If the band coefficient is `A / a` for a gap parameter `a ≤ 1`,
both Gaussian losses have the paper's rate with a constant independent of `a`. -/
theorem gaussianGroupedScoreTest_expectation_losses_of_band_count_scale
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (hC : Fintype.card C ≤ 2) (F : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, j ∈ group c → |sign c j| = 1)
    {A a temp τ : ℝ} (hA : 0 < A) (ha : 0 < a) (ha₁ : a ≤ 1)
    (htemp : 2 * (A / a) ≤ temp) (hτ : 0 < τ)
    (hBand : HeterogeneousGaussianBandCount F group hgroup sign bound (A / a)) :
    let p := (gaussianLaw F).real {x | groupedScoreMaximum group hgroup sign bound x ≤ 0}
    let ε := (5 * replacementScoreHazardConstant + 6 * (1 + 4 * A)) * (τ + 1 / (a * temp * τ))
    p - (∫ x, groupedScoreTest group sign bound τ temp 1 1 0 heterogeneousCutoff x ∂gaussianLaw F) ≤ ε ∧
      (∫ x, groupedScoreTest group sign bound τ temp (-2) (-1) 2 heterogeneousCutoff x ∂gaussianLaw F) - p ≤ ε := by
  have hAa : 0 < A / a := div_pos hA ha
  have hTemp₀ : 0 < temp := by linarith only [hAa, htemp]
  obtain ⟨hLower, hUpper⟩ := gaussianGroupedScoreTest_expectation_losses_of_band_count
    hC F hUnit group hgroup sign bound hSign hAa htemp hτ hBand
  let D := replacementScoreHazardConstant
  let B := 1 + 4 * A
  let W := 1 / (a * temp * τ)
  have hD : 0 ≤ D := by dsimp [D, replacementScoreHazardConstant]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hBandScale : 1 + 4 * (A / a) ≤ B / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ = a + 4 * A := by field_simp
      _ ≤ B := add_le_add_right ha₁ _
  have hQuotient : (1 + 4 * (A / a)) / (temp * τ) ≤ B * W := by
    calc
      _ ≤ (B / a) / (temp * τ) := div_le_div_of_nonneg_right hBandScale (by positivity)
      _ = B * W := by dsimp [W]; rw [div_div, div_eq_mul_inv]; ring
  have hCommon :
      5 * D * τ + 6 * (1 + 4 * (A / a)) / (temp * τ) ≤ (5 * D + 6 * B) * (τ + W) := by
    have h₀ : 0 ≤ 5 * D := by positivity
    have h₁ : 0 ≤ 6 * B := by positivity
    calc
      _ ≤ 5 * D * τ + 6 * (B * W) := by
        rw [mul_div_assoc]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hQuotient (by norm_num)) _
      _ = 5 * D * τ + (6 * B) * W := by ring
      _ ≤ (5 * D + 6 * B) * τ + (5 * D + 6 * B) * W :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₁) hτ.le)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₀) hW)
      _ = _ := (mul_add ..).symm
  have hLower_le :
      3 * D * τ + (1 + 4 * (A / a)) / (temp * τ) ≤
        5 * D * τ + 6 * (1 + 4 * (A / a)) / (temp * τ) := by
    rw [mul_div_assoc]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hD) hτ.le
    · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  exact ⟨hLower.trans (hLower_le.trans hCommon), hUpper.trans hCommon⟩

end ModerateDeviations
