import ModerateDeviations.HeterogeneousScalarSharpnessTail
import ModerateDeviations.EnvelopeTrimmingGaussian
import ModerateDeviations.MaximumReduction
import ModerateDeviations.HazardFaces

/-!
# The critical threshold for scalar self-normalized maxima

A reflected Bernoulli-shock sample separates both scalar self-normalized
maxima from their actual Gaussian targets at the critical threshold.
-/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Topology

noncomputable section

private theorem scalarSharpness_norm_fin_one (z : Vector 1) : ‖z‖ = |z 0| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j
    rw [Fin.eq_zero j, Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm z 0

private theorem scalarSharpness_gaussian_absolute_eq (A : Matrix (Fin 1) (Fin 1) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) {x : ℝ} (hx : 0 ≤ x) :
    maximumExit .absolute (gaussianLaw A) id x = 2 * normalSurvival x := by
  rw [maximumExit_eq_tail .absolute Nat.one_pos]
  let E : Set (Vector 1) := {z | x < z 0}
  let F : Set (Vector 1) := {z | x < -z 0}
  have hEvent : {z : Vector 1 | x < MaximumKind.absolute.value Nat.one_pos (id z)} =
      E ∪ F := by
    ext z
    change x < ‖z‖ ↔ x < z 0 ∨ x < -z 0
    rw [scalarSharpness_norm_fin_one, abs_eq_max_neg, lt_max_iff]
  have hPlus : (gaussianLaw A).real E = normalSurvival x := by
    simpa only [E, envelopeSignedCoordinates, Fin.append_left, normalSurvival] using
      envelopeSigned_gaussian_marginal_tail A hUnit x (Fin.castAdd 1 0)
  have hMinus : (gaussianLaw A).real F = normalSurvival x := by
    simpa only [F, envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply, normalSurvival] using
      envelopeSigned_gaussian_marginal_tail A hUnit x (Fin.natAdd 1 0)
  have hDisj : Disjoint E F := by
    rw [Set.disjoint_left]
    intro z hzE hzF
    change x < z 0 at hzE
    change x < -z 0 at hzF
    linarith only [hx, hzE, hzF]
  have hF : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin 1)).neg
  rw [hEvent, measureReal_union hDisj hF, hPlus, hMinus, two_mul]

private theorem scalarSharpness_gaussian_max_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector 1} (h : Observations μ X)
    (kind : MaximumKind) {x : ℝ} (hx : 0 ≤ x) :
    maximumExit kind h.gaussianTarget id x ≤ 2 * normalSurvival x := by
  have hUnit (j : Fin 1) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal j]
  have hAbs : maximumExit .absolute h.gaussianTarget id x = 2 * normalSurvival x :=
    scalarSharpness_gaussian_absolute_eq h.gaussianFactor hUnit hx
  cases kind
  · exact (maximumExit_oneSided_le_absolute Nat.one_pos h.gaussianTarget id x).trans hAbs.le
  · exact hAbs.le

private theorem scalarSharpness_sample_coordinate_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Vector 1)
    (kind : MaximumKind) (x : ℝ) :
    μ.real {s | x < Y s 0} ≤ maximumExit kind μ Y x := by
  rw [maximumExit_eq_tail kind Nat.one_pos]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro s hs
  exact hs.trans_le (kind.coordinate_le Nat.one_pos (Y s) 0)

/-- For every moment allowance above one, the actual scalar sample violates
both Gaussian maximum comparisons by a fixed factor at the critical power.
The same cutoffs are little-o of every strictly larger power. -/
theorem exists_scalarShock_critical_maximum_failure
    {q K : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3) (hK : 1 < K) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧
      (∀ exponent : ℝ, (q - 2) / (2 * q) < exponent →
        (fun n : ℕ => a * (n : ℝ) ^ ((q - 2) / (2 * q))) =o[atTop]
          (fun n => (n : ℝ) ^ exponent)) ∧
      ∀ᶠ n : ℕ in atTop,
        let p := scalarShockProbability 8 n
        let μ := activationSampleLaw n 1 p (scalarShockProbability_le_one 8 n)
        let X := scalarShockRows p (scalarShockAmplitude 8 ((K - 1) / 2) q n) (-1)
        let t := a * (n : ℝ) ^ ((q - 2) / (2 * q))
        ∃ h : Observations μ X,
          (∀ i j, Integrable (fun s => |X i s j| ^ q) μ) ∧
          (∀ i j, (∫ s, |X i s j| ^ q ∂μ) ≤ K) ∧
          ∀ kind : MaximumKind, (1 + ε) * maximumExit kind h.gaussianTarget id t <
            maximumExit kind μ (selfNormalizedSum X) t := by
  let ρ : ℝ := (K - 1) / 2
  let L : ℝ := 1 + 8 * Real.exp (-(3 / 2 : ℝ))
  let r : ℝ := (2 + L) / 2
  let ε : ℝ := (r - 2) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hK]
  have hρK : 1 + ρ < K := by dsimp [ρ]; linarith only [hK]
  have hL : 2 < L := scalarShock_two_count_limit_eight
  have hr : r < L := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      2 + L < L + L := add_lt_add_right hL L
      _ = L * 2 := by ring
  have hr₂ : 2 < r := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      (2 : ℝ) * 2 = 2 + 2 := by norm_num
      _ < 2 + L := add_lt_add_left hL 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hr₂) (by norm_num)
  let a : ℝ := (8 / ρ) ^ (1 / q)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, ε, ha, hε, ?_, ?_⟩
  · intro exponent hExponent
    exact scalarShockLevel_isLittleO_of_exponent_lt (κ := 8) (ρ := ρ) hExponent
  have hLower := eventually_scalarShock_reflected_tail_ratio_gt
    (κ := 8) (ρ := ρ) (q := q) (r := r) (by norm_num) hρ hq hq₃ hr
  have hMom := eventually_scalarShockRows_integral_rpow_le
    (κ := 8) (ρ := ρ) (q := q) (K := K) (by norm_num) hρ
    (by linarith only [hq]) hρK (u := -1) (by norm_num)
  filter_upwards [hLower, hMom, eventually_ge_atTop (2 : ℕ)] with n hn hM hN
  let p := scalarShockProbability 8 n
  let μ := activationSampleLaw n 1 p (scalarShockProbability_le_one 8 n)
  let X := scalarShockRows (n := n) p (scalarShockAmplitude 8 ρ q n) (-1)
  let t := a * (n : ℝ) ^ ((q - 2) / (2 * q))
  change r < μ.real {s | t < selfNormalizedSum X s 0} / normalSurvival t at hn
  change ∃ h : Observations μ X, (∀ i j, Integrable (fun s => |X i s j| ^ q) μ) ∧
    (∀ i j, (∫ s, |X i s j| ^ q ∂μ) ≤ K) ∧
    ∀ kind : MaximumKind, (1 + ε) * maximumExit kind h.gaussianTarget id t <
      maximumExit kind μ (selfNormalizedSum X) t
  let h := scalarShockRows_observations hN (scalarShockProbability_le_one 8 n)
    (scalarShockAmplitude 8 ρ q n) (u := -1) (by norm_num)
  refine ⟨h, (fun _ _ => Integrable.of_finite), hM, fun kind => ?_⟩
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hGauss := scalarSharpness_gaussian_max_le h kind ht
  have hSample := scalarSharpness_sample_coordinate_le μ (selfNormalizedSum X) kind t
  have hTailLower := (lt_div_iff₀ (normalSurvival_pos t)).mp hn
  calc
    (1 + ε) * maximumExit kind h.gaussianTarget id t ≤
      (1 + ε) * (2 * normalSurvival t) :=
        mul_le_mul_of_nonneg_left hGauss (by linarith only [hε])
    _ = r * normalSurvival t := by dsimp [ε]; ring
    _ < μ.real {s | t < selfNormalizedSum X s 0} := hTailLower
    _ ≤ maximumExit kind μ (selfNormalizedSum X) t := hSample

end
end ModerateDeviations
