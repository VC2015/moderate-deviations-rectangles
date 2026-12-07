import ModerateDeviations.MixtureSymmetricComparison
import ModerateDeviations.MixtureOccupancy

/-! Reducing the unrestricted mixture comparison to the symmetric comparison
and the lower tail estimate at a median. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

universe u v

/-- The lower tail at a scaled median that is established in MSP (7). -/
def MixtureMedianFloorInput (ε δ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} [NeZero n] {X : Fin n → Ω → Vector m},
    (∀ i, Measurable (X i)) → iIndepFun X μ →
    ∃ M : ℝ, 0 ≤ M ∧
      1 / 2 ≤ μ.real {x | ‖∑ i, X i x‖ ≤ M} ∧
      1 / 2 ≤ μ.real {x | M ≤ ‖∑ i, X i x‖} ∧
      δ ≤ (copyMeasure n (equalWeightMixture (fun i => μ.map (X i)))).real
        {x | ε * M ≤ ‖∑ i, x i‖}

/-- MSP (27)--(29), conditional on the symmetric comparison and the lower
tail at a median. This gives the comparison input for the actual finite-class
empirical discrepancy in Equation (E.1). -/
theorem montgomerySmithPrussInput_of_pruss_and_median_floor
    (hPruss : PrussSymmetricMixtureInput) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hMedian : MixtureMedianFloorInput.{u} ε δ) :
    MontgomerySmithPrussInput.{u, v} (max 32 (max (2 / ε) δ⁻¹)) := by
  let C : ℝ := max 32 (max (2 / ε) δ⁻¹)
  have hC32 : 32 ≤ C := le_max_left _ _
  have hCε : 2 / ε ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCδ : δ⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(by norm_num : (1 : ℝ) ≤ 32).trans hC32, ?_⟩
  intro Ω Ω' _ _ μ ν _ _ n m _ Z W hZ hW hZi hWi hLaw t ht
  let P := equalWeightMixture (fun i => μ.map (Z i))
  let Q := copyMeasure n P
  let S : Ω → Vector m := fun x => ∑ i, Z i x
  let A (r : ℝ) : Set (Fin n → Vector m) := {x | r ≤ ‖∑ i, x i‖}
  letI : ∀ i : Fin n, IsProbabilityMeasure (μ.map (Z i)) :=
    fun i => isProbabilityMeasure_map (hZ i).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  have hL : ν.map (fun ω i => W i ω) = Q := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hW i).aemeasurable)).mp hWi
    rw [h, show (fun i => ν.map (W i)) = fun _ => P from funext hLaw]
    rfl
  have hAm : MeasurableSet (A t) := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).norm
  have hTarget : ν.real {ω | t ≤ ‖∑ i, W i ω‖} = Q.real (A t) := by
    rw [← hL, map_measureReal_apply (measurable_pi_iff.mpr hW) hAm]
    rfl
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => hZ i)
  obtain ⟨M, _, hMlo, hMhi, hM⟩ := hMedian hZ hZi
  have hS : μ.real {x | 4 * t ≤ |‖S x‖ - M|} ≤ 32 * Q.real (A t) :=
    (norm_median_deviation_tail_le_symmetrization μ hSm (mul_pos (by norm_num) ht)
      hMlo hMhi).trans ((mul_le_mul_of_nonneg_left
        (symmetrized_sum_tail_le_mixture_of_pruss hZ hZi hPruss t ht) (by norm_num)).trans_eq (by ring))
  rw [hTarget]
  by_cases hSmall : C * t ≤ 2 * M
  · have hThreshold : t ≤ ε * M := by
      have h := (mul_le_mul_of_nonneg_right hCε ht.le).trans hSmall
      rw [div_mul_eq_mul_div] at h
      have hh := (div_le_iff₀ hε).mp h
      linarith only [hh]
    have hFloor : δ ≤ Q.real (A t) := hM.trans (measureReal_mono (fun x hx =>
      hThreshold.trans (show ε * M ≤ ‖∑ i, x i‖ from hx)))
    have hOne : 1 ≤ C * Q.real (A t) := by
      calc
        _ = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ C * Q.real (A t) := mul_le_mul hCδ hFloor hδ.le ((by norm_num : (0 : ℝ) ≤ 32).trans hC32)
    exact measureReal_le_one.trans hOne
  · have hBig : 2 * M < C * t := lt_of_not_ge hSmall
    have hCt := mul_le_mul_of_nonneg_right hC32 ht.le
    have hSet : {x | C * t ≤ ‖S x‖} ⊆ {x | 4 * t ≤ |‖S x‖ - M|} := by
      intro x hx
      change C * t ≤ ‖S x‖ at hx
      exact (show 4 * t ≤ ‖S x‖ - M by linarith only [hBig, hCt, hx, ht]).trans (le_abs_self _)
    exact ((measureReal_mono hSet).trans hS).trans
      (mul_le_mul_of_nonneg_right hC32 measureReal_nonneg)

end

end ModerateDeviations
