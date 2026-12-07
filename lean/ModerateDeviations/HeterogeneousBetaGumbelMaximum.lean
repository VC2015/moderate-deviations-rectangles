import ModerateDeviations.HeterogeneousBetaJitterHessian
import ModerateDeviations.HeterogeneousGumbelMaximum

/-!
# The Gumbel representation of the beta-smoothed maximum

The beta and Gumbel perturbations can be integrated in either order.
The beta integral gives the exact jittered maximum, while the Gumbel
integral gives the grouped smooth maximum up to a constant.
-/

namespace ModerateDeviations

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

private theorem independentGumbelLaw_map_eval {C : Type*} [Fintype C] (c : C) :
    (independentGumbelLaw C).map (fun z => z c) = standardGumbelLaw := by
  classical
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply (measurable_pi_apply c) ht, ← Set.univ_pi_update_univ,
    independentGumbelLaw, Measure.pi_pi]
  rw [Finset.prod_eq_single c]
  · simp
  · intro d _ hdc
    simp [Function.update_of_ne hdc]
  · simp

private theorem manyGroupSmoothMaximumScale_pos_of_pos
    (C : Type*) [Fintype C] [Nonempty C] {δ : ℝ} (hδ : 0 < δ) :
    0 < manyGroupSmoothMaximumScale C δ := by
  have hCard : (1 : ℝ) ≤ Fintype.card C := by
    exact_mod_cast Fintype.card_pos (α := C)
  have he : 1 < Real.exp 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num
  exact div_pos hδ (mul_pos (by norm_num)
    (Real.log_pos (he.trans_le (le_mul_of_one_le_right (Real.exp_nonneg _) hCard))))

private theorem manyGroupSmoothMaximum_gumbel_representation {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) :
    let τ := manyGroupSmoothMaximumScale C δ
    Integrable (fun g => betaJitteredMaximum (fun c => z c + τ * g c) (δ / 2))
      (independentGumbelLaw C) ∧
    manyGroupSmoothMaximum δ z + τ * (∫ g : ℝ, g ∂standardGumbelLaw) =
      ∫ g, betaJitteredMaximum (fun c => z c + τ * g c) (δ / 2) ∂independentGumbelLaw C := by
  let μ := smoothMaximumBetaProduct C
  let ν := independentGumbelLaw C
  let τ := manyGroupSmoothMaximumScale C δ
  let s := δ / 2
  let d := τ * ∫ g : ℝ, g ∂standardGumbelLaw
  let F (u g : C → ℝ) := gumbelShiftedMaximum τ (fun c => z c + s * u c) g
  have hτ : 0 < τ := manyGroupSmoothMaximumScale_pos_of_pos C hδ
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hMeas : Measurable (Function.uncurry F) := by
    let f : C → (C → ℝ) × (C → ℝ) → ℝ :=
      fun c p => z c + s * p.1 c + τ * p.2 c
    have hf (c : C) : Measurable (f c) := by
      dsimp [f]
      fun_prop
    have hEq : Function.uncurry F = Finset.univ.sup' Finset.univ_nonempty f := by
      funext p
      rw [Finset.sup'_apply]
      rfl
    rw [hEq]
    exact Finset.measurable_sup' Finset.univ_nonempty (fun c _ => hf c)
  let bound (g : C → ℝ) := ∑ c, (|z c| + s + τ * |g c|)
  have hAbs (c : C) : Integrable (fun g : C → ℝ => |g c|) ν := by
    have hPres : MeasurePreserving (fun g : C → ℝ => g c) ν standardGumbelLaw :=
      ⟨measurable_pi_apply c, independentGumbelLaw_map_eval c⟩
    exact (hPres.integrable_comp integrable_standardGumbel.abs.aestronglyMeasurable).mpr
      integrable_standardGumbel.abs
  have hBound : Integrable bound ν :=
    integrable_finset_sum _ fun c _ =>
      (integrable_const _).add ((hAbs c).const_mul _)
  have hBoundProd : Integrable (fun p : (C → ℝ) × (C → ℝ) => bound p.2) (μ.prod ν) := by
    have hMeasBound : Measurable bound := by dsimp [bound]; fun_prop
    apply (integrable_map_measure hMeasBound.aestronglyMeasurable measurable_snd.aemeasurable).mp
    simpa only [Measure.map_snd_prod, measure_univ, one_smul] using hBound
  have hU : ∀ᵐ p ∂μ.prod ν, ∀ c, p.1 c ∈ Icc (0 : ℝ) 1 := by
    exact ae_of_ae_map (p := fun u : C → ℝ => ∀ c, u c ∈ Icc (0 : ℝ) 1)
      (f := Prod.fst) measurable_fst.aemeasurable (by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
        exact smoothMaximumBetaProduct_ae_mem C)
  have hInt : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine hBoundProd.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [hU] with p hu
    have hOne (c : C) : |z c + s * p.1 c + τ * p.2 c| ≤ bound p.2 := by
      calc
        _ ≤ |z c + s * p.1 c| + |τ * p.2 c| := abs_add_le _ _
        _ ≤ (|z c| + |s * p.1 c|) + |τ * p.2 c| :=
          add_le_add_right (abs_add_le _ _) _
        _ ≤ |z c| + s + τ * |p.2 c| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hτ.le, abs_of_nonneg (hu c).1]
          exact add_le_add_right
            (add_le_add_left (mul_le_of_le_one_right hs (hu c).2) _) _
        _ ≤ _ := Finset.single_le_sum (f := fun i : C => |z i| + s + τ * |p.2 i|)
          (fun _ _ => add_nonneg (add_nonneg (abs_nonneg _) hs) (mul_nonneg hτ.le (abs_nonneg _)))
          (Finset.mem_univ c)
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    change -bound p.2 ≤ gumbelShiftedMaximum τ (fun c => z c + s * p.1 c) p.2 ∧ _
    constructor
    · obtain ⟨c⟩ := (inferInstance : Nonempty C)
      exact ((abs_le.mp (hOne c)).1).trans
        (Finset.le_sup' (fun i => z i + s * p.1 i + τ * p.2 i) (Finset.mem_univ c))
    · exact Finset.sup'_le Finset.univ_nonempty (fun i => z i + s * p.1 i + τ * p.2 i)
        (fun c _ => (abs_le.mp (hOne c)).2)
  have hG (u : C → ℝ) : (∫ g, F u g ∂ν) =
      groupedSmoothMaximum τ (fun c => z c + s * u c) + d :=
    integral_gumbelShiftedMaximum_eq hτ _
  have hB (g : C → ℝ) : (∫ u, F u g ∂μ) =
      betaJitteredMaximum (fun c => z c + τ * g c) s := by
    unfold betaJitteredMaximum
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      change (Finset.univ.sup' Finset.univ_nonempty (fun c => z c + s * u c + τ * g c)) =
        Finset.univ.sup' Finset.univ_nonempty (fun c => z c + τ * g c + s * u c)
      congr 1
      funext c
      ring
  have hSmooth : Integrable (fun u : C → ℝ => groupedSmoothMaximum τ (fun c => z c + s * u c)) μ := by
    have hInner : Integrable (fun u => ∫ g, F u g ∂ν) μ := hInt.integral_prod_left
    have hFun : (fun u => groupedSmoothMaximum τ (fun c => z c + s * u c)) =
        (fun u => ∫ g, F u g ∂ν) - (fun _ => d) := by
      funext u
      rw [Pi.sub_apply, hG, add_sub_cancel_right]
    rw [hFun]
    exact hInner.sub (integrable_const d)
  have hOuter : Integrable (fun g => ∫ u, F u g ∂μ) ν := hInt.integral_prod_right
  refine ⟨hOuter.congr (ae_of_all _ hB), ?_⟩
  calc
    _ = ∫ u, groupedSmoothMaximum τ (fun c => z c + s * u c) + d ∂μ := by
      rw [integral_add hSmooth (integrable_const d)]
      simp [manyGroupSmoothMaximum, d, τ, s, μ]
    _ = ∫ u, ∫ g, F u g ∂ν ∂μ := integral_congr_ae (ae_of_all _ fun u => (hG u).symm)
    _ = ∫ g, ∫ u, F u g ∂μ ∂ν := integral_integral_swap hInt
    _ = _ := integral_congr_ae (ae_of_all _ hB)

/-- The beta-jittered exact maximum is integrable under the Gumbel shifts. -/
theorem integrable_betaJitteredMaximum_gumbel {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) :
    let τ := manyGroupSmoothMaximumScale C δ
    Integrable (fun g => betaJitteredMaximum (fun c => z c + τ * g c) (δ / 2))
      (independentGumbelLaw C) :=
  (manyGroupSmoothMaximum_gumbel_representation hδ z).1

/-- The many-group smoother is the expected beta-jittered exact maximum
at Gumbel-shifted coordinates, less the common Gumbel mean. -/
theorem manyGroupSmoothMaximum_add_gumbel_mean_eq {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) :
    let τ := manyGroupSmoothMaximumScale C δ
    manyGroupSmoothMaximum δ z + τ * (∫ g : ℝ, g ∂standardGumbelLaw) =
      ∫ g, betaJitteredMaximum (fun c => z c + τ * g c) (δ / 2) ∂independentGumbelLaw C :=
  (manyGroupSmoothMaximum_gumbel_representation hδ z).2

end

end ModerateDeviations
