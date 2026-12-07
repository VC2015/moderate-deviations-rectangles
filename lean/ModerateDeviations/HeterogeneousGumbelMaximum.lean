import ModerateDeviations.HeterogeneousGroupedScores
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The Gumbel representation of the grouped smooth maximum

The maximum of independent shifted Gumbels is a location shift of a
single Gumbel with the same scale. The common first moment is finite,
so subtracting it gives the log-sum-exp identity.
-/

namespace ModerateDeviations

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The standard Gumbel distribution function. -/
def standardGumbelCDF : StieltjesFunction where
  toFun t := Real.exp (-Real.exp (-t))
  mono' := fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg h)))
  right_continuous' := by
    intro t
    exact (show Continuous (fun x : ℝ => Real.exp (-Real.exp (-x))) by fun_prop).continuousWithinAt

private theorem standardGumbelCDF_tendsto_atBot :
    Tendsto standardGumbelCDF atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

private theorem standardGumbelCDF_tendsto_atTop :
    Tendsto standardGumbelCDF atTop (𝓝 1) := by
  change Tendsto (fun t : ℝ => Real.exp (-Real.exp (-t))) atTop (𝓝 1)
  simpa only [Function.comp_apply, neg_zero, Real.exp_zero] using
    Real.continuous_exp.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero.neg

/-- The standard Gumbel measure. -/
def standardGumbelLaw : Measure ℝ := standardGumbelCDF.measure

instance : IsProbabilityMeasure standardGumbelLaw :=
  standardGumbelCDF.isProbabilityMeasure standardGumbelCDF_tendsto_atBot standardGumbelCDF_tendsto_atTop

theorem standardGumbelLaw_Iic (t : ℝ) :
    standardGumbelLaw (Iic t) = ENNReal.ofReal (Real.exp (-Real.exp (-t))) := by
  change standardGumbelCDF.measure (Iic t) = _
  rw [standardGumbelCDF.measure_Iic standardGumbelCDF_tendsto_atBot, sub_zero]
  rfl

theorem standardGumbelLaw_real_Iic (t : ℝ) :
    standardGumbelLaw.real (Iic t) = Real.exp (-Real.exp (-t)) := by
  rw [measureReal_def, standardGumbelLaw_Iic, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem standardGumbelLaw_norm_tail_le (t : ℝ) :
    standardGumbelLaw {x : ℝ | t < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hRight : standardGumbelLaw.real (Ioi t) ≤ Real.exp (-t) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one, standardGumbelLaw_real_Iic]
    linarith only [Real.add_one_le_exp (-Real.exp (-t))]
  have hLeft : standardGumbelLaw.real (Iio (-t)) ≤ Real.exp (-t) := by
    calc
      _ ≤ standardGumbelLaw.real (Iic (-t)) := measureReal_mono Iio_subset_Iic_self
      _ = Real.exp (-Real.exp t) := by rw [standardGumbelLaw_real_Iic, neg_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [Real.add_one_le_exp t])
  have hSubset : {x : ℝ | t < |x|} ⊆ Ioi t ∪ Iio (-t) := by
    intro x hx
    change t < |x| at hx
    by_cases h : 0 ≤ x
    · exact Or.inl (by simpa only [mem_Ioi, abs_of_nonneg h] using hx)
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge h)] at hx
        simpa only [mem_Iio, neg_neg] using (neg_lt_neg hx))
  have hReal : standardGumbelLaw.real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t) := calc
    _ ≤ standardGumbelLaw.real (Ioi t ∪ Iio (-t)) := measureReal_mono hSubset
    _ ≤ standardGumbelLaw.real (Ioi t) + standardGumbelLaw.real (Iio (-t)) := measureReal_union_le _ _
    _ ≤ _ := by linarith only [hLeft, hRight]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hReal

/-- The Gumbel law has a finite first absolute moment. -/
theorem integrable_standardGumbel : Integrable (fun x : ℝ => x) standardGumbelLaw := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  rw [lintegral_eq_lintegral_meas_lt (f := fun t : ℝ => |t|) standardGumbelLaw
    (Eventually.of_forall fun _ => abs_nonneg _) measurable_id.abs.aemeasurable]
  have hInt : IntegrableOn (fun t : ℝ => 2 * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  exact lt_of_le_of_lt (lintegral_mono standardGumbelLaw_norm_tail_le) hInt.lintegral_lt_top

/-- Independent Gumbel perturbations on a finite index type. -/
def independentGumbelLaw (C : Type*) [Fintype C] : Measure (C → ℝ) :=
  Measure.pi (fun _ : C => standardGumbelLaw)

instance (C : Type*) [Fintype C] : IsProbabilityMeasure (independentGumbelLaw C) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : C => standardGumbelLaw)))

/-- The maximum of the coordinates after adding scaled Gumbel perturbations. -/
def gumbelShiftedMaximum {C : Type*} [Fintype C] [Nonempty C]
    (τ : ℝ) (v z : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun c => v c + τ * z c)

theorem measurable_gumbelShiftedMaximum {C : Type*} [Fintype C] [Nonempty C]
    (τ : ℝ) (v : C → ℝ) : Measurable (gumbelShiftedMaximum τ v) := by
  let f : C → (C → ℝ) → ℝ := fun c z => v c + τ * z c
  have hf (c : C) : Measurable (f c) :=
    measurable_const.add (measurable_const.mul (measurable_pi_apply c))
  have hEq : gumbelShiftedMaximum τ v = Finset.univ.sup' Finset.univ_nonempty f := by
    funext z
    rw [Finset.sup'_apply]
    rfl
  rw [hEq]
  exact Finset.measurable_sup' Finset.univ_nonempty (fun c _ => hf c)

/-- The maximum of independent shifted Gumbels of the same scale is a
single Gumbel of that scale, shifted by the grouped log-sum-exp. -/
theorem gumbelShiftedMaximum_map_eq {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) (v : C → ℝ) :
    (independentGumbelLaw C).map (gumbelShiftedMaximum τ v) =
      standardGumbelLaw.map (fun t => groupedSmoothMaximum τ v + τ * t) := by
  classical
  let S := ∑ c, Real.exp (v c / τ)
  let m := groupedSmoothMaximum τ v
  have hS : 0 < S :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hm : m / τ = Real.log S := by
    change (τ * Real.log S) / τ = _
    rw [mul_comm, mul_div_assoc, div_self hτ.ne', mul_one]
  apply Measure.ext_of_Iic
  intro t
  have hLeft : (gumbelShiftedMaximum τ v) ⁻¹' Iic t =
      Set.univ.pi (fun c => Iic ((t - v c) / τ)) := by
    ext z
    simp only [mem_preimage, mem_Iic, gumbelShiftedMaximum, Finset.sup'_le_iff, Finset.mem_univ,
      true_implies, Set.mem_univ_pi]
    apply forall_congr'
    intro c
    rw [le_div_iff₀ hτ, mul_comm (z c) τ, le_sub_iff_add_le, add_comm (τ * z c)]
  have hRight : (fun y => m + τ * y) ⁻¹' Iic t = Iic ((t - m) / τ) := by
    ext y
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hτ, le_sub_iff_add_le, mul_comm y τ, add_comm m]
  rw [Measure.map_apply (measurable_gumbelShiftedMaximum τ v) measurableSet_Iic,
    Measure.map_apply (by fun_prop : Measurable (fun y : ℝ => m + τ * y)) measurableSet_Iic,
    hLeft, hRight, independentGumbelLaw, Measure.pi_pi, standardGumbelLaw_Iic]
  simp_rw [standardGumbelLaw_Iic]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
    Finset.sum_neg_distrib]
  congr 2
  simp_rw [show ∀ c, -((t - v c) / τ) = -t / τ + v c / τ by intro c; ring,
    Real.exp_add, ← Finset.mul_sum]
  change -(Real.exp (-t / τ) * S) = -Real.exp (-((t - m) / τ))
  rw [show -((t - m) / τ) = -t / τ + m / τ by ring, Real.exp_add, hm, Real.exp_log hS]

theorem integrable_gumbelShiftedMaximum {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) (v : C → ℝ) :
    Integrable (gumbelShiftedMaximum τ v) (independentGumbelLaw C) := by
  apply (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_gumbelShiftedMaximum τ v).aemeasurable).mp
  rw [gumbelShiftedMaximum_map_eq hτ v]
  have hm : Measurable (fun z : ℝ => groupedSmoothMaximum τ v + τ * z) := by fun_prop
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
    ((integrable_const _).add (integrable_standardGumbel.const_mul _))

/-- Subtracting the mean of the common Gumbel perturbation from the
expected shifted maximum gives the grouped log-sum-exp. -/
theorem integral_gumbelShiftedMaximum_eq {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) (v : C → ℝ) :
    (∫ z, gumbelShiftedMaximum τ v z ∂independentGumbelLaw C) =
      groupedSmoothMaximum τ v + τ * ∫ z : ℝ, z ∂standardGumbelLaw := by
  calc
    _ = ∫ y : ℝ, y ∂(independentGumbelLaw C).map (gumbelShiftedMaximum τ v) :=
      (integral_map (measurable_gumbelShiftedMaximum τ v).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    _ = ∫ z : ℝ, groupedSmoothMaximum τ v + τ * z ∂standardGumbelLaw := by
      rw [gumbelShiftedMaximum_map_eq hτ v]
      have hm : Measurable (fun z : ℝ => groupedSmoothMaximum τ v + τ * z) := by fun_prop
      exact integral_map hm.aemeasurable measurable_id.aestronglyMeasurable
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_standardGumbel.const_mul _), integral_const_mul]
      simp

end

end ModerateDeviations
