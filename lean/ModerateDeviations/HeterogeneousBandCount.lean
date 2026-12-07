import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From a near-face count to the softmax sum

The layer-cake identity turns an exponential bound on the number of deficits
below each level into a bound on the sum of their exponential weights.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory

/-- An exponential growth bound for near-face counts bounds the softmax sum
when the temperature is at least twice the growth coefficient. -/
theorem heterogeneous_softmax_le_of_band_count {ι : Type*} (s : Finset ι) (deficit : ι → ℝ)
    {A temp v p : ℝ} (hA : 0 < A) (hTemp : 2 * A ≤ temp)
    (hDeficit : ∀ j ∈ s, 0 ≤ deficit j)
    (hCount : ∀ r : ℝ, 0 ≤ r →
      ((s.filter fun j => deficit j ≤ r).card : ℝ) ≤
        Real.exp (A * (1 + r + v + Real.log (1 / p)))) :
    (∑ j ∈ s, Real.exp (-(temp * deficit j))) ≤
      2 * Real.exp (A * (1 + v + Real.log (1 / p))) := by
  let z := 1 + v + Real.log (1 / p)
  let M := Real.exp (A * z)
  let w : ℝ → ℝ := fun r => temp * Real.exp (-temp * r)
  let slice : ι → ℝ → ℝ := fun j => (Set.Ici (deficit j)).indicator w
  let majorant : ℝ → ℝ := fun r => (temp * M) * Real.exp (-(temp - A) * r)
  have hTemp₀ : 0 < temp := by linarith only [hA, hTemp]
  have hGap : 0 < temp - A := by linarith only [hA, hTemp]
  have hw : IntegrableOn w (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi.mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hTemp₀) 0)).const_mul _
  have hSlice (j : ι) : IntegrableOn (slice j) (Set.Ici 0) :=
    hw.indicator measurableSet_Ici
  have hMajorant : IntegrableOn majorant (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi.mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hGap) 0)).const_mul _
  have hTail (j : ι) (hj : j ∈ s) :
      (∫ r in Set.Ici 0, slice j r) = Real.exp (-(temp * deficit j)) := by
    change (∫ r in Set.Ici 0, (Set.Ici (deficit j)).indicator w r) = _
    rw [setIntegral_indicator measurableSet_Ici, Set.Ici_inter_Ici, sup_eq_right.mpr (hDeficit j hj),
      integral_Ici_eq_integral_Ioi]
    change (∫ r in Set.Ioi (deficit j), temp * Real.exp (-temp * r)) = _
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hTemp₀), neg_mul]
    field_simp [hTemp₀.ne']
  have hSum (r : ℝ) :
      (∑ j ∈ s, slice j r) = ((s.filter fun j => deficit j ≤ r).card : ℝ) * w r := by
    calc
      _ = ∑ j ∈ s, (if deficit j ≤ r then (1 : ℝ) else 0) * w r := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : deficit j ≤ r <;> simp [slice, h]
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_boole]
  have hLe (r : ℝ) (hr : r ∈ Set.Ici (0 : ℝ)) : (∑ j ∈ s, slice j r) ≤ majorant r := by
    rw [hSum]
    calc
      _ ≤ Real.exp (A * (1 + r + v + Real.log (1 / p))) * w r :=
        mul_le_mul_of_nonneg_right (hCount r hr) (mul_nonneg hTemp₀.le (Real.exp_nonneg _))
      _ = majorant r := by
        dsimp [w, majorant, M]
        calc
          _ = temp * (Real.exp (A * (1 + r + v + Real.log (1 / p))) *
              Real.exp (-temp * r)) := by ring
          _ = temp * (Real.exp (A * z) * Real.exp (-(temp - A) * r)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            dsimp [z]
            ring
          _ = _ := by ring
  calc
    _ = ∑ j ∈ s, ∫ r in Set.Ici 0, slice j r :=
      Finset.sum_congr rfl fun j hj => (hTail j hj).symm
    _ = ∫ r in Set.Ici 0, ∑ j ∈ s, slice j r :=
      (integral_finset_sum s (fun j _ => hSlice j)).symm
    _ ≤ ∫ r in Set.Ici 0, majorant r :=
      setIntegral_mono_on (integrable_finset_sum s (fun j _ => hSlice j))
        hMajorant measurableSet_Ici hLe
    _ = (temp / (temp - A)) * M := by
      simp only [majorant, integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hGap), mul_zero, Real.exp_zero, neg_div_neg_eq]
      ring
    _ ≤ 2 * M := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply (div_le_iff₀ hGap).mpr
      linarith only [hTemp]

end ModerateDeviations
