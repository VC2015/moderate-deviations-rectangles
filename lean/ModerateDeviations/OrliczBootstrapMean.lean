import ModerateDeviations.OrliczSecondMoment
import ModerateDeviations.Multipliers

/-! Concentration of the sample means that enter the centered multiplier. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

/-- The Bernstein radius for the clipped centered sample and its discarded part. -/
def orliczBootstrapMeanRadius (n : ℕ) (K γ a u : ℝ) : ℝ :=
  (Real.sqrt u * (2 * Real.sqrt (n : ℝ)) + u * (4 * orliczClipThreshold K γ a) +
    K * (u + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))))) / (n : ℝ)

private theorem orliczBootstrap_clippedSum_coordinate_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {T u : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (j : Fin d) :
    μ.real {ω | Real.sqrt u * (2 * Real.sqrt (n : ℝ)) + u * (4 * T) <
      |∑ i, centeredClippedRows μ X T i ω j|} ≤ 2 * Real.exp (-u) := by
  let Z : Fin n → Ω → ℝ := fun i ω => centeredClippedRows μ X T i ω j
  have hHyp := centeredClippedRows_boundedHypotheses h.measurable h.independent hT
  have hVar (i : Fin n) : (∫ ω, Z i ω ^ 2 ∂μ) ≤ ∫ ω, X i ω j ^ 2 ∂μ := by
    let f : Ω → ℝ := fun ω => clipAt T (X i ω j)
    have hf : MemLp f 2 μ := MemLp.of_bound (((clipAt_continuous T).measurable.comp
      ((measurable_pi_apply j).comp (h.measurable i))).aestronglyMeasurable) T
      (ae_of_all μ (fun ω => by
        simpa only [Real.norm_eq_abs] using abs_clipAt_le hT (X i ω j)))
    apply (integral_centered_sq_le hf).trans
    refine integral_mono ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
      ((memLp_two_iff_integrable_sq (h.squareIntegrable i j).aestronglyMeasurable).mp
        (h.squareIntegrable i j)) (fun ω => ?_)
    let x := X i ω j
    have habs : |clipAt T x| ≤ |x| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · exact le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hT) (neg_abs_le x))
      · exact max_le ((neg_nonpos.mpr hT).trans (abs_nonneg x)) ((min_le_right T x).trans (le_abs_self x))
    simpa only [f, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hSum : (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) = (n : ℝ) := by
    have ht := h.aggregateVariance j
    rw [one_div, inv_mul_eq_div] at ht
    exact (div_eq_iff hn.ne').mp ht |>.trans (one_mul _)
  let S : ℝ≥0 := ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩
  have hVarSum : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (S : ℝ) ^ 2 := by
    rw [show (S : ℝ) ^ 2 = (n : ℝ) from Real.sq_sqrt hn.le, ← hSum]
    exact Finset.sum_le_sum fun i _ => hVar i
  have ht := bounded_sum_abs_tail_of_bound Z
    (fun i => (measurable_pi_apply j).comp (hHyp.measurable i))
    (hHyp.independent.comp (fun _ x => x j) (fun _ => measurable_pi_apply j))
    (fun i => hHyp.centered i j) (2 * T) (by positivity) S
    (fun i => hHyp.abs_coordinate_le i j) hVarSum hu
  simpa only [Z, S, NNReal.coe_mk, show (2 : ℝ) * (2 * T) = 4 * T by ring] using ht

/-- The original sample means concentrate on the same logarithmic scale as
the empirical variances. -/
theorem orliczBootstrap_sampleMean_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K γ a u : ℝ} (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hu : 0 < u) :
    μ.real {ω | ∃ j, orliczBootstrapMeanRadius n K γ a u <
      |multiplierSampleMean (fun i => X i ω) j|} ≤ 3 * (d : ℝ) * Real.exp (-u) := by
  classical
  let T := orliczClipThreshold K γ a
  let U := Real.sqrt u * (2 * Real.sqrt (n : ℝ)) + u * (4 * T)
  let R := K * (u + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))))
  let C := sumVector (normalizedClippedRows μ X T)
  let E (j : Fin d) := {ω | U < |∑ i, centeredClippedRows μ X T i ω j|}
  let D := {ω | R / Real.sqrt (n : ℝ) < ‖ordinarySum X ω - C ω‖}
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hClip : μ.real (⋃ j, E j) ≤ 2 * (d : ℝ) * Real.exp (-u) := by
    calc
      _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _j : Fin d, 2 * Real.exp (-u) := Finset.sum_le_sum (fun j _ =>
        orliczBootstrap_clippedSum_coordinate_tail h hT hu j)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hDiff : μ.real D ≤ (d : ℝ) * Real.exp (-u) :=
    orliczOrdinarySum_clipping_tail h hK hX hγ ha hu.le
  have hSet : {ω | ∃ j, orliczBootstrapMeanRadius n K γ a u <
      |multiplierSampleMean (fun i => X i ω) j|} ⊆ (⋃ j, E j) ∪ D := by
    rintro ω ⟨j, hj⟩
    by_contra hb
    have hU : |∑ i, centeredClippedRows μ X T i ω j| ≤ U :=
      le_of_not_gt (fun hh => hb (Or.inl (Set.mem_iUnion.mpr ⟨j, hh⟩)))
    have hR : ‖ordinarySum X ω - C ω‖ ≤ R / Real.sqrt (n : ℝ) :=
      le_of_not_gt (fun hh => hb (Or.inr hh))
    have hC : |C ω j| ≤ U / Real.sqrt (n : ℝ) := by
      simp only [C, normalizedClippedRows, sumVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hU hs.le
    have hCoord := (norm_le_pi_norm (ordinarySum X ω - C ω) j).trans hR
    simp only [Real.norm_eq_abs, Pi.sub_apply] at hCoord
    have hOrd : |ordinarySum X ω j| ≤ (U + R) / Real.sqrt (n : ℝ) := by
      rw [add_div]
      calc
        _ ≤ |C ω j| + |ordinarySum X ω j - C ω j| := by
          simpa only [add_sub_cancel] using abs_add_le (C ω j) (ordinarySum X ω j - C ω j)
        _ ≤ _ := add_le_add hC hCoord
    have hEq : multiplierSampleMean (fun i => X i ω) j = ordinarySum X ω j / Real.sqrt (n : ℝ) := by
      simp only [multiplierSampleMean, ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply, div_eq_mul_inv]
      field_simp [hn.ne', hs.ne']
    rw [hEq, abs_div, abs_of_pos hs] at hj
    have hFinal := div_le_div_of_nonneg_right hOrd hs.le
    rw [div_div, Real.mul_self_sqrt hn.le] at hFinal
    exact (not_lt_of_ge hFinal) hj
  exact (measureReal_mono hSet).trans ((measureReal_union_le _ _).trans
    ((add_le_add hClip hDiff).trans_eq (by ring)))

end

end ModerateDeviations
