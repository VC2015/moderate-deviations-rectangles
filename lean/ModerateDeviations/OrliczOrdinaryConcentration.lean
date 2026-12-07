import ModerateDeviations.OrliczClippingCoupling
import ModerateDeviations.Denominator

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} {K γ a u : ℝ}

/-- Absolute clipping at a nonnegative cutoff decreases absolute magnitude. -/
private theorem clippedAbs_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |clipAt T x| ≤ |x| := by
  rw [abs_le]
  unfold clipAt
  exact ⟨(le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hT) (neg_abs_le x)).trans (le_max_right _ _),
    max_le ((neg_nonpos.mpr hT).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩

private theorem centeredClippedOrdinary_coordinate_tail (h : Observations μ X)
    {T : ℝ} (hT : 0 ≤ T) (hu : 0 < u) (j : Fin d) :
    μ.real {ω | ordinarySumRadius (2 * T) n u < |sumVector (normalizedClippedRows μ X T) ω j|} ≤
      2 * Real.exp (-u) := by
  let Y := centeredClippedRows μ X T
  let Z : Fin n → Ω → ℝ := fun i ω => Y i ω j
  let L : ℝ≥0 := ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩
  have hB := centeredClippedRows_boundedHypotheses (μ := μ) h.measurable h.independent hT
  have hj : Measurable (fun x : Vector d => x j) := measurable_pi_apply j
  have hClip (i : Fin n) : MemLp (fun ω => clipAt T (X i ω j)) 2 μ := by
    let f := fun ω => clipAt T (X i ω j)
    have hf : Measurable f := (clipAt_continuous T).measurable.comp (hj.comp (h.measurable i))
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ((integrable_and_sq_of_ae_bound f hf T hT (ae_of_all μ (fun ω => abs_clipAt_le hT (X i ω j)))).2)
  have hSecond (i : Fin n) : (∫ ω, Z i ω ^ 2 ∂μ) ≤ ∫ ω, X i ω j ^ 2 ∂μ := by
    have hI := (memLp_two_iff_integrable_sq (h.squareIntegrable i j).aestronglyMeasurable).mp (h.squareIntegrable i j)
    have hC := (memLp_two_iff_integrable_sq (hClip i).aestronglyMeasurable).mp (hClip i)
    apply (integral_centered_sq_le (hClip i)).trans (integral_mono hC hI (fun ω => ?_))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clippedAbs_le hT (X i ω j)) 2
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn
  have hAgg : (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) = (n : ℝ) := by
    have hh : (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / (n : ℝ) = 1 := by
      calc
        _ = (1 / (n : ℝ)) * (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) := by ring
        _ = 1 := h.aggregateVariance j
    exact ((div_eq_iff hn.ne').mp hh).trans (one_mul _)
  have hVar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (L : ℝ) ^ 2 := by
    exact (Finset.sum_le_sum (fun i _ => hSecond i)).trans_eq (by
      rw [hAgg]; exact (Real.sq_sqrt hn.le).symm)
  have hBernstein := bounded_sum_abs_tail_of_bound Z (fun i => hj.comp (hB.measurable i))
    (hB.independent.comp (fun _ x => x j) (fun _ => hj)) (fun i => hB.centered i j)
    (2 * T) (by positivity) L (fun i => hB.abs_coordinate_le i j) hVar hu
  have hNorm (ω : Ω) : sumVector (normalizedClippedRows μ X T) ω j = (∑ i, Z i ω) / Real.sqrt (n : ℝ) := by
    simp only [sumVector, Finset.sum_apply, normalizedClippedRows, Pi.smul_apply, smul_eq_mul, Z, Y,
      ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  convert hBernstein using 2
  ext ω
  simp only [Set.mem_setOf_eq, hNorm, ordinarySumRadius, abs_div, abs_of_pos hs,
    div_lt_div_iff_of_pos_right hs, L, NNReal.coe_mk]

def orliczOrdinaryConcentrationRadius (n : ℕ) (K γ a u : ℝ) : ℝ :=
  ordinarySumRadius (2 * orliczClipThreshold K γ a) n u +
    K * (u + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ)

/-- The original ordinary sum concentrates on the scale of its clipped
Bernstein bound and the discarded sample mass. -/
theorem orliczOrdinarySum_norm_tail (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hu : 0 < u) :
    μ.real {ω | orliczOrdinaryConcentrationRadius n K γ a u < ‖ordinarySum X ω‖} ≤
      3 * (d : ℝ) * Real.exp (-u) := by
  let T := orliczClipThreshold K γ a
  let C := sumVector (normalizedClippedRows μ X T)
  let r := ordinarySumRadius (2 * T) n u
  let e := K * (u + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ)
  let E : Fin d → Set Ω := fun j => {ω | r < |C ω j|}
  let F := {ω | e < ‖ordinarySum X ω - C ω‖}
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hr : 0 ≤ r := by dsimp [r, ordinarySumRadius]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hSet : {ω | orliczOrdinaryConcentrationRadius n K γ a u < ‖ordinarySum X ω‖} ⊆ (⋃ j, E j) ∪ F := by
    classical
    intro ω hω
    by_cases hh : ω ∈ (⋃ j, E j) ∪ F
    · exact hh
    exfalso
    have hClip (j : Fin d) : |C ω j| ≤ r := le_of_not_gt (fun hj => hh (Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩)))
    have hCN : ‖C ω‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).2 (fun j => by simpa only [Real.norm_eq_abs] using hClip j)
    have hRN : ‖ordinarySum X ω - C ω‖ ≤ e := le_of_not_gt (fun hR => hh (Or.inr hR))
    have hId : ordinarySum X ω = (ordinarySum X ω - C ω) + C ω := by abel
    have hGood : ‖ordinarySum X ω‖ ≤ r + e := by
      calc
        _ = ‖(ordinarySum X ω - C ω) + C ω‖ := congrArg norm hId
        _ ≤ ‖ordinarySum X ω - C ω‖ + ‖C ω‖ := norm_add_le _ _
        _ ≤ _ := by linarith only [hRN, hCN]
    exact (not_lt_of_ge hGood) hω
  have hE : μ.real (⋃ j, E j) ≤ (d : ℝ) * (2 * Real.exp (-u)) := by
    calc
      _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin d, 2 * Real.exp (-u) := Finset.sum_le_sum (fun j _ => centeredClippedOrdinary_coordinate_tail h hT hu j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hF : μ.real F ≤ (d : ℝ) * Real.exp (-u) := orliczOrdinarySum_clipping_tail h hK hX hγ ha hu.le
  calc
    _ ≤ μ.real ((⋃ j, E j) ∪ F) := measureReal_mono hSet
    _ ≤ μ.real (⋃ j, E j) + μ.real F := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hE hF).trans_eq (by ring)

end

end ModerateDeviations
