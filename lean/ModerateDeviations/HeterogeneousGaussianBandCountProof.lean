import ModerateDeviations.HeterogeneousBridgeEndpointEnergy
import ModerateDeviations.HeterogeneousDyadicFaces
import ModerateDeviations.HeterogeneousScoreThresholds

/-! The Gaussian near-face count on the factor space. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Matrix

noncomputable section

/-- The pointwise face count with a common endpoint entropy allocation.
The same allocation works for all nonnegative score deficits. -/
theorem gaussian_nearFace_card_le_of_endpointEnergy {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (sites : Finset (Fin d)) (sign b x : Vector d)
    (hSign : ∀ j ∈ sites, |sign j| = 1)
    {K : Set (Vector d)} (hK : MeasurableSet K) (hx : x ∈ K)
    (hMass : 0 < (standardGaussian d).real K)
    (hFace : ∀ j ∈ sites, ∀ z ∈ K, sign j * F.mulVec z j ≤ b j)
    {a r V : ℝ} {N : ℕ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 ≤ r) (hV : 0 ≤ V)
    (hGap : ∀ j ∈ sites, ∀ l ∈ sites, j ≠ l →
      sign j * sign l * (F * F.transpose) j l ≤ 1 - a)
    (hEnvelope : ∀ j ∈ sites, b j < 4 * (2 : ℝ) ^ N)
    (hNear : ∀ j ∈ sites, replacementScore (b j) -
      replacementScore (sign j * F.mulVec x j) ≤ r)
    (hFinite : gaussianHighBandEndpointEnergy K (Finset.range N) x ≠ ⊤)
    (hEnergy : (gaussianHighBandEndpointEnergy K (Finset.range N) x).toReal ≤ V) :
    (sites.card : ℝ) ≤ Real.exp ((2 * gaussianFaceCountingConstant / a) *
      (1 + r + V + Real.log (1 / (standardGaussian d).real K))) := by
  classical
  let W := 1 + r
  let low := sites.filter (fun j => b j ≤ 4 * Real.sqrt W)
  let high := sites.filter (fun j => 4 * Real.sqrt W < b j)
  let band j := gaussianHighFaceBand (b j) (Real.sqrt W)
  let bands := high.image band
  let faceSet k := high.filter (fun j => band j = k)
  let count k := ((faceSet k).card : ℝ)
  let E k := (gaussianHighBandEndpointBandEnergy K k x).toReal
  let cost k := (3 / 4 : ℝ) * E k
  let D := gaussianFaceCountingConstant
  let p := (standardGaussian d).real K
  have hp₀ : standardGaussian d K ≠ 0 := by
    intro h
    simp only [p, measureReal_def, h, ENNReal.toReal_zero] at hMass
    exact (lt_irrefl _ hMass)
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hLog : 0 ≤ Real.log (1 / p) := Real.log_nonneg
    ((le_div_iff₀ hMass).mpr (by simpa only [one_mul] using hp₁))
  have hW : 1 ≤ W := le_add_of_nonneg_right hr
  have hRoot : 1 ≤ Real.sqrt W := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
  have hBands : bands ⊆ Finset.range N := by
    intro k hk
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_filter.mp hj
    rw [← hEq]
    exact Finset.mem_range.mpr
      (gaussianHighFaceBand_lt_of_upperBound hRoot hj'.2.le (hEnvelope j hj'.1))
  have hBudget : ∑ k ∈ bands, cost k ≤ V := calc
    _ ≤ ∑ k ∈ Finset.range N, cost k :=
      Finset.sum_le_sum_of_subset_of_nonneg hBands (fun _ _ _ => by dsimp [cost]; positivity)
    _ = (gaussianHighBandEndpointEnergy K (Finset.range N) x).toReal := by
      rw [gaussianHighBandEndpointEnergy_toReal_eq hFinite, Finset.mul_sum]
    _ ≤ V := hEnergy
  have hLow : (low.card : ℝ) ≤ Real.exp ((D / a) * (W + Real.log (1 / p))) := by
    have hLow₀ := gaussian_lowThreshold_band_card_le F hUnit low id sign
      (fun j hj => hSign j (Finset.mem_of_mem_filter j hj)) ha ha₁ hr
      (fun j hj l hl hne => hGap j (Finset.mem_of_mem_filter j hj) l
        (Finset.mem_of_mem_filter l hl) hne) K hMass
      (fun z hz j hj => (hFace j (Finset.mem_of_mem_filter j hj) z hz).trans
        (Finset.mem_filter.mp hj).2)
    exact hLow₀.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right gaussianFaceCountingConstant_ge_low ha.le)
      (add_nonneg (zero_le_one.trans hW) hLog)))
  have hBoth (k : ℕ) (hk : k ∈ bands) :
      Real.exp (-(D * W)) ≤ cost k ∧ count k ≤ Real.exp ((D / a) * (W + cost k)) := by
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
    have hSites : (faceSet k).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩⟩
    have hMember (l : Fin d) (hl : l ∈ faceSet k) : l ∈ sites :=
      Finset.mem_of_mem_filter l (Finset.mem_of_mem_filter l hl)
    have hLarge (l : Fin d) (hl : l ∈ faceSet k) : 4 * Real.sqrt W < b l :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter l hl)).2
    have hBand (l : Fin d) (hl : l ∈ faceSet k) :
        4 * (2 : ℝ) ^ k * Real.sqrt W ≤ b l ∧ b l < 8 * (2 : ℝ) ^ k * Real.sqrt W := by
      have h := gaussianHighFaceBand_bounds (zero_lt_one.trans_le hRoot) (hLarge l hl).le
      change 4 * (2 : ℝ) ^ band l * Real.sqrt W ≤ b l ∧
        b l < 8 * (2 : ℝ) ^ band l * Real.sqrt W at h
      rwa [(Finset.mem_filter.mp hl).2] at h
    have hEk := gaussianHighBandEndpointBandEnergy_ne_top hFinite (hBands hk)
    have hStep := gaussianHighBand_card_cost_of_endpoint F hUnit (faceSet k) hSites sign b x
      (fun l hl => hSign l (hMember l hl)) hK hx hp₀
      (fun l hl => hFace l (hMember l hl)) ha ha₁ hr (show 0 ≤ E k from ENNReal.toReal_nonneg)
      (fun l hl j hj => hGap l (hMember l hl) j (hMember j hj))
      (gaussianHighBandBridgeRemaining_mem_time k) hLarge
      (fun l hl => (hBand l hl).1) (fun l hl => (hBand l hl).2.le)
      (fun l hl => hNear l (hMember l hl))
      (show gaussianHighBandEndpointBandEnergy K k x ≤ ENNReal.ofReal (E k) by
        rw [show E k = (gaussianHighBandEndpointBandEnergy K k x).toReal from rfl,
          ENNReal.ofReal_toReal hEk])
    exact gaussianHighBand_card_cost_three_fourths ha ha₁ hW ENNReal.toReal_nonneg
      (Finset.card_pos.mpr hSites) hStep.1 hStep.2
  have hPartition : sites.card = low.card + high.card := by
    have hfilter := Finset.filter_card_add_filter_neg_card_eq_card (s := sites)
      (fun j => b j ≤ 4 * Real.sqrt W)
    simpa only [low, high, not_le] using hfilter.symm
  have hHigh : high.card = ∑ k ∈ bands, (faceSet k).card := by
    simpa only [high, bands, faceSet] using Finset.card_eq_sum_card_image band high
  rw [hPartition, hHigh, Nat.cast_add, Nat.cast_sum]
  exact gaussianBandCount_aggregate bands count cost (low.card : ℝ)
    gaussianFaceCountingConstant_ge_one ha ha₁ (zero_le_one.trans hW) hV hLog
    hLow hBudget (fun k hk => (hBoth k hk).1) (fun k hk => (hBoth k hk).2)

/-- The Gaussian band-count assumption holds for any finite family of
groups separated within each group. No separation is used across groups. -/
theorem heterogeneousGaussianBandCount_of_withinGroupGap
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (group : C → Finset (Fin d))
    (hgroup : ∀ c, (group c).Nonempty) (sign bound : C → Vector d)
    (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (hSign : ∀ c j, j ∈ group c → |sign c j| = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hGap : ∀ c j, j ∈ group c → ∀ l, l ∈ group c → j ≠ l →
      sign c j * sign c l * (F * F.transpose) j l ≤ 1 - a) :
    HeterogeneousGaussianBandCount F group hgroup sign bound (2 * gaussianFaceCountingConstant / a) := by
  classical
  intro s K p hMass
  let b (c : C) (j : Fin d) := replacementScoreThreshold (s + replacementScore (bound c j))
  have hI := groupedScoreMaximum_event_thresholds F group hgroup sign bound s hMass
  have hK : MeasurableSet K := measurableSet_le
    ((measurable_groupedScoreMaximum group hgroup sign bound).comp (measurable_mulVec F)) measurable_const
  have hK₀ : standardGaussian d K ≠ 0 := by
    intro h
    simp only [p, measureReal_def, h, ENNReal.toReal_zero] at hMass
    exact (lt_irrefl _ hMass)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun z : C × Fin d => b z.1 z.2)
  have hTop : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := (hTop.eventually_gt_atTop (B / 4)).exists
  have hEnvelope (c : C) (j : Fin d) : b c j < 4 * (2 : ℝ) ^ N := by
    have h := hB (Set.mem_range_self (c, j))
    change b c j ≤ B at h
    linarith only [h, (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hN]
  obtain ⟨v, hvI, hv₀, hvMean, hvFinite, hvTop⟩ :=
    gaussianHighBandEndpointEnergy_exists_exact_mean hK hK₀ (Finset.range N) (B := (d : ℝ))
      (Nat.cast_nonneg d)
  refine ⟨v, hvI, fun x _ => hv₀ x, hvMean, ?_⟩
  intro x hx c r hr
  let sites := (group c).filter (fun j => s - (replacementScore (sign c j * F.mulVec x j) -
    replacementScore (bound c j)) ≤ r)
  change (sites.card : ℝ) ≤ Real.exp ((2 * gaussianFaceCountingConstant / a) *
    (1 + r + v x + Real.log (1 / p)))
  by_cases hF : gaussianHighBandEndpointEnergy K (Finset.range N) x = ⊤
  · have hLog : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((le_div_iff₀ hMass).mpr
      (by simpa only [one_mul] using (measureReal_le_one (μ := standardGaussian d) (s := K))))
    have hLarge : 1 ≤ 2 * gaussianFaceCountingConstant / a :=
      (le_div_iff₀ ha).mpr (by linarith [gaussianFaceCountingConstant_ge_one])
    calc
      _ ≤ (d : ℝ) := by
        exact_mod_cast (show sites.card ≤ d from by
          simpa only [Finset.card_univ, Fintype.card_fin] using (Finset.card_le_univ sites))
      _ ≤ v x := hvTop x hF
      _ ≤ (2 * gaussianFaceCountingConstant / a) * (1 + r + v x + Real.log (1 / p)) :=
        (by linarith : v x ≤ 1 + r + v x + Real.log (1 / p)).trans
          (le_mul_of_one_le_left (by linarith [hv₀ x]) hLarge)
      _ ≤ _ := by
        linarith only [Real.add_one_le_exp ((2 * gaussianFaceCountingConstant / a) *
          (1 + r + v x + Real.log (1 / p)))]
  · apply gaussian_nearFace_card_le_of_endpointEnergy F hUnit sites (sign c) (b c) x
      (fun j hj => hSign c j (Finset.mem_filter.mp hj).1) hK hx hMass ?_ ha ha₁ hr (hv₀ x)
      ?_ (fun j _ => hEnvelope c j) ?_ hF (hvFinite x hF)
    · intro j hj z hz
      exact (hI c j (Finset.mem_filter.mp hj).1).2 z hz
    · intro j hj l hl hne
      exact hGap c j (Finset.mem_filter.mp hj).1 l (Finset.mem_filter.mp hl).1 hne
    · intro j hj
      rw [(hI c j (Finset.mem_filter.mp hj).1).1]
      linarith only [(Finset.mem_filter.mp hj).2]

end

end ModerateDeviations
