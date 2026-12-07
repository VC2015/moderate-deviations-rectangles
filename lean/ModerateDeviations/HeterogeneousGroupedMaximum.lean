import ModerateDeviations.HeterogeneousGroupedAsymptotic
import ModerateDeviations.HeterogeneousCoordinateProjection

/-!
# Uniform maxima with a bounded number of groups

At moderate dimension the grouped rectangle input applies to the full
array. At large dimension one group contains enough coordinates to
saturate a restricted Gaussian maximum.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Asymptotics Filter
open scoped Topology BigOperators

universe u

private theorem exists_group_of_large_dimension {d G m S : ℕ} (group : Fin d → Fin G)
    (hG : G ≤ S) (hd : m * S < d) : ∃ g, m ≤ (coordinateGroup group g).card := by
  by_contra! h
  have hSum : d = ∑ g, (coordinateGroup group g).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, coordinateGroup] using
      (Finset.card_eq_sum_card_fiberwise (f := group) (s := Finset.univ) (t := Finset.univ)
        (by simp : (Finset.univ : Finset (Fin d)).toSet.MapsTo group (Finset.univ : Finset (Fin G))))
  have hLe : d ≤ G * m := by
    rw [hSum]
    calc
      _ ≤ ∑ _g : Fin G, m := Finset.sum_le_sum (fun g _ => (h g).le)
      _ = _ := by simp [nsmul_eq_mul]
  exact (not_le_of_gt hd) (hLe.trans (by simpa only [mul_comm] using Nat.mul_le_mul_right m hG))

private def groupedMaximumLogMultiplier (c : ℝ) (S : ℕ) : ℝ :=
  max 1 (maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4 + Real.log (S : ℝ))

private theorem groupedMaximum_groupLog_le {n m D S : ℕ} (hn : 1 ≤ n) (hD : 0 < D) (hS : 1 ≤ S)
    {b c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hm : m = maximumDimensionCutoff n b c) (hDS : D ≤ m * S)
    (hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b) :
    Real.log (Real.exp 1 * (D : ℝ) / α) ≤ groupedMaximumLogMultiplier c S * maximaLogScale n b := by
  let J := maximaLogScale n b
  have hJ : 1 ≤ J := (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b))
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (hm ▸ maximumDimensionCutoff_pos n b c)
  have hS₁ : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS₀ : (0 : ℝ) < S := zero_lt_one.trans_le hS₁
  have hD₀ : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD' : (D : ℝ) ≤ (m : ℝ) * (S : ℝ) := by exact_mod_cast hDS
  have hDlog := Real.log_le_log hD₀ hD'
  rw [Real.log_mul hm₀.ne' hS₀.ne'] at hDlog
  have hM : Real.log (m : ℝ) ≤ (maximumCutoffConstant c + 1) * J :=
    hm ▸ (maximumDimensionCutoff_log_bounds hn b hc).2
  have hSlog : Real.log (S : ℝ) ≤ Real.log (S : ℝ) * J :=
    le_mul_of_one_le_right (Real.log_nonneg hS₁) hJ
  have hEq : Real.log (Real.exp 1 * (D : ℝ) / α) = 1 + Real.log (D : ℝ) + Real.log (1 / α) := by
    rw [show Real.exp 1 * (D : ℝ) / α = (Real.exp 1 * (D : ℝ)) * (1 / α) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' hD₀.ne', Real.log_exp]
  rw [hEq]
  calc
    _ ≤ (maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4 + Real.log (S : ℝ)) * J := by
      change Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * J at hTailCost
      linarith only [hDlog, hM, hSlog, hTailCost, hJ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hJ)

private theorem groupedMomentRate_le_of_cardLog_le {n D G S : ℕ} (group : Fin D → Fin G)
    (hGroup : Function.Surjective group) (hG : G ≤ S) (hD : 0 < D) {q α L : ℝ}
    (hq : 0 ≤ q) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hLog : Real.log (Real.exp 1 * (D : ℝ) / α) ≤ L) :
    groupedMomentRate n q α group ≤ (S : ℝ) * heterogeneousMomentRate n q L := by
  have hG' : (G : ℝ) ≤ S := by exact_mod_cast hG
  have hL (g : Fin G) : (Real.log (Real.exp 1 * ((coordinateGroup group g).card : ℝ) / α)) ^ (q / 2) ≤
      L ^ (q / 2) := by
    have hg := Finset.card_pos.mpr (coordinateGroup_nonempty hGroup g)
    have hg₁ : (1 : ℝ) ≤ (coordinateGroup group g).card := by exact_mod_cast hg
    have hgD : ((coordinateGroup group g).card : ℝ) ≤ D := by
      exact_mod_cast (show (coordinateGroup group g).card ≤ D by simpa using Finset.card_le_univ (coordinateGroup group g))
    have hArg : 1 ≤ Real.exp 1 * ((coordinateGroup group g).card : ℝ) / α := by
      apply (le_div_iff₀ hα).mpr
      simpa only [one_mul] using hα₁.trans ((Real.one_le_exp (by norm_num)).trans
        (le_mul_of_one_le_right (Real.exp_nonneg _) hg₁))
    have hBound := (Real.log_le_log (zero_lt_one.trans_le hArg)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgD (Real.exp_nonneg _)) hα.le)).trans hLog
    exact Real.rpow_le_rpow (Real.log_nonneg hArg) hBound (by positivity)
  have hL₀ : 0 ≤ L := by
    have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
    apply (Real.log_nonneg ?_).trans hLog
    apply (le_div_iff₀ hα).mpr
    simpa only [one_mul] using hα₁.trans ((Real.one_le_exp (by norm_num)).trans
      (le_mul_of_one_le_right (Real.exp_nonneg _) hD₁))
  unfold groupedMomentRate groupedMomentLogSum heterogeneousMomentRate
  calc
    _ ≤ (n : ℝ) ^ (1 - q / 2) * (∑ _g : Fin G, L ^ (q / 2)) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => hL g)) (by positivity)
    _ = (G : ℝ) * ((n : ℝ) ^ (1 - q / 2) * L ^ (q / 2)) := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hG' (by positivity)

/-- The prescribed-group maximum conclusion of Theorem 2.8, conditional on
the additive comparison when the group moment rate is small. The fixed
bound on the number of groups is independent of the ambient dimension. -/
theorem eventually_heterogeneousGrouped_maximum_relative_of_additive {b : ℕ → ℝ} {S : ℕ}
    (hS : 1 ≤ S) {q K c ε : ℝ} (hq : 2 < q) (hc : 0 < c) (hc₁ : c ≤ 1) (hε : 0 < ε)
    (hAdd : HeterogeneousGroupedAdditiveInput.{u} q K c)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    ∀ᶠ n in atTop,
      ∀ (d G : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X) (group : Fin d → Fin G),
        G ≤ S → Function.Surjective group →
        (∀ j l, j ≠ l → group j = group l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) (x : ℝ), x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  let η := min (ε / 64) (1 / 8)
  let a := groupedMaximumLogMultiplier c S
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₈ : η ≤ 1 / 8 := min_le_right _ _
  have hηε : η ≤ ε / 64 := min_le_left _ _
  obtain ⟨δ, hδ, hBound⟩ := hAdd η hη
  have ha : 0 ≤ a := zero_le_one.trans (le_max_left _ _)
  have hq₀ : 0 ≤ q := by linarith
  have hRate : Tendsto (fun n => (S : ℝ) * heterogeneousMomentRate n q (a * maximaLogScale n (b n))) atTop (𝓝 0) := by
    have hBase := marginalMomentMaximumRate_tendsto_zero hq hb
    have hConst := hBase.const_mul ((S : ℝ) * a ^ (q / 2))
    rw [mul_zero] at hConst
    refine hConst.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hJ : 1 ≤ maximaLogScale n (b n) :=
      (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [heterogeneousMomentRate_mul (zero_le_one.trans hJ) ha, ← mul_assoc]
    unfold heterogeneousMomentRate maximaLogScale dimensionLog
    rw [Real.log_mul (Real.exp_pos _).ne' ((Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ))).ne', Real.log_exp]
    ring
  have hMissRate : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [one_div] using ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hNat).inv_tendsto_atTop
  filter_upwards [hRate.eventually_le_const hδ, hMissRate.eventually_le_const (show 0 < ε / 4 by positivity)]
    with n hRateN hMissN
  intro d G Ω _ μ _ X h group hG hGroup hGap hInt hMom kind x hxb
  let m := maximumDimensionCutoff n (b n) c
  let α := if d ≤ m * S then (gaussianReal 0 1).real (Set.Ioi (b n)) else 1 / 2
  have hm : 0 < m := maximumDimensionCutoff_pos n (b n) c
  have hn : 1 ≤ n := (by norm_num : 1 ≤ 2).trans h.sampleSize
  have hα : 0 < α := by
    unfold α
    split_ifs
    · exact standardUpperTail_pos (hb₀ n)
    · norm_num
  have hα₁ : α ≤ 1 := by
    unfold α
    split_ifs
    · exact measureReal_le_one
    · norm_num
  have hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n (b n) := by
    unfold α
    split_ifs
    · exact (maximaLogScale_tail_cost hn (hb₀ n)).1
    · exact (maximaLogScale_tail_cost hn (hb₀ n)).2
  have hRect {D g : ℕ} {Y : Fin n → Ω → Vector D} (hY : Observations μ Y) (groups : Fin D → Fin g)
      (hg : g ≤ S) (hsurj : Function.Surjective groups) (hDim : D ≤ m * S)
      (hYG : ∀ j l, j ≠ l → groups j = groups l → correlation μ Y j l ≤ 1 - c)
      (hYI : ∀ i j, Integrable (fun ω => |Y i ω j| ^ q) μ)
      (hYM : ∀ i j, (∫ ω, |Y i ω j| ^ q ∂μ) ≤ K)
      (A : ClosedRectangle D) (hTail : α ≤ gaussianExitProbability hY.gaussianTarget A) :
      |exitProbability μ (selfNormalizedSum Y) A / gaussianExitProbability hY.gaussianTarget A - 1| ≤ 16 * η := by
    have hLog := groupedMaximum_groupLog_le hn hY.dimension hS hc hα (m := m) rfl hDim hTailCost
    have hRateY := (groupedMomentRate_le_of_cardLog_le groups hsurj hg hY.dimension hq₀ hα hα₁ hLog).trans hRateN
    refine relative_selfNormalized_of_copyArray_additive hY A hα hTail hη₈ ?_
    intro k hk hkα
    let hRep := observations_copyArray (k := k) hY hk
    have hRepMom := heterogeneous_absMoment_copyArray (k := k) hY hq₀ hYI hYM
    exact hBound n (k * D) g (Fin k → Ω) (copyMeasure k μ) (copyArray (k := k) Y) hRep
      (copyGroupMap (k := k) groups) (copyGroupMap_surjective hsurj hk)
      (correlation_copyArray_withinGroup_le hY groups hc₁ hYG)
      (fun i j => (hRepMom i j).1) (fun i j => (hRepMom i j).2)
      ((groupedMomentRate_copy_le hsurj hk hq₀ hα hkα).trans hRateY) (copyRectangle (k := k) A)
  by_cases hd : d ≤ m * S
  · have hTail := gaussianMaximumExit_ge_standardUpperTail h.dimension kind h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal]) hxb
    exact (hRect h group hG hGroup hd hGap hInt hMom (kind.rectangle d x)
      (by simpa only [α, if_pos hd, gaussianExitProbability, maximumExit] using hTail)).trans (by
        linarith only [hηε, hε])
  · obtain ⟨g, hg⟩ := exists_group_of_large_dimension group hG (lt_of_not_ge hd)
    obtain ⟨f, hf⟩ := exists_embedding_fin_into_group group g hg
    let hProj := h.netObservations hm f
    let Y := netObservationArray f X
    have hGap' (j l : Fin m) (hjl : j ≠ l) : correlation μ Y j l ≤ 1 - c := by
      rw [h.correlation_netObservations hm f]
      exact hGap _ _ (fun hEq => hjl (f.injective hEq)) ((hf j).trans (hf l).symm)
    have hSat : 1 - 1 / (n : ℝ) ^ 2 ≤ maximumExit .oneSided hProj.gaussianTarget id x :=
      h.maximumExit_netObservations_saturation_at_cutoff slepianEquicorrelatedInput_proved
        (hb₀ n) hc hc₁ hxb f (fun j l hjl => hGap _ _ (fun hEq => hjl (f.injective hEq))
          ((hf j).trans (hf l).symm))
    have hδ : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have hδ₂ : 1 / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn₂ 2]
    have hFloor : 1 / 2 ≤ gaussianExitProbability hProj.gaussianTarget (kind.rectangle m x) := by
      have h₀ : 1 / 2 ≤ maximumExit .oneSided hProj.gaussianTarget id x := by linarith only [hSat, hδ₂]
      cases kind
      · exact h₀
      · exact h₀.trans (maximumExit_oneSided_le_absolute hm hProj.gaussianTarget id x)
    let oneGroup : Fin m → Fin 1 := fun _ => 0
    have hOne : Function.Surjective oneGroup := fun z => ⟨⟨0, hm⟩, Subsingleton.elim _ _⟩
    have hRel := hRect hProj oneGroup hS hOne (by simpa only [mul_one] using Nat.mul_le_mul_left m hS)
      (fun j l hjl _ => hGap' j l hjl) (fun i j => hInt i (f j)) (fun i j => hMom i (f j))
      (kind.rectangle m x) (by simpa only [α, if_neg hd] using hFloor)
    have hSatKind : 1 - 1 / (n : ℝ) ^ 2 ≤ maximumExit kind hProj.gaussianTarget id x := by
      cases kind
      · exact hSat
      · exact hSat.trans (maximumExit_oneSided_le_absolute hm hProj.gaussianTarget id x)
    exact (maximum_relative_of_saturated_projection hδ hδ₂ (show 0 ≤ 16 * η by positivity) hSatKind
      (h.gaussianMaximumExit_netObservations_le hm f kind x)
      (h.selfNormalizedMaximumExit_netObservations_le hm f kind x)
      measureReal_le_one measureReal_le_one hRel).trans (by linarith only [hMissN, hηε])

end ModerateDeviations
