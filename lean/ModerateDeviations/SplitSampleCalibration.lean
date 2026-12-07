import ModerateDeviations.SameSampleCalibration
import ModerateDeviations.MaximumReduction
import ModerateDeviations.BridgeMoments
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The independent calibration sample in Remark 3.5. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Filter
open scoped ENNReal Topology

noncomputable section

private theorem measureReal_prod_rectangle {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] (μ : Measure Ω) (ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set Ω) (B : Set Θ) :
    (μ.prod ν).real (A ×ˢ B) = μ.real A * ν.real B := by
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]

/-- A split-sample cutoff retains the product probability on the good
calibration event. Its exceptional event still contributes additively to
the upper rejection probability. -/
theorem split_sample_probability_bounds {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (score : Ω → ℝ) (cutoff : Θ → ℝ) (bad : Set Θ) (hMeasBad : MeasurableSet bad)
    {β qMinus qPlus : ℝ} (hBad : ν.real bad ≤ β)
    (hBracket : ∀ z ∉ bad, qMinus ≤ cutoff z ∧ cutoff z ≤ qPlus) :
    (1 - β) * μ.real {ω | qPlus < score ω} ≤ (μ.prod ν).real {z | cutoff z.2 < score z.1} ∧
      (μ.prod ν).real {z | cutoff z.2 < score z.1} ≤ μ.real {ω | qMinus < score ω} + β := by
  let plus : Set Ω := {ω | qPlus < score ω}
  let minus : Set Ω := {ω | qMinus < score ω}
  let reject : Set (Ω × Θ) := {z | cutoff z.2 < score z.1}
  have hLo : plus ×ˢ badᶜ ⊆ reject := by
    intro z hz
    exact (hBracket z.2 hz.2).2.trans_lt hz.1
  have hHi : reject ⊆ (minus ×ˢ Set.univ) ∪ (Set.univ ×ˢ bad) := by
    intro z hz
    by_cases hb : z.2 ∈ bad
    · exact Or.inr ⟨Set.mem_univ _, hb⟩
    · exact Or.inl ⟨(hBracket z.2 hb).1.trans_lt hz, Set.mem_univ _⟩
  have hGood : 1 - β ≤ ν.real badᶜ := by
    have hTotal := measureReal_add_measureReal_compl (μ := ν) hMeasBad
    rw [measureReal_univ_eq_one] at hTotal
    linarith only [hBad, hTotal]
  constructor
  · calc
      _ ≤ ν.real badᶜ * μ.real plus :=
        mul_le_mul_of_nonneg_right hGood measureReal_nonneg
      _ = μ.real plus * ν.real badᶜ := mul_comm _ _
      _ = (μ.prod ν).real (plus ×ˢ badᶜ) := (measureReal_prod_rectangle μ ν _ _).symm
      _ ≤ _ := measureReal_mono hLo
  · calc
      _ ≤ (μ.prod ν).real ((minus ×ˢ Set.univ) ∪ (Set.univ ×ˢ bad)) := measureReal_mono hHi
      _ ≤ (μ.prod ν).real (minus ×ˢ Set.univ) + (μ.prod ν).real (Set.univ ×ˢ bad) :=
        measureReal_union_le _ _
      _ = μ.real minus + ν.real bad := by simp only [measureReal_prod_rectangle,
          measureReal_univ_eq_one, mul_one, one_mul]
      _ ≤ _ := add_le_add_left hBad _



/-- If a cutoff collapses on the bad calibration event, its full probability
can be added to the rejection probability even under a product law. -/
theorem split_sample_probability_of_cutoff_collapse {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] (μ : Measure Ω) (ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (score : Ω → ℝ) (cutoff : Θ → ℝ) (bad : Set Θ) (hMeasBad : MeasurableSet bad)
    (q : ℝ) (hExact : ∀ z ∉ bad, cutoff z = q)
    (hCollapse : ∀ z ∈ bad, ∀ ω, cutoff z < score ω) :
    (μ.prod ν).real {z | cutoff z.2 < score z.1} =
      μ.real {ω | q < score ω} * (1 - ν.real bad) + ν.real bad := by
  let plus : Set Ω := {ω | q < score ω}
  let A : Set (Ω × Θ) := plus ×ˢ badᶜ
  let B : Set (Ω × Θ) := Set.univ ×ˢ bad
  have hSet : {z | cutoff z.2 < score z.1} = A ∪ B := by
    ext z
    by_cases hb : z.2 ∈ bad
    · have hz : cutoff z.2 < score z.1 := hCollapse z.2 hb z.1
      simp [A, B, hb, hz]
    · simp [A, B, plus, hb, hExact z.2 hb]
  have hDisj : Disjoint A B :=
    Set.disjoint_left.mpr (fun _ hA hB => hA.2 hB.2)
  have hComp : ν.real badᶜ = 1 - ν.real bad := by
    have hTotal := measureReal_add_measureReal_compl (μ := ν) hMeasBad
    rw [measureReal_univ_eq_one] at hTotal
    linarith only [hTotal]
  rw [hSet, measureReal_union hDisj (MeasurableSet.univ.prod hMeasBad)]
  simp only [A, B, measureReal_prod_rectangle, measureReal_univ_eq_one, one_mul, hComp, plus]

/-- Divide the probability bounds by the nominal level. The lower side
loses a factor of `1 - β`, and the upper side carries `β / α`. -/
theorem split_sample_relative_size_bounds {α ε r β Q sMinus sPlus : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hεsmall : ε < 1 / 4) (hβ : β ≤ 1)
    (hLower : (1 - β) * sPlus ≤ Q) (hUpper : Q ≤ sMinus + β)
    (hSamplingLower : (1 - r) * α / (1 + ε) ≤ sPlus)
    (hSamplingUpper : sMinus ≤ (1 + r) * α / (1 - ε)) :
    (1 - β) * ((1 - r) / (1 + ε)) ≤ Q / α ∧
      Q / α ≤ (1 + r) / (1 - ε) + β / α := by
  have hεPlus : 0 < 1 + ε := by linarith
  have hεMinus : 0 < 1 - ε := by linarith
  constructor
  · calc
      _ = ((1 - β) * ((1 - r) * α / (1 + ε))) / α := by
        field_simp [hα.ne', hεPlus.ne']
        ring
      _ ≤ Q / α := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hSamplingLower (sub_nonneg.mpr hβ)).trans hLower) hα.le
  · calc
      _ ≤ ((1 + r) * α / (1 - ε) + β) / α :=
        div_le_div_of_nonneg_right (hUpper.trans (add_le_add_right hSamplingUpper _)) hα.le
      _ = _ := by field_simp [hα.ne', hεMinus.ne']

/-- Monotonicity and measurable conditional probabilities at fixed rational
thresholds make the positive conditional quantile a random variable. -/
theorem measurable_positiveConditionalQuantile {Θ : Type*} [MeasurableSpace Θ]
    (tail : Θ → ℝ → ℝ) (α : ℝ)
    (hMonotone : ∀ z, AntitoneOn (tail z) (Set.Ioi 0))
    (hMeas : ∀ t : ℚ, Measurable (fun z => tail z (t : ℝ)))
    (hFinite : ∀ z, ∃ t : ℝ, 0 < t ∧ tail z t ≤ α) :
    Measurable (positiveConditionalQuantile tail α) := by
  apply measurable_of_Iio
  intro c
  let E (t : ℚ) : Set Θ := {z | 0 < (t : ℝ) ∧ (t : ℝ) < c ∧ tail z (t : ℝ) ≤ α}
  have hSet : positiveConditionalQuantile tail α ⁻¹' Set.Iio c = ⋃ t, E t := by
    ext z
    let S : Set ℝ := {t | 0 < t ∧ tail z t ≤ α}
    have hBd : BddBelow S := ⟨0, fun _ ht => ht.1.le⟩
    have hNE : S.Nonempty := hFinite z
    change sInf S < c ↔ z ∈ ⋃ t, E t
    constructor
    · intro hz
      obtain ⟨t, ht, htc⟩ := (csInf_lt_iff hBd hNE).mp hz
      obtain ⟨r, htr, hrc⟩ := exists_rat_btwn htc
      have hr₀ : 0 < (r : ℝ) := ht.1.trans htr
      exact Set.mem_iUnion.mpr ⟨r, hr₀, hrc, (hMonotone z ht.1 hr₀ htr.le).trans ht.2⟩
    · intro hz
      obtain ⟨r, hr₀, hrc, hrTail⟩ := Set.mem_iUnion.mp hz
      exact (csInf_le hBd ⟨hr₀, hrTail⟩).trans_lt hrc
  rw [hSet]
  apply MeasurableSet.iUnion
  intro t
  by_cases ht : 0 < (t : ℝ) ∧ (t : ℝ) < c
  · simpa only [E, ht.1, ht.2, true_and] using measurableSet_le (hMeas t) measurable_const
  · have hEmpty : E t = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun _ hz => ht ⟨hz.1, hz.2.1⟩)
    simp [hEmpty]

/-- The product-law accounting applies to the actual conditional quantile
when its deterministic brackets follow from two conditional relative bounds. -/
theorem split_sample_quantile_probability_bounds {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] (μ : Measure Ω) (ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (score : Ω → ℝ) (tail : Θ → ℝ → ℝ) (bad : Set Θ) (hMeasBad : MeasurableSet bad)
    {α δ ε β qMinus qPlus : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hSlack : δ < ε) (hε : ε < 1 / 4)
    (hqMinus : 0 < qMinus) (hqPlus : 0 < qPlus) (hBad : ν.real bad ≤ β)
    (hMonotone : ∀ z ∉ bad, AntitoneOn (tail z) (Set.Ioi 0))
    (hConditional : ∀ z ∉ bad,
      |tail z qMinus / (α / (1 - ε)) - 1| ≤ δ ∧
      |tail z qPlus / (α / (1 + ε)) - 1| ≤ δ) :
    (1 - β) * μ.real {ω | qPlus < score ω} ≤ (μ.prod ν).real
      {z | positiveConditionalQuantile tail α z.2 < score z.1} ∧
      (μ.prod ν).real {z | positiveConditionalQuantile tail α z.2 < score z.1} ≤
        μ.real {ω | qMinus < score ω} + β :=
  split_sample_probability_bounds μ ν score (positiveConditionalQuantile tail α)
    bad hMeasBad hBad (fun z hz =>
      positive_quantile_bracket_of_relative_errors_with_slack (hMonotone z hz)
        hα hδ hSlack hε hqMinus hqPlus (hConditional z hz).1 (hConditional z hz).2)


/-- The conditional exceedance probability for the chosen Gaussian multiplier
maximum, holding the independent calibration array fixed. -/
def multiplierMaximumTail {Θ : Type*} {m d : ℕ}
    (kind : MaximumKind) (centered standardized : Bool) (Y : Fin m → Θ → Vector d)
    (z : Θ) (x : ℝ) : ℝ :=
  multiplierConditionalExit centered standardized Y (kind.rectangle d x).carrier z

private theorem multiplierMaximumTail_eq {Θ : Type*} {m d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (centered standardized : Bool)
    (Y : Fin m → Θ → Vector d) (z : Θ) (x : ℝ) :
    multiplierMaximumTail kind centered standardized Y z x =
      (multiplierLaw centered standardized (fun i => Y i z)).real {v | x < kind.value hd v} := by
  unfold multiplierMaximumTail multiplierConditionalExit
  congr 1
  ext v
  simp only [Set.mem_compl_iff, kind.mem_rectangle hd, not_le, Set.mem_setOf_eq]

theorem antitone_multiplierMaximumTail {Θ : Type*} {m d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (centered standardized : Bool)
    (Y : Fin m → Θ → Vector d) (z : Θ) :
    Antitone (multiplierMaximumTail kind centered standardized Y z) := by
  intro x₁ x₂ hle
  rw [multiplierMaximumTail_eq kind hd, multiplierMaximumTail_eq kind hd]
  exact measureReal_mono (fun v hv => hle.trans_lt hv)

theorem measurable_multiplierMaximumQuantile {Θ : Type*} [MeasurableSpace Θ] {m d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (centered standardized : Bool)
    (Y : Fin m → Θ → Vector d) (hY : ∀ i, Measurable (Y i)) {α : ℝ} (hα : 0 < α) :
    Measurable (positiveConditionalQuantile (multiplierMaximumTail kind centered standardized Y) α) := by
  apply measurable_positiveConditionalQuantile
  · intro z
    exact (antitone_multiplierMaximumTail kind hd centered standardized Y z).antitoneOn _
  · intro t
    exact measurable_multiplierConditionalExit centered standardized Y hY (kind.rectangle d t).measurableSet_carrier
  · intro z
    let ν := multiplierLaw centered standardized (fun i => Y i z)
    let E (k : ℕ) : Set (Vector d) := (kind.rectangle d ((k : ℝ) + 1)).carrierᶜ
    have hE (k : ℕ) : E k = {v | (k : ℝ) + 1 < kind.value hd v} := by
      ext v
      simp only [E, Set.mem_compl_iff, kind.mem_rectangle hd, not_le, Set.mem_setOf_eq]
    have hMeas (k : ℕ) : MeasurableSet (E k) := (kind.rectangle d _).measurableSet_carrier.compl
    have hAnti : Antitone E := by
      intro k l hkl
      rw [hE k, hE l]
      intro v hv
      change (l : ℝ) + 1 < kind.value hd v at hv
      exact (add_le_add_right (Nat.cast_le.mpr hkl) 1).trans_lt hv
    have hEmpty : (⋂ k, E k) = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨k, hk⟩ := exists_nat_gt (kind.value hd v)
      have hv' := Set.mem_iInter.mp hv k
      rw [hE k] at hv'
      exact (not_lt_of_ge (hk.le.trans (le_add_of_nonneg_right zero_le_one))) hv'
    have hLim : Tendsto (fun k => ν (E k)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hMeas k).nullMeasurableSet) hAnti
        ⟨0, measure_ne_top _ _⟩
      simpa only [hEmpty, measure_empty, Function.comp_def] using h
    have hRealLim : Tendsto (fun k => ν.real (E k)) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hLim
    obtain ⟨k, hk⟩ := (hRealLim.eventually_lt_const hα).exists
    exact ⟨(k : ℝ) + 1, by positivity, hk.le⟩

/-- Split-sample rejection for either self-normalized maximum and the
conditional Gaussian multiplier quantile computed from independent data. -/
theorem split_sample_multiplier_maximum_probability_bounds {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] (μ : Measure Ω) (ν : Measure Θ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n m d : ℕ} (kind : MaximumKind) (hd : 0 < d)
    (X : Fin n → Ω → Vector d) (Y : Fin m → Θ → Vector d)
    (centered standardized : Bool) (bad : Set Θ) (hMeasBad : MeasurableSet bad)
    {α δ ε β qMinus qPlus : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hSlack : δ < ε) (hε : ε < 1 / 4)
    (hqMinus : 0 < qMinus) (hqPlus : 0 < qPlus) (hBad : ν.real bad ≤ β)
    (hConditional : ∀ z ∉ bad,
      |multiplierMaximumTail kind centered standardized Y z qMinus / (α / (1 - ε)) - 1| ≤ δ ∧
      |multiplierMaximumTail kind centered standardized Y z qPlus / (α / (1 + ε)) - 1| ≤ δ) :
    let Q := positiveConditionalQuantile (multiplierMaximumTail kind centered standardized Y) α
    let reject : Set (Ω × Θ) := {z | Q z.2 < kind.value hd (selfNormalizedSum X z.1)}
    (1 - β) * maximumExit kind μ (selfNormalizedSum X) qPlus ≤ (μ.prod ν).real reject ∧
      (μ.prod ν).real reject ≤ maximumExit kind μ (selfNormalizedSum X) qMinus + β := by
  simp only [maximumExit_eq_tail kind hd]
  exact split_sample_quantile_probability_bounds μ ν _ _ bad hMeasBad hα hδ hSlack hε
    hqMinus hqPlus hBad (fun z _ =>
      (antitone_multiplierMaximumTail kind hd centered standardized Y z).antitoneOn _) hConditional


/-- The split-sample rejection event is measurable for the actual
conditionally Gaussian critical value. -/
theorem measurableSet_split_sample_multiplier_maximum_rejection {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m d : ℕ}
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (kind : MaximumKind) (Y : Fin m → Θ → Vector d) (hY : ∀ i, Measurable (Y i))
    (centered standardized : Bool) {α : ℝ} (hα : 0 < α) :
    MeasurableSet {z : Ω × Θ |
      positiveConditionalQuantile (multiplierMaximumTail kind centered standardized Y) α z.2 <
        kind.value h.dimension (selfNormalizedSum X z.1)} := by
  have hMax : Measurable (kind.value h.dimension) := by
    apply measurable_of_Iic
    intro t
    have hEqual : (kind.value h.dimension) ⁻¹' Set.Iic t = (kind.rectangle d t).carrier := by
      ext v
      exact (kind.mem_rectangle h.dimension v t).symm
    rw [hEqual]
    exact (kind.rectangle d t).measurableSet_carrier
  exact measurableSet_lt
    ((measurable_multiplierMaximumQuantile kind h.dimension centered standardized Y hY hα).comp
      measurable_snd)
    ((hMax.comp h.measurable_selfNormalizedSum).comp measurable_fst)


private theorem dimensionLog_power_div_tendsto_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => dimensionLog n ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hRatio : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop a hb).comp_tendsto hNat).tendsto_div_nhds_zero
  apply squeeze_zero' (g := fun n : ℕ => (2 : ℝ) ^ a * (Real.log (n : ℝ) ^ a / (n : ℝ) ^ b))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans (log_exp_mul_nat_ge_one hn)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hLog.eventually_ge_atTop 1] with n hn hl
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hEll : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
    have hBound : dimensionLog n ≤ 2 * Real.log (n : ℝ) := by
      rw [dimensionLog, Real.log_mul (Real.exp_pos _).ne' hn'.ne', Real.log_exp]
      linarith only [hl]
    rw [← mul_div_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hl)]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hEll hBound ha) (Real.rpow_nonneg hn'.le _)
  · simpa only [mul_zero] using tendsto_const_nhds.mul hRatio

/-- The finite-envelope bridge rate in Theorem 3.2 is little-o of the
nominal level at the polynomial levels in Remark 3.5. -/
theorem finiteEnvelopeBridgeRate_div_polynomial_tendsto_zero
    {H : ℕ → ℝ} {C q c : ℝ} (hC : 0 < C) (hq : 2 < q) (_hc : 0 < c)
    (hRange : c < (q - 2) / (2 * q))
    (hH : ∀ᶠ n in atTop, 0 ≤ H n ∧ H n ≤ C * dimensionLog n) :
    Tendsto (fun n : ℕ =>
      ((H n ^ (3 * q - 2) * dimensionLog n ^ (q - 2) / (n : ℝ) ^ (q - 2)) ^
        (1 / (2 * q)) + 1 / (n : ℝ) ^ 2) / (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
  let p := 1 / (2 * q)
  let a := (3 * q - 2) * p
  let s := (q - 2) * p
  let b := s - c
  let e := 2 - c
  have hq₀ : 0 < 2 * q := by linarith only [hq]
  have hp : 0 < p := one_div_pos.mpr hq₀
  have ha : 0 ≤ a := mul_nonneg (by linarith only [hq]) hp.le
  have hs : 0 ≤ s := mul_nonneg (sub_nonneg.mpr hq.le) hp.le
  have hS : s = (q - 2) / (2 * q) := by simp only [s, p, mul_one_div]
  have hb : 0 < b := sub_pos.mpr (hS.symm ▸ hRange)
  have hlt : (q - 2) / (2 * q) < 2 := (div_lt_iff₀ hq₀).2 (by linarith only [hq])
  have he : 0 < e := sub_pos.mpr (hRange.trans hlt)
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLead := dimensionLog_power_div_tendsto_zero (add_nonneg ha hs) hb
  have hFine : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ e) atTop (𝓝 0) := by
    simpa only [one_div] using ((tendsto_rpow_atTop he).comp hNat).inv_tendsto_atTop
  have hMajor : Tendsto (fun n : ℕ =>
      C ^ a * (dimensionLog n ^ (a + s) / (n : ℝ) ^ b) + 1 / (n : ℝ) ^ e) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (tendsto_const_nhds.mul hLead).add hFine
  apply squeeze_zero' _ _ hMajor
  · filter_upwards [hH, eventually_gt_atTop (0 : ℕ)] with n h hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hL : 0 ≤ dimensionLog n := zero_le_one.trans (log_exp_mul_nat_ge_one hn)
    exact div_nonneg
      (add_nonneg (Real.rpow_nonneg
        (div_nonneg (mul_nonneg (Real.rpow_nonneg h.1 _) (Real.rpow_nonneg hL _))
          (Real.rpow_nonneg hn'.le _)) _) (by positivity))
      (Real.rpow_nonneg hn'.le _)
  · filter_upwards [hH, eventually_gt_atTop (0 : ℕ)] with n h hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hL : 0 < dimensionLog n := zero_lt_one.trans_le (log_exp_mul_nat_ge_one hn)
    have hExpand :
        ((H n ^ (3 * q - 2) * dimensionLog n ^ (q - 2) / (n : ℝ) ^ (q - 2)) ^ p +
          1 / (n : ℝ) ^ 2) / (n : ℝ) ^ (-c) =
        H n ^ a * dimensionLog n ^ s / (n : ℝ) ^ b + 1 / (n : ℝ) ^ e := by
      rw [add_div, Real.div_rpow
        (mul_nonneg (Real.rpow_nonneg h.1 _) (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg hn'.le _),
        Real.mul_rpow (Real.rpow_nonneg h.1 _) (Real.rpow_nonneg hL.le _),
        ← Real.rpow_mul h.1, ← Real.rpow_mul hL.le, ← Real.rpow_mul hn'.le, ← Real.rpow_two (n : ℝ)]
      have hB : (q - 2) * p + -c = b := by dsimp [b, s]; ring
      have hE : (2 : ℝ) + -c = e := by dsimp [e]; ring
      simp only [div_div, ← Real.rpow_add hn', hB, hE, a, s]
    rw [hExpand]
    apply add_le_add_right
    calc
      _ ≤ (C * dimensionLog n) ^ a * dimensionLog n ^ s / (n : ℝ) ^ b :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.1 h.2 ha) (Real.rpow_nonneg hL.le _))
          (Real.rpow_nonneg hn'.le _)
      _ = _ := by
        rw [Real.mul_rpow hC.le hL.le, mul_assoc, ← Real.rpow_add hL, mul_div_assoc]

end

end ModerateDeviations
