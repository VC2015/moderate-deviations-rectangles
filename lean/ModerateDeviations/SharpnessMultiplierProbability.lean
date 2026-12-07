import ModerateDeviations.SharpnessMultiplierTailLimit

/-! Convergence in sample probability for the raw activation multiplier tail. -/

namespace ModerateDeviations

open MeasureTheory Filter RectangleCLT RectangleCLT.Companion
open scoped Topology ENNReal

noncomputable section

/-- A limit valid along all sequences of typical data gives convergence in
probability when the atypical mass and the relative count error vanish. -/
private theorem probability_limit_of_typical_sequences
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (good : ∀ n, Ω n → Prop) (dev f : ∀ n, Ω n → ℝ) (a : ℝ)
    (hGood : Tendsto (fun n => (μ n).real {s | ¬ good n s}) atTop (𝓝 0))
    (hDev : ∀ δ > 0, Tendsto (fun n => (μ n).real {s | δ < |dev n s|}) atTop (𝓝 0))
    (hSeq : ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (s : ∀ j, Ω (N j)),
      (∀ j, good (N j) (s j)) → Tendsto (fun j => dev (N j) (s j)) atTop (𝓝 0) →
      Tendsto (fun j => f (N j) (s j)) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {s | ε < |f n s - a|}) atTop (𝓝 0) := by
  have hUniform : ∃ δ > 0, ∀ᶠ n in atTop, ∀ s,
      good n s → |dev n s| ≤ δ → |f n s - a| ≤ ε := by
    by_contra! h
    have hExists (j : ℕ) : ∃ n ≥ j, ∃ s : Ω n,
        good n s ∧ |dev n s| ≤ ((j : ℝ) + 1)⁻¹ ∧ ε < |f n s - a| := by
      have hf := h (((j : ℝ) + 1)⁻¹) (by positivity)
      have hfreq : ∃ᶠ n in atTop, ∃ s : Ω n,
          good n s ∧ |dev n s| ≤ ((j : ℝ) + 1)⁻¹ ∧ ε < |f n s - a| := by
        change ¬ ∀ᶠ n in atTop, ¬ ∃ s : Ω n,
          good n s ∧ |dev n s| ≤ ((j : ℝ) + 1)⁻¹ ∧ ε < |f n s - a|
        simpa only [not_exists, not_and, not_lt] using hf
      exact (hfreq.and_eventually (eventually_ge_atTop j)).exists.imp (fun n hn => ⟨hn.2, hn.1⟩)
    choose N hN z hGoodz hDevz hF using hExists
    have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
    have hDevT : Tendsto (fun j => dev (N j) (z j)) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [Real.dist_eq, sub_zero]
      exact squeeze_zero (fun _ => abs_nonneg _) hDevz
        (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat)
    have hT := hSeq N hNt z hGoodz hDevT
    have hNear := (Metric.tendsto_nhds.mp hT) ε hε
    obtain ⟨j, hj⟩ := hNear.exists
    exact (not_lt_of_ge (hF j).le) (by simpa only [Real.dist_eq] using hj)
  obtain ⟨δ, hδ, hδn⟩ := hUniform
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) _
    (by simpa only [add_zero] using hGood.add (hDev δ hδ))
  filter_upwards [hδn] with n hn
  have hSub : {s | ε < |f n s - a|} ⊆ {s | ¬ good n s} ∪ {s | δ < |dev n s|} := by
    intro s hs
    by_cases hg : good n s
    · exact Or.inr (lt_of_not_ge (fun hdev => (not_lt_of_ge (hn s hg hdev)) hs))
    · exact Or.inl hg
  exact (measureReal_mono hSub).trans (measureReal_union_le _ _)

/-- The actual raw multiplier tail converges in sample probability for any
activation scale with a diverging count and the displayed balance. -/
theorem activationRawMultiplierTail_ratio_tendsto_of_threshold
    {p : ℕ → ℝ≥0∞} {L a x : ℕ → ℝ} {κ ε : ℝ}
    (hp : ∀ n, p n ≤ 1) (hL₀ : ∀ n, 0 ≤ L n)
    (ha : ∀ n, 0 ≤ a n) (hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n))
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hxCut : ∀ᶠ n in atTop, x n ^ 2 ≤ L n)
    (hMeanEq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n)
    (hSmall : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0))
    (hBalance : Tendsto (fun n => x n * a n * L n / Real.sqrt (n : ℝ))
      atTop (𝓝 κ)) (hε : 0 < ε) :
    let d := fun n => ⌊Real.exp (L n)⌋₊
    Tendsto (fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
      {s | ε < |(multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i s)).real
        (oneSidedMaximumRectangle (d n) (x n)).carrierᶜ /
          normalSurvival (x n) - Real.exp (κ * Real.sqrt (2 / Real.pi))|})
      atTop (𝓝 0) := by
  let d := fun n => ⌊Real.exp (L n)⌋₊
  let Ω (n : ℕ) := Fin n → ActivationRowState (d n)
  let μ (n : ℕ) := activationSampleLaw n (d n) (p n) (hp n)
  let dev (n : ℕ) (s : Ω n) := (activationSampleCount s : ℝ) / L n - 1
  let f (n : ℕ) (s : Ω n) :=
    (multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i s)).real
      (oneSidedMaximumRectangle (d n) (x n)).carrierᶜ /
        normalSurvival (x n)
  have hd (n : ℕ) : 0 < d n := by
    apply Nat.floor_pos.mpr
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (hL₀ n)
  have hMean : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop atTop :=
    hL.congr' (hMeanEq.mono fun _ hn => hn.symm)
  have hGood : Tendsto (fun n => (μ n).real {s | ¬ activationSampleAllPatterns s}) atTop (𝓝 0) := by
    have h := activationSample_missingPatterns_tendsto hp hMean
    refine h.congr' ?_
    filter_upwards [hMeanEq] with n hn
    dsimp [μ, d]
    rw [hn]
  have hDev (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (μ n).real {s | δ < |dev n s|}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (activationSampleCount_relative_tendsto (d := d) hp hMean hδ)
    filter_upwards [hMeanEq] with n hn
    rw [hn]
    exact measureReal_mono (fun s hs => (show δ < |dev n s| from hs).le)
  refine probability_limit_of_typical_sequences μ (fun _ => activationSampleAllPatterns) dev f
    _ hGood hDev ?_ hε
  intro N hN s hPat hCount
  have hCount₁ : Tendsto (fun j => (activationSampleCount (s j) : ℝ) / L (N j)) atTop (𝓝 1) := by
    simpa only [dev, sub_add_cancel, zero_add] using
      hCount.add (tendsto_const_nhds (x := (1 : ℝ)))
  exact tendsto_activationMultiplier_rawTail_ratio_of_threshold (fun j => hd (N j)) s (p ∘ N)
    (fun j => ha (N j)) (hN.eventually hσ) (Eventually.of_forall hPat) (hL.comp hN)
    (hx.comp hN) (hN.eventually hxCut) (hN.eventually (eventually_gt_atTop 0)) (hSmall.comp hN) hCount₁ (hBalance.comp hN)

/-- The raw multiplier limit in sample probability at `sqrt L`. -/
theorem activationRawMultiplierTail_ratio_tendsto_of_balance
    {p : ℕ → ℝ≥0∞} {L a : ℕ → ℝ} {κ ε : ℝ}
    (hp : ∀ n, p n ≤ 1) (hL₀ : ∀ n, 0 ≤ L n)
    (ha : ∀ n, 0 ≤ a n) (hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n))
    (hL : Tendsto L atTop atTop)
    (hMeanEq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n)
    (hSmall : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0))
    (hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (n : ℝ))
      atTop (𝓝 κ)) (hε : 0 < ε) :
    let d := fun n => ⌊Real.exp (L n)⌋₊
    Tendsto (fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
      {s | ε < |(multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i s)).real
        (oneSidedMaximumRectangle (d n) (Real.sqrt (L n))).carrierᶜ /
          normalSurvival (Real.sqrt (L n)) - Real.exp (κ * Real.sqrt (2 / Real.pi))|})
      atTop (𝓝 0) := by
  let x n := Real.sqrt (L n)
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [hL.eventually_ge_atTop ((max y 0) ^ 2)] with n hn
    exact (le_max_left y 0).trans (by
      simpa only [x, Real.sqrt_sq (le_max_right y 0)] using Real.sqrt_le_sqrt hn)
  have hxCut : ∀ᶠ n in atTop, x n ^ 2 ≤ L n :=
    Eventually.of_forall fun n => (Real.sq_sqrt (hL₀ n)).le
  exact activationRawMultiplierTail_ratio_tendsto_of_threshold hp hL₀ ha hσ hL hx hxCut
    hMeanEq hSmall hBalance hε

/-- Under the actual finite-moment sharpness sample law, the conditional raw
multiplier exit divided by the scalar Gaussian tail converges in probability
to the constant in Appendix C.2. -/
theorem activationSharpness_rawMultiplierTail_ratio_tendsto
    {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let d := fun n => ⌊Real.exp (L n)⌋₊
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n => (activationSampleLaw n (d n) (p n)
      (activationSharpnessProbability_le_one hq n)).real
      {s | ε < |(multiplierLaw false true (fun i => activationSampleRows (p n) (a n) i s)).real
        (oneSidedMaximumRectangle (d n) (Real.sqrt (L n))).carrierᶜ /
          normalSurvival (Real.sqrt (L n)) - Real.exp (κ * Real.sqrt (2 / Real.pi))|})
      atTop (𝓝 0) := by
  let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
  let p := fun n => activationSharpnessProbability n q
  let a := fun n => κ * (p n).toReal ^ (-(1 / q))
  have hExp : 0 < activationSharpnessExponent q := by
    unfold activationSharpnessExponent
    exact div_pos (by linarith) (by linarith)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg hκ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hp := activationSharpnessProbability_tendsto_zero hq
  have hSmall : Tendsto (fun n => L n / (n : ℝ)) atTop (𝓝 0) :=
    hp.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact activationSharpnessProbability_eq_quotient hn q)
  have hσ : ∀ᶠ n in atTop, 0 < activationSigma (p n) (a n) := by
    filter_upwards [hp.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    apply activationSigma_pos _ (a n)
    apply lt_of_le_of_ne (activationSharpnessProbability_le_one hq n)
    intro heq
    change (p n).toReal < 1 at hn
    rw [show p n = 1 from heq, ENNReal.toReal_one] at hn
    exact (lt_irrefl _ hn)
  have hBalance : Tendsto (fun n => Real.sqrt (L n) * a n * L n / Real.sqrt (n : ℝ))
      atTop (𝓝 κ) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (activationSharpness_threshold_balance hn hq κ).symm)
  have hMeanEq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
    change (n : ℝ) * (activationSharpnessProbability n q).toReal = L n
    rw [activationSharpnessProbability_eq_quotient hn]
    field_simp [hn₀]
    rfl
  exact activationRawMultiplierTail_ratio_tendsto_of_balance
    (activationSharpnessProbability_le_one hq) (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    ha hσ hL hMeanEq hSmall hBalance hε

end

end ModerateDeviations
