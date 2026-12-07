import ModerateDeviations.SharpnessActivation
import ModerateDeviations.HazardPath
import GenericChaining.GaussianMinoration
import RectangleCLTCompanion.SplitV4.Printed.GaussianMaximumMomentsConvergence
import RectangleCLTCompanion.WeightedGaussianTailLimits

/-!
# The Gaussian common factor in the activation sharpness example

The independent coordinate maximum is governed by its actual finite
product law. After splitting out the common coordinate, the target tail
is an average of scalar normal tails.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SplitV4.Printed
open Filter Set
open scoped Topology BigOperators ENNReal

noncomputable section

private theorem oneSidedMaximum_eq_finiteMaximum {d : ℕ} (hd : 0 < d)
    [Nonempty (Fin d)] (z : Vector d) : oneSidedMaximum hd z = finiteMaximum z := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    exact le_finiteMaximum z j
  · apply finiteMaximum_le
    intro j
    exact Finset.le_sup' z (Finset.mem_univ j)

private theorem measurable_oneSidedMaximum {d : ℕ} (hd : 0 < d) :
    Measurable (oneSidedMaximum hd) := by
  have hs : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  unfold oneSidedMaximum
  have h := Finset.measurable_sup' hs (f := fun j (z : Vector d) => z j)
    (fun j _ => measurable_pi_apply j)
  convert h using 1
  funext z
  exact (Finset.sup'_apply hs (fun j (x : Vector d) => x j) z).symm

/-- The ordinary, one-sided maximum of the actual iid standard Gaussian
coordinates is asymptotic to `sqrt (2 log d)` in probability. -/
theorem iidGaussian_oneSidedMaximum_div_sqrt_log_tendsto_one
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) (hdTop : Tendsto d atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (standardGaussian (d n)).real
      {z | ε < |oneSidedMaximum (hd n) z / Real.sqrt (2 * Real.log (d n : ℝ)) - 1|})
      atTop (𝓝 0) := by
  have hk : Tendsto (fun n => d n - 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hdTop.eventually (eventually_ge_atTop (b + 2))] with n hn
    omega
  refine (normalizedGaussianMaximum_tendsto_in_probability hε |>.comp hk).congr' ?_
  filter_upwards [hdTop.eventually (eventually_ge_atTop 2)] with n hn
  let m := d n
  have h (m : ℕ) (hm : 2 ≤ m) :
      (standardGaussian ((m - 2) + 2)).real {z | ε < |normalizedGaussianMaximum (m - 2) z - 1|} =
      (standardGaussian m).real
        {z | ε < |oneSidedMaximum (show 0 < m by omega) z /
          Real.sqrt (2 * Real.log (m : ℝ)) - 1|} := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
      exact ⟨k, hk.trans (Nat.add_comm 2 k)⟩
    have hCut : k + 2 - 2 = k := by omega
    refine (congrArg (fun v : ℕ => (standardGaussian (v + 2)).real
      {z | ε < |normalizedGaussianMaximum v z - 1|}) hCut).trans ?_
    simp only [normalizedGaussianMaximum, oneSidedMaximum_eq_finiteMaximum]
  exact h m hn

private theorem oneSidedMaximum_common_add {d : ℕ} (hd : 0 < d)
    (w : Vector d) (u : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    oneSidedMaximum hd (fun j => u + b * w j) = u + b * oneSidedMaximum hd w := by
  let s : Finset (Fin d) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  change s.sup' hs (fun j => u + b * w j) = u + b * s.sup' hs w
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Finset.le_sup' w hj) hb) _
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hs w
    rw [he]
    exact Finset.le_sup' (fun j => u + b * w j) hj

/-- Conditioning on the local Gaussian coordinates leaves a scalar normal
survival at the displaced threshold. This equality is under the exact
product law of the common and local coordinates. -/
theorem gaussianCommonFactor_survival_eq {d : ℕ} (hd : 0 < d)
    {c b : ℝ} (hc : 0 < c) (x : ℝ) :
    ((gaussianReal 0 1).prod (standardGaussian d)).real
      {z : ℝ × Vector d | x < c * z.1 + b * oneSidedMaximum hd z.2} =
      ∫ z, normalSurvival ((x - b * oneSidedMaximum hd z) / c) ∂standardGaussian d := by
  let E := {z : ℝ × Vector d | x < c * z.1 + b * oneSidedMaximum hd z.2}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((measurable_fst.const_mul c).add
      (((measurable_oneSidedMaximum hd).comp measurable_snd).const_mul b))
  change (((gaussianReal 0 1).prod (standardGaussian d)) E).toReal = _
  rw [Measure.prod_apply_symm hE,
    ← integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
      (ae_of_all _ fun z => measure_lt_top (gaussianReal 0 1) ((fun y => (y, z)) ⁻¹' E))]
  apply integral_congr_ae
  filter_upwards [] with z
  unfold normalSurvival
  congr 2
  ext y
  change x < c * y + b * oneSidedMaximum hd z ↔
    (x - b * oneSidedMaximum hd z) / c < y
  rw [div_lt_iff₀ hc, mul_comm y c]
  exact ⟨fun h => sub_lt_iff_lt_add.mpr h, fun h => sub_lt_iff_lt_add.mp h⟩

/-- The activation target's maximum tail is the average of the normal tail
conditional on the independent coordinate maximum. -/
theorem sharpnessActivationGaussian_survival_eq {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p < 1) (a x : ℝ) :
    let h := activationSample_observations hn hd p hp.le a (activationSigma_pos hp a)
    let c := Real.sqrt ((1 - p.toReal) / activationVariance p a)
    let b := Real.sqrt (p.toReal * a ^ 2 / activationVariance p a)
    h.gaussianTarget.real {z | x < oneSidedMaximum hd z} =
      ∫ z, normalSurvival ((x - b * oneSidedMaximum hd z) / c) ∂standardGaussian d := by
  let h := activationSample_observations hn hd p hp.le a (activationSigma_pos hp a)
  let c := Real.sqrt ((1 - p.toReal) / activationVariance p a)
  let b := Real.sqrt (p.toReal * a ^ 2 / activationVariance p a)
  let E := {z : ℝ × Vector d | x < c * z.1 + b * oneSidedMaximum hd z.2}
  have hp₁ : p.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (ne_top_of_lt (hp.trans ENNReal.one_lt_top))
        ENNReal.one_ne_top).mpr hp
  have hv : 0 < activationVariance p a := Real.sqrt_pos.mp (activationSigma_pos hp a)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hp₁) hv)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((measurable_fst.const_mul c).add
      (((measurable_oneSidedMaximum hd).comp measurable_snd).const_mul b))
  have hSplit : MeasurePreserving (fun z : Vector (d + 1) => (z 0, fun j : Fin d => z j.succ))
      (standardGaussian (d + 1)) ((gaussianReal 0 1).prod (standardGaussian d)) := by
    exact measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) => gaussianReal 0 1) (0 : Fin (d + 1))
  change h.gaussianTarget.real {z | x < oneSidedMaximum hd z} = _
  rw [activationSample_gaussianTarget_eq hn hd p hp.le a (activationSigma_pos hp a)]
  unfold rectangularGaussianLaw
  rw [map_measureReal_apply (measurable_rectangular_mulVec _) (measurableSet_lt measurable_const
    (measurable_oneSidedMaximum hd))]
  rw [show (activationGaussianFactor d p a).mulVec ⁻¹' {z | x < oneSidedMaximum hd z} =
      (fun z : Vector (d + 1) => (z 0, fun j : Fin d => z j.succ)) ⁻¹' E by
    ext z
    change x < oneSidedMaximum hd ((activationGaussianFactor d p a).mulVec z) ↔
      x < c * z 0 + b * oneSidedMaximum hd (fun j => z j.succ)
    rw [show (activationGaussianFactor d p a).mulVec z = fun j => c * z 0 + b * z j.succ from
      funext (activationGaussianFactor_mulVec p a z), oneSidedMaximum_common_add hd _ _ hb]]
  rw [← map_measureReal_apply hSplit.measurable hE, hSplit.map_eq]
  exact gaussianCommonFactor_survival_eq hd hc x

/-- A deterministic displacement of a high Gaussian threshold gives the
Mills tail ratio with its exact leading constant. -/
theorem tendsto_normalSurvival_ratio_of_scaled_displacement
    {ι : Type*} {l : Filter ι} {x y : ι → ℝ} {τ : ℝ}
    (hx : Tendsto x l atTop)
    (hShift : Tendsto (fun i => x i * (x i - y i)) l (𝓝 τ)) :
    Tendsto (fun i => normalSurvival (y i) / normalSurvival (x i)) l (𝓝 (Real.exp τ)) := by
  have hd : Tendsto (fun i => x i - y i) l (𝓝 0) := by
    refine ((hShift.mul hx.inv_tendsto_atTop).congr' ?_).trans_eq (by simp)
    filter_upwards [hx.eventually_gt_atTop 0] with i hi
    dsimp only [Pi.inv_apply]
    field_simp [hi.ne']
  have hRatio : Tendsto (fun i => y i / x i) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hd.mul hx.inv_tendsto_atTop)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with i hi
    dsimp only [Pi.inv_apply]
    field_simp [hi.ne']
  have hy : Tendsto y l atTop := by
    refine (hx.atTop_mul_pos zero_lt_one hRatio).congr' ?_
    filter_upwards [hx.eventually_gt_atTop 0] with i hi
    field_simp [hi.ne']
  have hExp : Tendsto (fun i => Real.exp ((x i ^ 2 - y i ^ 2) / 2)) l (𝓝 (Real.exp τ)) := by
    apply Real.continuous_exp.continuousAt.tendsto.comp
    have h := hShift.sub ((hd.pow 2).div_const 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] at h
    convert h using 2
    ring
  have hWt := tendsto_normalWeightedTail_ratio hy hx hRatio
  have h := hExp.mul hWt
  rw [mul_one] at h
  apply h.congr
  intro i
  change Real.exp ((x i ^ 2 - y i ^ 2) / 2) * (normalWeightedTail (y i) / normalWeightedTail (x i)) =
    standardNormalUpperTail (y i) / standardNormalUpperTail (x i)
  rw [standardNormalUpperTail_eq_exp_mul_weighted, standardNormalUpperTail_eq_exp_mul_weighted,
    mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- A finite sandwich for the averaged normal tail with a random affine
threshold. It applies on any probability space, including finite products
whose dimension depends on the sample size. -/
theorem normalSurvival_integral_ratio_sandwich
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Ω → ℝ) (hM : Measurable M) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (x l u w : ℝ) :
    let R := fun z => normalSurvival ((x - b * z) / c) / normalSurvival x
    R l * μ.real {z | l < M z} ≤ ∫ z, R (M z) ∂μ ∧
      (∫ z, R (M z) ∂μ) ≤
        R u + R w * μ.real {z | u < M z} + μ.real {z | w < M z} / normalSurvival x := by
  let R := fun z => normalSurvival ((x - b * z) / c) / normalSurvival x
  let A := {z | l < M z}
  let B := {z | u < M z}
  let C := {z | w < M z}
  have hp := normalSurvival_pos x
  have hAnti : Antitone normalSurvival := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have hR : Monotone R := fun _ _ h => div_le_div_of_nonneg_right
    (hAnti (div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left h hb) _) hc.le)) hp.le
  have hR₀ (z : ℝ) : 0 ≤ R z := div_nonneg measureReal_nonneg hp.le
  have hR₁ (z : ℝ) : R z ≤ 1 / normalSurvival x :=
    div_le_div_of_nonneg_right measureReal_le_one hp.le
  have hA : MeasurableSet A := measurableSet_lt measurable_const hM
  have hB : MeasurableSet B := measurableSet_lt measurable_const hM
  have hC : MeasurableSet C := measurableSet_lt measurable_const hM
  have hMeas : Measurable (fun z => R (M z)) :=
    (hAnti.measurable.comp ((measurable_const.sub (hM.const_mul b)).div_const c)).div_const _
  have hInt : Integrable (fun z => R (M z)) μ :=
    (integrable_const (1 / normalSurvival x)).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hR₀ _)] using hR₁ (M z))
  have hL (z : Ω) : A.indicator (fun _ => R l) z ≤ R (M z) := by
    by_cases h : z ∈ A
    · rw [Set.indicator_of_mem h]
      exact hR (show l < M z from h).le
    · rw [Set.indicator_of_not_mem h]
      exact hR₀ _
  have hU (z : Ω) : R (M z) ≤ R u + B.indicator (fun _ => R w) z +
      C.indicator (fun _ => 1 / normalSurvival x) z := by
    have hB₀ : 0 ≤ B.indicator (fun _ => R w) z := indicator_nonneg (fun _ _ => hR₀ _) _
    have hC₀ : 0 ≤ C.indicator (fun _ => 1 / normalSurvival x) z :=
      indicator_nonneg (fun _ _ => by positivity) _
    by_cases h : z ∈ C
    · rw [Set.indicator_of_mem h]
      exact (hR₁ _).trans (le_add_of_nonneg_left (add_nonneg (hR₀ _) hB₀))
    · by_cases h' : z ∈ B
      · rw [Set.indicator_of_mem h']
        exact (hR (le_of_not_gt (show ¬ w < M z from h))).trans
          ((le_add_of_nonneg_left (hR₀ _)).trans (le_add_of_nonneg_right hC₀))
      · exact (hR (le_of_not_gt (show ¬ u < M z from h'))).trans
          ((le_add_of_nonneg_right hB₀).trans (le_add_of_nonneg_right hC₀))
  constructor
  · have h := integral_mono ((integrable_const (R l)).indicator hA) hInt hL
    simpa only [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm] using h
  · have hIB := (integrable_const (R w)).indicator hB (μ := μ)
    have hIC := (integrable_const (1 / normalSurvival x)).indicator hC (μ := μ)
    have hI : Integrable (fun z => R u + B.indicator (fun _ => R w) z) μ :=
      (integrable_const (R u)).add hIB
    have hStage : (∫ z, R u + B.indicator (fun _ => R w) z ∂μ) =
        (∫ _ : Ω, R u ∂μ) + ∫ z, B.indicator (fun _ => R w) z ∂μ :=
      integral_add (integrable_const (R u)) hIB
    have hSplit : (∫ z, R u + B.indicator (fun _ => R w) z +
        C.indicator (fun _ => 1 / normalSurvival x) z ∂μ) =
        (∫ z, R u + B.indicator (fun _ => R w) z ∂μ) +
          ∫ z, C.indicator (fun _ => 1 / normalSurvival x) z ∂μ := integral_add hI hIC
    have h : (∫ z, R (M z) ∂μ) ≤ ∫ z, R u + B.indicator (fun _ => R w) z +
        C.indicator (fun _ => 1 / normalSurvival x) z ∂μ :=
      integral_mono hInt (hI.add hIC) hU
    rw [hSplit, hStage, integral_indicator hB, integral_indicator hC] at h
    simp only [integral_const, measureReal_univ_eq_one, one_mul, setIntegral_const,
      smul_eq_mul, measureReal_restrict_apply_univ] at h
    simpa only [mul_comm (μ.real B), ← div_eq_mul_one_div, B, C] using h

set_option maxHeartbeats 450000 in
/-- Averaging the shifted scalar normal survival preserves the Mills
constant when the displacement concentrates and the far tail is negligible
relative to the unshifted survival. The probability spaces may vary. -/
theorem tendsto_normalSurvival_integral_ratio
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (M : ∀ n, Ω n → ℝ) (hM : ∀ n, Measurable (M n))
    {x c b v : ℕ → ℝ} {τ w : ℝ}
    (hx : Tendsto x atTop atTop) (hc : ∀ n, 0 < c n) (hb : ∀ n, 0 ≤ b n)
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hScale : Tendsto (fun n => x n ^ 2 * (1 - c n)) atTop (𝓝 0))
    (hShift : Tendsto (fun n => x n * b n * v n) atTop (𝓝 τ))
    (hConcentration : ∀ ε, 0 < ε → Tendsto
      (fun n => (μ n).real {z | ε < |M n z / v n - 1|}) atTop (𝓝 0))
    (hExtreme : Tendsto (fun n => (μ n).real {z | w * v n < M n z} / normalSurvival (x n))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, normalSurvival ((x n - b n * M n z) / c n) /
      normalSurvival (x n) ∂μ n) atTop (𝓝 (Real.exp τ)) := by
  let R := fun (a : ℝ) n =>
    normalSurvival ((x n - b n * (a * v n)) / c n) / normalSurvival (x n)
  have hc₁ : Tendsto c atTop (𝓝 1) := by
    have hSmall : Tendsto (fun n => 1 - c n) atTop (𝓝 0) := by
      have h := hScale.mul ((hx.inv_tendsto_atTop).pow 2)
      simp only [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [hx.eventually_gt_atTop 0] with n hn
      dsimp only [Pi.inv_apply]
      field_simp [hn.ne']
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hSmall
  have hR (a : ℝ) : Tendsto (R a) atTop (𝓝 (Real.exp (a * τ))) := by
    apply tendsto_normalSurvival_ratio_of_scaled_displacement hx
    have h := ((hShift.const_mul a).sub hScale).div hc₁ (by norm_num)
    simp only [sub_zero, div_one] at h
    refine h.congr (fun n => ?_)
    field_simp [(hc n).ne']
    ring
  have hProb (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (μ n).real {z | (1 - δ) * v n < M n z}) atTop (𝓝 1) ∧
      Tendsto (fun n => (μ n).real {z | (1 + δ) * v n < M n z}) atTop (𝓝 0) := by
    have hSmall := hConcentration (δ / 2) (by positivity)
    have hLow : Tendsto (fun n => (μ n).real {z | M n z ≤ (1 - δ) * v n}) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSmall
      filter_upwards [hv] with n hvn
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      have h := (div_le_iff₀ hvn).mpr (show M n z ≤ (1 - δ) * v n from hz)
      change δ / 2 < |M n z / v n - 1|
      rw [abs_of_nonpos (by linarith)]
      linarith
    constructor
    · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hLow
      simp only [sub_zero] at h
      apply h.congr
      intro n
      rw [show {z | (1 - δ) * v n < M n z} = {z | M n z ≤ (1 - δ) * v n}ᶜ by
        ext z; simp [not_le], measureReal_compl (measurableSet_le (hM n) measurable_const),
        measureReal_univ_eq_one]
    · refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSmall
      filter_upwards [hv] with n hvn
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      have h := (lt_div_iff₀ hvn).mpr (show (1 + δ) * v n < M n z from hz)
      change δ / 2 < |M n z / v n - 1|
      rw [abs_of_pos (by linarith)]
      linarith
  have hChooseLower (t : ℝ) (ht : t < Real.exp τ) :
      ∃ δ, 0 < δ ∧ t < Real.exp ((1 - δ) * τ) := by
    have hD : Continuous (fun δ : ℝ => Real.exp ((1 - δ) * τ)) := by fun_prop
    have hAt : ContinuousAt (fun δ : ℝ => Real.exp ((1 - δ) * τ)) 0 := hD.continuousAt
    have hT : Tendsto (fun δ : ℝ => Real.exp ((1 - δ) * τ)) (𝓝[>] 0) (𝓝 (Real.exp τ)) := by
      have h := hAt.tendsto.mono_left
        (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
      simpa only [sub_zero, one_mul] using h
    have hPos : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hNear : ∀ᶠ δ : ℝ in 𝓝[>] 0, t < Real.exp ((1 - δ) * τ) :=
      hT.eventually (eventually_gt_nhds ht)
    obtain ⟨δ, hδ, h⟩ := (hPos.and hNear).exists
    exact ⟨δ, hδ, h⟩
  have hChooseUpper (t : ℝ) (ht : Real.exp τ < t) :
      ∃ δ, 0 < δ ∧ Real.exp ((1 + δ) * τ) < t := by
    have hD : Continuous (fun δ : ℝ => Real.exp ((1 + δ) * τ)) := by fun_prop
    have hAt : ContinuousAt (fun δ : ℝ => Real.exp ((1 + δ) * τ)) 0 := hD.continuousAt
    have hT : Tendsto (fun δ : ℝ => Real.exp ((1 + δ) * τ)) (𝓝[>] 0) (𝓝 (Real.exp τ)) := by
      have h := hAt.tendsto.mono_left
        (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
      simpa only [add_zero, one_mul] using h
    have hPos : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hNear : ∀ᶠ δ : ℝ in 𝓝[>] 0, Real.exp ((1 + δ) * τ) < t :=
      hT.eventually (eventually_lt_nhds ht)
    obtain ⟨δ, hδ, h⟩ := (hPos.and hNear).exists
    exact ⟨δ, hδ, h⟩
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨δ, hδ, ht'⟩ := hChooseLower t ht
    have hLower := (hR (1 - δ)).mul (hProb δ hδ).1
    simp only [mul_one] at hLower
    filter_upwards [hLower.eventually (eventually_gt_nhds ht')] with n hn
    exact hn.trans_le (normalSurvival_integral_ratio_sandwich (μ n) (M n) (hM n)
      (hc n) (hb n) (x n) ((1 - δ) * v n) ((1 + δ) * v n) (w * v n)).1
  · intro t ht
    obtain ⟨δ, hδ, ht'⟩ := hChooseUpper t ht
    have hUpper := ((hR (1 + δ)).add ((hR w).mul (hProb δ hδ).2)).add hExtreme
    simp only [mul_zero, add_zero] at hUpper
    filter_upwards [hUpper.eventually (eventually_lt_nhds ht')] with n hn
    exact (normalSurvival_integral_ratio_sandwich (μ n) (M n) (hM n)
      (hc n) (hb n) (x n) ((1 - δ) * v n) ((1 + δ) * v n) (w * v n)).2.trans_lt hn

/-- The local Gaussian maximum beyond four times its natural size is
negligible even relative to a scalar Gaussian tail at that natural size. -/
theorem iidGaussian_oneSidedMaximum_farTail_div_survival_tendsto_zero
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) (hdTop : Tendsto d atTop atTop) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ≤ Real.sqrt (2 * Real.log (d n : ℝ))) :
    Tendsto (fun n => (standardGaussian (d n)).real
      {z | 4 * Real.sqrt (2 * Real.log (d n : ℝ)) < oneSidedMaximum (hd n) z} /
        normalSurvival (x n)) atTop (𝓝 0) := by
  let v := fun n => Real.sqrt (2 * Real.log (d n : ℝ))
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hdTop
  have hL := Real.tendsto_log_atTop.comp hD
  have hBig : ∀ᶠ n in atTop, 1 ≤ v n := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hln
    exact Real.le_sqrt_of_sq_le (by dsimp [Function.comp_def] at hln; linarith [hln])
  have hBound : Tendsto (fun n => (2 / C) * (d n : ℝ) ^ (-7 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).comp
      hD).const_mul (2 / C)
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg measureReal_nonneg
    (normalSurvival_pos _).le) ?_ hBound
  filter_upwards [hx, hBig] with n hxn hvn
  let D := (d n : ℝ)
  have hD₀ : 0 < D := Nat.cast_pos.mpr (hd n)
  have hD₁ : 1 ≤ D := by
    change 1 ≤ (d n : ℝ)
    exact_mod_cast (hd n)
  have hv₂ : v n ^ 2 = 2 * Real.log D := Real.sq_sqrt
    (mul_nonneg (by norm_num) (Real.log_nonneg hD₁))
  have hUpper : (standardGaussian (d n)).real {z | 4 * v n < oneSidedMaximum (hd n) z} ≤
      2 * D * D ^ (-16 : ℝ) := by
    have hIncl : {z : Vector (d n) | 4 * v n < oneSidedMaximum (hd n) z} ⊆
        {z | 4 * v n < ‖z‖} := by
      intro z hz
      exact (show 4 * v n < oneSidedMaximum (hd n) z from hz).trans_le (by
        apply Finset.sup'_le
        intro j _
        exact (le_abs_self (z j)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j))
    refine (measureReal_mono hIncl).trans ((gaussian_norm_tail_union _ (by
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans ?_)
    apply (min_le_right _ _).trans_eq
    rw [Real.rpow_def_of_pos hD₀, mul_pow, hv₂]
    congr 2
    ring
  have hLower : C * D ^ (-8 : ℝ) ≤ normalSurvival (x n) := by
    have hV : 0 ≤ v n + 1 := by linarith
    have hPoly : (v n + 1) ^ 2 ≤ 4 * v n ^ 2 := by
      have hle : v n + 1 ≤ 2 * v n := by linarith
      nlinarith [pow_le_pow_left₀ hV hle 2]
    calc
      _ ≤ C * Real.exp (-(v n + 1) ^ 2) := by
        rw [Real.rpow_def_of_pos hD₀]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
        linarith only [hPoly, hv₂]
      _ ≤ (gaussianReal 0 1).real (Ici (v n + 1)) :=
        GenericChaining.standardGaussian_upper_tail_exp_lower_bound hV
      _ ≤ _ := measureReal_mono (fun y hy => lt_of_lt_of_le (by linarith [hxn])
        (show v n + 1 ≤ y from hy))
  have hPos : 0 < C * D ^ (-8 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hD₀ _)
  change _ / normalSurvival (x n) ≤ (2 / C) * D ^ (-7 : ℝ)
  calc
    _ ≤ (2 * D * D ^ (-16 : ℝ)) / (C * D ^ (-8 : ℝ)) :=
      div_le_div₀ (by positivity) hUpper hPos hLower
    _ = _ := by
      have hProd : D * D ^ (-16 : ℝ) = D ^ (-15 : ℝ) := by
        calc
          _ = D ^ (1 : ℝ) * D ^ (-16 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hD₀]; norm_num
      rw [mul_assoc, hProd, mul_div_mul_comm, ← Real.rpow_sub hD₀]
      norm_num

/-- The averaged Gaussian target tail tends to the exact Mills constant
under the two scalar activation-scale limits from Appendix C.2. -/
theorem tendsto_sharpnessActivationGaussian_survival_ratio
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n) (hdTop : Tendsto d atTop atTop)
    (p : ℕ → ℝ≥0∞) (hp : ∀ n, p n < 1) (a : ℕ → ℝ) {x : ℕ → ℝ} {τ : ℝ}
    (hx : Tendsto x atTop atTop)
    (hCut : ∀ᶠ n in atTop, x n ≤ Real.sqrt (2 * Real.log (d n : ℝ)))
    (hScale : Tendsto (fun n => x n ^ 2 *
      (1 - Real.sqrt ((1 - (p n).toReal) / activationVariance (p n) (a n)))) atTop (𝓝 0))
    (hShift : Tendsto (fun n => x n *
      Real.sqrt ((p n).toReal * a n ^ 2 / activationVariance (p n) (a n)) *
      Real.sqrt (2 * Real.log (d n : ℝ))) atTop (𝓝 τ)) :
    Tendsto (fun n =>
      (activationSample_observations (n := n + 2) (by omega) (hd n) (p n) (hp n).le (a n)
        (activationSigma_pos (hp n) (a n))).gaussianTarget.real
          {z | x n < oneSidedMaximum (hd n) z} / normalSurvival (x n)) atTop (𝓝 (Real.exp τ)) := by
  let μ := fun n => standardGaussian (d n)
  let M := fun n => oneSidedMaximum (hd n)
  let c := fun n => Real.sqrt ((1 - (p n).toReal) / activationVariance (p n) (a n))
  let b := fun n => Real.sqrt ((p n).toReal * a n ^ 2 / activationVariance (p n) (a n))
  let v := fun n => Real.sqrt (2 * Real.log (d n : ℝ))
  have hc (n : ℕ) : 0 < c n := by
    have hp₁ : (p n).toReal < 1 := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal (ne_top_of_lt ((hp n).trans ENNReal.one_lt_top))
          ENNReal.one_ne_top).mpr (hp n)
    exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hp₁)
      (Real.sqrt_pos.mp (activationSigma_pos (hp n) (a n))))
  have hb (n : ℕ) : 0 ≤ b n := Real.sqrt_nonneg _
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hdTop.eventually_ge_atTop 2] with n hn
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (Real.log_pos (by exact_mod_cast (show 1 < d n by omega))))
  have h := tendsto_normalSurvival_integral_ratio μ M
    (fun n => measurable_oneSidedMaximum (hd n)) hx hc hb hv hScale hShift
    (fun _ hε => iidGaussian_oneSidedMaximum_div_sqrt_log_tendsto_one hd hdTop hε)
    (iidGaussian_oneSidedMaximum_farTail_div_survival_tendsto_zero hd hdTop hCut)
  refine h.congr (fun n => ?_)
  rw [sharpnessActivationGaussian_survival_eq (n := n + 2) (by omega) (hd n)
    (p n) (hp n) (a n) (x n), integral_div]

end

end ModerateDeviations
