import Mathlib.Analysis.SpecialFunctions.Integrals
import ModerateDeviations.HeterogeneousGroupedScores
import ModerateDeviations.HeterogeneousGaussianBandCountProof
import ModerateDeviations.HeterogeneousGaussianEndpoint

/-!
# The Su–Zhao smooth maximum for arbitrarily many groups

Equation (5.14) adds independent beta noise to a temperature-scaled
logarithm of a sum of exponentials. The temperature and the support of
the noise together give the width in equation (5.26).
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal

/-- The Beta(4,4) density on `[0,1]`, the law used in Su–Zhao (5.26). -/
def smoothMaximumBetaDensity (u : ℝ) : ℝ := 140 * u ^ 3 * (1 - u) ^ 3

/-- The beta perturbation law, with its density relative to Lebesgue
measure on the unit interval. -/
def smoothMaximumBeta : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity (fun u => ENNReal.ofReal (smoothMaximumBetaDensity u))

private theorem continuous_smoothMaximumBetaDensity : Continuous smoothMaximumBetaDensity := by
  unfold smoothMaximumBetaDensity
  fun_prop

private theorem smoothMaximumBetaDensity_integral :
    (∫ u in Set.Icc (0 : ℝ) 1, smoothMaximumBetaDensity u) = 1 := by
  let f (u : ℝ) := 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7
  have hDerivative (u : ℝ) : HasDerivAt f (smoothMaximumBetaDensity u) u := by
    have h := ((((hasDerivAt_id u).pow 4).const_mul 35).sub
      (((hasDerivAt_id u).pow 5).const_mul 84)).add (((hasDerivAt_id u).pow 6).const_mul 70)
    have h' := h.sub (((hasDerivAt_id u).pow 7).const_mul 20)
    convert h' using 1
    simp only [smoothMaximumBetaDensity, id_eq, Nat.cast_ofNat, mul_one]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDerivative u)
      (continuous_smoothMaximumBetaDensity.intervalIntegrable _ _)]
  norm_num [f]

instance : IsProbabilityMeasure smoothMaximumBeta := by
  constructor
  rw [smoothMaximumBeta, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hInt : IntegrableOn smoothMaximumBetaDensity (Set.Icc (0 : ℝ) 1) volume :=
    continuous_smoothMaximumBetaDensity.continuousOn.integrableOn_compact isCompact_Icc
  have hNonneg : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ smoothMaximumBetaDensity u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.1 _)) (pow_nonneg (sub_nonneg.mpr hu.2) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, smoothMaximumBetaDensity_integral, ENNReal.ofReal_one]

theorem smoothMaximumBeta_ae_mem : ∀ᵐ u ∂smoothMaximumBeta, u ∈ Set.Icc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

/-- The independent perturbations of the group scores. -/
def smoothMaximumBetaProduct (C : Type*) [Fintype C] : Measure (C → ℝ) :=
  Measure.pi (fun _ : C => smoothMaximumBeta)

instance (C : Type*) [Fintype C] : IsProbabilityMeasure (smoothMaximumBetaProduct C) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : C => smoothMaximumBeta)))

theorem smoothMaximumBetaProduct_ae_mem (C : Type*) [Fintype C] :
    ∀ᵐ u ∂smoothMaximumBetaProduct C, ∀ c, u c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro c
  change ∀ᵐ u ∂Measure.pi (fun _ : C => smoothMaximumBeta), u c ∈ Set.Icc (0 : ℝ) 1
  exact Measure.tendsto_eval_ae_ae.eventually smoothMaximumBeta_ae_mem

/-- The inverse of the temperature `2 log(e m) / δ` in equation (5.14). -/
def manyGroupSmoothMaximumScale (C : Type*) [Fintype C] (δ : ℝ) : ℝ :=
  δ / (2 * Real.log (Real.exp 1 * (Fintype.card C : ℝ)))

/-- The actual beta-smoothed maximum in Su–Zhao (5.14) and (5.26). -/
def manyGroupSmoothMaximum {C : Type*} [Fintype C] (δ : ℝ) (z : C → ℝ) : ℝ :=
  ∫ u, groupedSmoothMaximum (manyGroupSmoothMaximumScale C δ) (fun c => z c + δ / 2 * u c)
    ∂smoothMaximumBetaProduct C

private def manyGroupMaximum {C : Type*} [Fintype C] [Nonempty C] (z : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty z

private theorem one_le_groupCard (C : Type*) [Fintype C] [Nonempty C] :
    (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)

private theorem manyGroupSmoothMaximumScale_pos (C : Type*) [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) : 0 < manyGroupSmoothMaximumScale C δ := by
  have hCard := one_le_groupCard C
  have he : 1 < Real.exp 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num
  have hLog := Real.log_pos (he.trans_le (le_mul_of_one_le_right (Real.exp_nonneg 1) hCard))
  exact div_pos hδ (mul_pos (by norm_num) hLog)

private theorem manyGroupSmoothMaximumScale_log_card_le (C : Type*) [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    manyGroupSmoothMaximumScale C δ * Real.log (Fintype.card C) ≤ δ / 2 := by
  have hCard := one_le_groupCard C
  have hCard₀ : 0 < (Fintype.card C : ℝ) := zero_lt_one.trans_le hCard
  have hLog := Real.log_nonneg hCard
  unfold manyGroupSmoothMaximumScale
  rw [Real.log_mul (Real.exp_pos _).ne' hCard₀.ne', Real.log_exp]
  have hDen : 0 < 2 * (1 + Real.log (Fintype.card C)) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hDen]
  nlinarith only [hδ]

private theorem groupedSmoothMaximum_finite_bounds {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) (z : C → ℝ) :
    manyGroupMaximum z ≤ groupedSmoothMaximum τ z ∧
      groupedSmoothMaximum τ z ≤ manyGroupMaximum z + τ * Real.log (Fintype.card C) := by
  let M := manyGroupMaximum z
  let S := ∑ c, Real.exp (z c / τ)
  have hS : 0 < S := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hCard : 0 < (Fintype.card C : ℝ) := zero_lt_one.trans_le (one_le_groupCard C)
  change M ≤ τ * Real.log S ∧ τ * Real.log S ≤ M + τ * Real.log (Fintype.card C)
  constructor
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
    have h := Real.log_le_log (Real.exp_pos (z j / τ))
      (Finset.single_le_sum (f := fun c => Real.exp (z c / τ))
        (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ j))
    rw [Real.log_exp] at h
    change M = z j at hj
    rw [hj, mul_comm τ]
    exact (div_le_iff₀ hτ).mp h
  · have hUpper : S ≤ (Fintype.card C : ℝ) * Real.exp (M / τ) := calc
      S ≤ ∑ _c : C, Real.exp (M / τ) := Finset.sum_le_sum fun c _ =>
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' z (Finset.mem_univ c)) hτ.le)
      _ = _ := by simp [nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_log hS hUpper) hτ.le
    rw [Real.log_mul hCard.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add, mul_div_cancel₀ _ hτ.ne', add_comm] at h
    exact h

private theorem groupedSmoothMaximum_coordinate_mono {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) {z w : C → ℝ} (h : ∀ c, z c ≤ w c) :
    groupedSmoothMaximum τ z ≤ groupedSmoothMaximum τ w := by
  apply mul_le_mul_of_nonneg_left _ hτ.le
  apply Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
  exact Finset.sum_le_sum fun c _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (h c) hτ.le)

private theorem groupedSmoothMaximum_translate {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) (z : C → ℝ) (r : ℝ) :
    groupedSmoothMaximum τ (fun c => z c + r) = groupedSmoothMaximum τ z + r := by
  unfold groupedSmoothMaximum
  simp_rw [add_div, Real.exp_add]
  rw [← Finset.sum_mul, Real.log_mul
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne' (Real.exp_pos _).ne',
    Real.log_exp, mul_add, mul_div_cancel₀ _ hτ.ne']

private theorem measurable_manyGroupSmoothMaximum_integrand {C : Type*} [Fintype C]
    (δ : ℝ) (z : C → ℝ) : Measurable (fun u : C → ℝ =>
      groupedSmoothMaximum (manyGroupSmoothMaximumScale C δ) (fun c => z c + δ / 2 * u c)) := by
  unfold groupedSmoothMaximum
  exact measurable_const.mul ((Finset.measurable_sum _ fun c _ =>
    ((measurable_const.add (measurable_const.mul (measurable_pi_apply c))).div_const _).exp).log)

private theorem manyGroupSmoothMaximum_integrand_bounds {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) {u : C → ℝ} (hu : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1) :
    let f := groupedSmoothMaximum (manyGroupSmoothMaximumScale C δ) (fun c => z c + δ / 2 * u c)
    manyGroupMaximum z ≤ f ∧ f ≤ manyGroupMaximum z + δ := by
  intro f
  have hτ := manyGroupSmoothMaximumScale_pos C hδ
  have hRaw := groupedSmoothMaximum_finite_bounds hτ z
  have hLo : groupedSmoothMaximum (manyGroupSmoothMaximumScale C δ) z ≤ f :=
    groupedSmoothMaximum_coordinate_mono hτ (fun c => by linarith only [mul_nonneg (by positivity : 0 ≤ δ / 2) (hu c).1])
  have hHi : f ≤ groupedSmoothMaximum (manyGroupSmoothMaximumScale C δ) (fun c => z c + δ / 2) :=
    groupedSmoothMaximum_coordinate_mono hτ (fun c => add_le_add_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu c).2 (by positivity : 0 ≤ δ / 2)) _)
  rw [groupedSmoothMaximum_translate hτ] at hHi
  exact ⟨hRaw.1.trans hLo, by linarith only [hHi, hRaw.2, manyGroupSmoothMaximumScale_log_card_le C hδ.le]⟩

private theorem integrable_manyGroupSmoothMaximum_integrand {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) :
    Integrable (fun u : C → ℝ => groupedSmoothMaximum (manyGroupSmoothMaximumScale C δ)
      (fun c => z c + δ / 2 * u c)) (smoothMaximumBetaProduct C) := by
  refine (integrable_const (|manyGroupMaximum z| + δ)).mono'
    (measurable_manyGroupSmoothMaximum_integrand δ z).aestronglyMeasurable ?_
  filter_upwards [smoothMaximumBetaProduct_ae_mem C] with u hu
  obtain ⟨hLo, hHi⟩ := manyGroupSmoothMaximum_integrand_bounds hδ z hu
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨by linarith only [hLo, neg_abs_le (manyGroupMaximum z), hδ],
    by linarith only [hHi, le_abs_self (manyGroupMaximum z)]⟩

/-- Equation (5.26) has width `δ` independently of the number of groups. -/
theorem manyGroupSmoothMaximum_sandwich {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z ≤ manyGroupSmoothMaximum δ z ∧
      manyGroupSmoothMaximum δ z ≤ Finset.univ.sup' Finset.univ_nonempty z + δ := by
  have hAE := smoothMaximumBetaProduct_ae_mem C
  have hInt := integrable_manyGroupSmoothMaximum_integrand hδ z
  have hlo := integral_mono_ae (integrable_const (manyGroupMaximum z)) hInt
    (hAE.mono fun _ hu => (manyGroupSmoothMaximum_integrand_bounds hδ z hu).1)
  have hhi := integral_mono_ae hInt (integrable_const (manyGroupMaximum z + δ))
    (hAE.mono fun _ hu => (manyGroupSmoothMaximum_integrand_bounds hδ z hu).2)
  simpa only [integral_const, measureReal_univ_eq_one, one_smul, manyGroupMaximum, manyGroupSmoothMaximum]
    using And.intro hlo hhi

/-- The outer maximum is coordinatewise nondecreasing. -/
theorem manyGroupSmoothMaximum_monotone {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) : Monotone (manyGroupSmoothMaximum (C := C) δ) := by
  intro z w h
  exact integral_mono (integrable_manyGroupSmoothMaximum_integrand hδ z)
    (integrable_manyGroupSmoothMaximum_integrand hδ w) (fun _ =>
      groupedSmoothMaximum_coordinate_mono (manyGroupSmoothMaximumScale_pos C hδ)
        (fun c => add_le_add_right (h c) _))

/-- The outer maximum changes by exactly the common group-score shift. -/
theorem manyGroupSmoothMaximum_translate {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z : C → ℝ) (r : ℝ) :
    manyGroupSmoothMaximum δ (fun c => z c + r) = manyGroupSmoothMaximum δ z + r := by
  unfold manyGroupSmoothMaximum
  have hEq (u : C → ℝ) : (fun c => z c + r + δ / 2 * u c) =
      fun c => z c + δ / 2 * u c + r := funext fun c => add_right_comm _ _ _
  simp_rw [hEq, groupedSmoothMaximum_translate (manyGroupSmoothMaximumScale_pos C hδ)]
  rw [integral_add (integrable_manyGroupSmoothMaximum_integrand hδ z) (integrable_const r),
    integral_const, measureReal_univ_eq_one, one_smul]

/-- The absolute difference form of the second inequality in (5.26). -/
theorem manyGroupSmoothMaximum_abs_sub_le {C : Type*} [Fintype C] [Nonempty C]
    {δ r : ℝ} (hδ : 0 < δ) {z w : C → ℝ} (h : ∀ c, |z c - w c| ≤ r) :
    |manyGroupSmoothMaximum δ z - manyGroupSmoothMaximum δ w| ≤ r := by
  apply abs_sub_le_iff.mpr
  constructor
  · have hzw : z ≤ fun c => w c + r := fun c => by
      change z c ≤ w c + r
      linarith only [(abs_sub_le_iff.mp (h c)).1]
    simpa only [manyGroupSmoothMaximum_translate hδ, sub_le_iff_le_add, add_comm r]
      using manyGroupSmoothMaximum_monotone hδ hzw
  · have hwz : w ≤ fun c => z c + r := fun c => by
      change w c ≤ z c + r
      linarith only [(abs_sub_le_iff.mp (h c)).2]
    simpa only [manyGroupSmoothMaximum_translate hδ, sub_le_iff_le_add, add_comm r]
      using manyGroupSmoothMaximum_monotone hδ hwz

/-- The outer maximum is 1-Lipschitz in the supremum norm, uniformly in
the width and the number of groups. -/
theorem manyGroupSmoothMaximum_lipschitz {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) : LipschitzWith 1 (manyGroupSmoothMaximum (C := C) δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, dist_eq_norm]
  exact manyGroupSmoothMaximum_abs_sub_le hδ (fun c => by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z - w) c)

/-- The first derivative bound in Lemma 5.7 follows from (5.26). -/
theorem manyGroupSmoothMaximum_fderiv_apply_abs_le {C : Type*} [Fintype C] [Nonempty C]
    {δ : ℝ} (hδ : 0 < δ) (z u : C → ℝ) :
    |fderiv ℝ (manyGroupSmoothMaximum δ) z u| ≤ ‖u‖ := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (manyGroupSmoothMaximum_lipschitz (C := C) hδ)
  rw [NNReal.coe_one] at h
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ (manyGroupSmoothMaximum δ) z).le_opNorm u).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg u)

/-- The same lower and upper cutoffs as in (5.29), with the beta smoothing
applied at the group level. -/
def manyGroupScoreTest {C : Type*} [Fintype C] {d : ℕ} (group : C → Finset (Fin d))
    (sign bound : C → Vector d) (τ lam offset first second : ℝ) (χ : ℝ → ℝ) (x : Vector d) : ℝ :=
  χ (offset + (first * manyGroupSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x lam) +
    second * manyGroupSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x (2 * lam))) / τ)

private theorem manyGroup_innerScores {I : Type*} (s : Finset I) (hs : s.Nonempty) (z : I → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let M := s.sup' hs z
    let A := Real.log (∑ j ∈ s, Real.exp (lam * z j)) / lam
    let B := Real.log (∑ j ∈ s, Real.exp ((2 * lam) * z j)) / (2 * lam)
    M ≤ B ∧ B ≤ A ∧ 2 * B - A ≤ M := by
  intro M A B
  let P := ∑ j ∈ s, Real.exp (lam * z j)
  let Q := ∑ j ∈ s, Real.exp ((2 * lam) * z j)
  have hP : 0 < P := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have hQ : 0 < Q := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have h₂ : 0 < 2 * lam := by positivity
  have hSquare (j : I) : Real.exp (2 * lam * z j) = Real.exp (lam * z j) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hQP : Q ≤ P ^ 2 := by
    dsimp only [Q, P]
    simp_rw [hSquare]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)
  have hQM : Q ≤ Real.exp (lam * M) * P := by
    dsimp only [P, Q]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Real.exp_add]
    have hjM : z j ≤ M := Finset.le_sup' z hj
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hjM hlam.le])
  have h₁log := Real.log_le_log hQ hQP
  have h₂log := Real.log_le_log hQ hQM
  rw [Real.log_pow] at h₁log
  rw [Real.log_mul (Real.exp_pos _).ne' hP.ne', Real.log_exp] at h₂log
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_sup' hs z
    change M ≤ Real.log Q / (2 * lam)
    rw [le_div_iff₀ h₂, show M = z j from hEq, mul_comm]
    have h := Real.log_le_log (Real.exp_pos (2 * lam * z j))
      (Finset.single_le_sum (f := fun j => Real.exp (2 * lam * z j)) (fun _ _ => Real.exp_nonneg _) hj)
    rwa [Real.log_exp] at h
  · change Real.log Q / (2 * lam) ≤ Real.log P / lam
    rw [div_le_div_iff₀ h₂ hlam]
    push_cast at h₁log
    nlinarith only [mul_le_mul_of_nonneg_right h₁log hlam.le]
  · change 2 * (Real.log Q / (2 * lam)) - Real.log P / lam ≤ M
    rw [show 2 * (Real.log Q / (2 * lam)) = Real.log Q / lam by ring, ← sub_div, div_le_iff₀ hlam]
    linarith only [h₂log]

/-- The actual signed-score cutoff sandwich (5.29) for any finite family
of nonempty groups. -/
theorem manyGroupScoreTest_sandwich {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (x : Vector d) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    manyGroupScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ≤
        (if groupedScoreMaximum group hgroup sign bound x ≤ 0 then 1 else 0) ∧
      (if groupedScoreMaximum group hgroup sign bound x ≤ 0 then 1 else 0) ≤
        manyGroupScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x := by
  let z (c : C) (j : Fin d) := replacementScore (sign c j * x j) - replacementScore (bound c j)
  let M (c : C) := (group c).sup' (hgroup c) (z c)
  let A (c : C) := groupedInnerScore (group c) (sign c) (bound c) x lam
  let B (c : C) := groupedInnerScore (group c) (sign c) (bound c) x (2 * lam)
  let Y := manyGroupMaximum M
  let As := manyGroupSmoothMaximum τ A
  let Bs := manyGroupSmoothMaximum τ B
  have hInner (c : C) : M c ≤ B c ∧ B c ≤ A c ∧ 2 * B c - A c ≤ M c :=
    manyGroup_innerScores (group c) (hgroup c) (z c) hlam
  have hA : manyGroupMaximum A ≤ As := (manyGroupSmoothMaximum_sandwich hτ A).1
  have hB : Bs ≤ manyGroupMaximum B + τ := (manyGroupSmoothMaximum_sandwich hτ B).2
  have hY : Y ≤ manyGroupMaximum A := Finset.sup'_le Finset.univ_nonempty M (fun c hc =>
    ((hInner c).1.trans (hInner c).2.1).trans (Finset.le_sup' A hc))
  have hMax : 2 * manyGroupMaximum B - manyGroupMaximum A ≤ Y := by
    obtain ⟨c, hc, hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty B
    rw [show manyGroupMaximum B = B c from hEq]
    have hAc : A c ≤ manyGroupMaximum A := Finset.le_sup' A hc
    have hMc : M c ≤ Y := Finset.le_sup' M hc
    linarith only [hAc, hMc, (hInner c).2.2]
  change heterogeneousCutoff (1 + (1 * As + 0 * Bs) / τ) ≤ (if Y ≤ 0 then 1 else 0) ∧
    (if Y ≤ 0 then 1 else 0) ≤ heterogeneousCutoff (-2 + ((-1) * As + 2 * Bs) / τ)
  by_cases h : Y ≤ 0
  · rw [if_pos h]
    refine ⟨heterogeneousCutoff_le_one _, ?_⟩
    rw [heterogeneousCutoff_one_of_nonpos]
    have hh : ((-1) * As + 2 * Bs) / τ ≤ 2 := (div_le_iff₀ hτ).mpr
      (by linarith only [h, hA, hB, hMax])
    linarith only [hh]
  · rw [if_neg h]
    refine ⟨?_, heterogeneousCutoff_nonneg _⟩
    rw [heterogeneousCutoff_zero_of_one_le]
    have hAs : 0 ≤ As := (lt_of_not_ge h).le.trans (hY.trans hA)
    exact le_add_of_nonneg_right (div_nonneg (by simpa using hAs) hτ.le)

/-- The Gaussian smoothing losses in Section 5.5.5 for the actual
beta-smoothed lower and upper tests with arbitrarily many groups. -/
theorem manyGroupScoreTest_expectation_losses {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (μ : Measure (Vector d)) [IsProbabilityMeasure μ]
    {τ lam D M : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hStrip : ∀ a b : ℝ, a ≤ b →
      μ.real {x | groupedScoreMaximum group hgroup sign bound x ∈ Set.Icc a b} ≤ D * (b - a))
    (hOver : ∀ s u : ℝ, 0 < u →
      μ.real {x | groupedScoreMaximum group hgroup sign bound x ≤ s ∧
        ∃ c, s + u < groupedInnerScore (group c) (sign c) (bound c) x lam} ≤ M / (lam * u)) :
    let p := μ.real {x | groupedScoreMaximum group hgroup sign bound x ≤ 0}
    p - (∫ x, manyGroupScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ∂μ) ≤
        3 * D * τ + M / (lam * τ) ∧
      (∫ x, manyGroupScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x ∂μ) - p ≤
        5 * D * τ + 6 * M / (lam * τ) := by
  let z (c : C) (j : Fin d) (x : Vector d) :=
    replacementScore (sign c j * x j) - replacementScore (bound c j)
  let A (x : Vector d) (c : C) := groupedInnerScore (group c) (sign c) (bound c) x lam
  let B (x : Vector d) (c : C) := groupedInnerScore (group c) (sign c) (bound c) x (2 * lam)
  let Y := groupedScoreMaximum group hgroup sign bound
  let Astar (x : Vector d) := manyGroupMaximum (A x)
  let Bstar (x : Vector d) := manyGroupMaximum (B x)
  let Atilde (x : Vector d) := manyGroupSmoothMaximum τ (A x)
  let Btilde (x : Vector d) := manyGroupSmoothMaximum τ (B x)
  have hY : Measurable Y := measurable_groupedScoreMaximum group hgroup sign bound
  have hScore : Measurable replacementScore := by unfold replacementScore; fun_prop
  have hz (c : C) (j : Fin d) : Measurable (z c j) :=
    (hScore.comp (measurable_const.mul (measurable_pi_apply j))).sub_const _
  have hInner (β : ℝ) (c : C) : Measurable (fun x : Vector d =>
      groupedInnerScore (group c) (sign c) (bound c) x β) :=
    ((Finset.measurable_sum _ (fun j _ => (measurable_const.mul (hz c j)).exp)).log).div_const _
  have hAstar : Measurable Astar := by
    have h := Finset.measurable_sup' Finset.univ_nonempty (fun (c : C) _ => hInner lam c)
    convert h using 1
    funext x
    simp only [Astar, manyGroupMaximum, A, Finset.sup'_apply]
  have hOuter (β : ℝ) : Measurable (fun x : Vector d => manyGroupSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x β)) :=
    (manyGroupSmoothMaximum_lipschitz hτ).continuous.measurable.comp (measurable_pi_lambda _ (hInner β))
  have hYB (x : Vector d) : Y x ≤ Bstar x := by
    apply Finset.sup'_le Finset.univ_nonempty
    intro c hc
    exact (manyGroup_innerScores (group c) (hgroup c) (fun j => z c j x) hlam).1.trans (Finset.le_sup' (B x) hc)
  have hStrip' (a b : ℝ) (hab : a ≤ b) :
      μ.real {x | a < Y x ∧ Y x ≤ b} ≤ D * (b - a) := by
    have hsub : {x | a < Y x ∧ Y x ≤ b} ⊆ {x | Y x ∈ Set.Icc a b} :=
      fun _ hx => ⟨hx.1.le, hx.2⟩
    exact (measureReal_mono hsub).trans (hStrip a b hab)
  have hOver' (s u : ℝ) (hu : 0 < u) :
      μ.real {x | Y x ≤ s ∧ s + u < Astar x} ≤ M / (lam * u) := by
    apply (measureReal_mono ?_).trans (hOver s u hu)
    rintro x ⟨hYx, hAx⟩
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A x)
    rw [show Astar x = A x c from hc] at hAx
    exact ⟨hYx, c, hAx⟩
  have h := heterogeneous_gaussian_cutoff_losses μ Y Astar Bstar Atilde Btilde
    hY hAstar (hOuter lam) (hOuter (2 * lam)) hτ hlam hM
    (fun x => (manyGroupSmoothMaximum_sandwich hτ (A x)).2)
    (fun x => (manyGroupSmoothMaximum_sandwich hτ (B x)).1) hYB hStrip' hOver'
  have hLower (x : Vector d) :
      heterogeneousCutoff (1 + Atilde x / τ) =
        manyGroupScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x := by
    simp only [manyGroupScoreTest, Atilde, A, one_mul, zero_mul, add_zero]
  have hUpper (x : Vector d) :
      heterogeneousCutoff (-2 + (2 * Btilde x - Atilde x) / τ) =
        manyGroupScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x := by
    simp only [manyGroupScoreTest, Btilde, Atilde, A, B]
    congr 3
    ring
  simpa only [hLower, hUpper] using h

/-- The Gaussian endpoint smoothing losses for the beta-smoothed tests
follow from the signed within-group gap alone. -/
theorem gaussianManyGroupScoreTest_expectation_losses {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, j ∈ group c → |sign c j| = 1)
    {a τ temp : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hτ : 0 < τ)
    (hGap : ∀ c j, j ∈ group c → ∀ l, l ∈ group c → j ≠ l →
      sign c j * sign c l * (F * F.transpose) j l ≤ 1 - a)
    (htemp : 2 * (2 * gaussianFaceCountingConstant / a) ≤ temp) :
    let p := (gaussianLaw F).real {x | groupedScoreMaximum group hgroup sign bound x ≤ 0}
    let M := 1 + 4 * (2 * gaussianFaceCountingConstant / a)
    p - (∫ x, manyGroupScoreTest group sign bound τ temp 1 1 0 heterogeneousCutoff x ∂gaussianLaw F) ≤
        3 * replacementScoreHazardConstant * τ + M / (temp * τ) ∧
      (∫ x, manyGroupScoreTest group sign bound τ temp (-2) (-1) 2 heterogeneousCutoff x ∂gaussianLaw F) - p ≤
        5 * replacementScoreHazardConstant * τ + 6 * M / (temp * τ) := by
  intro p M
  let A := 2 * gaussianFaceCountingConstant / a
  have hCount : 0 < gaussianFaceCountingConstant := zero_lt_one.trans_le gaussianFaceCountingConstant_ge_one
  have hA : 0 < A := div_pos (mul_pos (by norm_num) hCount) ha
  have htemp₀ : 0 < temp := by linarith only [hA, show 2 * A ≤ temp from htemp]
  have hM : 0 ≤ M := by change 0 ≤ 1 + 4 * A; linarith only [hA]
  have hBand := heterogeneousGaussianBandCount_of_withinGroupGap F group hgroup sign bound hUnit hSign ha ha₁ hGap
  refine manyGroupScoreTest_expectation_losses group hgroup sign bound (gaussianLaw F)
    hτ htemp₀ hM ?_ (fun s u hu => gaussianGroupedInnerScore_overshoot_measure_le_of_band_count
      F group hgroup sign bound hA htemp hu hBand)
  intro u v huv
  letI : Nonempty (Σ c, ↥(group c)) := by
    obtain ⟨c⟩ := ‹Nonempty C›
    obtain ⟨j, hj⟩ := hgroup c
    exact ⟨⟨c, ⟨j, hj⟩⟩⟩
  simp only [groupedScoreMaximum_eq_iSup_faces]
  exact gaussianSignedReplacementScoreMaximum_interval_le F hUnit
    (fun j : (Σ c, ↥(group c)) => j.2.1) (fun j => sign j.1 j.2) (fun j => bound j.1 j.2)
    (fun j => hSign j.1 j.2 j.2.2) huv

private theorem groupedSmoothMaximum_raw_abs_sub_le {C : Type*} [Fintype C] [Nonempty C]
    {τ r : ℝ} (hτ : 0 < τ) {z w : C → ℝ} (h : ∀ c, |z c - w c| ≤ r) :
    |groupedSmoothMaximum τ z - groupedSmoothMaximum τ w| ≤ r := by
  apply abs_sub_le_iff.mpr
  constructor
  · have hzw : ∀ c, z c ≤ w c + r := fun c => by linarith only [(abs_sub_le_iff.mp (h c)).1]
    have h' := groupedSmoothMaximum_coordinate_mono hτ hzw
    rw [groupedSmoothMaximum_translate hτ] at h'
    linarith only [h']
  · have hwz : ∀ c, w c ≤ z c + r := fun c => by linarith only [(abs_sub_le_iff.mp (h c)).2]
    have h' := groupedSmoothMaximum_coordinate_mono hτ hwz
    rw [groupedSmoothMaximum_translate hτ] at h'
    linarith only [h']

/-- The beta-smoothed test as a function of the signed shifted face scores. -/
def manyGroupFaceScoreTest {C : Type*} [Fintype C] {d : ℕ} (group : C → Finset (Fin d))
    (τ lam offset first second : ℝ) (χ : ℝ → ℝ) (z : (Σ c, ↥(group c)) → ℝ) : ℝ :=
  χ (offset + (first * manyGroupSmoothMaximum τ
      (fun c => groupedSmoothMaximum lam⁻¹ (fun j : ↥(group c) => z ⟨c, j⟩)) +
    second * manyGroupSmoothMaximum τ
      (fun c => groupedSmoothMaximum (2 * lam)⁻¹ (fun j : ↥(group c) => z ⟨c, j⟩))) / τ)

theorem manyGroupFaceScoreTest_eq_manyGroupScoreTest {C : Type*} [Fintype C] {d : ℕ}
    (group : C → Finset (Fin d)) (sign bound : C → Vector d)
    (τ lam offset first second : ℝ) (χ : ℝ → ℝ) (x : Vector d) :
    manyGroupFaceScoreTest group τ lam offset first second χ
      (fun j => replacementScore (sign j.1 j.2 * x j.2) - replacementScore (bound j.1 j.2)) =
      manyGroupScoreTest group sign bound τ lam offset first second χ x := by
  unfold manyGroupFaceScoreTest manyGroupScoreTest
  have hEq (c : C) (β : ℝ) : groupedSmoothMaximum β⁻¹ (fun j : ↥(group c) =>
      replacementScore (sign c j * x j) - replacementScore (bound c j)) =
      groupedInnerScore (group c) (sign c) (bound c) x β := by
    unfold groupedSmoothMaximum groupedInnerScore groupedScoreSum
    simp_rw [div_inv_eq_mul, mul_comm _ β]
    have hSum := Finset.sum_coe_sort (group c) (fun j =>
      Real.exp (β * (replacementScore (sign c j * x j) - replacementScore (bound c j))))
    rw [hSum, div_eq_inv_mul]
  simp_rw [hEq]

/-- The many-group test has the same face-score Lipschitz bound as its
two-group counterpart. -/
theorem manyGroupFaceScoreTest_lipschitz {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (offset first second : ℝ)
    {χ : ℝ → ℝ} {K : NNReal} (hχ : LipschitzWith K χ) :
    LipschitzWith ⟨(K : ℝ) * (|first| + |second|) / τ, by positivity⟩
      (manyGroupFaceScoreTest group τ lam offset first second χ) := by
  letI (c : C) : Nonempty ↥(group c) := (hgroup c).to_subtype
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let r := ‖x - y‖
  have hcoord (j : Σ c, ↥(group c)) : |x j - y j| ≤ r := by
    simpa only [r, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) j
  let A (z : (Σ c, ↥(group c)) → ℝ) := manyGroupSmoothMaximum τ
    (fun c => groupedSmoothMaximum lam⁻¹ (fun j : ↥(group c) => z ⟨c, j⟩))
  let B (z : (Σ c, ↥(group c)) → ℝ) := manyGroupSmoothMaximum τ
    (fun c => groupedSmoothMaximum (2 * lam)⁻¹ (fun j : ↥(group c) => z ⟨c, j⟩))
  have hA : |A x - A y| ≤ r := manyGroupSmoothMaximum_abs_sub_le hτ
    (fun c => groupedSmoothMaximum_raw_abs_sub_le (inv_pos.mpr hlam) (fun j => hcoord ⟨c, j⟩))
  have hB : |B x - B y| ≤ r := manyGroupSmoothMaximum_abs_sub_le hτ
    (fun c => groupedSmoothMaximum_raw_abs_sub_le (inv_pos.mpr (by positivity : 0 < 2 * lam))
      (fun j => hcoord ⟨c, j⟩))
  let J (z : (Σ c, ↥(group c)) → ℝ) := offset + (first * A z + second * B z) / τ
  have hJ : |J x - J y| ≤ (|first| + |second|) * r / τ := by
    rw [show J x - J y = (first * (A x - A y) + second * (B x - B y)) / τ by dsimp [J]; ring,
      abs_div, abs_of_pos hτ]
    apply div_le_div_of_nonneg_right _ hτ.le
    calc
      _ ≤ |first| * |A x - A y| + |second| * |B x - B y| := by exact abs_add_le .. |>.trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |first| * r + |second| * r := add_le_add
        (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
      _ = _ := by rw [add_mul]
  change dist (χ (J x)) (χ (J y)) ≤ (K : ℝ) * (|first| + |second|) / τ * dist x y
  calc
    _ ≤ (K : ℝ) * dist (J x) (J y) := hχ.dist_le_mul _ _
    _ ≤ (K : ℝ) * ((|first| + |second|) * r / τ) := by
      rw [Real.dist_eq]
      exact mul_le_mul_of_nonneg_left hJ K.coe_nonneg
    _ = _ := by rw [dist_eq_norm]; dsimp only [r]; ring

namespace Observations

/-- The Gaussian self-normalizer replacement bound for the actual
beta-smoothed many-group score test. -/
theorem matchedRowHybrid_integral_manyGroupScoreTest_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 < K)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hr : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n
      (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2)
    {C : Type*} [Fintype C] [Nonempty C] (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hSign : ∀ c j, |sign c j| = 1)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (offset first second : ℝ)
    {χ : ℝ → ℝ} {Kχ : NNReal} (hχ : LipschitzWith Kχ χ) (hχBound : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    let F := manyGroupScoreTest group sign bound τ lam offset first second χ
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    |(∫ a, F (selfNormalizedSum (fun i (a : Fin n → Vector d) => a i) a) ∂h.matchedRowHybrid n) -
      ∫ x, F x ∂h.gaussianTarget| ≤
      (Kχ : ℝ) * (|first| + |second|) / τ * gaussianEndpointScoreRadius (K ^ (2 / q)) n u + 4 / (n : ℝ) ^ 2 := by
  have hBound (z : (Σ c, ↥(group c)) → ℝ) :
      manyGroupFaceScoreTest group τ lam offset first second χ z ∈ Set.Icc (0 : ℝ) 1 := hχBound _
  simpa only [manyGroupFaceScoreTest_eq_manyGroupScoreTest, NNReal.coe_mk] using
    h.matchedRowHybrid_integral_faceScore_test_sub_le hq hK hInt hMoment hr
      (fun j : Σ c, ↥(group c) => (j.2 : Fin d)) (fun j => sign j.1 j.2) (fun j => bound j.1 j.2)
      (fun j => hSign j.1 j.2) (manyGroupFaceScoreTest group τ lam offset first second χ)
      (manyGroupFaceScoreTest_lipschitz group hgroup hτ hlam offset first second hχ) hBound

end Observations

end ModerateDeviations
