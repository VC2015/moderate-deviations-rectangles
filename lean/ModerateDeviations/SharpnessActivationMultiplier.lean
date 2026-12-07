import ModerateDeviations.SharpnessActivationPatterns
import ModerateDeviations.Multipliers
import RectangleCLTCompanion.NormalTailAsymptotics
import RectangleCLTCompanion.SplitV4.Printed.GaussianOrthogonalIndependence

/-! The conditional raw multiplier maximum in Appendix C.2. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4.Printed
open scoped BigOperators ENNReal

noncomputable section

def activationInactiveGaussianSum {n d : ℕ} (s : Fin n → ActivationRowState d)
    (e : Vector n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), e i * activationSign ((s i).2 0)

def activationActiveGaussianAbsSum {n d : ℕ} (s : Fin n → ActivationRowState d)
    (e : Vector n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = true), |e i|

private theorem measurable_activationInactiveGaussianSum {n d : ℕ}
    (s : Fin n → ActivationRowState d) : Measurable (activationInactiveGaussianSum s) := by
  unfold activationInactiveGaussianSum
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)

theorem measurable_activationActiveGaussianAbsSum {n d : ℕ}
    (s : Fin n → ActivationRowState d) : Measurable (activationActiveGaussianAbsSum s) := by
  unfold activationActiveGaussianAbsSum
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).abs)

private theorem activationInactive_card {n d : ℕ} (s : Fin n → ActivationRowState d) :
    (Finset.univ.filter (fun i => (s i).1 = false)).card = n - activationSampleCount s := by
  classical
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n)))
    (fun i => (s i).1 = true)
  have he : (Finset.univ.filter (fun i => ¬ (s i).1 = true)) =
      (Finset.univ.filter (fun i => (s i).1 = false)) := by ext i; cases (s i).1 <;> simp
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  unfold activationSampleCount
  omega

private theorem activation_count_le {n d : ℕ} (s : Fin n → ActivationRowState d) :
    activationSampleCount s ≤ n := by
  simpa only [activationSampleCount, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (fun i => (s i).1 = true))

theorem activationMultiplier_rawDraw_apply {n d : ℕ} (p : ℝ≥0∞) {a : ℝ}
    (hσ : 0 < activationSigma p a) (s : Fin n → ActivationRowState d)
    (e : Vector n) (j : Fin d) :
    let k := activationSampleCount s
    multiplierDraw false true (fun i => activationSampleRows p a i s) e j =
      (∑ i, e i * activationUnscaledRow a (s i) j) /
        Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2) := by
  let k := activationSampleCount s
  let σ := activationSigma p a
  change _ = (∑ i, e i * activationUnscaledRow a (s i) j) /
    Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2)
  rw [multiplierDraw_apply]
  have hSq : (∑ i, (σ⁻¹ * activationUnscaledRow a (s i) j) ^ 2) =
      σ⁻¹ ^ 2 * ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2) := by
    simp only [mul_pow, ← Finset.mul_sum, activationSample_unscaled_sum_squares, k]
  change (∑ i, e i * (σ⁻¹ * activationUnscaledRow a (s i) j)) /
    Real.sqrt (∑ i, (σ⁻¹ * activationUnscaledRow a (s i) j) ^ 2) = _
  rw [hSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
  simp only [mul_left_comm (e _) (σ⁻¹), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero hσ.ne')

/-- The raw standardized maximum has the displayed pointwise numerator on
every multiplier draw when all active patterns occur. -/
theorem activationMultiplier_rawMaximum_eq {n d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (hPatterns : activationSampleAllPatterns s) (e : Vector n) :
    let k := activationSampleCount s
    oneSidedMaximum hd
        (multiplierDraw false true (fun i => activationSampleRows p a i s) e) =
      (activationInactiveGaussianSum s e + a * activationActiveGaussianAbsSum s e) /
        Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2) := by
  let k := activationSampleCount s
  let Q := Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2)
  let num (j : Fin d) := ∑ i, e i * activationUnscaledRow a (s i) j
  have hMax : oneSidedMaximum hd num =
      activationInactiveGaussianSum s e + a * activationActiveGaussianAbsSum s e := by
    apply activation_weighted_max_eq hd (fun i => (s i).1)
      (fun i => activationSign ((s i).2 0)) e (fun i j => activationSign ((s i).2 j.succ))
      ha (fun i j => activationSign_sq ((s i).2 j.succ))
    intro b
    obtain ⟨j, hj⟩ := hPatterns b
    exact ⟨j, fun i hi => by rw [hj i hi]; cases b i <;> rfl⟩
  change _ = (activationInactiveGaussianSum s e + a * activationActiveGaussianAbsSum s e) / Q
  rw [← hMax]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    rw [activationMultiplier_rawDraw_apply p hσ]
    exact div_le_div_of_nonneg_right (Finset.le_sup' num hj) (Real.sqrt_nonneg _)
  · obtain ⟨j, hj, hJ⟩ := Finset.exists_mem_eq_sup' (show (Finset.univ : Finset (Fin d)).Nonempty
      from ⟨⟨0, hd⟩, Finset.mem_univ _⟩) num
    change oneSidedMaximum hd num = num j at hJ
    rw [hJ, ← activationMultiplier_rawDraw_apply p hσ]
    exact Finset.le_sup' _ hj

/-- The inactive weighted sum has variance equal to the number of inactive
rows. After division by its standard deviation it is standard normal. -/
theorem activationInactiveGaussianSum_standardize_map {n d : ℕ}
    (s : Fin n → ActivationRowState d) (hN : activationSampleCount s < n) :
    let m := (n : ℝ) - (activationSampleCount s : ℝ)
    (standardGaussian n).map (fun e => activationInactiveGaussianSum s e / Real.sqrt m) =
      gaussianReal 0 1 := by
  let m := (n : ℝ) - (activationSampleCount s : ℝ)
  let u : Vector n := fun i =>
    if (s i).1 = false then activationSign ((s i).2 0) / Real.sqrt m else 0
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hN)
  have hcard : ((Finset.univ.filter (fun i => (s i).1 = false)).card : ℝ) = m := by
    rw [activationInactive_card, Nat.cast_sub (activation_count_le s)]
  have hNorm : vectorNormSq u = 1 := by
    unfold vectorNormSq
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), (1 / m : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (s i).1 = false
        · simp [u, hi, div_pow, activationSign_sq, Real.sq_sqrt hm.le]
        · simp [u, hi]
      _ = 1 := by simp [hcard, nsmul_eq_mul, hm.ne']
  rw [← standardGaussian_map_unit_faceDot u hNorm]
  congr 1
  funext e
  unfold activationInactiveGaussianSum faceDot
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (s i).1 = false
  · simp [u, hi, m, mul_div_assoc, mul_comm]
  · simp [u, hi]

/-- The inactive weighted sum is independent of the sum of the absolute
active multipliers, including when there are no active rows. -/
theorem activationGaussianSums_indep {n d : ℕ} (s : Fin n → ActivationRowState d) :
    IndepFun (activationInactiveGaussianSum s) (activationActiveGaussianAbsSum s)
      (standardGaussian n) := by
  let S := Finset.univ.filter (fun i : Fin n => (s i).1 = false)
  let T := Finset.univ.filter (fun i : Fin n => (s i).1 = true)
  have hDis : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have hF := (Finset.mem_filter.mp hi).2
    have hT := (Finset.mem_filter.mp hj).2
    simp [hF] at hT
  let f (z : S → ℝ) := ∑ i, z i * activationSign ((s i).2 0)
  let g (z : T → ℝ) := ∑ i, |z i|
  have hf : Measurable f :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _)
  have hg : Measurable g :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).abs)
  have h := ((GenericChaining.standardGaussian_coordinates_indep n).indepFun_finset S T hDis
    (fun i => measurable_pi_apply i)).comp hf hg
  have hF : f ∘ (fun (e : Vector n) (i : S) => e i) = activationInactiveGaussianSum s := by
    funext e
    exact Finset.sum_finset_coe (fun i => e i * activationSign ((s i).2 0)) S
  have hG : g ∘ (fun (e : Vector n) (i : T) => e i) = activationActiveGaussianAbsSum s := by
    funext e
    exact Finset.sum_finset_coe (fun i => |e i|) T
  rw [hF, hG] at h
  exact h

/-- The active absolute sum is the sum of exactly `N` independent
absolute standard normals on the canonical multiplier space. -/
theorem activationActiveGaussianAbsSum_map {n d : ℕ} (s : Fin n → ActivationRowState d) :
    let k := activationSampleCount s
    (standardGaussian n).map (activationActiveGaussianAbsSum s) =
      (standardGaussian k).map (fun e => ∑ i, |e i|) := by
  let T := Finset.univ.filter (fun i : Fin n => (s i).1 = true)
  let k := activationSampleCount s
  have hk : Fintype.card T = k := Fintype.card_coe T
  let b : Fin k ≃ T := (Fintype.equivFinOfCardEq hk).symm
  let select (e : Vector n) : Vector k := fun i => e (b i)
  let f (e : Vector k) := ∑ i, |e i|
  have hSel : Measurable select := measurable_pi_iff.mpr (fun i => measurable_pi_apply (b i : Fin n))
  have hf : Measurable f :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).abs)
  have hind := (GenericChaining.standardGaussian_coordinates_indep n).precomp
    (Subtype.val_injective.comp b.injective)
  have hMap := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin k => (measurable_pi_apply (b i : Fin n)).aemeasurable)).mp hind
  change (standardGaussian n).map select = _ at hMap
  simp_rw [GenericChaining.standardGaussian_coordinate_map] at hMap
  have hfun : activationActiveGaussianAbsSum s = f ∘ select := by
    funext e
    change (∑ i ∈ T, |e i|) = ∑ i : Fin k, |e (b i)|
    rw [← Finset.sum_finset_coe (fun i => |e i|) T]
    exact (Fintype.sum_equiv b (fun i : Fin k => |e (b i)|) (fun i : T => |e i|)
      (fun _ => rfl)).symm
  change (standardGaussian n).map (activationActiveGaussianAbsSum s) = (standardGaussian k).map f
  rw [hfun, ← Measure.map_map hf hSel, hMap]
  rfl

/-- The normalized inactive sum and the active absolute sum have the product
law used when conditioning on the active multipliers in Appendix C.2. -/
theorem activationGaussianSums_jointLaw {n d : ℕ} (s : Fin n → ActivationRowState d)
    (hN : activationSampleCount s < n) :
    let k := activationSampleCount s
    let m := (n : ℝ) - (k : ℝ)
    (standardGaussian n).map (fun e =>
      (activationInactiveGaussianSum s e / Real.sqrt m, activationActiveGaussianAbsSum s e)) =
      (gaussianReal 0 1).prod ((standardGaussian k).map (fun e => ∑ i, |e i|)) := by
  let m := (n : ℝ) - (activationSampleCount s : ℝ)
  have hI := (measurable_activationInactiveGaussianSum s).div_const (Real.sqrt m)
  have hA := measurable_activationActiveGaussianAbsSum s
  have h := (activationGaussianSums_indep s).comp (measurable_id.div_const (Real.sqrt m))
    measurable_id
  have heq := (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hA.aemeasurable).mp h
  rw [activationInactiveGaussianSum_standardize_map s hN, activationActiveGaussianAbsSum_map] at heq
  exact heq

/-- For a sample with all active patterns, the raw conditional exit is an
average of a scalar normal survival function over the active multipliers. -/
theorem activationMultiplier_rawTail_eq_integral {n d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (hPatterns : activationSampleAllPatterns s)
    (hN : activationSampleCount s < n) (x : ℝ) :
    let k := activationSampleCount s
    let m := (n : ℝ) - (k : ℝ)
    (multiplierLaw false true (fun i => activationSampleRows p a i s)).real
        (oneSidedMaximumRectangle d x).carrierᶜ =
      ∫ e : Vector k, standardNormalUpperTail
        (x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / m) -
          a * (∑ i, |e i|) / Real.sqrt m) ∂standardGaussian k := by
  let k := activationSampleCount s
  let m := (n : ℝ) - (k : ℝ)
  let t (b : ℝ) := x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / m) - a * b / Real.sqrt m
  let J : Set (ℝ × ℝ) := {z | t z.2 < z.1}
  let I (e : Vector n) := activationInactiveGaussianSum s e / Real.sqrt m
  let B := activationActiveGaussianAbsSum s
  let S : Set (Vector d) := (oneSidedMaximumRectangle d x).carrierᶜ
  let sample := fun i => activationSampleRows p a i s
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hN)
  have hQ : 0 < m + (k : ℝ) * a ^ 2 := by positivity
  have hM : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hR : Real.sqrt (m + (k : ℝ) * a ^ 2) / Real.sqrt m =
      Real.sqrt (1 + (k : ℝ) * a ^ 2 / m) := by
    rw [← Real.sqrt_div hQ.le, add_div, div_self hm.ne']
  have ht : Measurable t := measurable_const.sub
    ((measurable_const.mul measurable_id).div_const _)
  have hJ : MeasurableSet J := measurableSet_lt (ht.comp measurable_snd) measurable_fst
  have hS : MeasurableSet S := (oneSidedMaximumRectangle d x).measurableSet_carrier.compl
  have hI : Measurable I := (measurable_activationInactiveGaussianSum s).div_const _
  have hB : Measurable B := measurable_activationActiveGaussianAbsSum s
  have hEvent : multiplierDraw false true sample ⁻¹' S = (fun e => (I e, B e)) ⁻¹' J := by
    ext e
    change _ ∉ (oneSidedMaximumRectangle d x).carrier ↔
      t (B e) < activationInactiveGaussianSum s e / Real.sqrt m
    rw [mem_oneSidedMaximumRectangle_iff hd, not_le,
      activationMultiplier_rawMaximum_eq hd p ha hσ s hPatterns]
    change x < (activationInactiveGaussianSum s e + a * B e) /
      Real.sqrt (m + (k : ℝ) * a ^ 2) ↔ _
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hQ), ← sub_lt_iff_lt_add,
      ← div_lt_div_iff_of_pos_right hM, sub_div, mul_div_assoc, hR]
  change (multiplierLaw false true sample).real S = _
  unfold multiplierLaw
  rw [map_measureReal_apply (measurable_multiplierDraw_fixed false true sample) hS, hEvent,
    ← map_measureReal_apply (hI.prodMk hB) hJ, activationGaussianSums_jointLaw s hN]
  let f (e : Vector k) := ∑ i, |e i|
  have hf : Measurable f :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).abs)
  have hsection (b : ℝ) : (fun z : ℝ => (z, b)) ⁻¹' J = Set.Ioi (t b) := rfl
  have hMass : Measurable (fun b => (gaussianReal 0 1) (Set.Ioi (t b))) := by
    simpa only [hsection] using measurable_measure_prodMk_right (μ := gaussianReal 0 1) hJ
  rw [measureReal_def, Measure.prod_apply_symm hJ]
  simp_rw [hsection]
  rw [lintegral_map hMass hf]
  have hfin : ∀ᵐ e ∂standardGaussian k, (gaussianReal 0 1) (Set.Ioi (t (f e))) < ∞ :=
    Filter.Eventually.of_forall (fun _ => measure_lt_top _ _)
  exact (integral_toReal (hMass.comp hf).aemeasurable hfin).symm

end

end ModerateDeviations
