import ModerateDeviations.SharpnessPatterns
import ModerateDeviations.SharpnessPatternLaw
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Finset.Powerset
import RectangleCLTCompanion.SubexponentialGaussian

/-!
# The Bernoulli activation sample in Appendix C.2

One row consists of a Bernoulli activation bit and independent fair sign
bits for the common and coordinate-specific signs. The sample law is the
product of the row laws.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators ENNReal

noncomputable section

/-- The activation bit, followed by the common sign and the local signs. -/
abbrev ActivationRowState (d : ℕ) := Bool × (Fin (d + 1) → Bool)

/-- Convert a fair bit to a Rademacher sign. -/
def activationSign (b : Bool) : ℝ := if b then 1 else -1

theorem activationSign_sq (b : Bool) : activationSign b ^ 2 = 1 := by
  cases b <;> norm_num [activationSign]

/-- The activation bit is independent of the product of the fair signs. -/
def activationRowLaw (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    Measure (ActivationRowState d) :=
  (PMF.bernoulli p hp).toMeasure.prod (activationPatternLaw (d + 1))

instance (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) : IsProbabilityMeasure (activationRowLaw d p hp) := by
  unfold activationRowLaw
  infer_instance

/-- The original sample uses an independent copy of the row law per observation. -/
def activationSampleLaw (n d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    Measure (Fin n → ActivationRowState d) :=
  copyMeasure n (activationRowLaw d p hp)

instance (n d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    IsProbabilityMeasure (activationSampleLaw n d p hp) := by
  unfold activationSampleLaw
  infer_instance

theorem activationRowLaw_map_indicator (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    (activationRowLaw d p hp).map Prod.fst = (PMF.bernoulli p hp).toMeasure := by
  simp [activationRowLaw]

theorem activationRowLaw_map_signs (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    (activationRowLaw d p hp).map Prod.snd = activationPatternLaw (d + 1) := by
  simp [activationRowLaw, add_tsub_cancel_of_le hp]

theorem activationRowLaw_indicator_probability (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    (activationRowLaw d p hp).real {s | s.1 = true} = p.toReal := by
  change (activationRowLaw d p hp).real (Prod.fst ⁻¹' {true}) = _
  rw [← map_measureReal_apply measurable_fst (measurableSet_singleton true),
    activationRowLaw_map_indicator, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- The product sample projects to independent Bernoulli indicators. -/
theorem activationSampleLaw_map_indicators (n d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    (activationSampleLaw n d p hp).map (fun s i => (s i).1) =
    copyMeasure n (PMF.bernoulli p hp).toMeasure := by
  exact (measurePreserving_pi (fun _ : Fin n => activationRowLaw d p hp)
    (fun _ : Fin n => (PMF.bernoulli p hp).toMeasure)
    (fun _ => ⟨measurable_fst, activationRowLaw_map_indicator d p hp⟩)).map_eq

theorem integral_activationRowLaw_split {d : ℕ} {p : ℝ≥0∞} {hp : p ≤ 1}
    (f g : (Fin (d + 1) → Bool) → ℝ) :
    (∫ s : ActivationRowState d, (if s.1 then f s.2 else g s.2) ∂activationRowLaw d p hp) =
      (1 - p.toReal) * (∫ e, g e ∂activationPatternLaw (d + 1)) +
        p.toReal * (∫ e, f e ∂activationPatternLaw (d + 1)) := by
  unfold activationRowLaw
  rw [integral_prod _ Integrable.of_finite]
  have h (b : Bool) :
      (∫ e : Fin (d + 1) → Bool, (if (b, e).1 then f (b, e).2 else g (b, e).2)
        ∂activationPatternLaw (d + 1)) =
        if b then ∫ e, f e ∂activationPatternLaw (d + 1)
        else ∫ e, g e ∂activationPatternLaw (d + 1) := by
    cases b <;> simp
  simp_rw [h]
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp [PMF.bernoulli_apply, ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top, smul_eq_mul, add_comm]

theorem integral_fairActivationSign (k : ℕ) (j : Fin k) :
    ∫ e : Fin k → Bool, activationSign (e j) ∂activationPatternLaw k = 0 := by
  change (∫ e : Fin k → Bool, activationSign (e j) ∂copyMeasure k
    (PMF.uniformOfFintype Bool).toMeasure) = 0
  rw [integral_copy_eval _ _ j (measurable_of_finite activationSign),
    PMF.integral_eq_sum, Fintype.sum_bool]
  norm_num [activationSign, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]

theorem integral_fairActivationSign_mul (k : ℕ) (j l : Fin k) :
    (∫ e : Fin k → Bool, activationSign (e j) * activationSign (e l) ∂activationPatternLaw k) =
      if j = l then 1 else 0 := by
  by_cases h : j = l
  · subst l
    simp_rw [← pow_two, activationSign_sq]
    simp
  · rw [if_neg h]
    have hInd : IndepFun (fun e : Fin k → Bool => activationSign (e j))
        (fun e : Fin k → Bool => activationSign (e l)) (activationPatternLaw k) :=
      ((iIndepFun_copy_eval k (PMF.uniformOfFintype Bool).toMeasure).indepFun h).comp
        (measurable_of_finite activationSign) (measurable_of_finite activationSign)
    change (∫ e, ((fun e : Fin k → Bool => activationSign (e j)) *
      (fun e : Fin k → Bool => activationSign (e l))) e ∂activationPatternLaw k) = 0
    rw [hInd.integral_mul_of_integrable Integrable.of_finite Integrable.of_finite,
      integral_fairActivationSign k j, zero_mul]

/-- The unscaled row replaces the common sign by a local sign of amplitude
`a` when the indicator is true. -/
def activationUnscaledRow {d : ℕ} (a : ℝ) (s : ActivationRowState d) : Vector d :=
  fun j => activatedCoordinate s.1 (activationSign (s.2 0)) a (activationSign (s.2 j.succ))

def activationVariance (p : ℝ≥0∞) (a : ℝ) : ℝ :=
  1 - p.toReal + p.toReal * a ^ 2

def activationSigma (p : ℝ≥0∞) (a : ℝ) : ℝ :=
  Real.sqrt (activationVariance p a)

/-- The actual row used for the self-normalized statistic. -/
def activationNormalizedRow {d : ℕ} (p : ℝ≥0∞) (a : ℝ) (s : ActivationRowState d) : Vector d :=
  (activationSigma p a)⁻¹ • activationUnscaledRow a s

theorem activationVariance_nonneg {p : ℝ≥0∞} (hp : p ≤ 1) (a : ℝ) :
    0 ≤ activationVariance p a := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top hp
  rw [ENNReal.toReal_one] at h
  exact add_nonneg (sub_nonneg.mpr h) (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

theorem activationSigma_pos {p : ℝ≥0∞} (hp : p < 1) (a : ℝ) :
    0 < activationSigma p a := by
  have hP := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hp.trans ENNReal.one_lt_top))
    ENNReal.one_ne_top).mpr hp
  rw [ENNReal.toReal_one] at hP
  exact Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hP) (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))

theorem activationUnscaledRow_centered {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j : Fin d) :
    (∫ s, activationUnscaledRow a s j ∂activationRowLaw d p hp) = 0 := by
  simp only [activationUnscaledRow, activatedCoordinate]
  rw [integral_activationRowLaw_split (fun e => a * activationSign (e j.succ))
    (fun e => activationSign (e 0)), integral_const_mul, integral_fairActivationSign,
    integral_fairActivationSign]
  simp only [mul_zero, add_zero]

/-- The unstandardized cross moment has common contribution `1 - p`
and a local contribution only when the two coordinates coincide. -/
theorem activationUnscaledRow_crossMoment {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j l : Fin d) :
    (∫ s, activationUnscaledRow a s j * activationUnscaledRow a s l ∂activationRowLaw d p hp) =
      1 - p.toReal + p.toReal * a ^ 2 * (if j = l then 1 else 0) := by
  have h (s : ActivationRowState d) :
      activationUnscaledRow a s j * activationUnscaledRow a s l =
        if s.1 then a ^ 2 * (activationSign (s.2 j.succ) * activationSign (s.2 l.succ)) else 1 := by
    cases hs : s.1
    · simpa only [activationUnscaledRow, activatedCoordinate, hs, Bool.false_eq_true, if_false,
        ← pow_two] using activationSign_sq (s.2 0)
    · simp only [activationUnscaledRow, activatedCoordinate, hs, if_true]
      ring
  simp_rw [h]
  rw [integral_activationRowLaw_split
    (fun e => a ^ 2 * (activationSign (e j.succ) * activationSign (e l.succ))) (fun _ => 1),
    integral_const_mul, integral_fairActivationSign_mul]
  simp only [integral_const, measureReal_univ_eq_one, one_smul, mul_one, Fin.succ_inj]
  ring

theorem activationNormalizedRow_centered {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j : Fin d) :
    (∫ s, activationNormalizedRow p a s j ∂activationRowLaw d p hp) = 0 := by
  simp only [activationNormalizedRow, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    activationUnscaledRow_centered, mul_zero]

theorem activationNormalizedRow_crossMoment {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (j l : Fin d) :
    (∫ s, activationNormalizedRow p a s j * activationNormalizedRow p a s l
      ∂activationRowLaw d p hp) =
      (1 - p.toReal + p.toReal * a ^ 2 * (if j = l then 1 else 0)) / activationVariance p a := by
  have h (s : ActivationRowState d) :
      activationNormalizedRow p a s j * activationNormalizedRow p a s l =
        (activationVariance p a)⁻¹ * (activationUnscaledRow a s j * activationUnscaledRow a s l) := by
    simp only [activationNormalizedRow, activationSigma, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ((Real.sqrt (activationVariance p a))⁻¹) ^ 2 *
        (activationUnscaledRow a s j * activationUnscaledRow a s l) := by ring
      _ = _ := by rw [inv_pow, Real.sq_sqrt (activationVariance_nonneg hp a)]
  simp_rw [h, integral_const_mul, activationUnscaledRow_crossMoment, div_eq_mul_inv, mul_comm]

/-- The normalized row covariance is equicorrelated, with unit diagonal
whenever the normalizing variance is positive. -/
theorem activationNormalizedRow_covariance {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (hσ : 0 < activationSigma p a) (j l : Fin d) :
    covariance (activationRowLaw d p hp) (activationNormalizedRow p a) j l =
      if j = l then 1 else (1 - p.toReal) / activationVariance p a := by
  simp only [covariance, activationNormalizedRow_centered, mul_zero, sub_zero,
    activationNormalizedRow_crossMoment]
  by_cases h : j = l
  · subst l
    simp only [if_true, mul_one]
    change activationVariance p a / activationVariance p a = 1
    exact div_self (Real.sqrt_pos.mp hσ).ne'
  · simp [h]

/-- Exact envelope expectation under the actual Bernoulli activation row. -/
theorem activationNormalizedRow_integral_envelope {d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) (f : ℝ → ℝ) :
    (∫ s, f ‖activationNormalizedRow p a s‖ ∂activationRowLaw d p hp) =
      (1 - p.toReal) * f (1 / activationSigma p a) + p.toReal * f (|a| / activationSigma p a) := by
  simpa only [activationNormalizedRow, activationUnscaledRow, activationRowLaw_indicator_probability] using
    activationRow_integral_envelope (activationRowLaw d p hp) hd Prod.fst measurable_fst
      (fun s => activationSign (s.2 0)) (fun s j => activationSign (s.2 j.succ)) a
      (activationSigma p a) hσ (fun s => activationSign_sq (s.2 0))
      (fun s j => activationSign_sq (s.2 j.succ)) f

/-- The absolute `q`th envelope moment at the printed power-law amplitude. -/
theorem activationNormalizedRow_integral_rpow_envelope {d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ)
    (hp₀ : 0 < p.toReal) (hσ : 0 < activationSigma p (κ * p.toReal ^ (-(1 / q)))) :
    let a := κ * p.toReal ^ (-(1 / q))
    (∫ s, ‖activationNormalizedRow p a s‖ ^ q ∂activationRowLaw d p hp) =
      (1 - p.toReal + κ ^ q) / (activationSigma p a) ^ q := by
  let a := κ * p.toReal ^ (-(1 / q))
  let σ := activationSigma p a
  have ha : 0 ≤ a := mul_nonneg hκ (Real.rpow_nonneg hp₀.le _)
  have hσ' : 0 < σ := hσ
  have hA : a ^ q = κ ^ q / p.toReal := by
    dsimp [a]
    rw [Real.mul_rpow hκ (Real.rpow_nonneg hp₀.le _), ← Real.rpow_mul hp₀.le,
      show -(1 / q) * q = -1 by field_simp [hq.ne'], Real.rpow_neg_one, div_eq_mul_inv]
  change (∫ s, ‖activationNormalizedRow p a s‖ ^ q ∂activationRowLaw d p hp) =
    (1 - p.toReal + κ ^ q) / σ ^ q
  rw [activationNormalizedRow_integral_envelope hd p hp a hσ (fun x => x ^ q)]
  change (1 - p.toReal) * (1 / σ) ^ q + p.toReal * (|a| / σ) ^ q =
    (1 - p.toReal + κ ^ q) / σ ^ q
  rw [abs_of_nonneg ha, Real.div_rpow zero_le_one hσ'.le, Real.div_rpow ha hσ'.le, Real.one_rpow, hA]
  field_simp [hp₀.ne', (Real.rpow_pos_of_pos hσ' q).ne']
  ring

/-- The array of normalized activation rows on the original product sample. -/
def activationSampleRows {n d : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n)
    (s : Fin n → ActivationRowState d) : Vector d :=
  activationNormalizedRow p a (s i)

/-- The number of activated observations in a sample realization. -/
def activationSampleCount {n d : ℕ} (s : Fin n → ActivationRowState d) : ℕ :=
  (Finset.univ.filter (fun i => (s i).1 = true)).card

/-- The activation count has the binomial masses under the actual
independent sample law. -/
theorem activationSampleCount_probability {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) (k : ℕ) :
    (activationSampleLaw n d p hp).real {s | activationSampleCount s = k} =
      ((n.choose k : ℕ) : ℝ) * p.toReal ^ k * (1 - p.toReal) ^ (n - k) := by
  classical
  let activeSet := fun b : Fin n → Bool => Finset.univ.filter (fun i => b i = true)
  let bits := fun t : Finset (Fin n) => fun i => decide (i ∈ t)
  let K := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hBits (t : Finset (Fin n)) : activeSet (bits t) = t := by
    ext i
    simp [activeSet, bits]
  have hSetBits (b : Fin n → Bool) : bits (activeSet b) = b := by
    ext i
    simp [bits, activeSet]
  have hInjective : Function.Injective bits := Function.LeftInverse.injective hBits
  let ν := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let E := {b | (activeSet b).card = k}
  have hMap : (activationSampleLaw n d p hp).map
      (fun (s : Fin n → ActivationRowState d) i => (s i).1) = ν :=
    activationSampleLaw_map_indicators n d p hp
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  change (activationSampleLaw n d p hp).real
      ((fun (s : Fin n → ActivationRowState d) i => (s i).1) ⁻¹' E) = _
  rw [← map_measureReal_apply (measurable_of_finite _) hE, hMap]
  have hCover : E = ⋃ t ∈ K, ({bits t} : Set (Fin n → Bool)) := by
    ext b
    simp only [E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hb
      exact ⟨activeSet b, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩,
        (hSetBits b).symm⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hBits]
      exact (Finset.mem_powersetCard.mp ht).2
  have hDis : Set.PairwiseDisjoint (↑K : Set (Finset (Fin n)))
      (fun t => ({bits t} : Set (Fin n → Bool))) := by
    intro x _ y _ hxy
    exact Set.disjoint_singleton_left.mpr
      (fun hxy' => hxy (hInjective (Set.mem_singleton_iff.mp hxy')))
  have hAtom (t : Finset (Fin n)) :
      ν.real {bits t} = p.toReal ^ t.card * (1 - p.toReal) ^ (n - t.card) := by
    have hSingleton : ({bits t} : Set (Fin n → Bool)) = Set.univ.pi (fun i => {bits t i}) := by
      ext b
      simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
    have hOne (i : Fin n) :
        (PMF.bernoulli p hp).toMeasure {bits t i} = if i ∈ t then p else 1 - p := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      by_cases hi : i ∈ t <;> simp [bits, hi]
    have hPos : Finset.univ.filter (fun i => i ∈ t) = t := by ext i; simp
    have hNeg : Finset.univ.filter (fun i => i ∉ t) = Finset.univ \ t := by ext i; simp
    change ((Measure.pi (fun _ : Fin n => (PMF.bernoulli p hp).toMeasure)) {bits t}).toReal = _
    rw [hSingleton, Measure.pi_pi]
    simp_rw [hOne]
    rw [Finset.prod_ite, hPos, hNeg, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff (Finset.subset_univ t)]
    simp only [Finset.card_univ, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hCover, measureReal_biUnion_finset hDis (fun t _ => measurableSet_singleton (bits t))]
  calc
    _ = ∑ _t ∈ K, p.toReal ^ k * (1 - p.toReal) ^ (n - k) :=
      Finset.sum_congr rfl (fun t ht => by rw [hAtom, (Finset.mem_powersetCard.mp ht).2])
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, K, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, mul_assoc]

/-- The actual independent activation sample satisfies the observation
model, including unit aggregate coordinate variance. -/
theorem activationSample_observations {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) :
    Observations (activationSampleLaw n d p hp) (activationSampleRows p a) := by
  have hMeas (i : Fin n) : Measurable (activationSampleRows (d := d) p a i) :=
    measurable_of_finite _
  refine ⟨hn, hd, hMeas, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_copy_eval n (activationRowLaw d p hp)).comp
      (fun _ => activationNormalizedRow p a) (fun _ => measurable_of_finite _)
  · intro i j
    rw [show (∫ s, activationSampleRows p a i s j ∂activationSampleLaw n d p hp) =
      ∫ s, activationNormalizedRow p a s j ∂activationRowLaw d p hp from
      integral_copy_eval n (activationRowLaw d p hp) i
        (f := fun s : ActivationRowState d => activationNormalizedRow p a s j)
        (measurable_of_finite _)]
    exact activationNormalizedRow_centered p hp a j
  · intro i j
    exact (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp
      (hMeas i)).aestronglyMeasurable).mpr Integrable.of_finite
  · intro j
    have hRow (i : Fin n) :
        (∫ s, activationSampleRows p a i s j ^ 2 ∂activationSampleLaw n d p hp) = 1 := by
      rw [show (∫ s, activationSampleRows p a i s j ^ 2 ∂activationSampleLaw n d p hp) =
        ∫ s, activationNormalizedRow p a s j ^ 2 ∂activationRowLaw d p hp from
        integral_copy_eval n (activationRowLaw d p hp) i
          (f := fun s : ActivationRowState d => activationNormalizedRow p a s j ^ 2)
          (measurable_of_finite _)]
      simp_rw [pow_two]
      rw [activationNormalizedRow_crossMoment, if_pos rfl, mul_one]
      change activationVariance p a / activationVariance p a = 1
      exact div_self (Real.sqrt_pos.mp hσ).ne'
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hRow, hn₀]

/-- Exact sum of squares for each column of the unscaled sample.
All columns share the same denominator, with no probability exception. -/
theorem activationSample_unscaled_sum_squares {n d : ℕ}
    (a : ℝ) (s : Fin n → ActivationRowState d) (j : Fin d) :
    let N := activationSampleCount s
    (∑ i, activationUnscaledRow a (s i) j ^ 2) = (n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2 := by
  exact activation_sum_squares (fun i => (s i).1) (fun i => activationSign ((s i).2 0))
    (fun i j => activationSign ((s i).2 j.succ)) a
    (fun i => activationSign_sq ((s i).2 0)) (fun i j => activationSign_sq ((s i).2 j.succ)) j

/-- The normalized sample also has a common empirical second moment. -/
theorem activationSample_empiricalSecondMoment {n d : ℕ}
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (s : Fin n → ActivationRowState d) (j : Fin d) :
    let N := activationSampleCount s
    empiricalSecondMoment (activationSampleRows p a) s j =
      ((n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2) / (activationVariance p a * (n : ℝ)) := by
  simp only [empiricalSecondMoment, activationSampleRows, activationNormalizedRow,
    Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, activationSigma,
    Real.sq_sqrt (activationVariance_nonneg hp a), ← Finset.mul_sum,
    activationSample_unscaled_sum_squares, one_div, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The ordinary normalized sum under the actual sample law has the
same covariance as a single normalized activation row. -/
theorem activationSample_correlation {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) (j l : Fin d) :
    correlation (activationSampleLaw n d p hp) (activationSampleRows p a) j l =
      if j = l then 1 else (1 - p.toReal) / activationVariance p a := by
  let h := activationSample_observations hn hd p hp a hσ
  have hRow (i : Fin n) :
      (∫ s, activationSampleRows p a i s j * activationSampleRows p a i s l
        ∂activationSampleLaw n d p hp) =
      covariance (activationRowLaw d p hp) (activationNormalizedRow p a) j l := by
    rw [show (∫ s, activationSampleRows p a i s j * activationSampleRows p a i s l
        ∂activationSampleLaw n d p hp) =
      ∫ s, activationNormalizedRow p a s j * activationNormalizedRow p a s l
        ∂activationRowLaw d p hp from integral_copy_eval n (activationRowLaw d p hp) i
          (f := fun s : ActivationRowState d => activationNormalizedRow p a s j *
            activationNormalizedRow p a s l) (measurable_of_finite _)]
    simp only [covariance, activationNormalizedRow_centered, mul_zero, sub_zero]
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [h.correlation_apply]
  simp only [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, ← mul_assoc, inv_mul_cancel₀ hn₀, one_mul, activationNormalizedRow_covariance p hp a hσ]

/-- The normalizing population scale cancels, so the self-normalized
coordinate is its unscaled numerator over the exact common denominator. -/
theorem selfNormalizedSum_activationSampleRows_eq {n d : ℕ} (hn : 0 < n)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (j : Fin d) :
    let N := activationSampleCount s
    selfNormalizedSum (activationSampleRows p a) s j =
      (∑ i, activationUnscaledRow a (s i) j) /
        Real.sqrt ((n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2) := by
  let N := activationSampleCount s
  let Q := (n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2
  have hSq : (∑ i, activationUnscaledRow a (s i) j ^ 2) = Q :=
    activationSample_unscaled_sum_squares a s j
  have hQ : 0 ≤ Q := hSq ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [selfNormalizedSum, activationSample_empiricalSecondMoment p hp a]
  change ordinarySum (activationSampleRows p a) s j /
    Real.sqrt (Q / (activationVariance p a * (n : ℝ))) =
      (∑ i, activationUnscaledRow a (s i) j) / Real.sqrt Q
  rw [Real.sqrt_div hQ, Real.sqrt_mul (activationVariance_nonneg hp a)]
  simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, activationSampleRows, activationNormalizedRow, ← Finset.mul_sum]
  change ((Real.sqrt (n : ℝ))⁻¹ * ((activationSigma p a)⁻¹ *
    ∑ i, activationUnscaledRow a (s i) j)) /
      (Real.sqrt Q / (activationSigma p a * Real.sqrt (n : ℝ))) = _
  by_cases hq : Real.sqrt Q = 0
  · simp only [hq, zero_div, div_zero]
  · field_simp [hq, hσ.ne', hsN.ne']; ring

/-- Before conditioning on the activation count, every realization of the
sample maximum is bounded by the common inactive sum plus `N a`, divided
by the shared denominator. -/
theorem activationSample_oneSidedMaximum_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) {a : ℝ} (ha : 0 ≤ a) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) :
    let N := activationSampleCount s
    oneSidedMaximum hd (selfNormalizedSum (activationSampleRows p a) s) ≤
      ((∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)) +
        (N : ℝ) * a) / Real.sqrt ((n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2) := by
  let S := Finset.univ.filter (fun i : Fin n => (s i).1 = true)
  let N := activationSampleCount s
  let I := ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)
  let Q := (n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2
  change oneSidedMaximum hd (selfNormalizedSum (activationSampleRows p a) s) ≤
    (I + (N : ℝ) * a) / Real.sqrt Q
  apply Finset.sup'_le
  intro j _
  rw [selfNormalizedSum_activationSampleRows_eq hn p hp a hσ s j]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg Q)
  change (∑ i, activationUnscaledRow a (s i) j) ≤ I + (N : ℝ) * a
  have hSplit := activation_weighted_sum (fun i : Fin n => (s i).1)
    (fun i => activationSign ((s i).2 0)) (fun i => activationSign ((s i).2 j.succ))
    (fun _ => 1) a
  simp only [one_mul] at hSplit
  change (∑ i, activationUnscaledRow a (s i) j) =
    I + a * ∑ i ∈ S, activationSign ((s i).2 j.succ) at hSplit
  rw [hSplit, mul_comm (N : ℝ) a]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ ha
  have hle : (∑ i ∈ S, activationSign ((s i).2 j.succ)) ≤ ∑ _i ∈ S, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    cases ((s i).2 j.succ) <;> norm_num [activationSign]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hle

/-- The sample maximum attains the inactive-sum bound when one column has
positive signs at all activated rows. -/
theorem activationSample_oneSidedMaximum_eq_of_positive_column {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (p : ℝ≥0∞) (hp : p ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (j : Fin d)
    (hj : ∀ i, (s i).1 = true → (s i).2 j.succ = true) :
    let N := activationSampleCount s
    oneSidedMaximum hd (selfNormalizedSum (activationSampleRows p a) s) =
      ((∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)) +
        (N : ℝ) * a) / Real.sqrt ((n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2) := by
  let S := Finset.univ.filter (fun i : Fin n => (s i).1 = true)
  let N := activationSampleCount s
  let I := ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)
  let Q := (n : ℝ) - (N : ℝ) + (N : ℝ) * a ^ 2
  have hsum : (∑ i ∈ S, activationSign ((s i).2 j.succ)) = (N : ℝ) := by
    calc
      _ = ∑ i ∈ S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [activationSign, hj i (Finset.mem_filter.mp hi).2]
      _ = _ := by simp [S, N, activationSampleCount, nsmul_eq_mul]
  have hSplit := activation_weighted_sum (fun i : Fin n => (s i).1)
    (fun i => activationSign ((s i).2 0)) (fun i => activationSign ((s i).2 j.succ))
    (fun _ => 1) a
  simp only [one_mul] at hSplit
  change (∑ i, activationUnscaledRow a (s i) j) =
    I + a * ∑ i ∈ S, activationSign ((s i).2 j.succ) at hSplit
  apply le_antisymm (activationSample_oneSidedMaximum_le hn hd p hp ha hσ s)
  change (I + (N : ℝ) * a) / Real.sqrt Q ≤
    oneSidedMaximum hd (selfNormalizedSum (activationSampleRows p a) s)
  calc
    _ = selfNormalizedSum (activationSampleRows p a) s j := by
      rw [selfNormalizedSum_activationSampleRows_eq hn p hp a hσ s j, hSplit, hsum, mul_comm a]
    _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ j)

/-- The sample exceedance implies an exceedance of the inactive sign
sum at the scalar threshold displayed in Appendix C.2. -/
theorem activationSample_oneSidedMaximum_gt_imp_scalar {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (p : ℝ≥0∞) (hp : p ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hσ : 0 < activationSigma p a)
    (s : Fin n → ActivationRowState d) (hN : activationSampleCount s < n) {x : ℝ}
    (hx : x < oneSidedMaximum hd (selfNormalizedSum (activationSampleRows p a) s)) :
    let N := activationSampleCount s
    let m := (n : ℝ) - (N : ℝ)
    x * Real.sqrt (1 + (N : ℝ) * a ^ 2 / m) - (N : ℝ) * a / Real.sqrt m <
      (∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)) /
        Real.sqrt m := by
  let N := activationSampleCount s
  let m := (n : ℝ) - (N : ℝ)
  let Q := m + (N : ℝ) * a ^ 2
  let I := ∑ i ∈ Finset.univ.filter (fun i => (s i).1 = false), activationSign ((s i).2 0)
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hN)
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg hm (by positivity)
  have hSQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hSm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hUpper : x < (I + (N : ℝ) * a) / Real.sqrt Q :=
    hx.trans_le (activationSample_oneSidedMaximum_le hn hd p hp ha hσ s)
  have hLinear : x * Real.sqrt Q - (N : ℝ) * a < I :=
    (sub_lt_iff_lt_add).mpr ((lt_div_iff₀ hSQ).mp hUpper)
  have hRoot : Real.sqrt Q / Real.sqrt m = Real.sqrt (1 + (N : ℝ) * a ^ 2 / m) := by
    rw [← Real.sqrt_div hQ.le]
    change Real.sqrt ((m + (N : ℝ) * a ^ 2) / m) = _
    rw [add_div, div_self hm.ne']
  change x * Real.sqrt (1 + (N : ℝ) * a ^ 2 / m) - (N : ℝ) * a / Real.sqrt m <
    I / Real.sqrt m
  rw [← hRoot, ← mul_div_assoc, ← sub_div]
  exact div_lt_div_of_pos_right hLinear hSm

/-- The exact envelope moment is unchanged when the row is viewed as part
of the independent sample. -/
theorem activationSample_integral_rpow_envelope {n d : ℕ} (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ)
    (hp₀ : 0 < p.toReal) (hσ : 0 < activationSigma p (κ * p.toReal ^ (-(1 / q)))) (i : Fin n) :
    let a := κ * p.toReal ^ (-(1 / q))
    (∫ s, ‖activationSampleRows p a i s‖ ^ q ∂activationSampleLaw n d p hp) =
      (1 - p.toReal + κ ^ q) / (activationSigma p a) ^ q := by
  let a := κ * p.toReal ^ (-(1 / q))
  change (∫ s, ‖activationNormalizedRow p a (s i)‖ ^ q ∂activationSampleLaw n d p hp) = _
  rw [show activationSampleLaw n d p hp = copyMeasure n (activationRowLaw d p hp) from rfl]
  rw [integral_copy_eval n (activationRowLaw d p hp) i
    (f := fun s : ActivationRowState d => ‖activationNormalizedRow p a s‖ ^ q)
    (measurable_of_finite _)]
  exact activationNormalizedRow_integral_rpow_envelope hd p hp hq hκ hp₀ hσ

/-- Rectangular factor for the Gaussian target with one common standard
normal and one independent standard normal per coordinate. -/
def activationGaussianFactor (d : ℕ) (p : ℝ≥0∞) (a : ℝ) :
    Matrix (Fin d) (Fin (d + 1)) ℝ :=
  fun j => Fin.cases (Real.sqrt ((1 - p.toReal) / activationVariance p a))
    (fun i => if i = j then Real.sqrt (p.toReal * a ^ 2 / activationVariance p a) else 0)

theorem activationGaussianFactor_mulVec {d : ℕ} (p : ℝ≥0∞) (a : ℝ)
    (z : Vector (d + 1)) (j : Fin d) :
    (activationGaussianFactor d p a).mulVec z j =
      Real.sqrt ((1 - p.toReal) / activationVariance p a) * z 0 +
        Real.sqrt (p.toReal * a ^ 2 / activationVariance p a) * z j.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [activationGaussianFactor, Fin.cases_zero, Fin.cases_succ, ite_mul, zero_mul]
  simp

private theorem activationGaussianFactor_gram {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (a : ℝ) (hσ : 0 < activationSigma p a) (j l : Fin d) :
    (activationGaussianFactor d p a * (activationGaussianFactor d p a).transpose) j l =
      if j = l then 1 else (1 - p.toReal) / activationVariance p a := by
  let v := activationVariance p a
  let c := Real.sqrt ((1 - p.toReal) / v)
  let b := Real.sqrt (p.toReal * a ^ 2 / v)
  have hv : 0 < v := Real.sqrt_pos.mp hσ
  have hP : p.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hc : c ^ 2 = (1 - p.toReal) / v := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hP) hv.le)
  have hb : b ^ 2 = p.toReal * a ^ 2 / v := Real.sq_sqrt (by positivity)
  have hFactor : (activationGaussianFactor d p a *
      (activationGaussianFactor d p a).transpose) j l =
      c ^ 2 + b * (if j = l then b else 0) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [activationGaussianFactor, Matrix.transpose_apply, Fin.cases_zero, Fin.cases_succ]
    change c * c + ∑ i : Fin d, (if i = j then b else 0) * (if i = l then b else 0) = _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← pow_two]
  rw [hFactor, hc]
  by_cases h : j = l
  · rw [if_pos h, ← pow_two, hb, ← add_div]
    change v / v = if j = l then 1 else _
    rw [if_pos h, div_self hv.ne']
  · simp [h, v]

/-- The actual population Gaussian law equals the independent common and
local normal representation in Appendix C.2. -/
theorem activationSample_gaussianTarget_eq {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) (a : ℝ) (hσ : 0 < activationSigma p a) :
    (activationSample_observations hn hd p hp a hσ).gaussianTarget =
      rectangularGaussianLaw (activationGaussianFactor d p a) := by
  let h := activationSample_observations hn hd p hp a hσ
  change gaussianLaw h.gaussianFactor = _
  symm
  apply rectangularGaussianLaw_eq_gaussianLaw
  rw [h.gaussianFactor_covariance]
  ext j l
  rw [activationGaussianFactor_gram p hp a hσ, activationSample_correlation hn hd p hp a hσ]

end

end ModerateDeviations
