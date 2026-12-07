import ModerateDeviations.SharpnessActivationRademacher
import ModerateDeviations.SharpnessRademacherTail
import ModerateDeviations.MaximumReduction
import RectangleCLTCompanion.NormalTailLog

/-!
# From conditional inactive tails to the sharpness sample tail

The activation sample law splits into the Bernoulli bits and the fair
signs. At a fixed activation count, a positive active column attains the
deterministic upper bound for the sampling maximum.
-/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The scalar inactive-sign tail at the shifted threshold in Appendix C.2. -/
def activationSamplingScalarTail (n k : ℕ) (x a : ℝ) : ℝ :=
  familyRademacherUpperTail (n - k)
    (x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / ((n - k : ℕ) : ℝ)) -
      (k : ℝ) * a / Real.sqrt ((n - k : ℕ) : ℝ))

/-- The exact probability that at least one column is positive on all
active rows, conditional on a count of `k`. -/
def activationPositiveColumnProbability (d k : ℕ) : ℝ :=
  1 - (1 - (1 / 2 : ℝ) ^ k) ^ d

/-- The self-normalized sampling maximum under the actual activation law. -/
def activationSamplingMaximum {n d : ℕ} (hd : 0 < d) (p : ℝ≥0∞) (a : ℝ)
    (s : Fin n → ActivationRowState d) : ℝ :=
  oneSidedMaximum hd (selfNormalizedSum (activationSampleRows p a) s)

private def samplingBitCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => b i = true).card

theorem activationSampleLaw_real_eq_bits_integral {n d : ℕ}
    (p : ℝ≥0∞) (hp : p ≤ 1) (E : Set (Fin n → ActivationRowState d)) :
    (activationSampleLaw n d p hp).real E =
      ∫ b, (copyMeasure n (activationPatternLaw (d + 1))).real
        {z | (fun i => (b i, z i)) ∈ E} ∂copyMeasure n (PMF.bernoulli p hp).toMeasure := by
  let ν := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let η := copyMeasure n (activationPatternLaw (d + 1))
  let split := fun s : Fin n → ActivationRowState d => (fun i => (s i).1, fun i => (s i).2)
  let F := {w : (Fin n → Bool) × (Fin n → Fin (d + 1) → Bool) |
    (fun i => (w.1 i, w.2 i)) ∈ E}
  have hMap : (activationSampleLaw n d p hp).map split = ν.prod η :=
    (measurePreserving_arrowProdEquivProdArrow Bool (Fin (d + 1) → Bool) (Fin n)
      (fun _ => (PMF.bernoulli p hp).toMeasure) (fun _ => activationPatternLaw (d + 1))).map_eq
  have hF : MeasurableSet F := (Set.toFinite F).measurableSet
  change (activationSampleLaw n d p hp).real (split ⁻¹' F) =
    ∫ b, (η (Prod.mk b ⁻¹' F)).toReal ∂ν
  rw [← map_measureReal_apply (measurable_of_finite split) hF, hMap, measureReal_def,
    Measure.prod_apply hF, integral_toReal (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]

private theorem activationSignSample_common_map (n d : ℕ) :
    (copyMeasure n (activationPatternLaw (d + 1))).map
      (fun z : Fin n → Fin (d + 1) → Bool => fun i => z i 0) = activationPatternLaw n := by
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  exact (measurePreserving_pi (fun _ : Fin n => activationPatternLaw (d + 1)) (fun _ => μ)
    (fun _ => ⟨measurable_pi_apply 0, map_copy_eval (d + 1) μ 0⟩)).map_eq

private theorem activationSignSample_tail_sandwich {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≤ 1) {a : ℝ} (ha : 0 ≤ a) (hσ : 0 < activationSigma p a)
    (x : ℝ) (b : Fin n → Bool) (hk : samplingBitCount b < n) :
    let k := samplingBitCount b
    let P := (copyMeasure n (activationPatternLaw (d + 1))).real
      {z | x < activationSamplingMaximum hd p a (fun i => (b i, z i))}
    activationSamplingScalarTail n k x a * activationPositiveColumnProbability d k ≤ P ∧
      P ≤ activationSamplingScalarTail n k x a := by
  let k := samplingBitCount b
  let m : ℝ := ((n - k : ℕ) : ℝ)
  let q := m + (k : ℝ) * a ^ 2
  let y := x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / m) - (k : ℝ) * a / Real.sqrt m
  let inactive := Finset.univ.filter (fun i => b i = false)
  let Z := fun z : Fin n → Fin (d + 1) → Bool => ∑ i ∈ inactive, activationSign (z i 0)
  let ν := copyMeasure n (activationPatternLaw (d + 1))
  let E := {z | y < (1 / Real.sqrt m) * Z z}
  let F := {z : Fin n → Fin (d + 1) → Bool | x < activationSamplingMaximum hd p a (fun i => (b i, z i))}
  let G := {z | y < (1 / Real.sqrt m) * Z z ∧
    ∃ j : Fin d, ∀ i, b i = true → z i j.succ = true}
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hmEq : m = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk.le
  have hQ : 0 < q := add_pos_of_pos_of_nonneg hm (by positivity)
  have hSqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hSqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hQ
  have hRoot : Real.sqrt q / Real.sqrt m = Real.sqrt (1 + (k : ℝ) * a ^ 2 / m) := by
    rw [← Real.sqrt_div hQ.le]
    change Real.sqrt ((m + (k : ℝ) * a ^ 2) / m) = _
    rw [add_div, div_self hm.ne']
  have hUpper : F ⊆ E := by
    intro z hz
    have h := activationSample_oneSidedMaximum_gt_imp_scalar hn hd p hp ha hσ
      (fun i => (b i, z i)) hk hz
    change x * Real.sqrt (1 + (k : ℝ) * a ^ 2 / ((n : ℝ) - (k : ℝ))) -
        (k : ℝ) * a / Real.sqrt ((n : ℝ) - (k : ℝ)) <
      Z z / Real.sqrt ((n : ℝ) - (k : ℝ)) at h
    rw [← hmEq] at h
    simpa only [E, Set.mem_setOf_eq, one_div_mul_eq_div] using h
  have hLower : G ⊆ F := by
    intro z hz
    have hz' : y < (1 / Real.sqrt m) * Z z := hz.1
    obtain ⟨j, hj⟩ := hz.2
    have hEq := activationSample_oneSidedMaximum_eq_of_positive_column hn hd p hp ha hσ
      (fun i => (b i, z i)) j hj
    change activationSamplingMaximum hd p a (fun i => (b i, z i)) =
      (Z z + (k : ℝ) * a) / Real.sqrt ((n : ℝ) - (k : ℝ) + (k : ℝ) * a ^ 2) at hEq
    rw [← hmEq] at hEq
    have hzLinear : x * Real.sqrt q - (k : ℝ) * a < Z z := by
      dsimp only [y] at hz'
      rw [one_div_mul_eq_div, ← hRoot, ← mul_div_assoc, ← sub_div,
        div_lt_div_iff_of_pos_right hSqm] at hz'
      exact hz'
    change x < activationSamplingMaximum hd p a (fun i => (b i, z i))
    rw [hEq]
    exact (lt_div_iff₀ hSqq).mpr (by linarith only [hzLinear])
  have hE : ν.real E = activationSamplingScalarTail n k x a := by
    let C := {z : Fin n → Bool | y < (1 / Real.sqrt m) *
      ∑ i ∈ inactive, activationSign (z i)}
    change ν.real ((fun z i => z i 0) ⁻¹' C) = _
    rw [← map_measureReal_apply (measurable_of_finite _) ((Set.toFinite C).measurableSet)]
    rw [show ν.map (fun z i => z i 0) = activationPatternLaw n from activationSignSample_common_map n d]
    exact activationPatternLaw_inactiveUpperTail b y
  have hG : ν.real G = activationSamplingScalarTail n k x a * activationPositiveColumnProbability d k :=
    activationSignSample_positive_and_inactiveUpperTail b y
  change activationSamplingScalarTail n k x a * activationPositiveColumnProbability d k ≤ ν.real F ∧
    ν.real F ≤ activationSamplingScalarTail n k x a
  exact ⟨hG ▸ measureReal_mono hLower, hE ▸ measureReal_mono hUpper⟩

/-- A uniform scalar upper bound and a uniform scalar lower bound weighted
by positive-column occupancy transfer to the sample tail on any set of
activation counts. Both probability bounds use the actual count law. -/
theorem activationSample_tail_on_counts_sandwich {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (p : ℝ≥0∞) (hp : p ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < activationSigma p a) (x : ℝ) (counts : Set ℕ)
    (hCounts : ∀ k ∈ counts, k < n) {lo hi : ℝ}
    (hLo : ∀ k ∈ counts, lo ≤ activationSamplingScalarTail n k x a * activationPositiveColumnProbability d k)
    (hHi : ∀ k ∈ counts, activationSamplingScalarTail n k x a ≤ hi) :
    let ν := activationSampleLaw n d p hp
    let w := ν.real {s | activationSampleCount s ∈ counts}
    let P := ν.real {s | activationSampleCount s ∈ counts ∧ x < activationSamplingMaximum hd p a s}
    w * lo ≤ P ∧ P ≤ w * hi := by
  let μ := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let ν := activationSampleLaw n d p hp
  let η := copyMeasure n (activationPatternLaw (d + 1))
  let A := {b : Fin n → Bool | samplingBitCount b ∈ counts}
  let E := {s : Fin n → ActivationRowState d |
    activationSampleCount s ∈ counts ∧ x < activationSamplingMaximum hd p a s}
  let f := fun b : Fin n → Bool => η.real {z | (fun i => (b i, z i)) ∈ E}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hW : ν.real {s | activationSampleCount s ∈ counts} = μ.real A := by
    change ν.real ((fun s i => (s i).1) ⁻¹' A) = _
    rw [← map_measureReal_apply (measurable_of_finite _) hA, activationSampleLaw_map_indicators]
  have hP : ν.real E = ∫ b, f b ∂μ := activationSampleLaw_real_eq_bits_integral p hp E
  have hBounds (b : Fin n → Bool) :
      A.indicator (fun _ => lo) b ≤ f b ∧ f b ≤ A.indicator (fun _ => hi) b := by
    by_cases hb : b ∈ A
    · simp only [Set.indicator_of_mem hb, f]
      have hSet : {z : Fin n → Fin (d + 1) → Bool | (fun i => (b i, z i)) ∈ E} =
          {z : Fin n → Fin (d + 1) → Bool | x < activationSamplingMaximum hd p a (fun i => (b i, z i))} := by
        ext z
        change (b ∈ A ∧ _) ↔ _
        simp only [hb, true_and, Set.mem_setOf_eq]
      rw [hSet]
      obtain ⟨hlo, hhi⟩ := activationSignSample_tail_sandwich hn hd p hp ha hσ x b
        (hCounts _ hb)
      exact ⟨(hLo _ hb).trans hlo, hhi.trans (hHi _ hb)⟩
    · have hSet : {z : Fin n → Fin (d + 1) → Bool | (fun i => (b i, z i)) ∈ E} = ∅ := by
        ext z
        change (b ∈ A ∧ _) ↔ False
        simp only [hb, false_and]
      simp only [Set.indicator_of_not_mem hb, f, hSet, measureReal_empty, le_refl, and_self]
  change (ν.real {s | activationSampleCount s ∈ counts}) * lo ≤ ν.real E ∧
    ν.real E ≤ (ν.real {s | activationSampleCount s ∈ counts}) * hi
  rw [hW, hP]
  constructor
  · rw [← smul_eq_mul, ← integral_indicator_const lo hA]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun b => (hBounds b).1
  · rw [← smul_eq_mul, ← integral_indicator_const hi hA]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun b => (hBounds b).2

/-- At an individual count, the weight of the two bounds is its exact
binomial mass. Counts with zero probability need no special treatment. -/
theorem activationSample_tail_at_count_sandwich {n d k : ℕ}
    (hk : k < n) (hd : 0 < d) (p : ℝ≥0∞) (hp : p ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < activationSigma p a) (x : ℝ) :
    let w := (n.choose k : ℝ) * p.toReal ^ k * (1 - p.toReal) ^ (n - k)
    let P := (activationSampleLaw n d p hp).real
      {s | activationSampleCount s = k ∧ x < activationSamplingMaximum hd p a s}
    w * (activationSamplingScalarTail n k x a * activationPositiveColumnProbability d k) ≤ P ∧
      P ≤ w * activationSamplingScalarTail n k x a := by
  have h := activationSample_tail_on_counts_sandwich (Nat.zero_lt_of_lt hk) hd p hp ha hσ x {k}
    (fun j hj => by simpa only [Set.mem_singleton_iff.mp hj] using hk)
    (fun j hj => by rw [Set.mem_singleton_iff.mp hj])
    (fun j hj => by rw [Set.mem_singleton_iff.mp hj])
  simp only [Set.mem_singleton_iff] at h
  rw [activationSampleCount_probability p hp k] at h
  exact h

private def samplingPositiveColumnFailureBound (L : ℝ) : ℝ :=
  Real.exp (-(Real.exp ((1 / 10 : ℝ) * L) / 2))

private theorem samplingPositiveColumnProbability_lower {L : ℝ} (hL : 1 ≤ L) {k : ℕ}
    (hk : (k : ℝ) ≤ (11 / 10 : ℝ) * L) :
    1 - samplingPositiveColumnFailureBound L ≤
      activationPositiveColumnProbability ⌊Real.exp L⌋₊ k := by
  let d := ⌊Real.exp L⌋₊
  have hLog : (11 / 10 : ℝ) * Real.log 2 ≤ 9 / 10 := by
    linarith only [Real.log_two_lt_d9]
  have hK : (k : ℝ) * Real.log 2 ≤ (9 / 10 : ℝ) * L := by
    calc
      _ ≤ ((11 / 10 : ℝ) * L) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num))
      _ = ((11 / 10 : ℝ) * Real.log 2) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLog (by linarith only [hL])
  have hPow : (1 / 2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2)) := by
    rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hFloor : Real.exp L / 2 ≤ (d : ℝ) := by
    have hExp₂ : 2 ≤ Real.exp L := by linarith only [Real.add_one_le_exp L, hL]
    exact (by change Real.exp L / 2 ≤ (⌊Real.exp L⌋₊ : ℝ)
              linarith only [Nat.lt_floor_add_one (Real.exp L), hExp₂])
  have hProduct : Real.exp ((1 / 10 : ℝ) * L) / 2 ≤ (d : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [hPow]
    calc
      _ = (Real.exp L * Real.exp (-((9 / 10 : ℝ) * L))) / 2 := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = (Real.exp L / 2) * Real.exp (-((9 / 10 : ℝ) * L)) := by ring
      _ ≤ _ := mul_le_mul hFloor (Real.exp_le_exp.mpr (neg_le_neg hK))
        (Real.exp_nonneg _) (Nat.cast_nonneg _)
  let P := (1 / 2 : ℝ) ^ k
  have hP₁ : P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hMiss : (1 - P) ^ d ≤ Real.exp (-(d : ℝ) * P) := by
    calc
      _ ≤ (Real.exp (-P)) ^ d := pow_le_pow_left₀ (sub_nonneg.mpr hP₁)
        (by linarith only [Real.add_one_le_exp (-P)]) d
      _ = _ := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]
  apply sub_le_sub_left _ 1
  refine hMiss.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul]
  exact neg_le_neg hProduct

private theorem samplingPositiveColumnFailureBound_tendsto :
    Tendsto samplingPositiveColumnFailureBound atTop (𝓝 0) := by
  have hExp : Tendsto (fun L : ℝ => Real.exp ((1 / 10 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 10)).mpr tendsto_id)
  have hHalf : Tendsto (fun L : ℝ => Real.exp ((1 / 10 : ℝ) * L) / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mpr hExp
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hHalf

/-- Activation counts above four times their mean are negligible relative
to the Gaussian tail at the square root of the mean. -/
theorem activationSample_discardedCount_relative_tendsto {p : ℕ → ℝ≥0∞} {L : ℕ → ℝ}
    (hp : ∀ n, p n ≤ 1) (hL : Tendsto L atTop atTop)
    (hMean : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n) (d : ℕ → ℕ) :
    Tendsto (fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
      {s | 4 * L n < (activationSampleCount s : ℝ)} / standardNormalUpperTail (Real.sqrt (L n)))
      atTop (𝓝 0) := by
  have hX : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hL
  have hLog := tendsto_log_standardNormalUpperTail_div_sq.comp hX
  have hLow : ∀ᶠ n in atTop, Real.exp (-(L n)) ≤ standardNormalUpperTail (Real.sqrt (L n)) := by
    filter_upwards [hLog.eventually (eventually_gt_nhds
      (show (-1 : ℝ) < -1 / 2 by norm_num)), hL.eventually_gt_atTop 0] with n hn hLn
    change -1 < Real.log (standardNormalUpperTail (Real.sqrt (L n))) / (Real.sqrt (L n)) ^ 2 at hn
    rw [Real.sq_sqrt hLn.le] at hn
    apply (Real.le_log_iff_exp_le (standardNormalUpperTail_pos _)).mp
    have h := (lt_div_iff₀ hLn).mp hn
    linarith only [h]
  have hC : 2 ≤ 4 * Real.log 4 - 3 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith only [Real.log_two_gt_d9]
  apply squeeze_zero' (g := fun n => Real.exp (-(L n)))
  · exact Eventually.of_forall fun _ => div_nonneg measureReal_nonneg (standardNormalUpperTail_pos _).le
  · filter_upwards [hLow, hMean, hL.eventually_gt_atTop 0] with n hLow hMean hLn
    have hUpper := activationSampleCount_chernoff_le (n := n) (d := d n) (p n) (hp n)
      (show (1 : ℝ) ≤ 4 by norm_num)
    rw [hMean] at hUpper
    have hP : (activationSampleLaw n (d n) (p n) (hp n)).real
        {s | 4 * L n < (activationSampleCount s : ℝ)} ≤ Real.exp (-(2 * L n)) :=
      (measureReal_mono (fun s hs => show 4 * L n ≤ (activationSampleCount s : ℝ) from
        (show 4 * L n < (activationSampleCount s : ℝ) from hs).le)).trans (hUpper.trans
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hC hLn.le])))
    calc
      _ ≤ Real.exp (-(2 * L n)) / Real.exp (-(L n)) :=
        div_le_div₀ (Real.exp_nonneg _) hP (Real.exp_pos _) hLow
      _ = Real.exp (-(L n)) := by rw [← Real.exp_sub]; congr 1; ring
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hL

private theorem activationPositiveColumnProbability_nonneg (d k : ℕ) :
    0 ≤ activationPositiveColumnProbability d k := by
  have hP : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hP) (sub_le_self 1 (by positivity)))

/-- The large activation-count event stays negligible under a smaller
threshold, since the scalar normal tail is decreasing. -/
theorem activationSample_discardedCount_relative_tendsto_threshold {p : ℕ → ℝ≥0∞} {L level : ℕ → ℝ}
    (hp : ∀ n, p n ≤ 1) (hL : Tendsto L atTop atTop)
    (hMean : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n) (d : ℕ → ℕ)
    (hCut : ∀ᶠ n in atTop, level n ≤ Real.sqrt (L n)) :
    Tendsto (fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
      {s | 4 * L n < (activationSampleCount s : ℝ)} / standardNormalUpperTail (level n))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (activationSample_discardedCount_relative_tendsto hp hL hMean d)
  · exact Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg (standardNormalUpperTail_pos _).le
  · filter_upwards [hCut] with n hn
    have hMono : standardNormalUpperTail (Real.sqrt (L n)) ≤ standardNormalUpperTail (level n) :=
      measureReal_mono (Set.Ioi_subset_Ioi hn)
    exact div_le_div_of_nonneg_left measureReal_nonneg (standardNormalUpperTail_pos _) hMono

/-- Averaging the inactive scalar comparison over the activation count
gives the sampling tail limit in Appendix C.2. The uniform approximation
is required only up to four times the mean activation count. -/
theorem activationSamplingTail_ratio_tendsto_of_uniform_threshold
    {p : ℕ → ℝ≥0∞} {L a level : ℕ → ℝ} {κ : ℝ}
    (hp : ∀ n, p n ≤ 1) (hκ : 0 ≤ κ) (hL : Tendsto L atTop atTop)
    (hMean : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n)
    (hSize : ∀ᶠ n : ℕ in atTop, 8 * L n ≤ (n : ℝ))
    (hA : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < activationSigma (p n) (a n))
    (hCut : ∀ᶠ n in atTop, level n ≤ Real.sqrt (L n))
    (hScalar : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |activationSamplingScalarTail n k (level n) (a n) /
        standardNormalUpperTail (level n) - Real.exp (κ * (k : ℝ) / L n)| ≤ ε) :
    let d := fun n => ⌊Real.exp (L n)⌋₊
    Tendsto (fun n => maximumExit .oneSided (activationSampleLaw n (d n) (p n) (hp n))
      (selfNormalizedSum (activationSampleRows (p n) (a n))) (level n) /
        standardNormalUpperTail (level n)) atTop (𝓝 (Real.exp κ)) := by
  let d := fun n => ⌊Real.exp (L n)⌋₊
  let V := Real.exp κ
  let C := Real.exp (4 * κ) + 1
  have hV : 1 ≤ V := Real.one_le_exp_iff.mpr hκ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMeanTop : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop atTop :=
    hL.congr' (hMean.mono fun _ h => h.symm)
  have hOcc := samplingPositiveColumnFailureBound_tendsto.comp hL
  have hOver := activationSample_discardedCount_relative_tendsto_threshold hp hL hMean d hCut
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (1 / 2 : ℝ) (ε / (8 * (V + C + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδw : (4 * (V + C + 1)) * δ ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (V + C + 1))).mp
      (show δ ≤ ε / (8 * (V + C + 1)) from min_le_right _ _)
    calc
      _ = (δ * (8 * (V + C + 1))) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
  have hδlow : (2 * V + 2) * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hV, hC]) hδ.le).trans hδw
  have hδhigh : (C + 3) * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hV, hC]) hδ.le).trans hδw
  have hCont : ContinuousAt (fun z : ℝ => Real.exp (κ * z)) 1 := by fun_prop
  obtain ⟨ρ₀, hρ₀, hClose⟩ := Metric.continuousAt_iff.mp hCont δ hδ
  let ρ := min ρ₀ (1 / 10 : ℝ)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρsmall : ρ ≤ 1 / 10 := min_le_right _ _
  have hBad := (activationSampleCount_relative_tendsto (d := d) hp hMeanTop hρ).eventually_le_const hδ
  filter_upwards [hL.eventually_ge_atTop 1, hMean, hSize, hA, hScalar δ hδ,
    hBad, hOcc.eventually_le_const hδ, hOver.eventually_le_const hδ]
      with n hLn hM hSizeN haN hSN hBadN hOccN hOverN
  let x := level n
  let Φ := standardNormalUpperTail x
  let ν := activationSampleLaw n (d n) (p n) (hp n)
  have hL₀ : 0 < L n := zero_lt_one.trans_le hLn
  have hΦ : 0 < Φ := standardNormalUpperTail_pos x
  have hnR : (0 : ℝ) < n := by linarith only [hLn, hSizeN]
  have hn : 0 < n := Nat.cast_pos.mp hnR
  have hd : 0 < d n := by
    change 1 ≤ ⌊Real.exp (L n)⌋₊
    apply (Nat.le_floor_iff (Real.exp_nonneg _)).mpr
    simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hL₀.le
  let near := {k : ℕ | |(k : ℝ) / L n - 1| < ρ}
  let mid := {k : ℕ | (k : ℝ) ≤ 4 * L n ∧ k ∉ near}
  let T := {s : Fin n → ActivationRowState (d n) | x < activationSamplingMaximum hd (p n) (a n) s}
  let N := {s : Fin n → ActivationRowState (d n) | activationSampleCount s ∈ near}
  let M := {s : Fin n → ActivationRowState (d n) | activationSampleCount s ∈ mid}
  let O := {s : Fin n → ActivationRowState (d n) | 4 * L n < (activationSampleCount s : ℝ)}
  have hNearSmall (k : ℕ) (hk : k ∈ near) : (k : ℝ) ≤ (11 / 10 : ℝ) * L n := by
    have hk' : (k : ℝ) / L n - 1 < ρ := (abs_lt.mp hk).2
    apply (div_le_iff₀ hL₀).mp
    linarith only [hk', hρsmall]
  have hNearBudget (k : ℕ) (hk : k ∈ near) : (k : ℝ) ≤ 4 * L n := by
    linarith only [hNearSmall k hk, hL₀.le]
  have hCountN (k : ℕ) (hk : (k : ℝ) ≤ 4 * L n) : k < n := by
    exact_mod_cast (show (k : ℝ) < n by linarith only [hk, hL₀, hSizeN])
  have hNearTail (k : ℕ) (hk : k ∈ near) :
      |activationSamplingScalarTail n k x (a n) / Φ - V| ≤ 2 * δ := by
    have hRat : dist ((k : ℝ) / L n) 1 < ρ₀ :=
      lt_of_lt_of_le (by simpa only [Real.dist_eq] using hk) (min_le_left _ _)
    have hExpDiff : |Real.exp (κ * (k : ℝ) / L n) - V| ≤ δ := by
      have hh := (hClose hRat).le
      simpa only [Real.dist_eq, mul_one, mul_div_assoc, V] using hh
    calc
      _ ≤ |activationSamplingScalarTail n k x (a n) / Φ - Real.exp (κ * (k : ℝ) / L n)| +
          |Real.exp (κ * (k : ℝ) / L n) - V| := abs_sub_le _ _ _
      _ ≤ 2 * δ := by linarith only [hSN k (hNearBudget k hk), hExpDiff]
  have hNearLo (k : ℕ) (hk : k ∈ near) :
      (V - 2 * δ) * (1 - δ) * Φ ≤
        activationSamplingScalarTail n k x (a n) * activationPositiveColumnProbability (d n) k := by
    have hLo : (V - 2 * δ) * Φ ≤ activationSamplingScalarTail n k x (a n) :=
      (le_div_iff₀ hΦ).mp (by linarith only [(abs_le.mp (hNearTail k hk)).1])
    have hSuccess : 1 - δ ≤ activationPositiveColumnProbability (d n) k := by
      apply le_trans _ (samplingPositiveColumnProbability_lower hLn (hNearSmall k hk))
      exact sub_le_sub_left hOccN _
    calc
      _ = ((V - 2 * δ) * Φ) * (1 - δ) := by ring
      _ ≤ _ := mul_le_mul hLo hSuccess (by linarith only [hδhalf])
        (show 0 ≤ activationSamplingScalarTail n k x (a n) from measureReal_nonneg)
  have hNearHi (k : ℕ) (hk : k ∈ near) :
      activationSamplingScalarTail n k x (a n) ≤ (V + 2 * δ) * Φ :=
    (div_le_iff₀ hΦ).mp (by linarith only [(abs_le.mp (hNearTail k hk)).2])
  have hMidHi (k : ℕ) (hk : k ∈ mid) : activationSamplingScalarTail n k x (a n) ≤ C * Φ := by
    have hRatio : (k : ℝ) / L n ≤ 4 := (div_le_iff₀ hL₀).mpr hk.1
    have hExp : Real.exp (κ * (k : ℝ) / L n) ≤ Real.exp (4 * κ) := by
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hRatio hκ
    apply (div_le_iff₀ hΦ).mp
    dsimp only [C]
    linarith only [(abs_le.mp (hSN k hk.1)).2, hExp, hδhalf]
  have hNear := activationSample_tail_on_counts_sandwich hn hd (p n) (hp n)
    haN.1 haN.2 x near (fun k hk => hCountN k (hNearBudget k hk)) hNearLo hNearHi
  have hMid := activationSample_tail_on_counts_sandwich hn hd (p n) (hp n)
    haN.1 haN.2 x mid (fun k hk => hCountN k hk.1) (lo := 0)
    (fun _ _ => mul_nonneg measureReal_nonneg (activationPositiveColumnProbability_nonneg _ _)) hMidHi
  have hBadSet : Nᶜ =
      {s : Fin n → ActivationRowState (d n) | ρ ≤ |(activationSampleCount s : ℝ) / L n - 1|} := by
    ext s
    simp [N, near]
  have hBadMass : ν.real Nᶜ ≤ δ := by
    rw [hBadSet]
    rw [hM] at hBadN
    exact hBadN
  have hNearMass : 1 - δ ≤ ν.real N := by
    rw [measureReal_compl ((Set.toFinite N).measurableSet), measureReal_univ_eq_one] at hBadMass
    linarith only [hBadMass]
  have hMidMass : ν.real M ≤ δ :=
    (measureReal_mono (show M ⊆ Nᶜ from fun _ hs => hs.2)).trans hBadMass
  have hLBound : (V - 2 * δ) * (1 - δ) ^ 2 ≤ ν.real T / Φ := by
    have hL₁ : (1 - δ) * ((V - 2 * δ) * (1 - δ) * Φ) ≤ ν.real (T ∩ N) := by
      exact (mul_le_mul_of_nonneg_right hNearMass (by
        have hVδ : 0 ≤ V - 2 * δ := by linarith only [hV, hδhalf]
        have hOneδ : 0 ≤ 1 - δ := by linarith only [hδhalf]
        positivity)).trans (by
          simpa only [T, N, Set.inter_comm, Set.setOf_and] using hNear.1)
    apply (le_div_iff₀ hΦ).mpr
    calc
      _ = (1 - δ) * ((V - 2 * δ) * (1 - δ) * Φ) := by ring
      _ ≤ _ := hL₁.trans (measureReal_mono Set.inter_subset_left)
  have hUBound : ν.real T / Φ ≤ V + (C + 3) * δ := by
    have hNearUpper : ν.real (T ∩ N) ≤ (V + 2 * δ) * Φ :=
      (show ν.real (T ∩ N) ≤ ν.real N * ((V + 2 * δ) * Φ) by
        simpa only [T, N, Set.inter_comm, Set.setOf_and] using hNear.2).trans
        (mul_le_of_le_one_left (by positivity) measureReal_le_one)
    have hMidUpper : ν.real (T ∩ M) ≤ δ * (C * Φ) :=
      (show ν.real (T ∩ M) ≤ ν.real M * (C * Φ) by
        simpa only [T, M, Set.inter_comm, Set.setOf_and] using hMid.2).trans
        (mul_le_mul_of_nonneg_right hMidMass (mul_nonneg hC hΦ.le))
    have hOverUpper : ν.real O ≤ δ * Φ := (div_le_iff₀ hΦ).mp hOverN
    have hSplit : T ⊆ (T ∩ N) ∪ ((T ∩ M) ∪ O) := by
      intro s hs
      by_cases hNear : s ∈ N
      · exact Or.inl ⟨hs, hNear⟩
      · right
        by_cases hBudget : (activationSampleCount s : ℝ) ≤ 4 * L n
        · exact Or.inl ⟨hs, hBudget, hNear⟩
        · exact Or.inr (lt_of_not_ge hBudget)
    apply (div_le_iff₀ hΦ).mpr
    calc
      _ ≤ ν.real (T ∩ N) + (ν.real (T ∩ M) + ν.real O) :=
        (measureReal_mono hSplit).trans ((measureReal_union_le _ _).trans
          (add_le_add_left (measureReal_union_le _ _) _))
      _ ≤ (V + 2 * δ) * Φ + (δ * (C * Φ) + δ * Φ) :=
        add_le_add hNearUpper (add_le_add hMidUpper hOverUpper)
      _ = _ := by ring
  have hPoly : (V - 2 * δ) * (1 - 2 * δ) ≤ (V - 2 * δ) * (1 - δ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg δ])
      (by linarith only [hV, hδhalf])
  have hLerr : V - ν.real T / Φ ≤ ε / 2 := by
    calc
      _ ≤ (2 * V + 2) * δ := by nlinarith only [hPoly.trans hLBound, sq_nonneg δ]
      _ ≤ _ := hδlow
  have hUerr : ν.real T / Φ - V ≤ ε / 2 := by
    linarith only [hUBound, hδhigh]
  change dist (maximumExit .oneSided ν (selfNormalizedSum (activationSampleRows (p n) (a n))) x / Φ)
    V < ε
  rw [maximumExit_eq_tail .oneSided hd, Real.dist_eq]
  change |ν.real T / Φ - V| < ε
  exact abs_lt.mpr ⟨by linarith only [hLerr, hε], by linarith only [hUerr, hε]⟩

/-- The sampling tail at the square root of the mean activation count. -/
theorem activationSamplingTail_ratio_tendsto_of_uniform
    {p : ℕ → ℝ≥0∞} {L a : ℕ → ℝ} {κ : ℝ}
    (hp : ∀ n, p n ≤ 1) (hκ : 0 ≤ κ) (hL : Tendsto L atTop atTop)
    (hMean : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n).toReal = L n)
    (hSize : ∀ᶠ n : ℕ in atTop, 8 * L n ≤ (n : ℝ))
    (hA : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < activationSigma (p n) (a n))
    (hScalar : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ, (k : ℝ) ≤ 4 * L n →
      |activationSamplingScalarTail n k (Real.sqrt (L n)) (a n) /
        standardNormalUpperTail (Real.sqrt (L n)) - Real.exp (κ * (k : ℝ) / L n)| ≤ ε) :
    let d := fun n => ⌊Real.exp (L n)⌋₊
    Tendsto (fun n => maximumExit .oneSided (activationSampleLaw n (d n) (p n) (hp n))
      (selfNormalizedSum (activationSampleRows (p n) (a n))) (Real.sqrt (L n)) /
        standardNormalUpperTail (Real.sqrt (L n))) atTop (𝓝 (Real.exp κ)) := by
  exact activationSamplingTail_ratio_tendsto_of_uniform_threshold hp hκ hL hMean hSize hA
    (Eventually.of_forall fun _ => le_rfl) hScalar

private theorem samplingPowerScale_size {β : ℝ} (hβ : β < 1) :
    ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) ^ β ≤ (n : ℝ) := by
  have hPow := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hPow.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
    eventually_gt_atTop (0 : ℕ)] with n hBound hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hShift : (n : ℝ) ^ (-(1 - β)) = (n : ℝ) ^ β / n := by
    rw [show -(1 - β) = β - 1 by ring, Real.rpow_sub hn₀, Real.rpow_one]
  change (n : ℝ) ^ (-(1 - β)) ≤ 1 / 8 at hBound
  rw [hShift, div_le_iff₀ hn₀] at hBound
  linarith only [hBound]

/-- For the finite-moment sharpness example, the actual self-normalized
sampling tail has ratio `exp κ` to the scalar Gaussian tail. -/
theorem activationSharpness_sampling_ratio_tendsto {q κ : ℝ} (hq : 2 < q) (hκ : 0 ≤ κ) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let d := fun n => ⌊Real.exp (L n)⌋₊
    let p := fun n => activationSharpnessProbability n q
    let a := fun n => κ * (p n).toReal ^ (-(1 / q))
    Tendsto (fun n => maximumExit .oneSided
      (activationSampleLaw n (d n) (p n) (activationSharpnessProbability_le_one hq n))
      (selfNormalizedSum (activationSampleRows (p n) (a n))) (Real.sqrt (L n)) /
        standardNormalUpperTail (Real.sqrt (L n))) atTop (𝓝 (Real.exp κ)) := by
  intro L d p a
  have hDen : 0 < 3 * q - 2 := by linarith only [hq]
  have hβ : 0 < activationSharpnessExponent q := div_pos (sub_pos.mpr hq) hDen
  have hβ₁ : activationSharpnessExponent q < 1 :=
    (div_lt_one hDen).mpr (by linarith only [hq])
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  apply activationSamplingTail_ratio_tendsto_of_uniform (activationSharpnessProbability_le_one hq) hκ hL
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
    change (n : ℝ) * (activationSharpnessProbability n q).toReal = (n : ℝ) ^ activationSharpnessExponent q
    rw [activationSharpnessProbability_eq_quotient hn]
    field_simp [hn₀]
  · exact samplingPowerScale_size hβ₁
  · filter_upwards [(activationSharpnessProbability_tendsto_zero hq).eventually_lt_const zero_lt_one]
      with n hn
    have hpTop : p n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (activationSharpnessProbability_le_one hq n)
    have hp : p n < 1 := (ENNReal.toReal_lt_toReal hpTop ENNReal.one_ne_top).mp
      (by simpa only [ENNReal.toReal_one] using hn)
    exact ⟨mul_nonneg hκ (Real.rpow_nonneg ENNReal.toReal_nonneg _), activationSigma_pos hp _⟩
  · intro ε hε
    exact eventually_activationSharpness_retained_tail_ratio hq hκ hε

/-- The bounded symmetric sharpness example has sampling tail ratio `e`
at the boundary threshold `n^(1/6)`. -/
theorem activationBounded_sampling_ratio_tendsto :
    let L := fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)
    let d := fun n => ⌊Real.exp (L n)⌋₊
    let p := fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (-(2 / 3 : ℝ)))
    ∃ hp : ∀ n, p n ≤ 1,
      Tendsto (fun n => maximumExit .oneSided (activationSampleLaw n (d n) (p n) (hp n))
        (selfNormalizedSum (activationSampleRows (p n) 1)) (Real.sqrt (L n)) /
          standardNormalUpperTail (Real.sqrt (L n))) atTop (𝓝 (Real.exp 1)) := by
  intro L d p
  have hp (n : ℕ) : p n ≤ 1 := by
    change ENNReal.ofReal ((n : ℝ) ^ (-(2 / 3 : ℝ))) ≤ 1
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (show -(2 / 3 : ℝ) ≠ 0 by norm_num)]
    · have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← Real.rpow_zero (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  refine ⟨hp, ?_⟩
  have hL : Tendsto L atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp tendsto_natCast_atTop_atTop
  apply activationSamplingTail_ratio_tendsto_of_uniform hp zero_le_one hL
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change (n : ℝ) * (ENNReal.ofReal ((n : ℝ) ^ (-(2 / 3 : ℝ)))).toReal = (n : ℝ) ^ (1 / 3 : ℝ)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn₀.le _)]
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  · exact samplingPowerScale_size (show (1 / 3 : ℝ) < 1 by norm_num)
  · apply Eventually.of_forall
    intro n
    refine ⟨zero_le_one, ?_⟩
    unfold activationSigma activationVariance
    simp
  · intro ε hε
    simpa only [one_mul] using eventually_activationBounded_retained_tail_ratio hε

/-- In the sub-Weibull sharpness example the sampling tail still has
ratio `exp κ` to the scalar normal tail. The probability is capped at
one half for the finitely many indices before the asymptotic regime. -/
theorem activationWeibull_sampling_ratio_tendsto {γ κ : ℝ} (hγ : 1 ≤ γ) (hκ : 0 ≤ κ) :
    let L := fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ) ^ (2 / γ)) ^ (1 / 3 : ℝ)
    let d := fun n => ⌊Real.exp (L n)⌋₊
    let p := fun n : ℕ => ENNReal.ofReal (min (L n / (n : ℝ)) (1 / 2))
    let a := fun n : ℕ => κ * Real.log (n : ℝ) ^ (1 / γ)
    ∃ hp : ∀ n, p n ≤ 1,
      Tendsto (fun n => maximumExit .oneSided (activationSampleLaw n (d n) (p n) (hp n))
        (selfNormalizedSum (activationSampleRows (p n) (a n))) (Real.sqrt (L n)) /
          standardNormalUpperTail (Real.sqrt (L n))) atTop (𝓝 (Real.exp κ)) := by
  intro L d p a
  let D := fun n : ℕ => Real.log (n : ℝ) ^ (2 / γ)
  have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
  have hExp : 0 ≤ 2 / γ := by positivity
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1 : ℝ)
  have hD : ∀ᶠ n in atTop, 1 ≤ D n := hLog.mono fun _ h => Real.one_le_rpow h hExp
  have hDiv : Tendsto (fun n => D n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [D, Function.comp_apply, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (2 / γ) (s := 1) zero_lt_one).comp_tendsto hNat).tendsto_div_nhds_zero
  have hPos : ∀ᶠ n : ℕ in atTop, D n / (n : ℝ) ∈ Set.Ioi 0 := by
    filter_upwards [hD, eventually_gt_atTop (0 : ℕ)] with n hd hn
    exact div_pos (zero_lt_one.trans_le hd) (Nat.cast_pos.mpr hn)
  have hBase : Tendsto (fun n : ℕ => (n : ℝ) / D n) atTop atTop := by
    have hWithin : Tendsto (fun n => D n / (n : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hDiv, hPos⟩
    exact (tendsto_inv_nhdsGT_zero.comp hWithin).congr (fun _ => inv_div _ _)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hBase
  have hSize : ∀ᶠ n : ℕ in atTop, 8 * L n ≤ (n : ℝ) := by
    filter_upwards [hD, samplingPowerScale_size (show (1 / 3 : ℝ) < 1 by norm_num)] with n hn hN
    have hLBound : L n ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hn))
        (div_le_self (Nat.cast_nonneg n) hn) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hLBound (by norm_num)).trans hN
  have hpHalf (n : ℕ) : p n ≤ ENNReal.ofReal (1 / 2) :=
    ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hpStrict (n : ℕ) : p n < 1 :=
    (hpHalf n).trans_lt (by norm_num [ENNReal.ofReal_div_of_pos])
  refine ⟨fun n => (hpStrict n).le, ?_⟩
  refine activationSamplingTail_ratio_tendsto_of_uniform (fun n => (hpStrict n).le) hκ hL ?_ hSize ?_ ?_
  · filter_upwards [hSize, hL.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hSn hLn hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hSmall : L n / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn₀).mpr (by linarith only [hSn, hLn])
    change (n : ℝ) * (ENNReal.ofReal (min (L n / (n : ℝ)) (1 / 2))).toReal = L n
    rw [min_eq_left hSmall, ENNReal.toReal_ofReal (div_nonneg hLn.le hn₀.le)]
    field_simp [hn₀.ne']
  · filter_upwards [hLog] with n hn
    exact ⟨mul_nonneg hκ (Real.rpow_nonneg (zero_le_one.trans hn) _), activationSigma_pos (hpStrict n) _⟩
  · intro ε hε
    exact eventually_activationWeibull_retained_tail_ratio hγ hκ hε

end

end ModerateDeviations
