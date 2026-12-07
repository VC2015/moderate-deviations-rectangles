import ModerateDeviations.SharpnessActivationAsymptotic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Variance

/-!
# The active rows and patterns in the sharpness sample

The Bernoulli count concentrates around its mean under the actual sample law.
-/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

noncomputable section

private def activationIndicator {d : ℕ} (s : ActivationRowState d) : ℝ :=
  if s.1 = true then 1 else 0

private theorem activationIndicator_mean {d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) :
    (∫ s : ActivationRowState d, activationIndicator s ∂activationRowLaw d p hp) = p.toReal := by
  let A := {t : ActivationRowState d | t.1 = true}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hEq : activationIndicator = A.indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs : s.1 = true
    · simp [activationIndicator, A, hs]
    · simp [activationIndicator, A, hs]
  rw [hEq, integral_indicator hA]
  simpa using activationRowLaw_indicator_probability d p hp

/-- The activation count has mean `n p` under the independent sample law. -/
theorem activationSampleCount_mean {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) :
    (∫ s : Fin n → ActivationRowState d, (activationSampleCount s : ℝ)
      ∂activationSampleLaw n d p hp) = (n : ℝ) * p.toReal := by
  have hEq (s : Fin n → ActivationRowState d) :
      (activationSampleCount s : ℝ) = ∑ i, activationIndicator (s i) := by
    simp only [activationSampleCount, Finset.natCast_card_filter, activationIndicator]
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [show ∀ i : Fin n,
    (∫ s, activationIndicator (s i) ∂activationSampleLaw n d p hp) = p.toReal from
      fun i => (integral_copy_eval n (activationRowLaw d p hp) i
        (measurable_of_finite activationIndicator)).trans (activationIndicator_mean p hp)]
  simp

/-- The activation count has the binomial variance under the sample law. -/
theorem activationSampleCount_variance {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1) :
    variance (fun s : Fin n → ActivationRowState d => (activationSampleCount s : ℝ))
      (activationSampleLaw n d p hp) = (n : ℝ) * p.toReal * (1 - p.toReal) := by
  let ν := activationSampleLaw n d p hp
  let I : Fin n → (Fin n → ActivationRowState d) → ℝ := fun i s => activationIndicator (s i)
  have hI (i : Fin n) : MemLp (I i) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr Integrable.of_finite
  have hIndep : iIndepFun I ν :=
    (iIndepFun_copy_eval n (activationRowLaw d p hp)).comp
      (fun _ => activationIndicator) (fun _ => measurable_of_finite _)
  have hMean (i : Fin n) : ∫ s, I i s ∂ν = p.toReal :=
    (integral_copy_eval n (activationRowLaw d p hp) i
      (measurable_of_finite activationIndicator)).trans (activationIndicator_mean p hp)
  have hVar (i : Fin n) : variance (I i) ν = p.toReal * (1 - p.toReal) := by
    rw [variance_def' (hI i), show (I i) ^ 2 = I i by
      funext s; simp only [I, activationIndicator, Pi.pow_apply]; split_ifs <;> norm_num, hMean]
    ring
  rw [show (fun s : Fin n → ActivationRowState d => (activationSampleCount s : ℝ)) =
      ∑ i : Fin n, I i by
        funext s
        simp only [activationSampleCount, Finset.natCast_card_filter, Finset.sum_apply, I,
          activationIndicator]]
  change variance (∑ i : Fin n, I i) ν = _
  rw [IndepFun.variance_sum (fun i _ => hI i)
    (fun i _ j _ hij => hIndep.indepFun hij)]
  simp only [hVar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Chebyshev's inequality for the actual Bernoulli activation count. -/
theorem activationSampleCount_deviation_le {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (activationSampleLaw n d p hp).real
      {s | t ≤ |(activationSampleCount s : ℝ) - (n : ℝ) * p.toReal|} ≤
        (n : ℝ) * p.toReal * (1 - p.toReal) / t ^ 2 := by
  let ν := activationSampleLaw n d p hp
  let N : (Fin n → ActivationRowState d) → ℝ := fun s => activationSampleCount s
  have hN : MemLp N 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr Integrable.of_finite
  have h := meas_ge_le_variance_div_sq hN ht
  change ν {s | t ≤ |N s - (∫ z, N z ∂ν)|} ≤ ENNReal.ofReal (variance N ν / t ^ 2) at h
  rw [show (∫ z, N z ∂ν) = _ from activationSampleCount_mean p hp,
    show variance N ν = _ from activationSampleCount_variance p hp] at h
  have hp₁ : p.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
      (sub_nonneg.mpr hp₁)) (sq_nonneg t)) h

/-- Relative deviations of the count are controlled by the inverse of its
mean. This form also applies to the bounded and Orlicz sharpness variants. -/
theorem activationSampleCount_relative_deviation_le {n d : ℕ} (p : ℝ≥0∞)
    (hp : p ≤ 1) (hMean : 0 < (n : ℝ) * p.toReal) {ε : ℝ} (hε : 0 < ε) :
    (activationSampleLaw n d p hp).real
      {s | ε ≤ |(activationSampleCount s : ℝ) / ((n : ℝ) * p.toReal) - 1|} ≤
        (ε ^ 2)⁻¹ * ((n : ℝ) * p.toReal)⁻¹ := by
  let L := (n : ℝ) * p.toReal
  have hL : 0 < L := hMean
  have hp₀ : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hCount := activationSampleCount_deviation_le (n := n) (d := d) p hp
    (mul_pos hε hMean)
  have hSets : {s : Fin n → ActivationRowState d |
      ε ≤ |(activationSampleCount s : ℝ) / L - 1|} =
      {s | ε * L ≤ |(activationSampleCount s : ℝ) - L|} := by
    ext s
    simp only [Set.mem_setOf_eq, show (activationSampleCount s : ℝ) / L - 1 =
      ((activationSampleCount s : ℝ) - L) / L by field_simp [hL.ne'], abs_div,
      abs_of_pos hL, le_div_iff₀ hL]
  change (activationSampleLaw n d p hp).real
    {s | ε ≤ |(activationSampleCount s : ℝ) / L - 1|} ≤ _
  rw [hSets]
  refine hCount.trans ?_
  calc
    _ ≤ L / (ε * L) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show 1 - p.toReal ≤ 1 by linarith only [hp₀]) hMean.le
    _ = (ε ^ 2)⁻¹ * L⁻¹ := by
      field_simp [hL.ne', hε.ne']
      ring

/-- The count divided by its diverging mean converges to one in probability. -/
theorem activationSampleCount_relative_tendsto {d : ℕ → ℕ} {p : ℕ → ℝ≥0∞}
    (hp : ∀ n, p n ≤ 1) (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
      {s | ε ≤ |(activationSampleCount s : ℝ) / ((n : ℝ) * (p n).toReal) - 1|})
      atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun n : ℕ => (ε ^ 2)⁻¹ * ((n : ℝ) * (p n).toReal)⁻¹)
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [hMean.eventually_gt_atTop 0] with n hn
    exact activationSampleCount_relative_deviation_le (p n) (hp n) hn hε
  · simpa only [mul_zero] using hMean.inv_tendsto_atTop.const_mul ((ε ^ 2)⁻¹)

/-- At the finite-moment sharpness scale, the count divided by the printed
power of sample size tends to one in probability. -/
theorem activationSharpnessCount_relative_tendsto {d : ℕ → ℕ} {q : ℝ}
    (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (activationSampleLaw n (d n) (activationSharpnessProbability n q)
      (activationSharpnessProbability_le_one hq n)).real
      {s | ε ≤ |(activationSampleCount s : ℝ) / (n : ℝ) ^ activationSharpnessExponent q - 1|})
      atTop (𝓝 0) := by
  have hExp : 0 < activationSharpnessExponent q := by
    unfold activationSharpnessExponent
    exact div_pos (by linarith) (by linarith)
  have hL : Tendsto (fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q) atTop atTop :=
    (tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop
  have hMean : (fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q) =ᶠ[atTop]
      fun n => (n : ℝ) * (activationSharpnessProbability n q).toReal := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [activationSharpnessProbability_eq_quotient hn]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
  refine (activationSampleCount_relative_tendsto (d := d)
    (activationSharpnessProbability_le_one hq) (hL.congr' hMean) hε).congr' ?_
  filter_upwards [hMean] with n hn
  rw [← hn]

private def activationFairBit : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure activationFairBit :=
  PMF.toMeasure.isProbabilityMeasure _

private theorem map_copyMeasure_embedding {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {k n : ℕ} (select : Fin k ↪ Fin n) :
    (copyMeasure n ν).map (fun z : Fin n → α => fun i => z (select i)) = copyMeasure k ν := by
  have hInd := (iIndepFun_copy_eval n ν).precomp select.injective
  have hMap := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin k => (measurable_pi_apply (select i)).aemeasurable)).mp hInd
  simp_rw [map_copy_eval] at hMap
  exact hMap

/-- Transposing the sign matrix preserves the product of the fair-bit laws. -/
private theorem activationPatternLaw_transpose (n d : ℕ) :
    (copyMeasure n (activationPatternLaw d)).map (fun x : Fin n → Fin d → Bool => fun j i => x i j) =
      copyMeasure d (activationPatternLaw n) := by
  let transpose := fun x : Fin n → Fin d → Bool => fun j : Fin d => fun i : Fin n => x i j
  let flat := fun x : Fin d → Fin n → Bool => fun ij : Fin d × Fin n => x ij.1 ij.2
  let unflat := fun x : Fin d × Fin n → Bool => fun j : Fin d => fun i : Fin n => x (j, i)
  let ν := Measure.pi fun _ : Fin d × Fin n => activationFairBit
  have hFlat : Measurable flat := measurable_of_finite _
  have hTranspose : Measurable transpose := measurable_of_finite _
  have hLeft : ((copyMeasure n (activationPatternLaw d)).map transpose).map flat = ν := by
    rw [Measure.map_map hFlat hTranspose]
    apply (Measure.pi_eq (μ := fun _ : Fin d × Fin n => activationFairBit) ?_).symm
    intro t ht
    have hPre : (flat ∘ transpose) ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun i => Set.univ.pi (fun j => t (j, i))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply, flat, transpose]
      exact ⟨fun h i j => h (j, i), fun h ij => h ij.2 ij.1⟩
    rw [Measure.map_apply (hFlat.comp hTranspose) (MeasurableSet.univ_pi ht), hPre]
    change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => activationFairBit))) _ = _
    simp only [Measure.pi_pi, Fintype.prod_prod_type_right]
  have hRight : (copyMeasure d (activationPatternLaw n)).map flat = ν := by
    apply (Measure.pi_eq (μ := fun _ : Fin d × Fin n => activationFairBit) ?_).symm
    intro t ht
    have hPre : flat ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun j => Set.univ.pi (fun i => t (j, i))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
      exact ⟨fun h j i => h (j, i), fun h ij => h ij.1 ij.2⟩
    rw [Measure.map_apply hFlat (MeasurableSet.univ_pi ht), hPre]
    change (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin n => activationFairBit))) _ = _
    simp only [Measure.pi_pi, Fintype.prod_prod_type]
  have hUnflat : Measurable unflat := measurable_of_finite _
  have hInv : unflat ∘ flat = id := rfl
  have h := congrArg (fun μ : Measure (Fin d × Fin n → Bool) => μ.map unflat) (hLeft.trans hRight.symm)
  simpa only [Measure.map_map hUnflat hFlat, hInv, Measure.map_id] using h

/-- Conditioned on a fixed set of active rows, its local signs have the
independent column-pattern law. The shared sign is omitted. -/
theorem activationSignSample_activeColumns_map {n d k : ℕ} (pick : Fin k ↪ Fin n) :
    (copyMeasure n (activationPatternLaw (d + 1))).map
      (fun x : Fin n → Fin (d + 1) → Bool => fun j : Fin d => fun i : Fin k => x (pick i) j.succ) =
        copyMeasure d (activationPatternLaw k) := by
  let transpose := fun x : Fin n → Fin (d + 1) → Bool => fun j : Fin (d + 1) => fun i : Fin n => x i j
  let localColumns := fun z : Fin (d + 1) → Fin n → Bool => fun j : Fin d => z j.succ
  let activeRows := fun z : Fin d → Fin n → Bool => fun j : Fin d => fun i : Fin k => z j (pick i)
  let select : Fin d ↪ Fin (d + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hCols : (copyMeasure (d + 1) (activationPatternLaw n)).map localColumns =
      copyMeasure d (activationPatternLaw n) := map_copyMeasure_embedding (activationPatternLaw n) select
  have hRows : (copyMeasure d (activationPatternLaw n)).map activeRows =
      copyMeasure d (activationPatternLaw k) :=
    (measurePreserving_pi (fun _ : Fin d => activationPatternLaw n) (fun _ => activationPatternLaw k)
      (fun _ => ⟨measurable_of_finite _, map_copyMeasure_embedding activationFairBit pick⟩)).map_eq
  change (copyMeasure n (activationPatternLaw (d + 1))).map (activeRows ∘ localColumns ∘ transpose) = _
  rw [← Measure.map_map (measurable_of_finite activeRows) (measurable_of_finite (localColumns ∘ transpose)),
    ← Measure.map_map (measurable_of_finite localColumns) (measurable_of_finite transpose),
    activationPatternLaw_transpose, hCols, hRows]

/-- Every assignment of signs on the active rows is attained by at least
one coordinate. Values on the inactive rows impose no conditions. -/
def activationSampleAllPatterns {n d : ℕ} (s : Fin n → ActivationRowState d) : Prop :=
  ∀ b : Fin n → Bool, ∃ j : Fin d, ∀ i, (s i).1 = true → (s i).2 j.succ = b i

private def activationBitCount {n : ℕ} (bits : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => bits i = true).card

/-- For every fixed activation vector, the failure probability for the
full family of patterns is bounded by the occupancy estimate. -/
theorem activationSignSample_missingPatterns_le {n d : ℕ} (bits : Fin n → Bool) :
    let k := (Finset.univ.filter fun i => bits i = true).card
    (copyMeasure n (activationPatternLaw (d + 1))).real
      {z : Fin n → Fin (d + 1) → Bool | ¬ activationSampleAllPatterns (fun i => (bits i, z i))} ≤
      (2 : ℝ) ^ k * Real.exp (-(d : ℝ) * (1 / 2 : ℝ) ^ k) := by
  let k := activationBitCount bits
  let Active := {i : Fin n // bits i = true}
  have hCard : Fintype.card Active = k := Fintype.card_subtype _
  let e : Fin k ≃ Active := (Fintype.equivFinOfCardEq hCard).symm
  let pick : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let cols := fun z : Fin n → Fin (d + 1) → Bool => fun j : Fin d => fun r : Fin k => z (pick r) j.succ
  let E := {x : Fin d → Fin k → Bool | ∃ p, ∀ j, x j ≠ p}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hAll (z : Fin n → Fin (d + 1) → Bool) :
      activationSampleAllPatterns (fun i => (bits i, z i)) ↔ ∀ p, ∃ j, cols z j = p := by
    constructor
    · intro h p
      let b (i : Fin n) := if hi : bits i = true then p (e.symm ⟨i, hi⟩) else false
      obtain ⟨j, hj⟩ := h b
      refine ⟨j, ?_⟩
      funext r
      have hr : bits (pick r) = true := (e r).property
      change z (pick r) j.succ = p r
      have hh := hj (pick r) hr
      change z (pick r) j.succ = b (pick r) at hh
      dsimp only [b] at hh
      rw [dif_pos hr] at hh
      have hPick : (⟨pick r, hr⟩ : Active) = e r := Subtype.ext rfl
      rw [hPick, e.symm_apply_apply] at hh
      exact hh
    · intro h b
      obtain ⟨j, hj⟩ := h (fun r => b (pick r))
      refine ⟨j, fun i hi => ?_⟩
      have hh := congrFun hj (e.symm ⟨i, hi⟩)
      simpa [cols, pick] using hh
  have hSet : {z : Fin n → Fin (d + 1) → Bool |
      ¬ activationSampleAllPatterns (fun i => (bits i, z i))} = cols ⁻¹' E := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, E, hAll, not_forall, not_exists]
  rw [hSet, ← map_measureReal_apply (measurable_of_finite cols) hE]
  change ((copyMeasure n (activationPatternLaw (d + 1))).map cols).real E ≤ _
  rw [show (copyMeasure n (activationPatternLaw (d + 1))).map cols =
    copyMeasure d (activationPatternLaw k) from activationSignSample_activeColumns_map pick]
  exact activationPatternLaw_missing_le

/-- Uniform conditional pattern failure estimates on a set of counts can
be averaged under the actual activation sample law. -/
theorem activationSample_missingPatterns_le_of_count_bound {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    (counts : Set ℕ) {bound : ℝ} (hBound₀ : 0 ≤ bound)
    (hBound : ∀ k ∈ counts, (2 : ℝ) ^ k * Real.exp (-(d : ℝ) * (1 / 2 : ℝ) ^ k) ≤ bound) :
    (activationSampleLaw n d p hp).real
      {s | activationSampleCount s ∈ counts ∧ ¬ activationSampleAllPatterns s} ≤
      (activationSampleLaw n d p hp).real {s | activationSampleCount s ∈ counts} * bound := by
  let ν := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let η := copyMeasure n (activationPatternLaw (d + 1))
  let split := fun s : Fin n → ActivationRowState d => (fun i => (s i).1, fun i => (s i).2)
  let A := {b : Fin n → Bool | activationBitCount b ∈ counts}
  let E := {x : (Fin n → Bool) × (Fin n → Fin (d + 1) → Bool) | x.1 ∈ A ∧
    ¬ activationSampleAllPatterns (fun i => (x.1 i, x.2 i))}
  have hMap : (activationSampleLaw n d p hp).map split = ν.prod η :=
    (measurePreserving_arrowProdEquivProdArrow Bool (Fin (d + 1) → Bool) (Fin n)
      (fun _ => (PMF.bernoulli p hp).toMeasure) (fun _ => activationPatternLaw (d + 1))).map_eq
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hCount : (activationSampleLaw n d p hp).real {s | activationSampleCount s ∈ counts} =
      ν.real A := by
    change (activationSampleLaw n d p hp).real ((fun s i => (s i).1) ⁻¹' A) = _
    rw [← map_measureReal_apply (measurable_of_finite _) hA, activationSampleLaw_map_indicators]
  have hFibers (b : Fin n → Bool) :
      η (Prod.mk b ⁻¹' E) ≤ A.indicator (fun _ => ENNReal.ofReal bound) b := by
    by_cases hb : b ∈ A
    · rw [Set.indicator_of_mem hb]
      have hSet : Prod.mk b ⁻¹' E =
          {z | ¬ activationSampleAllPatterns (fun i => (b i, z i))} := by
        ext z
        simp only [Set.mem_preimage, E, Set.mem_setOf_eq, hb, true_and]
      have hOcc := (activationSignSample_missingPatterns_le (d := d) b).trans
        (hBound (activationBitCount b) hb)
      rw [← ENNReal.ofReal_toReal (measure_ne_top η _), hSet]
      exact ENNReal.ofReal_le_ofReal hOcc
    · rw [Set.indicator_of_not_mem hb]
      have hSet : Prod.mk b ⁻¹' E = ∅ := by
        ext z
        simp [E, hb]
      rw [hSet, measure_empty]
  change (activationSampleLaw n d p hp).real (split ⁻¹' E) ≤ _
  rw [← map_measureReal_apply (measurable_of_finite split) hE, hMap, hCount]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg measureReal_nonneg hBound₀)
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ b, A.indicator (fun _ => ENNReal.ofReal bound) b ∂ν := lintegral_mono hFibers
    _ = ENNReal.ofReal (ν.real A * bound) := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν A), mul_comm]

private def activationOccupancyDecay (L : ℝ) : ℝ :=
  let a := (11 / 10 : ℝ) * Real.log 2
  Real.exp (a * L - Real.exp ((1 - a) * L) / 2)

private theorem activationOccupancy_le {L : ℝ} (hL : 1 ≤ L) {k : ℕ}
    (hk : (k : ℝ) ≤ (11 / 10 : ℝ) * L) :
    (2 : ℝ) ^ k * Real.exp (-((⌊Real.exp L⌋₊ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) ≤
      activationOccupancyDecay L := by
  let a := (11 / 10 : ℝ) * Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂pow : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  have hK : (k : ℝ) * Real.log 2 ≤ a * L := by
    simpa only [a, mul_right_comm] using mul_le_mul_of_nonneg_right hk h2.le
  have h₁₂pow : (1 / 2 : ℝ) ^ k = Real.exp (-( (k : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, ← h₂pow, one_div, inv_pow]
  have hExp₂ : 2 ≤ Real.exp L := by
    linarith only [Real.add_one_le_exp L, hL]
  have hFloor : Real.exp L / 2 ≤ (⌊Real.exp L⌋₊ : ℕ) := by
    linarith only [Nat.lt_floor_add_one (Real.exp L), hExp₂]
  have hProduct :
      Real.exp ((1 - a) * L) / 2 ≤ ((⌊Real.exp L⌋₊ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [h₁₂pow]
    calc
      _ = (Real.exp L / 2) * Real.exp (-(a * L)) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul hFloor (Real.exp_le_exp.mpr (neg_le_neg hK))
        (Real.exp_nonneg _) (Nat.cast_nonneg _)
  rw [h₂pow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (k : ℝ) * Real.log 2 + -((⌊Real.exp L⌋₊ : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤
    a * L - Real.exp ((1 - a) * L) / 2
  rw [neg_mul, ← sub_eq_add_neg]
  exact sub_le_sub hK hProduct

private theorem activationOccupancyDecay_tendsto :
    Tendsto activationOccupancyDecay atTop (𝓝 0) := by
  let a := (11 / 10 : ℝ) * Real.log 2
  have ha : a < 1 := by dsimp [a]; linarith only [Real.log_two_lt_d9]
  have hβ : 0 < 1 - a := sub_pos.mpr ha
  have hExp : Tendsto (fun L : ℝ => Real.exp ((1 - a) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hβ).mpr tendsto_id)
  have hLin : ∀ᶠ L : ℝ in atTop, L ≤ (1 / 4 : ℝ) * Real.exp ((1 - a) * L) := by
    have h := (isLittleO_rpow_exp_pos_mul_atTop 1 hβ).bound (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L hL hL₀
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hL₀,
      abs_of_nonneg (Real.exp_nonneg _)] using hL
  apply squeeze_zero' (g := fun L : ℝ => Real.exp (-((1 / 4 : ℝ) * Real.exp ((1 - a) * L))))
  · exact Eventually.of_forall fun _ => Real.exp_nonneg _
  · filter_upwards [hLin, eventually_ge_atTop (0 : ℝ)] with L hL hL₀
    apply Real.exp_le_exp.mpr
    change a * L - Real.exp ((1 - a) * L) / 2 ≤ -((1 / 4 : ℝ) * Real.exp ((1 - a) * L))
    linarith only [hL, mul_le_mul_of_nonneg_right ha.le hL₀]
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).mpr hExp)

/-- With dimension `⌊exp L⌋` and mean activation count `L → ∞`, the sample
contains every active sign pattern with probability tending to one. -/
theorem activationSample_missingPatterns_tendsto {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n ≤ 1)
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (p n).toReal) atTop atTop) :
    let L := fun n : ℕ => (n : ℝ) * (p n).toReal
    let d := fun n => ⌊Real.exp (L n)⌋₊
    Tendsto (fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
      {s | ¬ activationSampleAllPatterns s}) atTop (𝓝 0) := by
  let L := fun n : ℕ => (n : ℝ) * (p n).toReal
  let d := fun n => ⌊Real.exp (L n)⌋₊
  let dev := fun n => (activationSampleLaw n (d n) (p n) (hp n)).real
    {s | (1 / 10 : ℝ) ≤ |(activationSampleCount s : ℝ) / L n - 1|}
  have hDev : Tendsto dev atTop (𝓝 0) :=
    activationSampleCount_relative_tendsto hp hMean (by norm_num)
  have hOcc := activationOccupancyDecay_tendsto.comp hMean
  have hUpper : Tendsto (fun n => dev n + activationOccupancyDecay (L n)) atTop (𝓝 0) := by
    simpa only [zero_add, Function.comp_apply] using hDev.add hOcc
  apply squeeze_zero' (g := fun n => dev n + activationOccupancyDecay (L n))
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [hMean.eventually_ge_atTop 1] with n hn
    let ν := activationSampleLaw n (d n) (p n) (hp n)
    let E := {s : Fin n → ActivationRowState (d n) |
      (1 / 10 : ℝ) ≤ |(activationSampleCount s : ℝ) / L n - 1|}
    let counts := {k : ℕ | (k : ℝ) ≤ (11 / 10 : ℝ) * L n}
    let F := {s : Fin n → ActivationRowState (d n) |
      activationSampleCount s ∈ counts ∧ ¬ activationSampleAllPatterns s}
    have hL₀ : 0 < L n := zero_lt_one.trans_le hn
    have hSubset : {s | ¬ activationSampleAllPatterns s} ⊆ E ∪ F := by
      intro s hs
      by_cases hk : activationSampleCount s ∈ counts
      · exact Or.inr ⟨hk, hs⟩
      · left
        have hk' : (11 / 10 : ℝ) * L n ≤ (activationSampleCount s : ℝ) := le_of_lt (lt_of_not_ge hk)
        have hrel := (le_div_iff₀ hL₀).mpr hk'
        exact (show (1 / 10 : ℝ) ≤ (activationSampleCount s : ℝ) / L n - 1 by linarith only [hrel]).trans
          (le_abs_self _)
    have hMiss : ν.real F ≤ activationOccupancyDecay (L n) :=
      (activationSample_missingPatterns_le_of_count_bound (p n) (hp n) counts (Real.exp_nonneg _)
        (fun _ hk => activationOccupancy_le hn hk)).trans
          (mul_le_of_le_one_left (Real.exp_nonneg _) measureReal_le_one)
    exact (measureReal_mono hSubset).trans
      ((measureReal_union_le E F).trans (add_le_add_left hMiss _))
  · exact hUpper

/-- At the finite-envelope scale, the sample with the manuscript's
dimension contains every active pattern with probability tending to one. -/
theorem activationSharpness_missingPatterns_tendsto {q : ℝ} (hq : 2 < q) :
    let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
    let d := fun n => ⌊Real.exp (L n)⌋₊
    Tendsto (fun n => (activationSampleLaw n (d n) (activationSharpnessProbability n q)
      (activationSharpnessProbability_le_one hq n)).real
      {s | ¬ activationSampleAllPatterns s}) atTop (𝓝 0) := by
  let L := fun n : ℕ => (n : ℝ) ^ activationSharpnessExponent q
  let p := fun n => activationSharpnessProbability n q
  have hExp : 0 < activationSharpnessExponent q := by
    unfold activationSharpnessExponent
    exact div_pos (by linarith) (by linarith)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop hExp).comp tendsto_natCast_atTop_atTop
  have hMean : L =ᶠ[atTop] fun n => (n : ℝ) * (p n).toReal := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change L n = (n : ℝ) * (activationSharpnessProbability n q).toReal
    rw [activationSharpnessProbability_eq_quotient hn]
    dsimp only [L]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
  refine (activationSample_missingPatterns_tendsto (activationSharpnessProbability_le_one hq)
    (hL.congr' hMean)).congr' ?_
  filter_upwards [hMean] with n hn
  change (activationSampleLaw n ⌊Real.exp ((n : ℝ) * (p n).toReal)⌋₊ (p n)
    (activationSharpnessProbability_le_one hq n)).real _ =
    (activationSampleLaw n ⌊Real.exp (L n)⌋₊ (p n) (activationSharpnessProbability_le_one hq n)).real _
  rw [← hn]

private theorem activationSignSample_map_commonLocal (n d : ℕ) :
    (copyMeasure n (activationPatternLaw (d + 1))).map
      (fun z : Fin n → Fin (d + 1) → Bool => (fun i => z i 0, fun (i : Fin n) (j : Fin d) => z i j.succ)) =
      (activationPatternLaw n).prod (copyMeasure n (activationPatternLaw d)) := by
  let f := fun z : Fin (d + 1) → Bool => (z 0, fun j : Fin d => z j.succ)
  have hRow : (activationPatternLaw (d + 1)).map f =
      activationFairBit.prod (activationPatternLaw d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => activationFairBit) 0).map_eq
  let g := fun z : Fin n → Fin (d + 1) → Bool => fun i : Fin n => f (z i)
  let κ := fun _ : Fin n => activationFairBit.prod (activationPatternLaw d)
  have hRows : (copyMeasure n (activationPatternLaw (d + 1))).map g = Measure.pi κ :=
    (measurePreserving_pi _ κ (fun _ => ⟨measurable_of_finite _, hRow⟩)).map_eq
  let e := MeasurableEquiv.arrowProdEquivProdArrow Bool (Fin d → Bool) (Fin n)
  change (copyMeasure n (activationPatternLaw (d + 1))).map (e ∘ g) = _
  rw [← Measure.map_map e.measurable (measurable_of_finite g), hRows]
  exact (measurePreserving_arrowProdEquivProdArrow Bool (Fin d → Bool) (Fin n)
    (fun _ => activationFairBit) (fun _ => activationPatternLaw d)).map_eq

/-- For a fixed activation vector, the all-positive column event is
independent of every event in the shared signs. Its success probability is
the exact one-pattern occupancy probability. -/
theorem activationSignSample_common_and_positive {n d : ℕ} (bits : Fin n → Bool)
    (A : Set (Fin n → Bool)) :
    let k := (Finset.univ.filter fun i => bits i = true).card
    (copyMeasure n (activationPatternLaw (d + 1))).real
      {z : Fin n → Fin (d + 1) → Bool | (fun i => z i 0) ∈ A ∧
        ∃ j : Fin d, ∀ i, bits i = true → z i j.succ = true} =
      (activationPatternLaw n).real A * (1 - (1 - (1 / 2 : ℝ) ^ k) ^ d) := by
  let k := activationBitCount bits
  let Active := {i : Fin n // bits i = true}
  have hCard : Fintype.card Active = k := Fintype.card_subtype _
  let e : Fin k ≃ Active := (Fintype.equivFinOfCardEq hCard).symm
  let pick : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let cols := fun z : Fin n → Fin (d + 1) → Bool => fun j : Fin d => fun r : Fin k => z (pick r) j.succ
  let ν := copyMeasure n (activationPatternLaw (d + 1))
  let Q := {z : Fin n → Fin (d + 1) → Bool |
    ∃ j : Fin d, ∀ i, bits i = true → z i j.succ = true}
  let E := {x : Fin d → Fin k → Bool | ∀ j, x j ≠ fun _ => true}
  let B := {x : Fin n → Fin d → Bool | ∃ j : Fin d, ∀ i, bits i = true → x i j = true}
  let split := fun z : Fin n → Fin (d + 1) → Bool => (fun i => z i 0, fun (i : Fin n) (j : Fin d) => z i j.succ)
  have hQ : MeasurableSet Q := (Set.toFinite Q).measurableSet
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hSet : Qᶜ = cols ⁻¹' E := by
    ext z
    have hIff : z ∈ Q ↔ ∃ j, cols z j = fun _ => true := by
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, funext fun r => ?_⟩
        exact hj (pick r) (e r).property
      · rintro ⟨j, hj⟩
        refine ⟨j, fun i hi => ?_⟩
        have hh := congrFun hj (e.symm ⟨i, hi⟩)
        simpa [cols, pick] using hh
    simp only [Set.mem_compl_iff, hIff, Set.mem_preimage, E, Set.mem_setOf_eq, not_exists]
  have hMiss : ν.real Qᶜ = (1 - (1 / 2 : ℝ) ^ k) ^ d := by
    rw [hSet, ← map_measureReal_apply (measurable_of_finite cols) hE]
    change (ν.map cols).real E = _
    rw [show ν.map cols = copyMeasure d (activationPatternLaw k)
      from activationSignSample_activeColumns_map pick]
    exact activationPatternLaw_miss fun _ => true
  have hSuccess : ν.real Q = 1 - (1 - (1 / 2 : ℝ) ^ k) ^ d := by
    have hc := measureReal_compl (μ := ν) hQ
    rw [measureReal_univ_eq_one, hMiss] at hc
    linarith only [hc]
  have hMap : ν.map split = (activationPatternLaw n).prod (copyMeasure n (activationPatternLaw d)) :=
    activationSignSample_map_commonLocal n d
  have hB : (copyMeasure n (activationPatternLaw d)).real B = ν.real Q := by
    have hPre : Q = split ⁻¹' (Set.univ ×ˢ B) := by
      ext z
      simp [Q, split, B]
    rw [hPre, ← map_measureReal_apply (measurable_of_finite split) ((Set.toFinite _).measurableSet),
      hMap, measureReal_prod_prod, measureReal_univ_eq_one, one_mul]
  change ν.real (split ⁻¹' (A ×ˢ B)) = _
  rw [← map_measureReal_apply (measurable_of_finite split) ((Set.toFinite _).measurableSet),
    hMap, measureReal_prod_prod, hB, hSuccess]
  rfl

/-- The binomial Chernoff exponent for the activation count, under the
actual Bernoulli sample law. -/
theorem activationSampleCount_chernoff_le {n d : ℕ} (p : ℝ≥0∞) (hp : p ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) :
    (activationSampleLaw n d p hp).real {s | a * ((n : ℝ) * p.toReal) ≤ (activationSampleCount s : ℝ)} ≤
      Real.exp (-(a * Real.log a - a + 1) * ((n : ℝ) * p.toReal)) := by
  let ν := activationSampleLaw n d p hp
  let I : Fin n → (Fin n → ActivationRowState d) → ℝ := fun i s => activationIndicator (s i)
  let N : (Fin n → ActivationRowState d) → ℝ := fun s => activationSampleCount s
  let L := (n : ℝ) * p.toReal
  let t := Real.log a
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have ht : 0 ≤ t := Real.log_nonneg ha
  have hIndep : iIndepFun I ν :=
    (iIndepFun_copy_eval n (activationRowLaw d p hp)).comp
      (fun _ => activationIndicator) (fun _ => measurable_of_finite _)
  have hMean (i : Fin n) : (∫ z, I i z ∂ν) = p.toReal :=
    (integral_copy_eval n (activationRowLaw d p hp) i
      (measurable_of_finite activationIndicator)).trans (activationIndicator_mean p hp)
  have hMgfRow (i : Fin n) :
      mgf (I i) ν t ≤ Real.exp (p.toReal * (Real.exp t - 1)) := by
    have hEq (z : Fin n → ActivationRowState d) :
        Real.exp (t * I i z) = 1 + (Real.exp t - 1) * I i z := by
      change Real.exp (t * (if (z i).1 = true then 1 else 0)) =
        1 + (Real.exp t - 1) * (if (z i).1 = true then 1 else 0)
      split_ifs <;> simp
    unfold mgf
    simp_rw [hEq]
    rw [integral_add (integrable_const _) ((Integrable.of_finite : Integrable (I i) ν).const_mul _),
      integral_const_mul, hMean]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    simpa only [add_comm, mul_comm] using Real.add_one_le_exp (p.toReal * (Real.exp t - 1))
  have hSum : N = ∑ i : Fin n, I i := by
    funext z
    simp only [N, activationSampleCount, Finset.natCast_card_filter, Finset.sum_apply,
      I, activationIndicator]
  have hMgf : mgf N ν t ≤ Real.exp (L * (Real.exp t - 1)) := by
    rw [hSum, hIndep.mgf_sum (fun _ => measurable_of_finite _) Finset.univ]
    calc
      _ ≤ ∏ _ : Fin n, Real.exp (p.toReal * (Real.exp t - 1)) :=
        Finset.prod_le_prod (fun _ _ => mgf_nonneg) (fun i _ => hMgfRow i)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        dsimp [L]
        ring
  calc
    _ ≤ Real.exp (-t * (a * L)) * mgf N ν t :=
      measure_ge_le_exp_mul_mgf (a * L) ht Integrable.of_finite
    _ ≤ Real.exp (-t * (a * L)) * Real.exp (L * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left hMgf (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add, show Real.exp t = a from Real.exp_log ha₀]
      congr 1
      dsimp [t, L]
      ring

end

end ModerateDeviations
