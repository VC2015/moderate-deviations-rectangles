import ModerateDeviations.HeterogeneousRelativeRate
import ModerateDeviations.MaximumScales
import ModerateDeviations.MaximumSlepian
import ModerateDeviations.Radius
import ModerateDeviations.UnboundedRangeRates

/-!
# Relative comparison from the heterogeneous additive rectangle estimate

The additive estimate is the input from Appendix C.3. Replication and the
root lemma give the relative rectangle error, and the Gaussian saturation
of a projected block gives the dimension-uniform maximum error.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Asymptotics Filter
open scoped Topology

universe u

/-- The sample-size and dimension logarithm in Appendix C.3. -/
def heterogeneousAdditiveLogScale (n d : ℕ) : ℝ :=
  Real.log (2 * Real.exp 1 * (n : ℝ) * (d : ℝ))

/-- The single-gap additive rectangle comparison required by Theorem 2.8.
Its comparison constant is fixed independently of sample size and dimension. -/
def HeterogeneousSingleGapAdditiveInput (q K c C : ℝ) : Prop :=
  ∀ (n d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vector d) (h : Observations μ X),
    (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
    (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
    (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
    let r := heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n d)
    r ≤ 1 → ∀ A : ClosedRectangle d,
      |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
        C * heterogeneousRelativeModulus r

private theorem heterogeneousAdditiveLogScale_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d) :
    0 < heterogeneousAdditiveLogScale n d := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  unfold heterogeneousAdditiveLogScale
  apply Real.log_pos
  calc
    1 < Real.exp 1 := he
    _ ≤ 2 * Real.exp 1 * (n : ℝ) * (d : ℝ) := by
      exact (by linarith : Real.exp 1 ≤ 2 * Real.exp 1).trans
        (le_mul_of_one_le_right (by positivity) hn₁ |>.trans (le_mul_of_one_le_right (by positivity) hd₁))

private theorem heterogeneousAdditiveLogScale_copy_le {n d k : ℕ} {α : ℝ}
    (hn : 2 ≤ n) (hd : 0 < d) (hk : 0 < k) (hα : 0 < α) (hα₁ : α ≤ 1) (hK : (k : ℝ) ≤ 1 / α) :
    heterogeneousAdditiveLogScale n (k * d) ≤ 2 * rectangleLogScale n d α := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hH := (replicated_log_confidence_bounds hn hd hk hα hα₁ hK).1
  have hBase : Real.exp 1 * (n : ℝ) * (↑(k * d) : ℝ) ≤ Real.exp 1 * (n : ℝ) * (d : ℝ) / α := by
    push_cast
    rw [show Real.exp 1 * (n : ℝ) * ((k : ℝ) * (d : ℝ)) =
      (Real.exp 1 * (n : ℝ) * (d : ℝ)) * (k : ℝ) by ring]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hK
      (show 0 ≤ Real.exp 1 * (n : ℝ) * (d : ℝ) by positivity)
  have hLog : Real.log (Real.exp 1 * (n : ℝ) * (↑(k * d) : ℝ)) ≤ rectangleLogScale n d α :=
    Real.log_le_log (by push_cast; positivity) hBase
  have h2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
    (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  unfold heterogeneousAdditiveLogScale
  rw [show 2 * Real.exp 1 * (n : ℝ) * (↑(k * d) : ℝ) =
    2 * (Real.exp 1 * (n : ℝ) * (↑(k * d) : ℝ)) by ring,
    Real.log_mul (by norm_num) (by push_cast; positivity)]
  linarith only [hLog, h2, hH]

theorem heterogeneous_absMoment_copyArray
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d k : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {q K : ℝ} (hq : 0 ≤ q)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) (i : Fin n) (j : Fin (k * d)) :
    Integrable (fun a => |copyArray (k := k) X i a j| ^ q) (copyMeasure k μ) ∧
    (∫ a, |copyArray (k := k) X i a j| ^ q ∂copyMeasure k μ) ≤ K := by
  obtain ⟨⟨r, l⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)).surjective j
  let f (ω : Ω) := |X i ω l| ^ q
  have hf : Measurable f := (Real.continuous_rpow_const hq).measurable.comp
    (((measurable_pi_apply l).comp (h.measurable i)).abs)
  have hMap := integrable_map_measure (μ := copyMeasure k μ)
    hf.aestronglyMeasurable (measurable_pi_apply r).aemeasurable
  rw [map_copy_eval k μ r] at hMap
  simp only [copyArray_apply]
  refine ⟨hMap.mp (hInt i l), ?_⟩
  rw [show (∫ ω, |X i (ω r) l| ^ q ∂copyMeasure k μ) = ∫ ω, f ω ∂μ from integral_copy_eval k μ r hf]
  exact hMom i l

/-- An additive self-normalized comparison on the product rectangle gives
the relative comparison for the original observation array. -/
theorem relative_selfNormalized_of_copyArray_additive
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (A : ClosedRectangle d) {α ε : ℝ} (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : ε ≤ 1 / 8)
    (hAdd : ∀ (k : ℕ) (hk : 0 < k), (k : ℝ) ≤ 1 / α →
      let hRep := observations_copyArray (k := k) h hk
      |exitProbability (copyMeasure k μ) (selfNormalizedSum (copyArray (k := k) X))
          (copyRectangle (k := k) A) - gaussianExitProbability hRep.gaussianTarget
            (copyRectangle (k := k) A)| ≤ ε) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
  let p := gaussianExitProbability h.gaussianTarget A
  let s := exitProbability μ (selfNormalizedSum X) A
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hs₁ : s ≤ 1 := measureReal_le_one
  let k := replicationCount p
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hK := replicationCount_le_inv hα hTail hp₁
  let hRep := observations_copyArray (k := k) h hk
  have hNoExit := hAdd k hk hK
  change |exitProbability (copyMeasure k μ) (selfNormalizedSum (copyArray (k := k) X))
      (copyRectangle (k := k) A) - exitProbability hRep.gaussianTarget id (copyRectangle (k := k) A)| ≤ ε at hNoExit
  rw [exitProbability_eq_one_sub _ _ hRep.measurable_selfNormalizedSum,
    exitProbability_eq_one_sub _ _ measurable_id,
    Set.preimage_id, selfNormalizedSum_copyArray_survival (k := k) h,
    gaussianTarget_copyArray_survival (k := k) h hk, sub_sub_sub_cancel_left, abs_sub_comm] at hNoExit
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hNoExit

/-- The actual self-normalized rectangle relative error from the single-gap
additive theorem at any upper bound on the replicated logarithmic scale. -/
theorem heterogeneousRectangle_relative_of_additive_scale
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {q K c C α L : ℝ} (hq : 0 ≤ q) (hc₁ : c ≤ 1) (hC : 0 ≤ C)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} q K c C)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hScale : 2 * rectangleLogScale n d α ≤ L)
    (hRate : heterogeneousMomentRate n q L ≤ 1)
    (hSmall : C * heterogeneousRelativeModulus (heterogeneousMomentRate n q L) ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (C * heterogeneousRelativeModulus (heterogeneousMomentRate n q L)) := by
  apply relative_selfNormalized_of_copyArray_additive h A hα hTail hSmall
  intro k hk hK
  have hα₁ : α ≤ 1 := hTail.trans measureReal_le_one
  let hRep := observations_copyArray (k := k) h hk
  have hLog := (heterogeneousAdditiveLogScale_copy_le h.sampleSize h.dimension hk hα hα₁ hK).trans hScale
  have hLog₀ := heterogeneousAdditiveLogScale_pos ((by decide : 1 ≤ 2).trans h.sampleSize)
    (Nat.mul_pos hk h.dimension)
  have hRate0 := heterogeneousMomentRate_pos (lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize) (q := q) hLog₀
  have hRateLe := heterogeneousMomentRate_mono (n := n) hq hLog₀.le hLog
  have hRepMom := heterogeneous_absMoment_copyArray (k := k) h hq hInt hMom
  have hAdd' := hAdd n (k * d) (Fin k → Ω) (copyMeasure k μ) (copyArray (k := k) X) hRep
    (correlation_copyArray_offDiagonal_le h hc₁ hGap) (fun i j => (hRepMom i j).1)
    (fun i j => (hRepMom i j).2) (hRateLe.trans hRate) (copyRectangle (k := k) A)
  exact hAdd'.trans (mul_le_mul_of_nonneg_left (heterogeneousRelativeModulus_mono_pos hRate0 hRateLe) hC)

private theorem heterogeneous_maximumLogScale_pos {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    1 ≤ maximaLogScale n b :=
  (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b))

/-- A dimension-free logarithmic multiplier for both branches of the
one-sided-gap maximum comparison. -/
def heterogeneousMaximumLogMultiplier (c : ℝ) : ℝ :=
  2 * max 1 (maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4)

/-- The finite maximum reduction with the explicit projected logarithmic
scale. Both one-sided and absolute maxima use the same estimate. -/
theorem heterogeneousMaximum_relative_of_additive_scale
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (kind : MaximumKind)
    {q K c C b x : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 0 ≤ C)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} q K c C)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) (hb : 0 ≤ b) (hxb : x ≤ b)
    (hRate : heterogeneousMomentRate n q (heterogeneousMaximumLogMultiplier c * maximaLogScale n b) ≤ 1)
    (hSmall : C * heterogeneousRelativeModulus
      (heterogeneousMomentRate n q (heterogeneousMaximumLogMultiplier c * maximaLogScale n b)) ≤ 1 / 8) :
    |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      2 * (1 / (n : ℝ) ^ 2 + 16 * (C * heterogeneousRelativeModulus
        (heterogeneousMomentRate n q (heterogeneousMaximumLogMultiplier c * maximaLogScale n b)))) := by
  let m := maximumDimensionCutoff n b c
  let α := if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2
  let J := maximaLogScale n b
  let L := heterogeneousMaximumLogMultiplier c * J
  let δ := 1 / (n : ℝ) ^ 2
  let ε := 16 * (C * heterogeneousRelativeModulus (heterogeneousMomentRate n q L))
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hm : 0 < m := maximumDimensionCutoff_pos n b c
  have hJ : 1 ≤ J := heterogeneous_maximumLogScale_pos hn b
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn₂ 2]
  have hL : 0 < L := by
    have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
    unfold L heterogeneousMaximumLogMultiplier
    exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))) hJ₀
  have hω : 0 < heterogeneousRelativeModulus (heterogeneousMomentRate n q L) :=
    heterogeneousRelativeModulus_pos (heterogeneousMomentRate_pos (lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize) hL)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hα : 0 < α := by
    unfold α
    split_ifs
    · exact standardUpperTail_pos hb
    · norm_num
  have hTailCost : Real.log (1 / α) ≤ (|Real.log gaussianTailLowerConstant| + 2) * J := by
    unfold α
    split_ifs
    · exact (maximaLogScale_tail_cost hn hb).1
    · exact (maximaLogScale_tail_cost hn hb).2
  apply maximumExit_dimension_reduction h hm kind .selfNormalized hxb hε hδ hδhalf
  · intro D hD hDd hDm hProj A hTail
    have hGap' (j l : Fin D) (hjl : j ≠ l) :
        correlation μ (firstObservationArray hDd X) j l ≤ 1 - c := by
      rw [h.correlation_firstObservations hD hDd]
      exact hGap _ _ (fun he => hjl (Fin.castLE_injective hDd he))
    have hH := rectangleLogScale_le_at_maximumCutoff hn hD hc hα hDm hTailCost
    have hScale : 2 * rectangleLogScale n D α ≤ L := by
      apply (mul_le_mul_of_nonneg_left hH (by norm_num)).trans
      dsimp [L, heterogeneousMaximumLogMultiplier]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hJ)) (by norm_num : (0 : ℝ) ≤ 2)
    exact heterogeneousRectangle_relative_of_additive_scale hProj hq hc₁ hC hAdd hGap'
      (fun i j => hInt i (Fin.castLE hDd j)) (fun i j => hMom i (Fin.castLE hDd j))
      A hα hTail hScale hRate hSmall
  · intro hmd _
    exact h.maximumExit_saturation_at_cutoff slepianEquicorrelatedInput_proved hb hc hc₁ hxb hGap hmd

private theorem heterogeneous_scaledRate_smallness {a C : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, 0 < r → r ≤ c →
      a * r ≤ 1 ∧ C * heterogeneousRelativeModulus (a * r) ≤ 1 / 8 := by
  have hmul : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (show Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) from tendsto_id).const_mul a
  have hlim : Tendsto (fun r : ℝ => C * heterogeneousRelativeModulus (a * r)) (𝓝 0) (𝓝 0) := by
    simpa only [heterogeneousRelativeModulus_zero, mul_zero, Function.comp_apply] using
      (continuousAt_heterogeneousRelativeModulus_zero.tendsto.comp hmul).const_mul C
  have hEvent := hlim.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp hEvent
  refine ⟨min (η / 2) (1 / a), lt_min (by positivity) (by positivity), ?_⟩
  intro r hr hrc
  refine ⟨?_, ?_⟩
  · have hra := (le_div_iff₀ ha).mp (hrc.trans (min_le_right _ _))
    rwa [mul_comm] at hra
  · have hrBall : r ∈ Metric.ball 0 η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
      exact (hrc.trans (min_le_left _ _)).trans_lt (by linarith)
    exact (hBall hrBall).le

/-- The relative rectangle constants depend only on the exponent and the
constant in the single-gap additive comparison. -/
def heterogeneousRectangleRelativeConstant (q C : ℝ) : ℝ :=
  16 * C * Real.sqrt (1 + (q / 2) * Real.log 2)

/-- The finite-sample rectangle part of Theorem 2.8 follows from the printed
single-gap additive comparison, with a threshold uniform in dimension and
nominal level. -/
theorem heterogeneousRectangle_relative_of_additive {q K c C : ℝ}
    (hq : 0 ≤ q) (hc₁ : c ≤ 1) (hC : 0 ≤ C)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} q K c C) :
    ∃ cSmall > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
      (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
      (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
      (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
      ∀ (A : ClosedRectangle d) {α : ℝ}, 0 < α → α ≤ gaussianExitProbability h.gaussianTarget A →
      heterogeneousMomentRate n q (rectangleLogScale n d α) ≤ cSmall →
      |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
        heterogeneousRectangleRelativeConstant q C *
          heterogeneousRelativeModulus (heterogeneousMomentRate n q (rectangleLogScale n d α)) := by
  obtain ⟨cSmall, hcSmall, hSmall⟩ := heterogeneous_scaledRate_smallness (C := C)
    (show 0 < (2 : ℝ) ^ (q / 2) by positivity)
  refine ⟨cSmall, hcSmall, ?_⟩
  intro Ω _ μ _ n d X h hGap hInt hMom A α hα hTail hr
  let H := rectangleLogScale n d α
  have hα₁ : α ≤ 1 := hTail.trans measureReal_le_one
  have hOne : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).mpr (by simpa using hα₁)
  have hH : 0 < H := zero_lt_one.trans_le
    (replicated_log_confidence_bounds (k := 1) h.sampleSize h.dimension Nat.one_pos hα hα₁
      (by simpa using hOne)).1
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  have hr₀ := heterogeneousMomentRate_pos (q := q) hn hH
  have hScale := hSmall (heterogeneousMomentRate n q H) hr₀ hr
  rw [← heterogeneousMomentRate_mul hH.le (by norm_num : (0 : ℝ) ≤ 2)] at hScale
  have hRel := heterogeneousRectangle_relative_of_additive_scale h hq hc₁ hC hAdd hGap hInt hMom A hα hTail
    (L := 2 * H) le_rfl hScale.1 hScale.2
  have hMod := heterogeneousRelativeModulus_momentRate_mul_le (q := q) hn hq hH (a := 2) (by norm_num)
  exact hRel.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMod hC) (by norm_num)).trans_eq (by
    unfold heterogeneousRectangleRelativeConstant H
    ring))

/-- A single relative maximum constant for the two branches of Theorem 2.8. -/
def heterogeneousMaximumRelativeConstant (q c C : ℝ) : ℝ :=
  2 * (2 + 16 * C * Real.sqrt (1 + (q / 2) * Real.log (heterogeneousMaximumLogMultiplier c)))

/-- The finite-sample maximum part of Theorem 2.8 follows from the printed
single-gap additive comparison. The cutoff and the constant are uniform in
both the dimension and the choice of the two maxima. -/
theorem heterogeneousMaximum_relative_of_additive {q K c C : ℝ}
    (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 0 ≤ C)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} q K c C) :
    ∃ cSmall > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
      (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
      (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
      (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
      ∀ (kind : MaximumKind) {b x : ℝ}, 0 ≤ b → x ≤ b →
      heterogeneousMomentRate n q (maximaLogScale n b) ≤ cSmall →
      |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
        heterogeneousMaximumRelativeConstant q c C *
          heterogeneousRelativeModulus (heterogeneousMomentRate n q (maximaLogScale n b)) := by
  let a := heterogeneousMaximumLogMultiplier c
  have ha : 1 ≤ a := by
    unfold a heterogeneousMaximumLogMultiplier
    linarith only [le_max_left (1 : ℝ) (maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4)]
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨cSmall, hcSmall, hSmall⟩ := heterogeneous_scaledRate_smallness (C := C)
    (show 0 < a ^ (q / 2) by positivity)
  refine ⟨cSmall, hcSmall, ?_⟩
  intro Ω _ μ _ n d X h hGap hInt hMom kind b x hb hxb hr
  let J := maximaLogScale n b
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hJ := heterogeneous_maximumLogScale_pos hn b
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hq : 0 ≤ q := by linarith
  have hr₀ := heterogeneousMomentRate_pos (q := q) (lt_of_lt_of_le Nat.zero_lt_one hn) hJ₀
  have hScale := hSmall (heterogeneousMomentRate n q J) hr₀ hr
  rw [← heterogeneousMomentRate_mul hJ₀.le ha₀.le] at hScale
  have hRel := heterogeneousMaximum_relative_of_additive_scale h kind hq hc hc₁ hC hAdd hGap hInt hMom hb hxb
    hScale.1 hScale.2
  have hMod := heterogeneousRelativeModulus_momentRate_mul_le
    (q := q) (lt_of_lt_of_le Nat.zero_lt_one hn) hq hJ₀ ha
  have hMiss := inv_sq_le_heterogeneousRelativeModulus_momentRate hn hJ hq₂ hq₃
  exact hRel.trans ((mul_le_mul_of_nonneg_left (add_le_add hMiss
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMod hC) (by norm_num))) (by norm_num)).trans_eq (by
      unfold heterogeneousMaximumRelativeConstant a J
      ring))

/-- The printed `log(ed/α)` range implies smallness of the finite-sample
rectangle rate with its additional sample-size logarithm. -/
theorem heterogeneousRectangleRate_tendsto_zero {d : ℕ → ℕ} {α : ℕ → ℝ} {q : ℝ}
    (hq : 2 < q) (hd : ∀ n, 0 < d n) (hα : ∀ n, 0 < α n) (hα₁ : ∀ n, α n ≤ 1)
    (hGrowth : (fun n => Real.log (Real.exp 1 * (d n : ℝ) / α n)) =o[atTop]
      fun n => (n : ℝ) ^ ((q - 2) / q)) :
    Tendsto (fun n => heterogeneousMomentRate n q (rectangleLogScale n (d n) (α n))) atTop (𝓝 0) := by
  have hExp : 0 < (q - 2) / q := div_pos (sub_pos.mpr hq) (by linarith)
  have hLog := (isLittleO_log_rpow_atTop hExp).comp_tendsto tendsto_natCast_atTop_atTop
  apply marginalMomentRectangleRate_tendsto_zero hq
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have ha : (1 : ℝ) ≤ 1 / α n := (le_div_iff₀ (hα n)).mpr (by simpa using hα₁ n)
    exact zero_le_one.trans (replicated_log_confidence_bounds (k := 1) hn (hd n) Nat.one_pos
      (hα n) (hα₁ n) (by simpa using ha)).1
  · apply (hLog.add hGrowth).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdR : (0 : ℝ) < d n := Nat.cast_pos.mpr (hd n)
    have haR : 0 < α n := hα n
    change Real.log (n : ℝ) + Real.log (Real.exp 1 * (d n : ℝ) / α n) = rectangleLogScale n (d n) (α n)
    unfold rectangleLogScale
    rw [show Real.exp 1 * (n : ℝ) * (d n : ℝ) / α n =
      (n : ℝ) * (Real.exp 1 * (d n : ℝ) / α n) by ring,
      Real.log_mul hnR.ne' (by positivity)]

/-- The relative rectangle error tends to zero uniformly over the laws and
eligible rectangles in the little-o range of Theorem 2.8. -/
theorem eventually_heterogeneousRectangle_relative_of_additive {d : ℕ → ℕ} {α : ℕ → ℝ}
    {q K c C ε : ℝ} (hq : 2 < q) (hc₁ : c ≤ 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} q K c C)
    (hd : ∀ n, 0 < d n) (hα : ∀ n, 0 < α n) (hα₁ : ∀ n, α n ≤ 1)
    (hGrowth : (fun n => Real.log (Real.exp 1 * (d n : ℝ) / α n)) =o[atTop]
      fun n => (n : ℝ) ^ ((q - 2) / q)) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ A : ClosedRectangle (d n), α n ≤ gaussianExitProbability h.gaussianTarget A →
          |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ ε := by
  obtain ⟨cSmall, hc, hFinite⟩ := heterogeneousRectangle_relative_of_additive
    (show 0 ≤ q by linarith) hc₁ hC hAdd
  have hRate := heterogeneousRectangleRate_tendsto_zero hq hd hα hα₁ hGrowth
  have hErr := (heterogeneousRelativeModulus_comp_tendsto_zero hRate).const_mul
    (heterogeneousRectangleRelativeConstant q C)
  rw [mul_zero] at hErr
  filter_upwards [hRate.eventually_le_const hc, hErr.eventually_le_const hε] with n hn hnε
  intro Ω _ μ _ X h hGap hInt hMom A hTail
  exact (hFinite h hGap hInt hMom A (hα n) hTail hn).trans hnε

/-- The dimension-uniform relative maximum error tends to zero for both
maxima at the cutoffs in Theorem 2.8. -/
theorem eventually_heterogeneousMaximum_relative_of_additive {b : ℕ → ℝ}
    {q K c C ε : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} q K c C)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) (x : ℝ), x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  obtain ⟨cSmall, hSmall, hFinite⟩ := heterogeneousMaximum_relative_of_additive hq.le hq₃ hc hc₁ hC hAdd
  have hRate : Tendsto (fun n => heterogeneousMomentRate n q (maximaLogScale n (b n))) atTop (𝓝 0) := by
    refine (marginalMomentMaximumRate_tendsto_zero hq hb).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    unfold heterogeneousMomentRate maximaLogScale dimensionLog
    rw [Real.log_mul (Real.exp_pos _).ne' (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)).ne', Real.log_exp]
  have hErr := (heterogeneousRelativeModulus_comp_tendsto_zero hRate).const_mul
    (heterogeneousMaximumRelativeConstant q c C)
  rw [mul_zero] at hErr
  filter_upwards [hRate.eventually_le_const hSmall, hErr.eventually_le_const hε] with n hn hnε
  intro d Ω _ μ _ X h hGap hInt hMom kind x hxb
  exact (hFinite h hGap hInt hMom kind (hb₀ n) hxb hn).trans hnε

/-- A higher marginal moment supplies an integrable third moment with a
constant independent of the observation and coordinate indices. -/
theorem Observations.thirdMoment_integrable_and_le_of_higher
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {q K : ℝ} (hq : 3 ≤ q)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) (i : Fin n) (j : Fin d) :
    Integrable (fun ω => |X i ω j| ^ (3 : ℝ)) μ ∧
    (∫ ω, |X i ω j| ^ (3 : ℝ) ∂μ) ≤ 1 + K := by
  have hDom : Integrable (fun ω => 1 + |X i ω j| ^ q) μ := (integrable_const _).add (hInt i j)
  have hMeas : Measurable (fun ω => |X i ω j| ^ (3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3)).measurable.comp
      (((measurable_pi_apply j).comp (h.measurable i)).abs)
  have hPoint (ω : Ω) : |X i ω j| ^ (3 : ℝ) ≤ 1 + |X i ω j| ^ q := by
    by_cases hw : |X i ω j| ≤ 1
    · have hS : |X i ω j| ^ (3 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num : (0 : ℝ) ≤ 3)
      exact hS.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) q))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hw) hq).trans (le_add_of_nonneg_left zero_le_one)
  have hF : Integrable (fun ω => |X i ω j| ^ (3 : ℝ)) μ :=
    hDom.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hPoint ω)
  refine ⟨hF, (integral_mono hF hDom hPoint).trans ?_⟩
  rw [integral_add (integrable_const _) (hInt i j), integral_const, measureReal_univ_eq_one, one_smul]
  exact add_le_add_left (hMom i j) 1

/-- A marginal moment of order at least three yields the `o(n^(1/6))`
maximum threshold range through the third-moment additive comparison. -/
theorem eventually_heterogeneousMaximum_relative_of_higher_moment {b : ℕ → ℝ}
    {q K c C ε : ℝ} (hq : 3 ≤ q) (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hAdd : HeterogeneousSingleGapAdditiveInput.{u} 3 (1 + K) c C)
    (hb₀ : ∀ n, 0 ≤ b n) (hb : b =o[atTop] fun n => (n : ℝ) ^ (1 / 6 : ℝ)) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        (∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c) →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (kind : MaximumKind) (x : ℝ), x ≤ b n →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  have hexp : ((3 : ℝ) - 2) / (2 * 3) = 1 / 6 := by norm_num
  have hb' : b =o[atTop] fun n => (n : ℝ) ^ (((3 : ℝ) - 2) / (2 * 3)) := by simpa only [hexp] using hb
  filter_upwards [eventually_heterogeneousMaximum_relative_of_additive (by norm_num : (2 : ℝ) < 3)
    le_rfl hc hc₁ hC hε hAdd hb₀ hb'] with n hn
  intro d Ω _ μ _ X h hGap hInt hMom kind x hxb
  have hThird := h.thirdMoment_integrable_and_le_of_higher hq hInt hMom
  exact hn d Ω μ X h hGap (fun i j => (hThird i j).1) (fun i j => (hThird i j).2) kind x hxb

end ModerateDeviations
