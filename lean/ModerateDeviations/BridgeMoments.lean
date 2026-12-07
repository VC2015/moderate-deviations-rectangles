import ModerateDeviations.Bridge
import ModerateDeviations.Multipliers
import ModerateDeviations.Replication
import Mathlib.MeasureTheory.Integral.Prod

/-! Survival moments for independent draws sharing one observed sample. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal

noncomputable section

/-- Draw the sample once, then draw all the marks independently on its
product with the sample space. -/
def sharedSampleNoExitProbability {Ω E V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (m : ℕ) (μ : Measure Ω) (ν : Measure E)
    (draw : Ω × E → V) (A : Set V) : ℝ :=
  (μ.prod (copyMeasure m ν)).real {z | ∀ r, draw (z.1, z.2 r) ∈ A}

/-- The actual joint no-exit probability is the corresponding moment
of the one-draw conditional survival probability. -/
theorem sharedSampleNoExitProbability_eq_integral {Ω E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace V]
    (m : ℕ) (μ : Measure Ω) (ν : Measure E) [IsProbabilityMeasure ν]
    (draw : Ω × E → V) (hDraw : Measurable draw) {A : Set V} (hA : MeasurableSet A) :
    sharedSampleNoExitProbability m μ ν draw A =
      ∫ ω, (ν.real ((fun e => draw (ω, e)) ⁻¹' A)) ^ m ∂μ := by
  let event : Set (Ω × (Fin m → E)) := {z | ∀ r, draw (z.1, z.2 r) ∈ A}
  have hEvent : MeasurableSet event := by
    have hEval (r : Fin m) : Measurable (fun z : Ω × (Fin m → E) => draw (z.1, z.2 r)) :=
      hDraw.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
    simp only [event, Set.setOf_forall]
    exact MeasurableSet.iInter (fun r => hEval r hA)
  have hSection (ω : Ω) :
      (copyMeasure m ν).real (Prod.mk ω ⁻¹' event) =
        (ν.real ((fun e => draw (ω, e)) ⁻¹' A)) ^ m := by
    have hFix : Measurable (fun e => draw (ω, e)) := hDraw.comp measurable_prodMk_left
    have h := copy_survival_probability m ν hFix hA
    rw [measureReal_compl (hFix hA), measureReal_univ_eq_one, sub_sub_cancel] at h
    exact h
  change ((μ.prod (copyMeasure m ν)) event).toReal = _
  rw [Measure.prod_apply hEvent,
    ← integral_toReal (measurable_measure_prodMk_left hEvent).aemeasurable
      (ae_of_all _ fun ω => measure_lt_top (copyMeasure m ν) (Prod.mk ω ⁻¹' event))]
  exact integral_congr_ae (ae_of_all _ hSection)

private theorem integrable_conditionalNoExitPower {Ω E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace V]
    (m : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (draw : Ω × E → V)
    (hDraw : Measurable draw) {A : Set V} (hA : MeasurableSet A) :
    Integrable (fun ω => (ν.real ((fun e => draw (ω, e)) ⁻¹' A)) ^ m) μ := by
  have hMeas : Measurable (fun ω => ν.real ((fun e => draw (ω, e)) ⁻¹' A)) :=
    (measurable_measure_prodMk_left (ν := ν) (hDraw hA)).ennreal_toReal
  refine (integrable_const (1 : ℝ)).mono' (hMeas.pow_const m).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have hNonneg : 0 ≤ ν.real ((fun e => draw (ω, e)) ⁻¹' A) := measureReal_nonneg
  have hLe : ν.real ((fun e => draw (ω, e)) ⁻¹' A) ≤ 1 := measureReal_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hNonneg _)]
  simpa using pow_le_pow_left₀ hNonneg hLe m

/-- An averaged conditional comparison bounds the difference between two
actual replicated survival probabilities on the shared sample. -/
theorem sharedSampleNoExitProbability_sub_le_integral {Ω E F V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace V]
    (m : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (ξ : Measure F) [IsProbabilityMeasure ξ]
    (draw : Ω × E → V) (signDraw : Ω × F → V)
    (hDraw : Measurable draw) (hSign : Measurable signDraw)
    {A : Set V} (hA : MeasurableSet A) :
    |sharedSampleNoExitProbability m μ ν draw A -
      sharedSampleNoExitProbability m μ ξ signDraw A| ≤
      ∫ ω, |(ν.real ((fun e => draw (ω, e)) ⁻¹' A)) ^ m -
        (ξ.real ((fun e => signDraw (ω, e)) ⁻¹' A)) ^ m| ∂μ := by
  rw [sharedSampleNoExitProbability_eq_integral m μ ν draw hDraw hA,
    sharedSampleNoExitProbability_eq_integral m μ ξ signDraw hSign hA]
  rw [← integral_sub (integrable_conditionalNoExitPower m μ ν draw hDraw hA)
    (integrable_conditionalNoExitPower m μ ξ signDraw hSign hA)]
  exact abs_integral_le_integral_abs

/-- The conditional multiplier exit probability of the actual Gaussian
transform, holding the original observed array fixed. -/
def multiplierConditionalExit {Ω : Type*} {n d : ℕ} (centered standardized : Bool)
    (X : Fin n → Ω → Vector d) (A : Set (Vector d)) (ω : Ω) : ℝ :=
  (multiplierLaw centered standardized (fun i => X i ω)).real Aᶜ

theorem measurable_multiplierConditionalExit {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    (hX : ∀ i, Measurable (X i)) {A : Set (Vector d)} (hA : MeasurableSet A) :
    Measurable (multiplierConditionalExit centered standardized X A) :=
  ((multiplierKernel centered standardized X hX).measurable_coe hA.compl).ennreal_toReal

def sharedMultiplierNoExitProbability {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (m : ℕ) (μ : Measure Ω) (centered standardized : Bool)
    (X : Fin n → Ω → Vector d) (A : Set (Vector d)) : ℝ :=
  sharedSampleNoExitProbability m μ (standardGaussian n)
    (fun z => multiplierDraw centered standardized (fun i => X i z.1) z.2) A

/-- Conditional survival is the complement of the actual multiplier exit. -/
theorem multiplierSectionNoExit_eq_one_sub {Ω : Type*} {n d : ℕ}
    (centered standardized : Bool) (X : Fin n → Ω → Vector d) (ω : Ω)
    {A : Set (Vector d)} (hA : MeasurableSet A) :
    (standardGaussian n).real (multiplierDraw centered standardized (fun i => X i ω) ⁻¹' A) =
      1 - multiplierConditionalExit centered standardized X A ω := by
  let sample := fun i => X i ω
  let ν := multiplierLaw centered standardized sample
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hMap : ν.real A =
      (standardGaussian n).real (multiplierDraw centered standardized sample ⁻¹' A) := by
    simp only [ν, multiplierLaw, Measure.real,
      Measure.map_apply (measurable_multiplierDraw_fixed centered standardized sample) hA]
  change (standardGaussian n).real (multiplierDraw centered standardized sample ⁻¹' A) =
    1 - ν.real Aᶜ
  rw [← hMap, measureReal_compl hA, measureReal_univ_eq_one, sub_sub_cancel]

/-- Both moments in Appendix E are joint survival probabilities, with the
same sample used in every Gaussian multiplier block. -/
theorem sharedMultiplierNoExitProbability_eq_power_moment {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (m : ℕ) (μ : Measure Ω) (centered standardized : Bool)
    (X : Fin n → Ω → Vector d) (hX : ∀ i, Measurable (X i))
    {A : Set (Vector d)} (hA : MeasurableSet A) :
    sharedMultiplierNoExitProbability m μ centered standardized X A =
      ∫ ω, (1 - multiplierConditionalExit centered standardized X A ω) ^ m ∂μ := by
  rw [sharedMultiplierNoExitProbability, sharedSampleNoExitProbability_eq_integral
    m μ (standardGaussian n) _ (measurable_multiplierDraw centered standardized X hX) hA]
  simp_rw [multiplierSectionNoExit_eq_one_sub centered standardized X _ hA]

/-- The probability-level bridge to conditional relative accuracy once
the two additive shared-sample product comparisons have been proved. -/
theorem multiplierBridge_relative_of_shared_survival {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (centered standardized : Bool)
    (X : Fin n → Ω → Vector d) (hX : ∀ i, Measurable (X i))
    (target : Measure (Vector d)) [IsProbabilityMeasure target]
    {A : Set (Vector d)} (hA : MeasurableSet A) (hp : 0 < target.real Aᶜ)
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hCompared : ∀ m : ℕ,
      m = replicationCount (target.real Aᶜ) ∨ m = 2 * replicationCount (target.real Aᶜ) →
      |sharedMultiplierNoExitProbability m μ centered standardized X A -
        (copyMeasure m target).real {z | ∀ r, z r ∈ A}| ≤ δ) :
    μ.real {ω | ε < |multiplierConditionalExit centered standardized X A ω /
      target.real Aᶜ - 1|} ≤ 768 * δ / ε ^ 2 := by
  have hTarget (m : ℕ) :
      (copyMeasure m target).real {z | ∀ r, z r ∈ A} = (1 - target.real Aᶜ) ^ m := by
    simpa only [id_eq, Set.preimage_id] using
      (copy_survival_probability m target measurable_id hA)
  apply bridge_relative_of_power_moments μ
    (measurable_multiplierConditionalExit centered standardized X hX hA)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hp measureReal_le_one hε hε₁
  · have h := hCompared (replicationCount (target.real Aᶜ)) (Or.inl rfl)
    rwa [sharedMultiplierNoExitProbability_eq_power_moment _ μ centered standardized X hX hA,
      hTarget] at h
  · have h := hCompared (2 * replicationCount (target.real Aᶜ)) (Or.inr rfl)
    rwa [sharedMultiplierNoExitProbability_eq_power_moment _ μ centered standardized X hX hA,
      hTarget] at h

/-- The fair sign law used for the shared-data Rademacher bridge. -/
def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure rademacherLaw where
  measure_univ := by
    simp [rademacherLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ← add_mul]
    simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

theorem integrable_rademacherLaw (f : ℝ → ℝ) : Integrable f rademacherLaw := by
  unfold rademacherLaw
  exact (integrable_dirac.smul_measure (by norm_num)).add_measure
    (integrable_dirac.smul_measure (by norm_num))

theorem integral_rademacherLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherLaw = (f (-1) + f 1) / 2 := by
  have hInt (a : ℝ) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    integrable_dirac.smul_measure (by norm_num)
  rw [rademacherLaw, integral_add_measure (hInt (-1)) (hInt 1)]
  norm_num [integral_smul_measure, ENNReal.toReal_div, smul_eq_mul]
  ring

/-- One independent sign for each observation and each replicate. -/
def bridgeSignLaw (m n : ℕ) : Measure (Fin m → Vector n) :=
  copyMeasure m (copyMeasure n rademacherLaw)

instance (m n : ℕ) : IsProbabilityMeasure (bridgeSignLaw m n) := by
  unfold bridgeSignLaw
  infer_instance

private theorem measurable_bridgeSignEval {m n : ℕ} (r : Fin m) (i : Fin n) :
    Measurable (fun e : Fin m → Vector n => e r i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply r)

theorem map_bridgeSignEval {m n : ℕ} (r : Fin m) (i : Fin n) :
    (bridgeSignLaw m n).map (fun e => e r i) = rademacherLaw := by
  unfold bridgeSignLaw
  change (copyMeasure m (copyMeasure n rademacherLaw)).map
    ((fun x : Vector n => x i) ∘ (fun e : Fin m → Vector n => e r)) = _
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply r),
    map_copy_eval, map_copy_eval]

theorem integral_bridgeSignEval {m n : ℕ} (r : Fin m) (i : Fin n) (f : ℝ → ℝ)
    (hF : Measurable f) :
    ∫ e : Fin m → Vector n, f (e r i) ∂bridgeSignLaw m n = (f (-1) + f 1) / 2 := by
  rw [← integral_map (measurable_bridgeSignEval r i).aemeasurable hF.aestronglyMeasurable,
    map_bridgeSignEval, integral_rademacherLaw]

private theorem integrable_bridgeSignEval {m n : ℕ} (r : Fin m) (i : Fin n) :
    Integrable (fun e : Fin m → Vector n => e r i) (bridgeSignLaw m n) := by
  have h := integrable_rademacherLaw id
  rw [← map_bridgeSignEval r i] at h
  exact h.comp_measurable (measurable_bridgeSignEval r i)

/-- Products of signs from different replicates have mean zero at the
same observation. The diagonal second moment is one. -/
theorem integral_bridgeSignEval_mul {m n : ℕ} (r s : Fin m) (i : Fin n) :
    (∫ e : Fin m → Vector n, e r i * e s i ∂bridgeSignLaw m n) =
      if r = s then 1 else 0 := by
  by_cases hrs : r = s
  · subst s
    rw [if_pos rfl]
    simp_rw [← pow_two]
    rw [integral_bridgeSignEval r i (fun x => x ^ 2) (measurable_id.pow_const 2)]
    norm_num
  · rw [if_neg hrs]
    have hInd : IndepFun (fun e : Fin m → Vector n => e r i) (fun e => e s i)
        (bridgeSignLaw m n) :=
      ((iIndepFun_copy_eval m (copyMeasure n rademacherLaw)).indepFun hrs).comp
        (measurable_pi_apply i) (measurable_pi_apply i)
    calc
      _ = (∫ e : Fin m → Vector n, id (e r i) ∂bridgeSignLaw m n) *
          (∫ e : Fin m → Vector n, id (e s i) ∂bridgeSignLaw m n) :=
        hInd.integral_mul_of_integrable (integrable_bridgeSignEval r i)
          (integrable_bridgeSignEval s i)
      _ = 0 := by
        rw [integral_bridgeSignEval r i id measurable_id]
        norm_num

/-- The contribution of one observation to a replicate of the signed sum. -/
def bridgeSignRow {Ω : Type*} {m n d : ℕ} (Y : Fin n → Ω → Vector d)
    (i : Fin n) (z : Ω × (Fin m → Vector n)) (r : Fin m) (j : Fin d) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * Y i z.1 j * z.2 r i

theorem sum_bridgeSignRow_eq_draw {Ω : Type*} {m n d : ℕ} (Y : Fin n → Ω → Vector d)
    (z : Ω × (Fin m → Vector n)) (r : Fin m) (j : Fin d) :
    (∑ i, bridgeSignRow Y i z r j) =
      multiplierDraw false false (fun i => Y i z.1) (z.2 r) j := by
  simp only [multiplierDraw, Matrix.mulVec, dotProduct, multiplierCoefficients,
    multiplierResidual, multiplierDenominator, Bool.false_eq_true, if_false,
    bridgeSignRow, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bridgeSignRow_conditional_centered {Ω : Type*} {m n d : ℕ}
    (Y : Fin n → Ω → Vector d) (i : Fin n) (ω : Ω) (r : Fin m) (j : Fin d) :
    ∫ e : Fin m → Vector n, bridgeSignRow Y i (ω, e) r j ∂bridgeSignLaw m n = 0 := by
  change (∫ e : Fin m → Vector n, ((Real.sqrt (n : ℝ))⁻¹ * Y i ω j) * id (e r i)
    ∂bridgeSignLaw m n) = 0
  rw [integral_const_mul, integral_bridgeSignEval r i id measurable_id]
  norm_num

theorem bridgeSignRow_unconditional_centered {Ω : Type*} [MeasurableSpace Ω] {m n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin n → Ω → Vector d)
    (i : Fin n) (r : Fin m) (j : Fin d) :
    ∫ z : Ω × (Fin m → Vector n), bridgeSignRow Y i z r j
      ∂μ.prod (bridgeSignLaw m n) = 0 := by
  unfold bridgeSignRow
  rw [integral_prod_mul (μ := μ) (ν := bridgeSignLaw m n)
    (fun ω => (Real.sqrt (n : ℝ))⁻¹ * Y i ω j) (fun e => e r i)]
  change (∫ ω, (Real.sqrt (n : ℝ))⁻¹ * Y i ω j ∂μ) *
    (∫ e : Fin m → Vector n, id (e r i) ∂bridgeSignLaw m n) = 0
  rw [integral_bridgeSignEval r i id measurable_id]
  norm_num

/-- At a fixed sample, the cross-block second moments vanish. The
within-block moment retains the sample row. -/
theorem bridgeSignRow_conditional_cross {Ω : Type*} {m n d : ℕ}
    (Y : Fin n → Ω → Vector d) (i : Fin n) (ω : Ω)
    (r s : Fin m) (j k : Fin d) :
    (∫ e : Fin m → Vector n, bridgeSignRow Y i (ω, e) r j *
      bridgeSignRow Y i (ω, e) s k ∂bridgeSignLaw m n) =
      if r = s then (1 / (n : ℝ)) * (Y i ω j * Y i ω k) else 0 := by
  have hScale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 / (n : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  have hFactor (e : Fin m → Vector n) :
      bridgeSignRow Y i (ω, e) r j * bridgeSignRow Y i (ω, e) s k =
        ((1 / (n : ℝ)) * (Y i ω j * Y i ω k)) * (e r i * e s i) := by
    unfold bridgeSignRow
    rw [← hScale]
    ring
  simp_rw [hFactor]
  rw [integral_const_mul, integral_bridgeSignEval_mul]
  split_ifs <;> simp

/-- Averaging over the shared data keeps the covariance block diagonal
and replaces the within-block empirical second moment by its expectation. -/
theorem bridgeSignRow_unconditional_cross {Ω : Type*} [MeasurableSpace Ω] {m n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin n → Ω → Vector d)
    (i : Fin n) (r s : Fin m) (j k : Fin d) :
    (∫ z : Ω × (Fin m → Vector n), bridgeSignRow Y i z r j *
      bridgeSignRow Y i z s k ∂μ.prod (bridgeSignLaw m n)) =
      if r = s then (1 / (n : ℝ)) * (∫ ω, Y i ω j * Y i ω k ∂μ) else 0 := by
  have hScale : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 / (n : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  have hFactor (z : Ω × (Fin m → Vector n)) :
      bridgeSignRow Y i z r j * bridgeSignRow Y i z s k =
        ((1 / (n : ℝ)) * (Y i z.1 j * Y i z.1 k)) * (z.2 r i * z.2 s i) := by
    unfold bridgeSignRow
    rw [← hScale]
    ring
  simp_rw [hFactor]
  rw [integral_prod_mul (μ := μ) (ν := bridgeSignLaw m n)
    (fun ω => (1 / (n : ℝ)) * (Y i ω j * Y i ω k))
    (fun e => e r i * e s i), integral_const_mul, integral_bridgeSignEval_mul]
  split_ifs <;> simp

/-- The shared-data probability of all signed sums lying in the rectangle.
Using raw coefficients gives the normalization by the square root of the sample size. -/
def sharedRademacherNoExitProbability {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (m : ℕ) (μ : Measure Ω) (Y : Fin n → Ω → Vector d) (A : Set (Vector d)) : ℝ :=
  sharedSampleNoExitProbability m μ (copyMeasure n rademacherLaw)
    (fun z => multiplierDraw false false (fun i => Y i z.1) z.2) A

/-- The conditional and unconditional probability comparisons in the
Rademacher bridge combine into the actual multiplier error. The analytic
estimates on the two replicated spaces are explicit hypotheses. -/
theorem multiplierBridge_relative_of_rademacher_comparisons {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (centered standardized : Bool)
    (X Y : Fin n → Ω → Vector d) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (target : Measure (Vector d)) [IsProbabilityMeasure target]
    {A : Set (Vector d)} (hA : MeasurableSet A) (hp : 0 < target.real Aᶜ)
    {ε δConditional δPopulation : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hConditional : ∀ m : ℕ,
      m = replicationCount (target.real Aᶜ) ∨ m = 2 * replicationCount (target.real Aᶜ) →
      (∫ ω, |(1 - multiplierConditionalExit centered standardized X A ω) ^ m -
        ((copyMeasure n rademacherLaw).real
          (multiplierDraw false false (fun i => Y i ω) ⁻¹' A)) ^ m| ∂μ) ≤ δConditional)
    (hPopulation : ∀ m : ℕ,
      m = replicationCount (target.real Aᶜ) ∨ m = 2 * replicationCount (target.real Aᶜ) →
      |sharedRademacherNoExitProbability m μ Y A -
        (copyMeasure m target).real {z | ∀ r, z r ∈ A}| ≤ δPopulation) :
    μ.real {ω | ε < |multiplierConditionalExit centered standardized X A ω /
      target.real Aᶜ - 1|} ≤ 768 * (δConditional + δPopulation) / ε ^ 2 := by
  apply multiplierBridge_relative_of_shared_survival μ centered standardized X hX target hA hp
    hε hε₁
  intro m hm
  have hAvg := sharedSampleNoExitProbability_sub_le_integral
    m μ (standardGaussian n) (copyMeasure n rademacherLaw) _ _
    (measurable_multiplierDraw centered standardized X hX)
    (measurable_multiplierDraw false false Y hY) hA
  simp_rw [multiplierSectionNoExit_eq_one_sub centered standardized X _ hA] at hAvg
  exact (abs_sub_le _ (sharedRademacherNoExitProbability m μ Y A) _).trans
    (add_le_add (hAvg.trans (hConditional m hm)) (hPopulation m hm))

end

end ModerateDeviations
