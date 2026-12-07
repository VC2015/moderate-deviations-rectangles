import ModerateDeviations.Model
import RectangleCLTCompanion.SubexponentialGap
import Mathlib.Analysis.MeanInequalitiesPow

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- The normalized exponent in the manuscript's marginal Orlicz condition. -/
def weibullEnergy (K γ x : ℝ) : ℝ := (|x| / K) ^ γ

/-- The integrability field is needed because the real Bochner integral is totalized. -/
structure OrliczMomentBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (K γ : ℝ) : Prop where
  measurable : Measurable X
  scale_pos : 0 < K
  integrable_exp : Integrable (fun ω => Real.exp (weibullEnergy K γ (X ω))) μ
  integral_exp_le : (∫ ω, Real.exp (weibullEnergy K γ (X ω)) ∂μ) ≤ 2

theorem weibullEnergy_eq_rpow_div {K γ x : ℝ} (hK : 0 ≤ K) :
    weibullEnergy K γ x = |x| ^ γ / K ^ γ :=
  Real.div_rpow (abs_nonneg x) hK γ

/-- The cutoff at exponent `a`; the manuscript uses `a = 4 * log (e * n)`. -/
def orliczClipThreshold (K γ a : ℝ) : ℝ := K * a ^ (1 / γ)

theorem orliczClipThreshold_nonneg {K γ a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) :
    0 ≤ orliczClipThreshold K γ a := mul_nonneg hK (Real.rpow_nonneg ha _)

private theorem le_one_add_rpow {y γ : ℝ} (hy : 0 ≤ y) (hγ : 1 ≤ γ) :
    y ≤ 1 + y ^ γ := by
  by_cases h : 1 ≤ y
  · have hpow := Real.rpow_le_rpow_of_exponent_le h hγ
    rw [Real.rpow_one] at hpow
    linarith
  · linarith [Real.rpow_nonneg hy γ]

private theorem clipResidual_energy_le {K γ a x : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a)
    (hx : orliczClipThreshold K γ a < |x|) :
    a + (|clipResidual (orliczClipThreshold K γ a) x| / K) ^ γ ≤ weibullEnergy K γ x := by
  let T := orliczClipThreshold K γ a
  let r := |clipResidual T x|
  have hT : 0 ≤ T := orliczClipThreshold_nonneg hK.le ha
  have hγ' : γ ≠ 0 := (zero_lt_one.trans_le hγ).ne'
  have hr : r = |x| - T := abs_clipResidual_eq_sub hT hx
  have hScale : a ^ (1 / γ) + r / K = |x| / K := by
    rw [hr, sub_div]
    dsimp [T, orliczClipThreshold]
    rw [mul_div_cancel_left₀ _ hK.ne']
    ring
  have hAdd := Real.add_rpow_le_rpow_add (Real.rpow_nonneg ha (1 / γ))
    (div_nonneg (abs_nonneg _) hK.le : 0 ≤ r / K) hγ
  rw [hScale, one_div, Real.rpow_inv_rpow ha hγ'] at hAdd
  exact hAdd

private theorem exp_clipResidual_le_pointwise {K γ a : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (x : ℝ) :
    Real.exp (|clipResidual (orliczClipThreshold K γ a) x| / K) ≤
      1 + (Real.exp 1 * Real.exp (-a)) * Real.exp (weibullEnergy K γ x) := by
  let T := orliczClipThreshold K γ a
  let y := |clipResidual T x| / K
  by_cases hx : |x| ≤ T
  · rw [clipResidual_eq_zero hx, abs_zero, zero_div, Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  · have hEnergy := clipResidual_energy_le hK hγ ha (lt_of_not_ge hx)
    have hY : 0 ≤ y := div_nonneg (abs_nonneg _) hK.le
    have hExp : Real.exp y ≤ Real.exp (1 + (weibullEnergy K γ x - a)) := by
      apply Real.exp_le_exp.mpr
      change a + y ^ γ ≤ weibullEnergy K γ x at hEnergy
      linarith [le_one_add_rpow hY hγ]
    calc
      _ ≤ Real.exp (1 + (weibullEnergy K γ x - a)) := hExp
      _ = (Real.exp 1 * Real.exp (-a)) * Real.exp (weibullEnergy K γ x) := by
        rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

private theorem clipResidual_sq_le_pointwise {K γ a : ℝ}
    (hK : 0 < K) (hγ : 1 ≤ γ) (ha : 0 ≤ a) (x : ℝ) :
    clipResidual (orliczClipThreshold K γ a) x ^ 2 ≤
      (2 * Real.exp 1 * K ^ 2 * Real.exp (-a)) * Real.exp (weibullEnergy K γ x) := by
  let T := orliczClipThreshold K γ a
  let y := |clipResidual T x| / K
  have hY : 0 ≤ y := div_nonneg (abs_nonneg _) hK.le
  by_cases hx : |x| ≤ T
  · rw [clipResidual_eq_zero hx]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  · have hEnergy := clipResidual_energy_le hK hγ ha (lt_of_not_ge hx)
    have hExp : Real.exp y ≤ Real.exp (1 + (weibullEnergy K γ x - a)) := by
      apply Real.exp_le_exp.mpr
      change a + y ^ γ ≤ weibullEnergy K γ x at hEnergy
      linarith [le_one_add_rpow hY hγ]
    have hSq : y ^ 2 ≤ 2 * Real.exp y := by
      have h := Real.pow_div_factorial_le_exp y hY 2
      norm_num at h
      linarith
    calc
      _ = y ^ 2 * K ^ 2 := by
        dsimp only [y, T]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hK.ne'), sq_abs]
      _ ≤ (2 * Real.exp y) * K ^ 2 := mul_le_mul_of_nonneg_right hSq (sq_nonneg K)
      _ ≤ (2 * Real.exp (1 + (weibullEnergy K γ x - a))) * K ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num)) (sq_nonneg K)
      _ = _ := by rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]; ring

namespace OrliczMomentBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {K γ a : ℝ}

/-- The discarded magnitude has the scaled sub-Weibull tail after clipping. -/
theorem residual_tail_le [IsFiniteMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < |clipResidual (orliczClipThreshold K γ a) (X ω)|} ≤
      2 * Real.exp (-a) * Real.exp (-((s / K) ^ γ)) := by
  let T := orliczClipThreshold K γ a
  let b := a + (s / K) ^ γ
  have hSet : {ω | s < |clipResidual T (X ω)|} ⊆
      {ω | Real.exp b ≤ Real.exp (weibullEnergy K γ (X ω))} := by
    intro ω hω
    have hr : s < |clipResidual T (X ω)| := hω
    have hx : T < |X ω| := by
      by_contra hbad
      rw [clipResidual_eq_zero (le_of_not_gt hbad), abs_zero] at hr
      exact (not_lt_of_ge hs) hr
    have hh := clipResidual_energy_le h.scale_pos hγ ha hx
    have hLe : (s / K) ^ γ ≤ (|clipResidual T (X ω)| / K) ^ γ :=
      Real.rpow_le_rpow (div_nonneg hs h.scale_pos.le)
        (div_le_div_of_nonneg_right hr.le h.scale_pos.le) (zero_le_one.trans hγ)
    exact Real.exp_le_exp.mpr ((add_le_add_left hLe a).trans hh)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => Real.exp_nonneg (weibullEnergy K γ (X ω)))) h.integrable_exp (Real.exp b)
  have hBound := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSet) (Real.exp_nonneg b)).trans
    (hMarkov.trans h.integral_exp_le)
  calc
    _ ≤ 2 / Real.exp b := (le_div_iff₀ (Real.exp_pos b)).2 (by simpa only [mul_comm] using hBound)
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.exp_neg, show -b = -a + -((s / K) ^ γ) by dsimp [b]; ring,
        Real.exp_add]
      ring

theorem integrable_exp_residual [IsFiniteMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    Integrable (fun ω => Real.exp (|clipResidual (orliczClipThreshold K γ a) (X ω)| / K)) μ := by
  have hm := ((continuous_abs.measurable.comp
    ((clipResidual_continuous (orliczClipThreshold K γ a)).measurable.comp h.measurable)).div_const K).exp
  exact ((integrable_const (1 : ℝ)).add
    (h.integrable_exp.const_mul (Real.exp 1 * Real.exp (-a)))).mono' hm.aestronglyMeasurable
      (ae_of_all μ (fun ω => by
        simpa only [Pi.add_apply, Real.norm_eq_abs, Real.abs_exp] using
          exp_clipResidual_le_pointwise h.scale_pos hγ ha (X ω)))

/-- A linear exponential moment for the clipped residual, at scale `K`. -/
theorem integral_exp_residual_le [IsProbabilityMeasure μ] (h : OrliczMomentBound μ X K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    (∫ ω, Real.exp (|clipResidual (orliczClipThreshold K γ a) (X ω)| / K) ∂μ) ≤
      1 + 2 * Real.exp 1 * Real.exp (-a) := by
  let D := Real.exp 1 * Real.exp (-a)
  calc
    _ ≤ ∫ ω, 1 + D * Real.exp (weibullEnergy K γ (X ω)) ∂μ :=
      integral_mono (h.integrable_exp_residual hγ ha)
        ((integrable_const (1 : ℝ)).add (h.integrable_exp.const_mul D))
        (fun ω => exp_clipResidual_le_pointwise h.scale_pos hγ ha (X ω))
    _ = 1 + D * (∫ ω, Real.exp (weibullEnergy K γ (X ω)) ∂μ) := by
      rw [integral_add (integrable_const (1 : ℝ)) (h.integrable_exp.const_mul D), integral_const_mul]
      simp
    _ ≤ 1 + D * 2 := add_le_add_left (mul_le_mul_of_nonneg_left h.integral_exp_le (by positivity)) 1
    _ = _ := by dsimp [D]; ring

theorem integrable_residual_sq (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    Integrable (fun ω => clipResidual (orliczClipThreshold K γ a) (X ω) ^ 2) μ := by
  have hm := ((clipResidual_continuous (orliczClipThreshold K γ a)).measurable.comp h.measurable).pow_const 2
  refine (h.integrable_exp.const_mul (2 * Real.exp 1 * K ^ 2 * Real.exp (-a))).mono'
    hm.aestronglyMeasurable (ae_of_all μ (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact clipResidual_sq_le_pointwise h.scale_pos hγ ha (X ω)

/-- The actual residual coordinate second moment at the stated cutoff. -/
theorem integral_residual_sq_le (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    (∫ ω, clipResidual (orliczClipThreshold K γ a) (X ω) ^ 2 ∂μ) ≤
      4 * Real.exp 1 * K ^ 2 * Real.exp (-a) := by
  let D := 2 * Real.exp 1 * K ^ 2 * Real.exp (-a)
  calc
    _ ≤ ∫ ω, D * Real.exp (weibullEnergy K γ (X ω)) ∂μ :=
      integral_mono (h.integrable_residual_sq hγ ha) (h.integrable_exp.const_mul D)
        (fun ω => clipResidual_sq_le_pointwise h.scale_pos hγ ha (X ω))
    _ = D * (∫ ω, Real.exp (weibullEnergy K γ (X ω)) ∂μ) := integral_const_mul D _
    _ ≤ D * 2 := mul_le_mul_of_nonneg_left h.integral_exp_le (by positivity)
    _ = _ := by dsimp [D]; ring

end OrliczMomentBound

/-- Centered clipped observations retain independence, with a deterministic
maximum norm envelope twice the clipping threshold. -/
theorem orliczCenteredClippedRows_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) {K γ a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) :
    BoundedIndependentHypotheses μ (centeredClippedRows μ X (orliczClipThreshold K γ a))
      (2 * orliczClipThreshold K γ a) :=
  centeredClippedRows_boundedHypotheses h.measurable h.independent (orliczClipThreshold_nonneg hK ha)

section ClippedArray

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The original sum splits pointwise into the centered clipped sum and the
centered residual sum at any nonnegative cutoff. -/
theorem ordinarySum_eq_clipped_add_residual (h : Observations μ X)
    {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    ordinarySum X ω = sumVector (normalizedClippedRows μ X T) ω +
      sumVector (normalizedResidualRows μ X T) ω := by
  have hRow (i : Fin n) (j : Fin d) :
      centeredClippedRows μ X T i ω j + centeredResidualRows μ X T i ω j = X i ω j := by
    have hi := (h.squareIntegrable i j).integrable (by norm_num)
    have hc := integrable_clipped_coordinate (μ := μ) h.measurable hT i j
    have hm : (∫ a, clipResidual T (X i a j) ∂μ) = -(∫ a, clipAt T (X i a j) ∂μ) := by
      simp only [clipResidual]
      rw [integral_sub hi hc, h.centered i j, zero_sub]
    simp only [centeredClippedRows, centeredResidualRows]
    rw [hm]
    simp only [clipResidual]
    ring
  ext j
  simp only [ordinarySum, normalizedObservationSum, normalizedClippedRows, normalizedResidualRows,
    sumVector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, hRow i j]

/-- The variance bound for an independent, normalized sum of actual centered
residual coordinates. The `n⁻¹` scale cancels the sum of the row bounds. -/
theorem orliczNormalizedResidual_meanSquare_le (h : Observations μ X) {K γ a : ℝ}
    (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (j : Fin d) :
    (∫ ω, sumVector (normalizedResidualRows μ X (orliczClipThreshold K γ a)) ω j ^ 2 ∂μ) ≤
      4 * Real.exp 1 * K ^ 2 * Real.exp (-a) := by
  let T := orliczClipThreshold K γ a
  let D := 4 * Real.exp 1 * K ^ 2 * Real.exp (-a)
  let U := centeredResidualRows μ X T
  have hRaw (i : Fin n) (j : Fin d) :
      MemLp (fun ω => clipResidual T (X i ω j)) 2 μ := by
    have hm := (clipResidual_continuous T).measurable.comp (hMom i j).measurable
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      ((hMom i j).integrable_residual_sq hγ ha)
  have hLp (i : Fin n) (j : Fin d) : MemLp (fun ω => U i ω j) 2 μ :=
    (hRaw i j).sub (memLp_const _)
  have hZero (i : Fin n) (j : Fin d) : (∫ ω, U i ω j ∂μ) = 0 := by
    simp only [U, centeredResidualRows]
    rw [integral_sub ((hRaw i j).integrable (by norm_num)) (integrable_const _)]
    simp
  have hsLp := memLp_sumVector_coordinate hLp j
  have hMean := integral_sumVector_coordinate_zero (fun i j => (hLp i j).integrable (by norm_num))
    hZero j
  have hind := centeredResidualRows_independent h.independent T
  have hvar : variance (fun ω => sumVector U ω j) μ =
      ∑ i, variance (fun ω => U i ω j) μ := by
    simp only [sumVector, Finset.sum_apply]
    rw [show (fun ω => ∑ i : Fin n, U i ω j) = (∑ i : Fin n, fun ω => U i ω j) by
      funext ω
      simp only [Finset.sum_apply]]
    exact IndepFun.variance_sum (s := Finset.univ) (fun i _ => hLp i j)
      (fun i _ k _ hik => (hind.indepFun hik).comp
        (measurable_pi_apply j) (measurable_pi_apply j))
  have hvarLe : variance (fun ω => sumVector U ω j) μ ≤ (n : ℝ) * D := by
    rw [hvar]
    calc
      _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum (fun i _ =>
        (variance_le_expectation_sq (hLp i j).aestronglyMeasurable).trans
          ((integral_centered_sq_le (hRaw i j)).trans ((hMom i j).integral_residual_sq_le hγ ha)))
      _ = _ := by simp
  have hfun : (fun ω => sumVector (normalizedResidualRows μ X T) ω j) =
      (fun ω => (Real.sqrt (n : ℝ))⁻¹ * sumVector U ω j) := by
    funext ω
    simp only [sumVector, Finset.sum_apply, normalizedResidualRows, Pi.smul_apply,
      smul_eq_mul, U, Finset.mul_sum]
  have hnp : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize)
  have hscale : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * (n : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hnp.le]
    exact inv_mul_cancel₀ hnp.ne'
  have hVarToMoment : variance (fun ω => sumVector U ω j) μ =
      ∫ ω, sumVector U ω j ^ 2 ∂μ := by
    rw [variance_def' hsLp, hMean]
    simp only [Pi.pow_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  change (∫ ω, (fun ω => sumVector (normalizedResidualRows μ X T) ω j) ω ^ 2 ∂μ) ≤ D
  rw [hfun]
  simp_rw [mul_pow]
  rw [integral_const_mul, ← hVarToMoment]
  calc
    _ ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * ((n : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hvarLe (sq_nonneg _)
    _ = D := by rw [← mul_assoc, hscale, one_mul]

/-- The marginal standard deviations of the centered clipped ordinary sum. -/
def clippedStandardDeviation (μ : Measure Ω) (X : Fin n → Ω → Vector d) (T : ℝ) : Vector d :=
  fun j => Real.sqrt (covariance μ (sumVector (normalizedClippedRows μ X T)) j j)

/-- Coordinates are rescaled after clipping and centering, using the actual
standard deviations of the clipped sum. -/
def standardizedClippedRows (μ : Measure Ω) (X : Fin n → Ω → Vector d) (T : ℝ) :
    Fin n → Ω → Vector d :=
  fun i ω => diagonalScale (fun j => (clippedStandardDeviation μ X T j)⁻¹)
    (centeredClippedRows μ X T i ω)

/-- The residual standard-deviation bound at clipping exponent `a`. -/
def orliczResidualDeviation (K a : ℝ) : ℝ := Real.sqrt (4 * Real.exp 1 * K ^ 2 * Real.exp (-a))

/-- The standardization of the actual clipped array preserves its observation
model and gives quantitative entrywise correlation stability. -/
theorem orliczStandardizedClippedRows (h : Observations μ X) {K γ a : ℝ}
    (hK : 0 ≤ K) (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hsmall : orliczResidualDeviation K a ≤ 1 / 2) :
    let T := orliczClipThreshold K γ a
    let Y := standardizedClippedRows μ X T
    Observations μ Y ∧ BoundedIndependentHypotheses μ Y (4 * T) ∧
      (∀ j, |clippedStandardDeviation μ X T j - 1| ≤ orliczResidualDeviation K a) ∧
      ∀ j k, |correlation μ Y j k - correlation μ X j k| ≤ 4 * orliczResidualDeviation K a := by
  let T := orliczClipThreshold K γ a
  let τ := orliczResidualDeviation K a
  let C := sumVector (normalizedClippedRows μ X T)
  let W := ordinarySum X
  let σ := clippedStandardDeviation μ X T
  let Y := standardizedClippedRows μ X T
  let S := fun ω => diagonalScale (fun j => (σ j)⁻¹) (C ω)
  have hT := orliczClipThreshold_nonneg (γ := γ) hK ha
  have hCrows := normalizedClippedRows_boundedHypotheses h.measurable h.independent hT
  have hCrowL2 := normalizedClippedRows_coordinate_memLp_two h.measurable h.independent hT
  have hc (j : Fin d) : MemLp (fun ω => C ω j) 2 μ := memLp_sumVector_coordinate hCrowL2 j
  have hcm (j : Fin d) : (∫ ω, C ω j ∂μ) = 0 :=
    integral_sumVector_coordinate_zero (fun i k => (hCrowL2 i k).integrable (by norm_num))
      hCrows.centered j
  have hw (j : Fin d) : MemLp (fun ω => W ω j) 2 μ :=
    (memLp_sumVector_coordinate h.squareIntegrable j).const_mul _
  have hwm (j : Fin d) : (∫ ω, W ω j ∂μ) = 0 := by
    simp only [W, ordinarySum, normalizedObservationSum, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_sumVector_coordinate_zero (fun i k => (h.squareIntegrable i k).integrable (by norm_num))
      h.centered j, mul_zero]
  have hwUnit (j : Fin d) : covariance μ W j j = 1 := h.correlation_diagonal j
  have hσsq (j : Fin d) : covariance μ C j j = (σ j) ^ 2 := by
    apply (Real.sq_sqrt _).symm
    rw [covariance_diagonal_eq_variance j (hc j)]
    exact variance_nonneg _ _
  have hσNorm (j : Fin d) : ‖(hc j).toLp (fun ω => C ω j)‖ = σ j := by
    have he : covariance μ C j j = ∫ ω, C ω j ^ 2 ∂μ := by
      simp only [covariance, hcm, zero_mul, sub_zero, pow_two]
    rw [← sqrt_integral_sq_eq_norm_toLp (hc j), ← he]
    rfl
  have hCompare (j : Fin d) : ‖(hc j).toLp (fun ω => C ω j) - (hw j).toLp (fun ω => W ω j)‖ ≤ τ := by
    rw [← sqrt_integral_sub_sq_eq_norm_toLp (hc j) (hw j)]
    apply Real.sqrt_le_sqrt
    have he (ω : Ω) : (C ω j - W ω j) ^ 2 =
        sumVector (normalizedResidualRows μ X T) ω j ^ 2 := by
      have hh := congrFun (ordinarySum_eq_clipped_add_residual h hT ω) j
      simp only [Pi.add_apply] at hh
      change (C ω j - ordinarySum X ω j) ^ 2 = _
      rw [hh]
      change (C ω j - (C ω j + _)) ^ 2 = _
      ring
    simp_rw [he]
    exact orliczNormalizedResidual_meanSquare_le h hMom hγ ha j
  have hσDist (j : Fin d) : |σ j - 1| ≤ τ := by
    rw [← hσNorm j, ← norm_toLp_coordinate_eq_one hw hwm hwUnit j]
    exact (abs_norm_sub_norm_le _ _).trans (hCompare j)
  have hσLow (j : Fin d) : (1 / 2 : ℝ) ≤ σ j := by
    linarith [neg_le_of_abs_le (hσDist j)]
  have hσPos (j : Fin d) : 0 < σ j := lt_of_lt_of_le (by norm_num) (hσLow j)
  have hs (j : Fin d) : MemLp (fun ω => S ω j) 2 μ := (hc j).const_mul _
  have hsm (j : Fin d) : (∫ ω, S ω j ∂μ) = 0 := by
    simp only [S, diagonalScale, integral_const_mul, hcm, mul_zero]
  have hsUnit (j : Fin d) : covariance μ S j j = 1 :=
    covariance_standardize_diagonal μ C σ (fun j => (hσPos j).ne') hσsq j
  have hstDist (j : Fin d) : Real.sqrt (∫ ω, (S ω j - W ω j) ^ 2 ∂μ) ≤ 2 * τ := by
    change Real.sqrt (∫ ω, ((σ j)⁻¹ * C ω j - W ω j) ^ 2 ∂μ) ≤ _
    rw [sqrt_integral_const_mul_sub_sq_eq_norm_toLp (hc j) (hw j)]
    exact norm_normalized_sub_le (hσPos j) (hσNorm j) (hCompare j) (hσDist j)
  have hYS : ordinarySum Y = S := by
    funext ω
    ext j
    simp only [Y, S, C, standardizedClippedRows, ordinarySum, normalizedObservationSum, diagonalScale,
      sumVector, normalizedClippedRows, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
    change (Real.sqrt (n : ℝ))⁻¹ * ((σ j)⁻¹ * _) = (σ j)⁻¹ * ((Real.sqrt (n : ℝ))⁻¹ * _)
    ring
  have hb : BoundedIndependentHypotheses μ Y (4 * T) := by
    have hh := boundedIndependent_standardize
      (orliczCenteredClippedRows_bounded h hK ha (γ := γ)) σ hσLow
    convert hh using 1
    ring
  refine ⟨⟨h.sampleSize, h.dimension, hb.measurable, hb.independent, hb.centered, ?_, ?_⟩,
    hb, hσDist, ?_⟩
  · intro i j
    apply (memLp_two_iff_integrable_sq
      ((measurable_pi_apply j).comp (hb.measurable i)).aestronglyMeasurable).mpr
    exact integrable_coordinate_pow_of_bounded hb.measurable hb.abs_coordinate_le i j 2
  · intro j
    rw [← SplitV4.bounded_normalizedObservationSum_covariance_diagonal hb j]
    change covariance μ (ordinarySum Y) j j = 1
    rw [hYS, hsUnit j]
  · intro j k
    change |covariance μ (ordinarySum Y) j k - covariance μ W j k| ≤ 4 * τ
    rw [hYS]
    exact (covariance_difference_le_two_error hw hs hwm hsm hwUnit hsUnit hstDist j k).trans_eq (by ring)

/-- A one-sided gap `c₀` survives standardization at gap `c₀/2`. -/
theorem orliczStandardizedClippedRows_oneSidedGap (h : Observations μ X) {K γ a c₀ : ℝ}
    (hK : 0 ≤ K) (hMom : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (hc₀ : c₀ ≤ 1)
    (hsmall : 4 * orliczResidualDeviation K a ≤ c₀ / 2)
    (hgap : ∀ j k, j ≠ k → correlation μ X j k ≤ 1 - c₀) (j k : Fin d) (hjk : j ≠ k) :
    correlation μ (standardizedClippedRows μ X (orliczClipThreshold K γ a)) j k ≤ 1 - c₀ / 2 := by
  have hsmall' : orliczResidualDeviation K a ≤ 1 / 2 := by linarith
  have hdist := (orliczStandardizedClippedRows h hK hMom hγ ha hsmall').2.2.2 j k
  linarith [le_of_abs_le hdist, hgap j k hjk]

end ClippedArray

end

end ModerateDeviations
