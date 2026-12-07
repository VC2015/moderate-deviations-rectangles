import ModerateDeviations.BoundedRelative
import GenericChaining.GaussianMinoration
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Deterministic entropy and rate bounds for Appendix D's polynomial covering corollary. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set RectangleCLT RectangleCLTArxivV1
open scoped Interval

noncomputable section

/-- The entropy integral below the chosen net radius. -/
def coveringEntropyIntegral (N : ℝ → ℕ) (ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ε, Real.sqrt (Real.log (2 * (N t : ℝ)))

private theorem sqrt_add_le_sum_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have hCross := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, hCross]

private theorem log_coveringNumber_le {N : ℝ → ℕ} {A v t : ℝ} (hA : 1 ≤ A)
    (ht : 0 < t) (hN : 1 ≤ N t) (hPoly : (N t : ℝ) ≤ (A / t) ^ v) :
    Real.log (N t : ℝ) ≤ v * Real.log (A / t) := by
  have hnt : 0 < (N t : ℝ) := Nat.cast_pos.mpr hN
  exact (Real.log_le_log hnt hPoly).trans_eq
    (Real.log_rpow (div_pos (zero_lt_one.trans_le hA) ht) v)

/-- Integrating the polynomial covering majorant gives the local Dudley bound. -/
theorem coveringEntropyIntegral_le_polynomial {N : ℝ → ℕ} (hMeas : Measurable N)
    {A v ε : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hN : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hPoly : ∀ t ∈ Ioc 0 ε, (N t : ℝ) ≤ (A / t) ^ v) :
    coveringEntropyIntegral N ε ≤
      ε * (Real.sqrt (Real.log 2 + v * Real.log (A / ε)) + 2 * Real.sqrt v) := by
  let C := Real.log 2 + v * Real.log (A / ε)
  let f (t : ℝ) := Real.sqrt (Real.log (2 * (N t : ℝ)))
  let g (t : ℝ) := Real.sqrt C + (Real.sqrt v * Real.sqrt ε) * t ^ (-(1 / 2) : ℝ)
  have hAε : 0 < A / ε := div_pos (zero_lt_one.trans_le hA) hε
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg hv (Real.log_nonneg ((one_le_div hε).mpr (hε₁.trans hA))))
  have hFg (t : ℝ) (ht : t ∈ Ioc 0 ε) : f t ≤ g t := by
    have hNt : 0 < (N t : ℝ) := Nat.cast_pos.mpr (hN t ht)
    have ht₀ : 0 < t := ht.1
    have hεt : 0 < ε / t := div_pos hε ht₀
    have hlogDecomp : Real.log (A / t) = Real.log (A / ε) + Real.log (ε / t) := by
      rw [← Real.log_mul hAε.ne' hεt.ne']
      congr 1
      field_simp [hε.ne', ht₀.ne']
    have hlog : Real.log (2 * (N t : ℝ)) ≤ C + v * (ε / t) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNt.ne']
      have h := log_coveringNumber_le hA ht₀ (hN t ht) (hPoly t ht)
      rw [hlogDecomp, mul_add] at h
      have htLog := mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hεt).trans (sub_le_self _ zero_le_one)) hv
      dsimp only [C]
      linarith only [h, htLog]
    calc
      f t ≤ Real.sqrt (C + v * (ε / t)) := Real.sqrt_le_sqrt hlog
      _ ≤ Real.sqrt C + Real.sqrt (v * (ε / t)) :=
        sqrt_add_le_sum_sqrt hC (mul_nonneg hv hεt.le)
      _ = g t := by
        unfold g
        rw [Real.sqrt_mul hv, Real.sqrt_div hε.le, Real.rpow_neg ht₀.le,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg : IntervalIntegrable g volume 0 ε := intervalIntegrable_const.add
    (hp.const_mul (Real.sqrt v * Real.sqrt ε))
  have hfMeas : Measurable f := by
    unfold f
    exact Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hMeas)))
  have hf : IntervalIntegrable f volume 0 ε := by
    apply hg.mono_fun' hfMeas.aestronglyMeasurable
    rw [uIoc_of_le hε.le]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    change ‖Real.sqrt (Real.log (2 * (N t : ℝ)))‖ ≤ g t
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hFg t ht
  calc
    coveringEntropyIntegral N ε = ∫ t in (0 : ℝ)..ε, f t := rfl
    _ ≤ ∫ t in (0 : ℝ)..ε, g t :=
      intervalIntegral.integral_mono_on_of_le_Ioo hε.le hf hg (fun t ht => hFg t ⟨ht.1, ht.2.le⟩)
    _ = _ := by
      unfold g
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hp.const_mul (Real.sqrt v * Real.sqrt ε)), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sqrt_zero]
      simp only [sub_zero, smul_eq_mul]
      calc
        _ = ε * Real.sqrt C + 2 * Real.sqrt v * (Real.sqrt ε) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hε.le]; unfold C; ring

/-- The resolution chosen in the polynomial covering corollary. -/
def polynomialNetRadius (n : ℕ) : ℝ := 1 / Real.sqrt (n : ℝ)

theorem polynomialNetRadius_mem_Ioc {n : ℕ} (hn : 1 ≤ n) : polynomialNetRadius n ∈ Ioc 0 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨one_div_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hnR)),
    (one_div_le_one_div_of_le zero_lt_one (Real.one_le_sqrt.mpr hnR)).trans_eq (by norm_num)⟩

private theorem dimensionLog_eq_one_add_log_of_pos {n : ℕ} (hn : 0 < n) :
    dimensionLog n = 1 + Real.log (n : ℝ) := by
  unfold dimensionLog
  rw [Real.log_mul (Real.exp_ne_zero _) (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)).ne',
    Real.log_exp]

/-- The logarithmic factor `log(e n² / α)` in the polynomial net oscillation bound. -/
def coveringTailBudget (n : ℕ) (α : ℝ) : ℝ := rectangleLogScale n n α

/-- The entropy term plus the tail allowance in the chaining bound. -/
def coveringOscillationScale (N : ℝ → ℕ) (n : ℕ) (α ε : ℝ) : ℝ :=
  coveringEntropyIntegral N ε + ε * Real.sqrt (coveringTailBudget n α)

private theorem rectangleLogScale_eq_add_logs {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {α : ℝ} (hα : 0 < α) : rectangleLogScale n m α =
    dimensionLog n + Real.log (m : ℝ) + Real.log (1 / α) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold rectangleLogScale dimensionLog
  rw [show Real.exp 1 * (n : ℝ) * (m : ℝ) / α =
    (Real.exp 1 * (n : ℝ) * (m : ℝ)) * (1 / α) by ring,
    Real.log_mul (by positivity : (Real.exp 1 * (n : ℝ)) * (m : ℝ) ≠ 0)
      ((one_div_pos.mpr hα).ne'),
    Real.log_mul (by positivity : Real.exp 1 * (n : ℝ) ≠ 0) hmR.ne']

private theorem log_div_polynomialNetRadius {A : ℝ} (hA : 1 ≤ A) {n : ℕ} (hn : 0 < n) :
    Real.log (A / polynomialNetRadius n) = Real.log A + Real.log (n : ℝ) / 2 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [polynomialNetRadius, div_div_eq_mul_div, div_one, Real.log_mul (zero_lt_one.trans_le hA).ne'
    (Real.sqrt_pos.mpr hnR).ne', Real.sqrt_eq_rpow, Real.log_rpow hnR]
  ring

/-- The net logarithm at the printed resolution depends only on `n`, `α` and the
polynomial-cover constants. -/
theorem polynomialCovering_rectangleLogScale_le {N : ℝ → ℕ} {A v α : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hv : 0 ≤ v) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hN : 1 ≤ N (polynomialNetRadius n))
    (hPoly : (N (polynomialNetRadius n) : ℝ) ≤ (A / polynomialNetRadius n) ^ v) :
    rectangleLogScale n (N (polynomialNetRadius n)) α ≤
      (1 + v * Real.log A + v / 2) * (dimensionLog n + Real.log (1 / α)) := by
  let L := Real.log (1 / α)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hα).mpr hα₁)
  have hS : 1 ≤ dimensionLog n + L := (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right hL)
  have hlogn : Real.log (n : ℝ) ≤ dimensionLog n + L := by
    rw [dimensionLog_eq_one_add_log_of_pos hn]
    linarith only [hL]
  have h := log_coveringNumber_le hA (polynomialNetRadius_mem_Ioc hn).1 hN hPoly
  rw [log_div_polynomialNetRadius hA hn] at h
  rw [rectangleLogScale_eq_add_logs hn hN hα]
  change dimensionLog n + Real.log (N (polynomialNetRadius n) : ℝ) + L ≤ _
  have hA' : v * Real.log A ≤ v * Real.log A * (dimensionLog n + L) :=
    le_mul_of_one_le_right (mul_nonneg hv (Real.log_nonneg hA)) hS
  have hv' := mul_le_mul_of_nonneg_left hlogn (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 2))
  linarith only [h, hA', hv']

/-- The failure-probability budget at the printed radius is at most twice the common log scale. -/
theorem coveringTailBudget_le {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 < α) (hα₁ : α ≤ 1) :
    coveringTailBudget n α ≤ 2 * (dimensionLog n + Real.log (1 / α)) := by
  rw [coveringTailBudget, rectangleLogScale_eq_add_logs hn hn hα,
    dimensionLog_eq_one_add_log_of_pos hn]
  linarith only [Real.log_nonneg ((one_le_div hα).mpr hα₁)]

/-- The budget for the replicated geometric tail absorbs the number of copies. -/
theorem copied_coveringTailBudget_exp_le {n k : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hk : (k : ℝ) ≤ 1 / α) :
    (k : ℝ) * Real.exp (-coveringTailBudget n α) ≤ Real.exp (-1) / (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hExp : Real.exp (-coveringTailBudget n α) =
      α * (Real.exp (-1) / (n : ℝ) ^ 2) := by
    unfold coveringTailBudget rectangleLogScale
    rw [Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg]
    field_simp [hα.ne', hnR.ne', Real.exp_ne_zero _]
    ring
  rw [hExp, ← mul_assoc]
  have hK := mul_le_mul_of_nonneg_right hk hα.le
  rw [one_div_mul_cancel hα.ne'] at hK
  exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (one_mul _)

def polynomialCoveringLogConstant (A v : ℝ) : ℝ := 1 + v * Real.log A + v / 2

def polynomialCoveringOscillationConstant (A v : ℝ) : ℝ :=
  Real.sqrt (Real.log 2 + v * Real.log A + v / 2) + 2 * Real.sqrt v + Real.sqrt 2

/-- At radius `n⁻¹ᐟ²`, the entire chaining scale is of order
`sqrt ((log (e n) + log (1 / α)) / n)`. -/
theorem polynomialCovering_oscillationScale_le {N : ℝ → ℕ} (hMeas : Measurable N)
    {A v α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hN : ∀ t ∈ Ioc 0 1, 1 ≤ N t)
    (hPoly : ∀ t ∈ Ioc 0 1, (N t : ℝ) ≤ (A / t) ^ v) :
    coveringOscillationScale N n α (polynomialNetRadius n) ≤
      polynomialCoveringOscillationConstant A v *
        Real.sqrt (dimensionLog n + Real.log (1 / α)) / Real.sqrt (n : ℝ) := by
  let ε := polynomialNetRadius n
  let S := dimensionLog n + Real.log (1 / α)
  let C := Real.log 2 + v * Real.log A + v / 2
  have hε := polynomialNetRadius_mem_Ioc hn
  have hL : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα₁)
  have hS : 1 ≤ S := (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right hL)
  have hlogn : Real.log (n : ℝ) ≤ S := by
    dsimp [S]
    rw [dimensionLog_eq_one_add_log_of_pos hn]
    linarith only [hL]
  have hBase : 0 ≤ Real.log 2 + v * Real.log A :=
    add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hv (Real.log_nonneg hA))
  have hC : 0 ≤ C := add_nonneg hBase (div_nonneg hv (by norm_num))
  have hEntropy := coveringEntropyIntegral_le_polynomial hMeas hA hv hε.1 hε.2
    (fun t ht => hN t ⟨ht.1, ht.2.trans hε.2⟩)
    (fun t ht => hPoly t ⟨ht.1, ht.2.trans hε.2⟩)
  have hSqrtEnt : Real.sqrt (Real.log 2 + v * Real.log (A / ε)) ≤
      Real.sqrt C * Real.sqrt S := by
    rw [← Real.sqrt_mul hC, show ε = polynomialNetRadius n from rfl, log_div_polynomialNetRadius hA hn]
    apply Real.sqrt_le_sqrt
    have h₁ := le_mul_of_one_le_right hBase hS
    have h₂ := mul_le_mul_of_nonneg_left hlogn (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 2))
    calc
      _ = Real.log 2 + v * Real.log A + (v / 2) * Real.log (n : ℝ) := by ring
      _ ≤ (Real.log 2 + v * Real.log A) * S + (v / 2) * S := add_le_add h₁ h₂
      _ = C * S := by unfold C; ring
  have hSqrtTail : Real.sqrt (coveringTailBudget n α) ≤ Real.sqrt 2 * Real.sqrt S := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (coveringTailBudget_le hn hα hα₁)
  have hSqrtV : 2 * Real.sqrt v ≤ 2 * Real.sqrt v * Real.sqrt S :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hS)
  calc
    coveringOscillationScale N n α ε ≤ ε *
        (Real.sqrt (Real.log 2 + v * Real.log (A / ε)) + 2 * Real.sqrt v +
          Real.sqrt (coveringTailBudget n α)) := by
      unfold coveringOscillationScale
      linarith only [hEntropy]
    _ ≤ ε * (polynomialCoveringOscillationConstant A v * Real.sqrt S) := by
      apply mul_le_mul_of_nonneg_left _ hε.1.le
      unfold polynomialCoveringOscillationConstant
      linarith only [hSqrtEnt, hSqrtV, hSqrtTail]
    _ = _ := by unfold ε polynomialNetRadius; ring

/-- The dimension-free rate in the polynomial covering corollary before the failure term. -/
def polynomialCoveringRate (n : ℕ) (α : ℝ) : ℝ :=
  (1 + Real.sqrt (Real.log (1 / α))) * (dimensionLog n + Real.log (1 / α)) *
    Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)

theorem polynomialCovering_rate_le {N : ℝ → ℕ} (hMeas : Measurable N)
    {A v α g G : ℝ} {n : ℕ} (hn : 1 ≤ n) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hN : ∀ t ∈ Ioc 0 1, 1 ≤ N t)
    (hPoly : ∀ t ∈ Ioc 0 1, (N t : ℝ) ≤ (A / t) ^ v) (hg : 0 ≤ g) (hG : g ≤ G) :
    tailAdjustedWidth g α *
        (rectangleLogScale n (N (polynomialNetRadius n)) α * Real.sqrt (dimensionLog n) /
            Real.sqrt (n : ℝ) + coveringOscillationScale N n α (polynomialNetRadius n)) ≤
      ((G + Real.sqrt 2) *
        (polynomialCoveringLogConstant A v + polynomialCoveringOscillationConstant A v)) *
          polynomialCoveringRate n α := by
  let L := Real.log (1 / α)
  let E := dimensionLog n
  let S := E + L
  let Cs := polynomialCoveringOscillationConstant A v
  let Ch := polynomialCoveringLogConstant A v
  have hε := polynomialNetRadius_mem_Ioc hn
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hα).mpr hα₁)
  have hE : 1 ≤ E := log_exp_mul_nat_ge_one hn
  have hS : 1 ≤ S := hE.trans (le_add_of_nonneg_right hL)
  have hCs : 0 ≤ Cs := by unfold Cs polynomialCoveringOscillationConstant; positivity
  have hCh : 0 ≤ Ch := by
    unfold Ch polynomialCoveringLogConstant
    have hh := mul_nonneg hv (Real.log_nonneg hA)
    positivity
  have hSqrtS : Real.sqrt S ≤ S * Real.sqrt E := by
    have h₁ : Real.sqrt S ≤ S := (Real.sqrt_le_left (zero_le_one.trans hS)).mpr (by nlinarith)
    exact h₁.trans (le_mul_of_one_le_right (zero_le_one.trans hS) (Real.one_le_sqrt.mpr hE))
  have hH := polynomialCovering_rectangleLogScale_le hn hA hv hα hα₁ (hN _ hε) (hPoly _ hε)
  have hNet : rectangleLogScale n (N (polynomialNetRadius n)) α * Real.sqrt E /
      Real.sqrt (n : ℝ) ≤ Ch * (S * Real.sqrt E / Real.sqrt (n : ℝ)) := by
    calc
      _ ≤ (Ch * S) * Real.sqrt E / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hM : coveringOscillationScale N n α (polynomialNetRadius n) ≤
      Cs * (S * Real.sqrt E / Real.sqrt (n : ℝ)) := by
    refine (polynomialCovering_oscillationScale_le hMeas hn hA hv hα hα₁ hN hPoly).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtS hCs) (Real.sqrt_nonneg _)
  have hWidth : tailAdjustedWidth g α ≤ (G + Real.sqrt 2) * (1 + Real.sqrt L) := by
    unfold tailAdjustedWidth
    change g + Real.sqrt (2 * L) ≤ _
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [hG, hg, Real.sqrt_nonneg (2 : ℝ), Real.sqrt_nonneg L,
      mul_nonneg (hg.trans hG) (Real.sqrt_nonneg L)]
  calc
    _ ≤ tailAdjustedWidth g α * ((Ch + Cs) * (S * Real.sqrt E / Real.sqrt (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (add_nonneg hg (Real.sqrt_nonneg _))
      rw [add_mul]
      exact add_le_add hNet hM
    _ ≤ ((G + Real.sqrt 2) * (1 + Real.sqrt L)) *
        ((Ch + Cs) * (S * Real.sqrt E / Real.sqrt (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hWidth (by positivity)
    _ = _ := by unfold polynomialCoveringRate; ring

/-- Substitution of the scalar Gaussian tail cost converts the rectangle rate to the
maximum rate. This lemma takes the tail cost as an explicit upper bound. -/
theorem polynomialCoveringRate_le_maximumRate {n : ℕ} {b α D : ℝ} (hn : 1 ≤ n)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hD : 0 ≤ D)
    (hTailCost : Real.log (1 / α) ≤ D * (dimensionLog n + b ^ 2)) :
    polynomialCoveringRate n α ≤
      ((1 + Real.sqrt D) * (1 + D)) *
        ((dimensionLog n + b ^ 2) * Real.sqrt (dimensionLog n + b ^ 2) *
          Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) := by
  let L := Real.log (1 / α)
  let E := dimensionLog n
  let J := E + b ^ 2
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hα).mpr hα₁)
  have hE : 1 ≤ E := log_exp_mul_nat_ge_one hn
  have hJ : 1 ≤ J := hE.trans (le_add_of_nonneg_right (sq_nonneg b))
  have hFirst : 1 + Real.sqrt L ≤ (1 + Real.sqrt D) * Real.sqrt J := by
    rw [add_mul, one_mul, ← Real.sqrt_mul hD]
    exact add_le_add (Real.one_le_sqrt.mpr hJ) (Real.sqrt_le_sqrt hTailCost)
  have hSecond : E + L ≤ (1 + D) * J := by
    rw [add_mul, one_mul]
    exact add_le_add (le_add_of_nonneg_right (sq_nonneg b)) hTailCost
  calc
    polynomialCoveringRate n α ≤ (((1 + Real.sqrt D) * Real.sqrt J) * ((1 + D) * J)) *
        Real.sqrt E / Real.sqrt (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul hFirst hSecond (add_nonneg (zero_le_one.trans hE) hL) (by positivity)
    _ = _ := by ring

/-- The actual standard normal tail gives the printed maximum-rate substitution. -/
theorem polynomialCoveringRate_standardGaussianTail_le {n : ℕ} (hn : 1 ≤ n)
    {b : ℝ} (hb : 0 ≤ b) :
    let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
    let D := |Real.log C| + 2
    let α := (gaussianReal 0 1).real (Set.Ioi b)
    polynomialCoveringRate n α ≤
      ((1 + Real.sqrt D) * (1 + D)) *
        ((dimensionLog n + b ^ 2) * Real.sqrt (dimensionLog n + b ^ 2) *
          Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)) := by
  dsimp only
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  let α := (gaussianReal 0 1).real (Set.Ioi b)
  let J := dimensionLog n + b ^ 2
  have hC : 0 < C := by unfold C; positivity
  have hLower : C * Real.exp (-(b + 1) ^ 2) ≤ α :=
    (GenericChaining.standardGaussian_upper_tail_exp_lower_bound
      (show 0 ≤ b + 1 by positivity)).trans
      (measureReal_mono (fun t ht => lt_of_lt_of_le (by linarith : b < b + 1) ht))
  have hα : 0 < α := (mul_pos hC (Real.exp_pos _)).trans_le hLower
  apply polynomialCoveringRate_le_maximumRate hn hα measureReal_le_one (by positivity)
  have hLog := Real.log_le_log (mul_pos hC (Real.exp_pos _)) hLower
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
  rw [one_div, Real.log_inv]
  change -Real.log α ≤ (|Real.log C| + 2) * J
  have hJ : 1 + b ^ 2 ≤ J := add_le_add_right (log_exp_mul_nat_ge_one hn) _
  have hAbs := le_mul_of_one_le_right (abs_nonneg (Real.log C))
    ((le_add_of_nonneg_right (sq_nonneg b)).trans hJ)
  nlinarith only [hLog, hJ, hAbs, sq_nonneg (b - 1), neg_le_abs (Real.log C)]

theorem inv_sq_le_polynomialCoveringRate {n : ℕ} {α : ℝ} (hn : 1 ≤ n)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    1 / (n : ℝ) ^ 2 ≤ polynomialCoveringRate n α := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hnSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hn₀.le hn₁
  have hSqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 :=
    ((Real.sqrt_le_left hn₀.le).mpr hnSq).trans hnSq
  have hℓ := log_exp_mul_nat_ge_one hn
  have hL : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα₁)
  have hNum : 1 ≤ (1 + Real.sqrt (Real.log (1 / α))) *
      (dimensionLog n + Real.log (1 / α)) * Real.sqrt (dimensionLog n) := by
    have hLeft : 1 ≤ 1 + Real.sqrt (Real.log (1 / α)) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hMiddle := hℓ.trans (le_add_of_nonneg_right hL)
    simpa only [one_mul] using one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hLeft hMiddle) (Real.one_le_sqrt.mpr hℓ)
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn₀) hSqrt).trans
    (div_le_div_of_nonneg_right hNum (Real.sqrt_nonneg _))

/-- The radius and failure terms in `coordinateNet_relative` can be bounded by
the dimension-free rate using the explicit oscillation and failure estimates. -/
theorem polynomialCovering_transferBudget_le {N : ℝ → ℕ} (hMeas : Measurable N)
    {A v α g G B Cosc Cfail ηS ηG βS βG : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hv : 0 ≤ v) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hN : ∀ t ∈ Ioc 0 1, 1 ≤ N t) (hPoly : ∀ t ∈ Ioc 0 1, (N t : ℝ) ≤ (A / t) ^ v)
    (hg : 0 ≤ g) (hG : g ≤ G) (hB : 0 ≤ B) (hCosc : 0 ≤ Cosc) (hCfail : 0 ≤ Cfail)
    (hOsc : ηS + ηG ≤ Cosc * (coveringOscillationScale N n α (polynomialNetRadius n) +
      rectangleLogScale n (N (polynomialNetRadius n)) α / Real.sqrt (n : ℝ)))
    (hFail : βS + βG ≤ Cfail / (n : ℝ) ^ 2) :
    let m := N (polynomialNetRadius n)
    intrinsicUniversalConstant * (boundedRelativeRate n m B g α * Real.sqrt (dimensionLog n)) +
        βS + βG + 2 * (ηS + ηG) * tailAdjustedWidth g α ≤
      ((intrinsicUniversalConstant * B + 2 * Cosc) * ((G + Real.sqrt 2) *
        (polynomialCoveringLogConstant A v + polynomialCoveringOscillationConstant A v)) + Cfail) *
        polynomialCoveringRate n α := by
  let m := N (polynomialNetRadius n)
  let H := rectangleLogScale n m α
  let E := Real.sqrt (dimensionLog n)
  let R := Real.sqrt (n : ℝ)
  let x := H * E / R
  let M := coveringOscillationScale N n α (polynomialNetRadius n)
  let w := tailAdjustedWidth g α
  let C := (G + Real.sqrt 2) *
    (polynomialCoveringLogConstant A v + polynomialCoveringOscillationConstant A v)
  have hH : 0 ≤ H := by
    have hm : 1 ≤ m := hN _ (polynomialNetRadius_mem_Ioc hn)
    have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [H]
    rw [rectangleLogScale_eq_add_logs hn hm hα]
    exact add_nonneg (add_nonneg (zero_le_one.trans (log_exp_mul_nat_ge_one hn))
      (Real.log_nonneg hmR)) (Real.log_nonneg ((one_le_div hα).mpr hα₁))
  have hw : 0 ≤ w := add_nonneg hg (Real.sqrt_nonneg _)
  have hM : 0 ≤ M := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall (polynomialNetRadius_mem_Ioc hn).1.le
      (fun _ => Real.sqrt_nonneg _))
    (mul_nonneg (polynomialNetRadius_mem_Ioc hn).1.le (Real.sqrt_nonneg _))
  have hx : H / R ≤ x := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hH (Real.one_le_sqrt.mpr (log_exp_mul_nat_ge_one hn)))
    (Real.sqrt_nonneg _)
  have hOsc' : ηS + ηG ≤ Cosc * (M + x) :=
    hOsc.trans (mul_le_mul_of_nonneg_left (add_le_add_left hx M) hCosc)
  have hShell := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hOsc' (by norm_num : (0 : ℝ) ≤ 2)) hw
  have hRate : w * (x + M) ≤ C * polynomialCoveringRate n α :=
    polynomialCovering_rate_le hMeas hn hA hv hα hα₁ hN hPoly hg hG
  have hCb : 0 ≤ intrinsicUniversalConstant * B := mul_nonneg intrinsicUniversalConstant_pos.le hB
  have hFailure : Cfail / (n : ℝ) ^ 2 ≤ Cfail * polynomialCoveringRate n α := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (inv_sq_le_polynomialCoveringRate hn hα hα₁) hCfail
  calc
    _ ≤ intrinsicUniversalConstant * (boundedRelativeRate n m B g α * E) +
        Cfail / (n : ℝ) ^ 2 + 2 * (Cosc * (M + x)) * w := by
      linarith only [hFail, hShell]
    _ = (intrinsicUniversalConstant * B * x + 2 * Cosc * (M + x)) * w +
        Cfail / (n : ℝ) ^ 2 := by
      unfold boundedRelativeRate x H R w
      ring
    _ ≤ (intrinsicUniversalConstant * B + 2 * Cosc) * (w * (x + M)) +
        Cfail / (n : ℝ) ^ 2 := by
      have h := mul_nonneg (mul_nonneg hCb hM) hw
      linarith only [h]
    _ ≤ (intrinsicUniversalConstant * B + 2 * Cosc) * (C * polynomialCoveringRate n α) +
        Cfail * polynomialCoveringRate n α :=
      add_le_add (mul_le_mul_of_nonneg_left hRate (by positivity)) hFailure
    _ = _ := by unfold C; ring

end

end ModerateDeviations
