import ModerateDeviations.HeterogeneousRetainedDenominator
import ModerateDeviations.HeterogeneousSelfNormalizedTail
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Logarithmic moments of retained group scales

A bound on the exponential square moment of each coordinate controls the
moment of the maximum over a group. The coordinates can be dependent.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

private theorem shifted_rpow_le_exp_square {q u : ℝ} (hq : q ≤ 3) (hu : 0 ≤ u) :
    (1 + u) ^ q ≤ 16 * Real.exp (u ^ 2) := by
  have hcubic : (1 + u) ^ q ≤ (1 + u) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hq)
  refine hcubic.trans ?_
  by_cases h : u ≤ 1
  · have h' := pow_le_pow_left₀ (show 0 ≤ 1 + u by positivity) (show 1 + u ≤ 2 by linarith) 3
    have he := Real.one_le_exp (sq_nonneg u)
    nlinarith only [h', he]
  · have hu₁ : 1 ≤ u := le_of_not_ge h
    have h' := pow_le_pow_left₀ (show 0 ≤ 1 + u by positivity) (show 1 + u ≤ 2 * u by linarith) 3
    have he := Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) 2
    norm_num [pow_mul] at he
    have hu₄ : u ^ 3 ≤ u ^ 4 := by
      simpa only [pow_succ] using le_mul_of_one_le_right (show 0 ≤ u ^ 3 by positivity) hu₁
    nlinarith only [h', he, hu₄]

private theorem polynomial_le_rescaled_exp {q L x : ℝ} (hq₀ : 0 ≤ q) (hq₃ : q ≤ 3)
    (hL : 1 ≤ L) (hx : 0 ≤ x) :
    (1 + x) ^ q ≤ 2000 * L ^ (q / 2) * Real.exp (x ^ 2 / (20 * L)) := by
  let u := x / Real.sqrt (20 * L)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have h20 : 0 < 20 * L := by positivity
  have hs : 0 < Real.sqrt (20 * L) := Real.sqrt_pos.mpr h20
  have hu : 0 ≤ u := div_nonneg hx hs.le
  have hroot₁ : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hroot₂ : Real.sqrt (20 * L) ≤ 5 * Real.sqrt L := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg L)
  have hx' : x = Real.sqrt (20 * L) * u := by
    dsimp [u]
    field_simp
  have hlin : 1 + x ≤ (5 * Real.sqrt L) * (1 + u) := by
    rw [hx', mul_add, mul_one]
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right hroot₂ hu)
  have h5 : (5 : ℝ) ^ q ≤ 125 := by
    calc
      _ ≤ (5 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq₃
      _ = _ := by norm_num [← Real.rpow_natCast]
  have hu_sq : u ^ 2 = x ^ 2 / (20 * L) := by
    rw [show u = x / Real.sqrt (20 * L) from rfl, div_pow, Real.sq_sqrt h20.le]
  calc
    _ ≤ ((5 * Real.sqrt L) * (1 + u)) ^ q := Real.rpow_le_rpow (by positivity) hlin hq₀
    _ = ((5 : ℝ) ^ q * L ^ (q / 2)) * (1 + u) ^ q := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (Real.sqrt_nonneg L),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hL₀, one_div_mul_eq_div]
    _ ≤ (125 * L ^ (q / 2)) * (16 * Real.exp (u ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h5 (by positivity))
        (shifted_rpow_le_exp_square hq₃ hu) (by positivity) (by positivity)
    _ = _ := by rw [hu_sq]; ring

/-- An exponential square bound on each coordinate gives a logarithmic moment
bound on a finite group's maximum. -/
theorem integral_groupScale_rpow_le_of_exp_square
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → J → ℝ)
    (hT : Measurable T) {q K : ℝ} (hq₀ : 0 ≤ q) (hq₃ : q ≤ 3) (hK : 1 ≤ K)
    (hInt : ∀ j, Integrable (fun ω => Real.exp (T ω j ^ 2 / 20)) μ)
    (hMom : ∀ j, (∫ ω, Real.exp (T ω j ^ 2 / 20) ∂μ) ≤ K) :
    Integrable (fun ω => (1 + ‖T ω‖) ^ q) μ ∧
    (∫ ω, (1 + ‖T ω‖) ^ q ∂μ) ≤
      2000 * (Real.log (Real.exp 1 * (Fintype.card J : ℝ))) ^ (q / 2) * (K * Real.exp 1) := by
  let m : ℝ := Fintype.card J
  let L := Real.log (Real.exp 1 * m)
  let G := fun ω => Real.exp (‖T ω‖ ^ 2 / 20)
  let H := fun ω => Real.exp (‖T ω‖ ^ 2 / (20 * L))
  have hm : 1 ≤ m := by
    change (1 : ℝ) ≤ ↑(Fintype.card J)
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos (α := J))
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hL_eq : L = 1 + Real.log m := by
    rw [show L = Real.log (Real.exp 1 * m) from rfl,
      Real.log_mul (Real.exp_pos _).ne' hm₀.ne', Real.log_exp]
  have hL₁ : 1 ≤ L := by rw [hL_eq]; linarith [Real.log_nonneg hm]
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hG : Measurable G := ((hT.norm.pow_const 2).div_const 20).exp
  have hH : Measurable H := ((hT.norm.pow_const 2).div_const (20 * L)).exp
  have hG₁ : ∀ ω, 1 ≤ G ω := fun ω => Real.one_le_exp (by positivity)
  have hGsum (ω : Ω) : G ω ≤ ∑ j : J, Real.exp (T ω j ^ 2 / 20) := by
    let A := ∑ j : J, Real.exp (T ω j ^ 2 / 20)
    have hA : 1 ≤ A := by
      obtain ⟨j⟩ := ‹Nonempty J›
      exact (Real.one_le_exp (show 0 ≤ T ω j ^ 2 / 20 by positivity)).trans
        (Finset.single_le_sum (f := fun j => Real.exp (T ω j ^ 2 / 20))
          (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ j))
    have hnorm : ‖T ω‖ ≤ Real.sqrt (20 * Real.log A) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro j
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      have hj : Real.exp (T ω j ^ 2 / 20) ≤ A :=
        Finset.single_le_sum (f := fun j => Real.exp (T ω j ^ 2 / 20))
          (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ j)
      have := Real.log_le_log (Real.exp_pos _) hj
      rw [Real.log_exp] at this
      linarith
    have hnorm_sq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hA))] at hnorm_sq
    change G ω ≤ A
    rw [show G ω = Real.exp (‖T ω‖ ^ 2 / 20) from rfl, ← Real.exp_log (zero_lt_one.trans_le hA)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hSumInt : Integrable (fun ω => ∑ j : J, Real.exp (T ω j ^ 2 / 20)) μ :=
    integrable_finset_sum _ (fun j _ => hInt j)
  have hGInt : Integrable G μ := hSumInt.mono' hG.aestronglyMeasurable <|
    ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hG₁ ω))]; exact hGsum ω
  have hGmom : (∫ ω, G ω ∂μ) ≤ K * m := by
    calc
      _ ≤ ∫ ω, ∑ j : J, Real.exp (T ω j ^ 2 / 20) ∂μ := integral_mono hGInt hSumInt hGsum
      _ ≤ _ := by
        rw [integral_finset_sum _ (fun j _ => hInt j)]
        simpa [m, mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hMom j)
  have hpow₀ : 0 ≤ 1 / L := by positivity
  have hpow₁ : 1 / L ≤ 1 := (div_le_one₀ hL).mpr hL₁
  have hH_eq (ω : Ω) : H ω = G ω ^ (1 / L) := by
    dsimp [H, G]
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hHInt : Integrable H μ := hGInt.mono' hH.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ H ω from Real.exp_nonneg _), hH_eq]
    simpa using Real.rpow_le_rpow_of_exponent_le (hG₁ ω) hpow₁)
  have hJ := (Real.concaveOn_rpow hpow₀ hpow₁).le_map_integral
    (Real.continuous_rpow_const hpow₀).continuousOn isClosed_Ici
    (ae_of_all μ fun ω => zero_le_one.trans (hG₁ ω)) hGInt
    (show Integrable ((fun x : ℝ => x ^ (1 / L)) ∘ G) μ from by
      convert hHInt using 1
      exact funext (fun ω => (hH_eq ω).symm))
  change (∫ ω, G ω ^ (1 / L) ∂μ) ≤ (∫ ω, G ω ∂μ) ^ (1 / L) at hJ
  simp_rw [← hH_eq] at hJ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hHmom : (∫ ω, H ω ∂μ) ≤ K * Real.exp 1 := by
    calc
      _ ≤ (∫ ω, G ω ∂μ) ^ (1 / L) := hJ
      _ ≤ (K * m) ^ (1 / L) :=
        Real.rpow_le_rpow (integral_nonneg fun ω => zero_le_one.trans (hG₁ ω)) hGmom hpow₀
      _ = K ^ (1 / L) * m ^ (1 / L) := Real.mul_rpow hK₀ hm₀.le
      _ ≤ _ := by
        apply mul_le_mul _ _ (by positivity) hK₀
        · simpa using Real.rpow_le_rpow_of_exponent_le hK hpow₁
        · rw [← Real.exp_log hm₀, ← Real.exp_mul]
          exact Real.exp_le_exp.mpr (by rw [mul_one_div, div_le_one₀ hL, hL_eq]; linarith)
  have hScale : Measurable (fun ω => (1 + ‖T ω‖) ^ q) :=
    (Real.continuous_rpow_const hq₀).measurable.comp (measurable_const.add hT.norm)
  have hBound (ω : Ω) : (1 + ‖T ω‖) ^ q ≤ 2000 * L ^ (q / 2) * H ω :=
    polynomial_le_rescaled_exp hq₀ hq₃ hL₁ (norm_nonneg _)
  have hBoundInt := hHInt.const_mul (2000 * L ^ (q / 2))
  have hScaleInt : Integrable (fun ω => (1 + ‖T ω‖) ^ q) μ :=
    hBoundInt.mono' hScale.aestronglyMeasurable (ae_of_all μ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact hBound ω)
  refine ⟨hScaleInt, (integral_mono hScaleInt hBoundInt hBound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hHmom (by positivity)

/-- A retained coordinate with its sum of squares floored at half the full
sample size. It equals the retained ratio on the good denominator event. -/
def flooredRetainedRatio {n d : ℕ} (a : Fin n → Vector d) (j : Fin d) : ℝ :=
  (∑ l, a l j) / Real.sqrt (max (∑ l, a l j ^ 2) (((n : ℝ) + 1) / 2))

theorem measurable_flooredRetainedRatio {n d : ℕ} (j : Fin d) :
    Measurable (fun a : Fin n → Vector d => flooredRetainedRatio a j) := by
  have hMeas (l : Fin n) : Measurable (fun a : Fin n → Vector d => a l j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply l)
  exact (Finset.measurable_sum _ (fun l _ => hMeas l)).div
    (((Finset.measurable_sum _ (fun l _ => (hMeas l).pow_const 2)).max measurable_const).sqrt)

private theorem flooredRetainedRatio_exp_sq_le {n d : ℕ}
    (a : Fin n → Vector d) (j : Fin d) {b : ℝ} (hb : 0 < b) (hb' : b ≤ (n : ℝ) + 1) :
    Real.exp (flooredRetainedRatio a j ^ 2 / 20) ≤
      Real.exp ((∑ l, a l j) ^ 2 / (4 * ((∑ l, a l j ^ 2) + 2 * b))) := by
  let Q := ∑ l, a l j ^ 2
  let Q' := max Q (((n : ℝ) + 1) / 2)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hN : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have hQ' : 0 < Q' := hN.trans_le (le_max_right _ _)
  have hden : 4 * (Q + 2 * b) ≤ 20 * Q' := by
    dsimp [Q']
    linarith only [le_max_left Q (((n : ℝ) + 1) / 2),
      le_max_right Q (((n : ℝ) + 1) / 2), hb']
  apply Real.exp_le_exp.mpr
  rw [flooredRetainedRatio, div_pow, Real.sq_sqrt hQ'.le, div_div, mul_comm Q' 20]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden

/-- The exact retained group scale used in the weighted Taylor remainder. -/
def retainedGroupScale {J : Type*} [Fintype J] {n d : ℕ} (group : J → Fin d)
    (a : Fin n → Vector d) : ℝ :=
  1 + ‖fun j : J => (∑ l, a l (group j)) / Real.sqrt (∑ l, a l (group j) ^ 2)‖

/-- A group scale agrees with its floored version wherever the retained
coordinates of the group have sufficiently large denominators. -/
theorem retainedGroupScale_eq_of_denominators_ge
    {J : Type*} [Fintype J] {n d : ℕ} (group : J → Fin d) (a : Fin n → Vector d)
    (hQ : ∀ j, ((n : ℝ) + 1) / 2 ≤ ∑ l, a l (group j) ^ 2) :
    retainedGroupScale group a = 1 + ‖fun j : J => flooredRetainedRatio a (group j)‖ := by
  simp only [retainedGroupScale, flooredRetainedRatio, max_eq_left (hQ _)]

theorem measurable_retainedGroupScale {J : Type*} [Fintype J] {n d : ℕ}
    (group : J → Fin d) : Measurable (retainedGroupScale (n := n) group) := by
  have hc (j : J) (l : Fin n) : Measurable (fun a : Fin n → Vector d => a l (group j)) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  apply measurable_const.add (Measurable.norm ?_)
  apply measurable_pi_lambda
  intro j
  exact (Finset.measurable_sum _ (fun l _ => hc j l)).div
    ((Finset.measurable_sum _ (fun l _ => (hc j l).pow_const 2)).sqrt)

/-- A group's exact scale majorizes each of its shifted absolute ratios. -/
theorem add_abs_retainedRatio_le_retainedGroupScale {J : Type*} [Fintype J] {n d : ℕ}
    (group : J → Fin d) (a : Fin n → Vector d) (j : J) :
    1 + |(∑ l, a l (group j)) / Real.sqrt (∑ l, a l (group j) ^ 2)| ≤
      retainedGroupScale group a := by
  simpa only [retainedGroupScale, ← Real.norm_eq_abs] using
    add_le_add_left (norm_le_pi_norm
      (fun j : J => (∑ l, a l (group j)) / Real.sqrt (∑ l, a l (group j) ^ 2)) j) 1

private theorem retainedRatio_abs_le_sqrt {n d : ℕ} (a : Fin n → Vector d) (j : Fin d) :
    |(∑ l, a l j) / Real.sqrt (∑ l, a l j ^ 2)| ≤ Real.sqrt (n : ℝ) := by
  let Q := ∑ l, a l j ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change |(∑ l, a l j) / Real.sqrt Q| ≤ _
  by_cases hQ₀ : Q = 0
  · rw [hQ₀, Real.sqrt_zero, div_zero, abs_zero]
    exact Real.sqrt_nonneg _
  have hCS : (∑ l, a l j) ^ 2 ≤ (n : ℝ) * Q := by
    simpa only [Q, Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l : Fin n => a l j))
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, div_pow, Real.sq_sqrt hQ]
  exact (div_le_iff₀ (lt_of_le_of_ne hQ (Ne.symm hQ₀))).mpr hCS

/-- The usual Cauchy–Schwarz bound holds on the entire retained space,
including where a column vanishes. -/
theorem retainedGroupScale_le_one_add_sqrt {J : Type*} [Fintype J] {n d : ℕ}
    (group : J → Fin d) (a : Fin n → Vector d) : retainedGroupScale group a ≤ 1 + Real.sqrt (n : ℝ) := by
  apply add_le_add_left
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro j
  simpa only [Real.norm_eq_abs] using retainedRatio_abs_le_sqrt a (group j)

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → Vector d}

/-- Every retained coordinate has mean zero under the actual mixed law. -/
theorem integral_matchedRetainedRow_eq_zero (h : Observations μ X)
    (i : Fin (n + 1)) (l : Fin n) (j : Fin d) :
    (∫ a : Fin n → Vector d, a l j ∂h.matchedRowRetainedLaw i) = 0 := by
  have hMeas : Measurable (fun y : Vector d => y j) := measurable_pi_apply j
  have hMap := integral_map (μ := h.matchedRowRetainedLaw i)
    (φ := fun a : Fin n → Vector d => a l) (measurable_pi_apply l).aemeasurable
    (f := fun y : Vector d => y j) hMeas.aestronglyMeasurable
  rw [← hMap, h.matchedRowRetainedLaw_map_eval, mixedRowMarginal]
  split_ifs
  · exact gaussianLaw_integral_coordinate _ _
  · rw [integral_map (h.measurable (i.succAbove l)).aemeasurable hMeas.aestronglyMeasurable]
    exact h.centered (i.succAbove l) j

/-- The exact group scale has a logarithmic-order moment on any measurable
part of the good denominator event. The same constant works for all hybrid
steps and the groups do not need to be disjoint. -/
private theorem integral_matchedRetained_groupScale_rpow_le_of_exp_sq (h : Observations μ X)
    (i : Fin (n + 1)) {J : Type*} [Fintype J] [Nonempty J] (group : J → Fin d)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₃ : q ≤ 3) {E : Set (Fin n → Vector d)} (hE : MeasurableSet E)
    (hQ : ∀ a ∈ E, ∀ j, ((n : ℝ) + 1) / 2 ≤ ∑ l, a l (group j) ^ 2)
    (hM : ∀ j, Integrable (fun a => Real.exp (flooredRetainedRatio a (group j) ^ 2 / 20))
        (h.matchedRowRetainedLaw i) ∧
      (∫ a, Real.exp (flooredRetainedRatio a (group j) ^ 2 / 20) ∂h.matchedRowRetainedLaw i) ≤ 2) :
    IntegrableOn (fun a => retainedGroupScale group a ^ q) E (h.matchedRowRetainedLaw i) ∧
    (∫ a in E, retainedGroupScale group a ^ q ∂h.matchedRowRetainedLaw i) ≤
      2000 * (Real.log (Real.exp 1 * (Fintype.card J : ℝ))) ^ (q / 2) * (2 * Real.exp 1) := by
  let T (a : Fin n → Vector d) (j : J) := flooredRetainedRatio a (group j)
  have hT : Measurable T := measurable_pi_lambda _ (fun j => measurable_flooredRetainedRatio (group j))
  have hMoment := integral_groupScale_rpow_le_of_exp_square (h.matchedRowRetainedLaw i)
    T hT hq₀ hq₃ (by norm_num : (1 : ℝ) ≤ 2) (fun j => (hM j).1) (fun j => (hM j).2)
  have heq : Set.EqOn (fun a => (1 + ‖T a‖) ^ q) (fun a => retainedGroupScale group a ^ q) E :=
    fun a ha => by
      change (1 + ‖T a‖) ^ q = retainedGroupScale group a ^ q
      rw [retainedGroupScale_eq_of_denominators_ge group a (hQ a ha)]
  refine ⟨hMoment.1.integrableOn.congr_fun heq hE, ?_⟩
  rw [← setIntegral_congr_fun hE heq]
  exact (setIntegral_le_integral hMoment.1 (ae_of_all _ fun a =>
    Real.rpow_nonneg (by positivity) q)).trans hMoment.2

/-- A retained coordinate under the mixed product law has a uniformly
bounded exponential square moment after flooring the denominator. -/
theorem matchedRetained_flooredRatio_exp_sq_moment (h : Observations μ X)
    (i : Fin (n + 1)) (j : Fin d) (hRemoved : (∫ ω, X i ω j ^ 2 ∂μ) < (n : ℝ) + 1) :
    Integrable (fun a => Real.exp (flooredRetainedRatio a j ^ 2 / 20)) (h.matchedRowRetainedLaw i) ∧
    (∫ a, Real.exp (flooredRetainedRatio a j ^ 2 / 20) ∂h.matchedRowRetainedLaw i) ≤ 2 := by
  let ν := h.matchedRowRetainedLaw i
  let Z (l : Fin n) (a : Fin n → Vector d) := a l j
  let b := ∑ l, ∫ a, Z l a ^ 2 ∂ν
  have hZ (l : Fin n) : Measurable (Z l) := (measurable_pi_apply j).comp (measurable_pi_apply l)
  have hInd : iIndepFun Z ν := (h.matchedRowRetainedLaw_independent i).comp
    (fun _ (y : Vector d) => y j) (fun _ => measurable_pi_apply j)
  have hSq (l : Fin n) : Integrable (fun a => Z l a ^ 2) ν := h.matchedRetainedRow_square_integrable i l j
  have hInt (l : Fin n) : Integrable (Z l) ν :=
    ((integrable_const (1 : ℝ)).add (hSq l)).mono' (hZ l).aestronglyMeasurable <|
      ae_of_all _ fun a => by
        rw [Real.norm_eq_abs]
        change |Z l a| ≤ 1 + Z l a ^ 2
        nlinarith only [sq_nonneg (|Z l a| - 1), sq_abs (Z l a)]
  have hMean (l : Fin n) : (∫ a, Z l a ∂ν) = 0 := h.integral_matchedRetainedRow_eq_zero i l j
  have hb_eq : b = (n : ℝ) + 1 - ∫ ω, X i ω j ^ 2 ∂μ := by
    rw [show b = ∑ l, ∫ a, Z l a ^ 2 ∂ν from rfl,
      ← integral_finset_sum _ (fun l _ => hSq l)]
    exact h.integral_matchedRetained_denominator i j
  have hb : 0 < b := by rw [hb_eq]; exact sub_pos.mpr hRemoved
  have hb' : b ≤ (n : ℝ) + 1 := by rw [hb_eq]; exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hDom, hDomMom⟩ := selfNormalized_exp_sq_moment ν Z hZ hInd hInt hSq hMean hb
  have hMeas := (((measurable_flooredRetainedRatio (n := n) j).pow_const 2).div_const 20).exp
  have hBound (a : Fin n → Vector d) := flooredRetainedRatio_exp_sq_le a j hb hb'
  have hIntegrable : Integrable (fun a => Real.exp (flooredRetainedRatio a j ^ 2 / 20)) ν :=
    hDom.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact hBound a)
  exact ⟨hIntegrable, (integral_mono hIntegrable hDom hBound).trans hDomMom⟩

/-- The logarithmic group-scale moment in the replacement argument, under
its actual retained hybrid law. The integration may be over any measurable
part of the good denominator event. -/
theorem integral_matchedRetained_groupScale_rpow_le (h : Observations μ X)
    (i : Fin (n + 1)) {J : Type*} [Fintype J] [Nonempty J] (group : J → Fin d)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₃ : q ≤ 3) {E : Set (Fin n → Vector d)} (hE : MeasurableSet E)
    (hQ : ∀ a ∈ E, ∀ j, ((n : ℝ) + 1) / 2 ≤ ∑ l, a l (group j) ^ 2)
    (hRemoved : ∀ j, (∫ ω, X i ω (group j) ^ 2 ∂μ) < (n : ℝ) + 1) :
    IntegrableOn (fun a => retainedGroupScale group a ^ q) E (h.matchedRowRetainedLaw i) ∧
    (∫ a in E, retainedGroupScale group a ^ q ∂h.matchedRowRetainedLaw i) ≤
      2000 * (Real.log (Real.exp 1 * (Fintype.card J : ℝ))) ^ (q / 2) * (2 * Real.exp 1) :=
  h.integral_matchedRetained_groupScale_rpow_le_of_exp_sq i group hq₀ hq₃ hE hQ (fun j =>
    h.matchedRetained_flooredRatio_exp_sq_moment i (group j) (hRemoved j))

/-- The full retained group-scale moment. The second term comes from the
union of the group's small denominator events. -/
theorem integral_matchedRetained_groupScale_rpow_le_with_bad_denominator
    (h : Observations μ X) (i : Fin (n + 1)) {J : Type*} [Fintype J] [Nonempty J]
    (group : J → Fin d) {q K B : ℝ} (hq : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hB : 0 < B)
    (hXq : ∀ k j, Integrable (fun ω => |X k ω (group j)| ^ q) μ)
    (hMom : ∀ k j, (∫ ω, |X k ω (group j)| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ j, (∫ ω, X i ω (group j) ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    Integrable (fun a => retainedGroupScale group a ^ q) (h.matchedRowRetainedLaw i) ∧
    (∫ a, retainedGroupScale group a ^ q ∂h.matchedRowRetainedLaw i) ≤
      2000 * (Real.log (Real.exp 1 * (Fintype.card J : ℝ))) ^ (q / 2) * (2 * Real.exp 1) +
        8 * ((n : ℝ) + 1) ^ (q / 2) * ((Fintype.card J : ℝ) *
          Real.exp (-((n : ℝ) + 1) / (40 * B ^ 2))) := by
  let ν := h.matchedRowRetainedLaw i
  let N : ℝ := (n : ℝ) + 1
  let Q (a : Fin n → Vector d) (j : J) := ∑ l, a l (group j) ^ 2
  let E : Set (Fin n → Vector d) := {a | ∀ j, N / 2 ≤ Q a j}
  let c := 8 * N ^ (q / 2)
  have hq₀ : 0 ≤ q := by linarith
  have hE : MeasurableSet E := measurableSet_retained_denominators_ge Q _ (fun j =>
    Finset.measurable_sum _ (fun l _ => ((measurable_pi_apply (group j)).comp (measurable_pi_apply l)).pow_const 2))
  have hR (j : J) : (∫ ω, X i ω (group j) ^ 2 ∂μ) < N := by
    have hN : 0 < N := by dsimp [N]; positivity
    exact (hRemoved j).trans_lt (div_lt_self hN (by norm_num))
  obtain ⟨_, hGood⟩ := h.integral_matchedRetained_groupScale_rpow_le i group hq₀ hq₃ hE
    (fun _ ha => ha) hR
  have hLin (a : Fin n → Vector d) : retainedGroupScale group a ≤ 2 * Real.sqrt N := by
    have hS₁ : 1 ≤ Real.sqrt N := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hS₂ : Real.sqrt (n : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by dsimp [N]; linarith)
    exact (retainedGroupScale_le_one_add_sqrt group a).trans (by linarith)
  have hBound (a : Fin n → Vector d) : retainedGroupScale group a ^ q ≤ c := by
    have hs : 0 ≤ retainedGroupScale group a := by unfold retainedGroupScale; positivity
    have hTwo : (2 : ℝ) ^ q ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq₃
        _ = _ := by norm_num [← Real.rpow_natCast]
    calc
      _ ≤ (2 * Real.sqrt N) ^ q := Real.rpow_le_rpow hs (hLin a) hq₀
      _ = (2 : ℝ) ^ q * N ^ (q / 2) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg N), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (show 0 ≤ N by dsimp [N]; positivity), one_div_mul_eq_div]
      _ ≤ c := mul_le_mul_of_nonneg_right hTwo (by dsimp [N]; positivity)
  have hMeas := (Real.continuous_rpow_const hq₀).measurable.comp (measurable_retainedGroupScale (n := n) group)
  have hInt : Integrable (fun a => retainedGroupScale group a ^ q) ν :=
    (integrable_const c).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by unfold retainedGroupScale; positivity) _)]
      exact hBound a)
  have hBad : ν.real Eᶜ ≤ (Fintype.card J : ℝ) * Real.exp (-N / (40 * B ^ 2)) := by
    have heq : Eᶜ = ⋃ j, {a | Q a j < N / 2} := by
      ext a
      simp [E, not_forall, not_le]
    rw [heq]
    calc
      _ ≤ ∑ j, ν.real {a | Q a j < N / 2} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : J, Real.exp (-N / (40 * B ^ 2)) := Finset.sum_le_sum (fun j _ =>
        h.matchedRetained_denominator_lower_tail i (group j) hB hq hK
          (fun k => hXq k j) (fun k => hMom k j) (hRemoved j) hLoss)
      _ = _ := by simp [nsmul_eq_mul]
  have hComp := setIntegral_mono_on hInt.integrableOn (integrable_const c).integrableOn
    hE.compl (fun a _ => hBound a)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hComp
  refine ⟨hInt, ?_⟩
  change (∫ a, retainedGroupScale group a ^ q ∂ν) ≤ _
  rw [← integral_add_compl hE hInt]
  exact add_le_add hGood (hComp.trans (mul_le_mul_of_nonneg_left hBad (by dsimp [c, N]; positivity)))

/-- The pooled group-scale moment on the good denominator event, allowing
different group sizes and overlap between groups. -/
theorem integral_matchedRetained_sum_groupScale_rpow_le (h : Observations μ X)
    (i : Fin (n + 1)) {C : Type*} [Fintype C] {J : C → Type*} [∀ c, Fintype (J c)]
    [∀ c, Nonempty (J c)] (group : ∀ c, J c → Fin d)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₃ : q ≤ 3) {E : Set (Fin n → Vector d)} (hE : MeasurableSet E)
    (hQ : ∀ a ∈ E, ∀ j, ((n : ℝ) + 1) / 2 ≤ ∑ l, a l j ^ 2)
    (hRemoved : ∀ j, (∫ ω, X i ω j ^ 2 ∂μ) < (n : ℝ) + 1) :
    IntegrableOn (fun a => ∑ c, retainedGroupScale (group c) a ^ q) E (h.matchedRowRetainedLaw i) ∧
    (∫ a in E, ∑ c, retainedGroupScale (group c) a ^ q ∂h.matchedRowRetainedLaw i) ≤
      ∑ c, 2000 * (Real.log (Real.exp 1 * (Fintype.card (J c) : ℝ))) ^ (q / 2) * (2 * Real.exp 1) := by
  have hGroup (c : C) := h.integral_matchedRetained_groupScale_rpow_le i (group c) hq₀ hq₃ hE
    (fun a ha j => hQ a ha (group c j)) (fun j => hRemoved (group c j))
  refine ⟨integrable_finset_sum _ (fun c _ => (hGroup c).1), ?_⟩
  rw [integral_finset_sum _ (fun c _ => (hGroup c).1)]
  exact Finset.sum_le_sum (fun c _ => (hGroup c).2)

end Observations

end ModerateDeviations
