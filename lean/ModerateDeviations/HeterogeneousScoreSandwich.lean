import ModerateDeviations.HeterogeneousGroupedScores
import ModerateDeviations.HeterogeneousCutoff
import ModerateDeviations.HeterogeneousSmoothingLoss

/-!
# The deterministic sandwich for the signed rectangle score
-/

noncomputable section

namespace ModerateDeviations

open RectangleCLT
open scoped BigOperators

private def groupMaximum {C : Type*} [Fintype C] [Nonempty C] (v : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

private theorem le_groupedSmoothMaximum {C : Type*} [Fintype C] [Nonempty C]
    {τ : ℝ} (hτ : 0 < τ) (v : C → ℝ) : groupMaximum v ≤ groupedSmoothMaximum τ v := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have h := Real.log_le_log (Real.exp_pos (v j / τ))
    (Finset.single_le_sum (f := fun c => Real.exp (v c / τ))
      (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ j))
  rw [Real.log_exp] at h
  rw [groupMaximum, hj, groupedSmoothMaximum, mul_comm]
  exact (div_le_iff₀ hτ).mp h

private theorem groupedSmoothMaximum_le {C : Type*} [Fintype C] [Nonempty C]
    (hC : Fintype.card C ≤ 2) {τ : ℝ} (hτ : 0 < τ) (v : C → ℝ) :
    groupedSmoothMaximum τ v ≤ groupMaximum v + τ := by
  let M := groupMaximum v
  have hS : (∑ c, Real.exp (v c / τ)) ≤ Real.exp ((M + τ) / τ) := by
    calc
      _ ≤ ∑ _c : C, Real.exp (M / τ) := Finset.sum_le_sum (fun c _ =>
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' v (Finset.mem_univ c)) hτ.le))
      _ = (Fintype.card C : ℝ) * Real.exp (M / τ) := by simp [nsmul_eq_mul]
      _ ≤ Real.exp 1 * Real.exp (M / τ) := by
        have hCard : (Fintype.card C : ℝ) ≤ 2 := by exact_mod_cast hC
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right (hCard.trans he) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; ring
  have h := Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hS
  rw [Real.log_exp] at h
  rw [groupedSmoothMaximum, mul_comm]
  exact (le_div_iff₀ hτ).mp h

private theorem innerScore_bounds {I : Type*} (s : Finset I) (hs : s.Nonempty) (z : I → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let M := s.sup' hs z
    let A := Real.log (∑ j ∈ s, Real.exp (lam * z j)) / lam
    let B := Real.log (∑ j ∈ s, Real.exp ((2 * lam) * z j)) / (2 * lam)
    M ≤ B ∧ B ≤ A ∧ 2 * B - A ≤ M := by
  intro M A B
  let P₁ := ∑ j ∈ s, Real.exp (lam * z j)
  let P₂ := ∑ j ∈ s, Real.exp ((2 * lam) * z j)
  have h₁ : 0 < P₁ := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have h₂ : 0 < P₂ := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have ht : 0 < 2 * lam := by positivity
  have hsub : P₂ ≤ P₁ ^ 2 := by
    dsimp [P₁, P₂]
    have hpow (j : I) : Real.exp (2 * lam * z j) = Real.exp (lam * z j) ^ 2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    simp_rw [hpow]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)
  have hmul : P₂ ≤ Real.exp (lam * M) * P₁ := by
    dsimp [P₂, P₁]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Real.exp_add]
    have hjM : z j ≤ M := Finset.le_sup' z hj
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hjM hlam.le])
  have hAB : Real.log P₂ ≤ 2 * Real.log P₁ := by
    have h := Real.log_le_log h₂ hsub
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hBM : Real.log P₂ ≤ lam * M + Real.log P₁ := by
    have h := Real.log_le_log h₂ hmul
    rwa [Real.log_mul (Real.exp_pos _).ne' h₁.ne', Real.log_exp] at h
  have hB : 2 * B * lam = Real.log P₂ := by
    change 2 * (Real.log P₂ / (2 * lam)) * lam = _
    field_simp
    ring
  have hA : A * lam = Real.log P₁ := div_mul_cancel₀ _ hlam.ne'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_sup' hs z
    have hM : M = z j := hEq
    change M ≤ Real.log P₂ / (2 * lam)
    rw [le_div_iff₀ ht, hM, mul_comm]
    have h := Real.log_le_log (Real.exp_pos (2 * lam * z j))
      (Finset.single_le_sum (f := fun j => Real.exp (2 * lam * z j)) (fun _ _ => Real.exp_nonneg _) hj)
    rwa [Real.log_exp] at h
  · apply (mul_le_mul_right hlam).mp
    rw [← hA, ← hB] at hAB
    linarith only [hAB]
  · apply (mul_le_mul_right hlam).mp
    rw [sub_mul, hA, hB]
    linarith only [hBM]

/-- The maximum of the signed shifted scores over all finite faces. -/
def groupedScoreMaximum {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (x : Vector d) : ℝ :=
  groupMaximum (fun c => (group c).sup' (hgroup c) (fun j =>
    replacementScore (sign c j * x j) - replacementScore (bound c j)))

private theorem replacementScore_strictMono : StrictMono replacementScore := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_replacementScore x).deriv]
  let r := Real.sqrt (1 + x ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hx : |x| < r := by
    dsimp [r]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hx' : 0 < x + r := by linarith only [hx, neg_le_abs x]
  have hdiv : -1 < x / r := (lt_div_iff₀ hr).mpr (by linarith only [hx'])
  change 0 < (x + r) * (1 + x / r) / 2
  exact div_pos (mul_pos hx' (by linarith only [hdiv])) (by norm_num)

/-- The score event is exactly the conjunction of the original signed
coordinate upper bounds. -/
theorem groupedScoreMaximum_nonpos_iff {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (x : Vector d) :
    groupedScoreMaximum group hgroup sign bound x ≤ 0 ↔
      ∀ c j, j ∈ group c → sign c j * x j ≤ bound c j := by
  simp only [groupedScoreMaximum, groupMaximum, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
    sub_nonpos, replacementScore_strictMono.le_iff_le]

/-- The lower and upper grouped tests bound the indicator of the rectangle's
signed score event. The outer smooth maximum costs at most `τ` for two groups. -/
theorem groupedScoreTest_sandwich {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (hC : Fintype.card C ≤ 2) (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (x : Vector d) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ≤
        (if groupedScoreMaximum group hgroup sign bound x ≤ 0 then 1 else 0) ∧
      (if groupedScoreMaximum group hgroup sign bound x ≤ 0 then 1 else 0) ≤
        groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x := by
  let z (c : C) (j : Fin d) := replacementScore (sign c j * x j) - replacementScore (bound c j)
  let M (c : C) := (group c).sup' (hgroup c) (z c)
  let A (c : C) := groupedInnerScore (group c) (sign c) (bound c) x lam
  let B (c : C) := groupedInnerScore (group c) (sign c) (bound c) x (2 * lam)
  let Astar := groupMaximum A
  let Bstar := groupMaximum B
  let Y := groupMaximum M
  let As := groupedSmoothMaximum τ A
  let Bs := groupedSmoothMaximum τ B
  have hInner (c : C) : M c ≤ B c ∧ B c ≤ A c ∧ 2 * B c - A c ≤ M c :=
    innerScore_bounds (group c) (hgroup c) (z c) hlam
  have hY : Y ≤ Astar := Finset.sup'_le Finset.univ_nonempty M (fun c hc =>
    ((hInner c).1.trans (hInner c).2.1).trans (Finset.le_sup' A hc))
  have hLower : Y ≤ As := hY.trans (le_groupedSmoothMaximum hτ A)
  have hUpperMax : 2 * Bstar - Astar ≤ Y := by
    obtain ⟨c, hc, hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty B
    have hBc : Bstar = B c := hEq
    have hAc : A c ≤ Astar := Finset.le_sup' A hc
    have hMc : M c ≤ Y := Finset.le_sup' M hc
    linarith only [hBc, hAc, hMc, (hInner c).2.2]
  have hUpper : 2 * Bs - As ≤ Y + 2 * τ := by
    linarith only [hUpperMax, groupedSmoothMaximum_le hC hτ B, le_groupedSmoothMaximum hτ A]
  change heterogeneousCutoff (1 + (1 * As + 0 * Bs) / τ) ≤ (if Y ≤ 0 then 1 else 0) ∧
    (if Y ≤ 0 then 1 else 0) ≤ heterogeneousCutoff (-2 + ((-1) * As + 2 * Bs) / τ)
  by_cases h : Y ≤ 0
  · rw [if_pos h]
    refine ⟨heterogeneousCutoff_le_one _, ?_⟩
    rw [heterogeneousCutoff_one_of_nonpos]
    nlinarith only [(div_le_iff₀ hτ).mpr (show (-1 : ℝ) * As + 2 * Bs ≤ 2 * τ by
      linarith only [h, hUpper])]
  · rw [if_neg h]
    refine ⟨?_, heterogeneousCutoff_nonneg _⟩
    rw [heterogeneousCutoff_zero_of_one_le]
    have hAs : 0 ≤ As := (lt_of_not_ge h).le.trans hLower
    exact le_add_of_nonneg_right (div_nonneg (by simpa using hAs) hτ.le)

open MeasureTheory in
/-- For the actual lower and upper grouped score tests, the expectation losses
are controlled by a bound on score strips and one on the softmax overshoot. -/
theorem groupedScoreTest_expectation_losses {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (hC : Fintype.card C ≤ 2) (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (μ : Measure (Vector d)) [IsProbabilityMeasure μ]
    {τ lam D M : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hStrip : ∀ a b : ℝ, a ≤ b →
      μ.real {x | groupedScoreMaximum group hgroup sign bound x ∈ Set.Icc a b} ≤ D * (b - a))
    (hOver : ∀ s u : ℝ, 0 < u →
      μ.real {x | groupedScoreMaximum group hgroup sign bound x ≤ s ∧
        ∃ c, s + u < groupedInnerScore (group c) (sign c) (bound c) x lam} ≤ M / (lam * u)) :
    let p := μ.real {x | groupedScoreMaximum group hgroup sign bound x ≤ 0}
    p - (∫ x, groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x ∂μ) ≤
        3 * D * τ + M / (lam * τ) ∧
      (∫ x, groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x ∂μ) - p ≤
        5 * D * τ + 6 * M / (lam * τ) := by
  let z (c : C) (j : Fin d) (x : Vector d) :=
    replacementScore (sign c j * x j) - replacementScore (bound c j)
  let A (x : Vector d) (c : C) := groupedInnerScore (group c) (sign c) (bound c) x lam
  let B (x : Vector d) (c : C) := groupedInnerScore (group c) (sign c) (bound c) x (2 * lam)
  let Y := groupedScoreMaximum group hgroup sign bound
  let Astar (x : Vector d) := groupMaximum (A x)
  let Bstar (x : Vector d) := groupMaximum (B x)
  let Atilde (x : Vector d) := groupedSmoothMaximum τ (A x)
  let Btilde (x : Vector d) := groupedSmoothMaximum τ (B x)
  have hScore : Measurable replacementScore := by unfold replacementScore; fun_prop
  have hz (c : C) (j : Fin d) : Measurable (z c j) :=
    (hScore.comp (measurable_const.mul (measurable_pi_apply j))).sub_const _
  have hInner (β : ℝ) (c : C) : Measurable (fun x : Vector d =>
      groupedInnerScore (group c) (sign c) (bound c) x β) :=
    ((Finset.measurable_sum _ (fun j _ => (measurable_const.mul (hz c j)).exp)).log).div_const _
  have hY : Measurable Y := by
    have hm (c : C) : Measurable (fun x => (group c).sup' (hgroup c) (fun j => z c j x)) := by
      simpa only [← Finset.sup'_apply] using Finset.measurable_sup' (hgroup c) (fun j _ => hz c j)
    have h := Finset.measurable_sup' Finset.univ_nonempty (fun (c : C) _ => hm c)
    convert h using 1
    funext x
    simp only [Y, groupedScoreMaximum, groupMaximum, Finset.sup'_apply, z]
  have hAstar : Measurable Astar := by
    have h := Finset.measurable_sup' Finset.univ_nonempty (fun (c : C) _ => hInner lam c)
    convert h using 1
    funext x
    simp only [Astar, groupMaximum, A, Finset.sup'_apply]
  have hOuter (β : ℝ) : Measurable (fun x : Vector d => groupedSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x β)) :=
    measurable_const.mul ((Finset.measurable_sum _ (fun c _ => ((hInner β c).div_const _).exp)).log)
  have hYB (x : Vector d) : Y x ≤ Bstar x := by
    apply Finset.sup'_le Finset.univ_nonempty
    intro c hc
    exact (innerScore_bounds (group c) (hgroup c) (fun j => z c j x) hlam).1.trans (Finset.le_sup' (B x) hc)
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
    have hEq : Astar x = A x c := hc
    rw [hEq] at hAx
    exact ⟨hYx, c, hAx⟩
  have h := heterogeneous_gaussian_cutoff_losses μ Y Astar Bstar Atilde Btilde
    hY hAstar (hOuter lam) (hOuter (2 * lam)) hτ hlam hM
    (fun x => groupedSmoothMaximum_le hC hτ (A x))
    (fun x => le_groupedSmoothMaximum hτ (B x)) hYB hStrip' hOver'
  have hLower (x : Vector d) :
      heterogeneousCutoff (1 + Atilde x / τ) =
        groupedScoreTest group sign bound τ lam 1 1 0 heterogeneousCutoff x := by
    simp only [groupedScoreTest, Atilde, A, one_mul, zero_mul, add_zero]
  have hUpper (x : Vector d) :
      heterogeneousCutoff (-2 + (2 * Btilde x - Atilde x) / τ) =
        groupedScoreTest group sign bound τ lam (-2) (-1) 2 heterogeneousCutoff x := by
    simp only [groupedScoreTest, Btilde, Atilde, A, B]
    congr 3
    ring
  simpa only [hLower, hUpper] using h

end ModerateDeviations
