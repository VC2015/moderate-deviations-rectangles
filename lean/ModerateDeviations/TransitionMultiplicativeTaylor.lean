import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Relative Taylor bounds for the bounded-shift replacement of Appendix D.2. -/

noncomputable section

namespace ModerateDeviations

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    {A₁ A₃ : ℝ}

/-- A relative first derivative bound gives a global bound on log changes. -/
theorem transition_log_abs_sub_le (hF : Differentiable ℝ F) (hPos : ∀ w, 0 < F w)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w) (x y : E) :
    |Real.log (F x) - Real.log (F y)| ≤ A₁ * ‖x - y‖ := by
  have hd (w : E) :
      HasFDerivAt (fun z => Real.log (F z)) ((F w)⁻¹ • fderiv ℝ F w) w :=
    (hF w).hasFDerivAt.log (hPos w).ne'
  have hnorm (w : E) : ‖fderiv ℝ (fun z => Real.log (F z)) w‖ ≤ A₁ := by
    rw [(hd w).fderiv]
    calc
      _ ≤ ‖(F w)⁻¹‖ * ‖fderiv ℝ F w‖ := norm_smul_le _ _
      _ ≤ (F w)⁻¹ * (A₁ * F w) := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos w).le)]
        exact mul_le_mul_of_nonneg_left (h₁ w) (inv_nonneg.mpr (hPos w).le)
      _ = _ := by field_simp [(hPos w).ne']
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hd w).differentiableAt) (fun w _ => hnorm w)
      (convex_univ : Convex ℝ (univ : Set E)) (mem_univ y) (mem_univ x)

/-- The test on a shifted argument is comparable in both directions. -/
theorem transition_test_exp_bounds (hF : Differentiable ℝ F) (hPos : ∀ w, 0 < F w)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w) (w u : E) :
    Real.exp (-(A₁ * ‖u‖)) * F w ≤ F (w + u) ∧
      F (w + u) ≤ Real.exp (A₁ * ‖u‖) * F w := by
  have hlog : |Real.log (F (w + u)) - Real.log (F w)| ≤ A₁ * ‖u‖ := by
    simpa only [add_sub_cancel_left] using transition_log_abs_sub_le hF hPos h₁ (w + u) w
  have hlow : -(A₁ * ‖u‖) + Real.log (F w) ≤ Real.log (F (w + u)) :=
    le_sub_iff_add_le.mp (abs_le.mp hlog).1
  have hhigh : Real.log (F (w + u)) ≤ A₁ * ‖u‖ + Real.log (F w) := by
    linarith only [(abs_le.mp hlog).2]
  constructor
  · simpa only [Real.exp_add, Real.exp_log (hPos _)] using Real.exp_le_exp.mpr hlow
  · simpa only [Real.exp_add, Real.exp_log (hPos _)] using Real.exp_le_exp.mpr hhigh

private theorem transition_iteratedDeriv_ray
    (hF : ContDiff ℝ 3 F) (w u : E) (x : ℝ) {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k (fun t : ℝ => F (w + t • u)) x =
      iteratedFDeriv ℝ k F (w + x • u) (fun _ => u) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hL (t : ℝ) : L t = t • u := rfl
  let G : E → ℝ := fun z => F (w + z)
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add contDiff_id)
  rw [show (fun t : ℝ => F (w + t • u)) = G ∘ L from by funext t; rfl]
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hG x (by exact_mod_cast hk)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, one_smul]
  exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ =>
    M (fun _ => u)) (iteratedFDeriv_comp_add_left k w (x • u))

private theorem transition_ray_taylor_le
    (hF : ContDiff ℝ 3 F) (w u : E) {C : ℝ}
    (h₃ : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 F (w + r • u)‖ ≤ C) :
    |F (w + u) - F w - fderiv ℝ F w u - iteratedFDeriv ℝ 2 F w (fun _ => u) / 2| ≤
      C * ‖u‖ ^ 3 / 6 := by
  let g := fun r : ℝ => F (w + r • u)
  let s := Icc (0 : ℝ) 1
  have hg : ContDiff ℝ 3 g :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have hwithin (m : ℕ) (hm : m ≤ 3) {r : ℝ} (hr : r ∈ s) :
      iteratedDerivWithin m g s r = iteratedDeriv m g r := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.contDiffAt.of_le (by exact_mod_cast hm)) hr]
  obtain ⟨r, hr, hrEq⟩ := taylor_mean_remainder_lagrange (n := 2) (by norm_num : (0 : ℝ) < 1)
    (hg.contDiffOn.of_le (by decide))
    ((hg.contDiffOn.differentiableOn_iteratedDerivWithin (by decide : (2 : ℕ) < (3 : WithTop ℕ∞)) hs).mono Ioo_subset_Icc_self)
  have hzero : (0 : ℝ) ∈ s := by simp [s]
  have heval : taylorWithinEval g 2 s 0 1 = g 0 + deriv g 0 + iteratedDeriv 2 g 0 / 2 := by
    change taylorWithinEval g (1 + 1) s 0 1 = _
    rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval,
      hwithin 2 (by decide) hzero, hwithin 1 (by decide) hzero, iteratedDeriv_one]
    norm_num [Nat.factorial, smul_eq_mul]
    ring
  change g 1 - taylorWithinEval g 2 s 0 1 =
    iteratedDerivWithin 3 g s r * (1 - 0) ^ (2 + 1 : ℕ) / (2 + 1 : ℕ).factorial at hrEq
  rw [heval, hwithin 3 (by decide) (Ioo_subset_Icc_self hr)] at hrEq
  have hd1 : deriv g 0 = fderiv ℝ F w u := by
    rw [← iteratedDeriv_one]
    simpa only [zero_smul, add_zero, iteratedFDeriv_one_apply] using
      transition_iteratedDeriv_ray hF w u 0 (k := 1) (by decide)
  have hd2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 F w (fun _ => u) := by
    simpa only [zero_smul, add_zero] using transition_iteratedDeriv_ray hF w u 0 (k := 2) (by decide)
  have hd3 : |iteratedDeriv 3 g r| ≤ C * ‖u‖ ^ 3 := by
    rw [transition_iteratedDeriv_ray hF w u r (k := 3) (by decide), ← Real.norm_eq_abs]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 3 F (w + r • u)‖ * (∏ _ : Fin 3, ‖u‖) :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C * ‖u‖ ^ 3 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (h₃ r (Ioo_subset_Icc_self hr)) (by positivity)
  rw [hd1, hd2, show g 1 = F (w + u) by simp [g], show g 0 = F w by simp [g]] at hrEq
  norm_num [Nat.factorial] at hrEq
  rw [show F (w + u) - F w - fderiv ℝ F w u - iteratedFDeriv ℝ 2 F w (fun _ => u) / 2 =
    F (w + u) - (F w + fderiv ℝ F w u + iteratedFDeriv ℝ 2 F w (fun _ => u) / 2) by ring,
    hrEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right hd3 (by norm_num)

/-- A globally bounded third derivative gives the absolute cubic error. -/
theorem transition_taylor_uniform_abs_le (hF : ContDiff ℝ 3 F)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃) (w u : E) :
    |F (w + u) - F w - fderiv ℝ F w u - iteratedFDeriv ℝ 2 F w (fun _ => u) / 2| ≤
      A₃ * ‖u‖ ^ 3 / 6 :=
  transition_ray_taylor_le hF w u (fun _ _ => h₃ _)

/-- The relative cubic remainder is paid at the test value before the shift. -/
theorem transition_taylor_abs_le (hF : ContDiff ℝ 3 F) (hPos : ∀ w, 0 < F w)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃ * F w) (w u : E) :
    |F (w + u) - F w - fderiv ℝ F w u - iteratedFDeriv ℝ 2 F w (fun _ => u) / 2| ≤
      A₃ * Real.exp (A₁ * ‖u‖) * ‖u‖ ^ 3 * F w / 6 := by
  have h₁₀ : 0 ≤ A₁ := (mul_nonneg_iff_of_pos_right (hPos w)).mp ((norm_nonneg _).trans (h₁ w))
  have h₃₀ : 0 ≤ A₃ := (mul_nonneg_iff_of_pos_right (hPos w)).mp ((norm_nonneg _).trans (h₃ w))
  have hDiff := hF.differentiable (by decide : 1 ≤ (3 : WithTop ℕ∞))
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ 3 F (w + r • u)‖ ≤ A₃ * (Real.exp (A₁ * ‖u‖) * F w) := by
    have hn : ‖r • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    refine (h₃ _).trans (mul_le_mul_of_nonneg_left ?_ h₃₀)
    exact (transition_test_exp_bounds hDiff hPos h₁ w (r • u)).2.trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn h₁₀)) (hPos w).le)
  exact (transition_ray_taylor_le hF w u hb).trans_eq (by ring)

end ModerateDeviations
