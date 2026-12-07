import ModerateDeviations.TransitionSaturatedExitThreshold

/-! Dimension-independent Fréchet derivative bounds for the threshold map. -/

namespace ModerateDeviations

open RectangleCLT
open scoped BigOperators

noncomputable section

private theorem transition_scaled_scalar_deriv_le {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) {B A a z : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hz : 1 ≤ z) (ha : |a| ≤ A * z) (hD : ∀ t, |iteratedDeriv (n + 1) f t| ≤ B) (t : ℝ) :
    |iteratedDeriv (n + 1) (fun t => a * f (z⁻¹ * t)) t| ≤ A * B := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hzInv : 0 ≤ z⁻¹ := inv_nonneg.mpr hz₀.le
  have hzOne : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  have hCont : ContDiff ℝ (n + 1 : ℕ) (fun t => f (z⁻¹ * t)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_const_mul hCont.contDiffAt, iteratedDeriv_comp_const_mul hf, abs_mul,
    abs_mul, abs_of_nonneg (pow_nonneg hzInv _)]
  calc
    _ ≤ (A * z) * ((z⁻¹) ^ (n + 1) * B) :=
      mul_le_mul ha (mul_le_mul_of_nonneg_left (hD _) (pow_nonneg hzInv _))
        (mul_nonneg (pow_nonneg hzInv _) (abs_nonneg _)) (mul_nonneg hA hz₀.le)
    _ = (A * B) * (z * z⁻¹) * (z⁻¹) ^ n := by rw [pow_succ]; ring
    _ ≤ A * B := by
      rw [mul_inv_cancel₀ hz₀.ne', mul_one]
      exact mul_le_of_le_one_right (mul_nonneg hA hB) (pow_le_one₀ hzInv hzOne)

private theorem transition_projected_scalar_norm_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (f : ℝ → ℝ) (hf : ContDiff ℝ n f)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {B : ℝ} (hB : ∀ t, |iteratedDeriv n f t| ≤ B) (v : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) v‖ ≤ B := by
  rw [L.iteratedFDeriv_comp_right hf v le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hB (L v)

/-- Every positive order of the saturated threshold map has a
dimension-independent Fréchet derivative bound. -/
theorem transitionSaturatedThreshold_iteratedFDeriv_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ {d m : ℕ} (x : ℝ) (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m),
      1 ≤ x → (∀ j, |b j| ≤ 2 * x) → (∀ j, 1 / 2 ≤ σ j) → (∀ j, |s j| = 1) →
      ∀ v : Vector d × Vector d, ‖iteratedFDeriv ℝ (n + 1) (transitionSaturatedThreshold r x b σ i s) v‖ ≤ C := by
  obtain ⟨C₁, hC₁, hS⟩ := transitionSaturation_deriv_bound n
  obtain ⟨C₂, hC₂, hV⟩ := transitionVarianceSaturation_deriv_bound hr hr' n
  let C := 4 * C₂ + 2 * (C₁ / r ^ n)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d m x b σ i s hx hb hσ hs v
  let E := Vector d × Vector d
  let z := 1 + x
  let T := transitionSaturatedThreshold r x b σ i s
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hz₁ : 1 ≤ z := le_add_of_nonneg_right hx₀.le
  let L₁ (j : Fin m) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i j)).comp (ContinuousLinearMap.fst ℝ (Vector d) (Vector d))
  let L₂ (j : Fin m) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i j)).comp (ContinuousLinearMap.snd ℝ (Vector d) (Vector d))
  have hL₁ (j : Fin m) : ‖L₁ j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.1 (i j)‖ ≤ _
    simpa only [one_mul] using (norm_le_pi_norm w.1 (i j)).trans (norm_fst_le w)
  have hL₂ (j : Fin m) : ‖L₂ j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖w.2 (i j)‖ ≤ _
    simpa only [one_mul] using (norm_le_pi_norm w.2 (i j)).trans (norm_snd_le w)
  let A (j : Fin m) (t : ℝ) := (b j / σ j) * transitionVarianceSaturation r (z⁻¹ * t)
  let B (j : Fin m) (t : ℝ) := -(s j * x / σ j) * transitionSaturation r (x⁻¹ * t)
  have hA (j : Fin m) : ContDiff ℝ (n+1 : ℕ) (A j) :=
    contDiff_const.mul ((transitionVarianceSaturation_contDiff hr.le hr').comp
      (contDiff_const.mul contDiff_id))
  have hB (j : Fin m) : ContDiff ℝ (n+1 : ℕ) (B j) :=
    contDiff_const.mul ((transitionSaturation_contDiff r).comp (contDiff_const.mul contDiff_id))
  have hAco (j : Fin m) : |b j / σ j| ≤ 4 * z := by
    have hc : 0 < σ j := (by norm_num : (0 : ℝ) < 1/2).trans_le (hσ j)
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc
      _ ≤ 2 * x := hb j
      _ ≤ 4 * z * (1/2) := by dsimp only [z]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hσ j) (by positivity)
  have hBco (j : Fin m) : |-(s j * x / σ j)| ≤ 2 * x := by
    have hc : 0 < σ j := (by norm_num : (0 : ℝ) < 1/2).trans_le (hσ j)
    rw [abs_neg, abs_div, abs_mul, hs, one_mul, abs_of_pos hx₀, abs_of_pos hc, div_le_iff₀ hc]
    have h := mul_le_mul_of_nonneg_left (hσ j) (show 0 ≤ 2 * x by positivity)
    linarith only [h]
  have hAN (j : Fin m) : ‖iteratedFDeriv ℝ (n + 1) (A j ∘ L₂ j) v‖ ≤ 4 * C₂ :=
    transition_projected_scalar_norm_deriv_le (A j) (hA j) (L₂ j) (hL₂ j)
      (transition_scaled_scalar_deriv_le (transitionVarianceSaturation_contDiff hr.le hr')
        hC₂ (by norm_num) hz₁ (hAco j) hV) v
  have hBN (j : Fin m) : ‖iteratedFDeriv ℝ (n + 1) (B j ∘ L₁ j) v‖ ≤ 2 * (C₁ / r ^ n) :=
    transition_projected_scalar_norm_deriv_le (B j) (hB j) (L₁ j) (hL₁ j)
      (transition_scaled_scalar_deriv_le (transitionSaturation_contDiff r)
        (by positivity) (by norm_num) hx (hBco j) (hS hr)) v
  have hT (j : Fin m) : (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ) ∘ T =
      (A j ∘ L₂ j) + (B j ∘ L₁ j) := by
    funext w
    change (b j * transitionVarianceSaturation r (w.2 (i j) / z) -
      s j * transitionSaturation (r * x) (w.1 (i j))) / σ j =
      b j / σ j * transitionVarianceSaturation r (z⁻¹ * w.2 (i j)) +
        -(s j * x / σ j) * transitionSaturation r (x⁻¹ * w.1 (i j))
    rw [transitionSaturation_rescale hr hx₀, ← div_eq_inv_mul, ← div_eq_inv_mul]
    ring
  have hTD : ContDiff ℝ (n+1 : ℕ) T := by
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ (n+1 : ℕ) ((ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ) ∘ T)
    rw [hT]
    exact (hA j |>.comp (L₂ j).contDiff).add (hB j |>.comp (L₁ j).contDiff)
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hEntry : (iteratedFDeriv ℝ (n+1) T v w) j =
      (iteratedFDeriv ℝ (n+1) (A j ∘ L₂ j) v + iteratedFDeriv ℝ (n+1) (B j ∘ L₁ j) v) w := by
    change ((ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ).compContinuousMultilinearMap
      (iteratedFDeriv ℝ (n+1) T v)) w = _
    rw [← (ContinuousLinearMap.proj j).iteratedFDeriv_comp_left hTD.contDiffAt
        (show ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (n + 1 : ℕ) from le_rfl),
      hT, iteratedFDeriv_add_apply ((hA j).comp (L₂ j).contDiff).contDiffAt
        ((hB j).comp (L₁ j).contDiff).contDiffAt]
  rw [hEntry]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_add_le _ _).trans (add_le_add (hAN j) (hBN j))

end

end ModerateDeviations
