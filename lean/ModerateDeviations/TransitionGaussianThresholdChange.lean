import ModerateDeviations.TransitionRestorationGaussian
import ModerateDeviations.TransitionRestorationScale

/-! A two-sided change of signed thresholds measured in log exit probability. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT Set

noncomputable section

theorem transitionRectangle_gaussianExit_antitone {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) {I : Finset (TransitionFace d)} {b b' : TransitionFace d → ℝ}
    (hb : ∀ f ∈ I, b f ≤ b' f) :
    gaussianExitProbability (gaussianLaw F) (transitionRectangle I b') ≤
      gaussianExitProbability (gaussianLaw F) (transitionRectangle I b) := by
  simp only [gaussianExitProbability, exitProbability, preimage_compl_transitionRectangle]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro y ⟨f, hf, hy⟩
  exact ⟨f, hf, (hb f hf).trans_lt hy⟩

theorem transitionRectangle_gaussianExit_log_thresholdChange {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
    {I : Finset (TransitionFace d)} (hI : I.Nonempty)
    {b b' : TransitionFace d → ℝ} {x Δ : ℝ} (hx : 1 ≤ x) (hΔ : 0 ≤ Δ)
    (hb : ∀ f ∈ I, 0 ≤ b f ∧ b f ≤ 2 * x) (hb' : ∀ f ∈ I, 0 ≤ b' f ∧ b' f ≤ 2 * x)
    (hDiff : ∀ f ∈ I, |b' f - b f| ≤ Δ) :
    |Real.log (gaussianExitProbability (gaussianLaw F) (transitionRectangle I b') /
      gaussianExitProbability (gaussianLaw F) (transitionRectangle I b))| ≤
      3 * Real.exp (3 / 2) * x * Δ := by
  let l (f : TransitionFace d) := min (b f) (b' f)
  let p := gaussianExitProbability (gaussianLaw F) (transitionRectangle I b)
  let p' := gaussianExitProbability (gaussianLaw F) (transitionRectangle I b')
  let T := 3 * Real.exp (3 / 2) * x * Δ
  have hp : 0 < p := (Real.exp_pos _).trans_le
    (transitionRectangle_gaussianExit_exp_floor F hF hI hx (fun f hf => (hb f hf).2))
  have hp' : 0 < p' := (Real.exp_pos _).trans_le
    (transitionRectangle_gaussianExit_exp_floor F hF hI hx (fun f hf => (hb' f hf).2))
  have hInto (f : TransitionFace d) (hf : f ∈ I) : l f ≤ b f ∧ b f - l f ≤ Δ := by
    refine ⟨min_le_left _ _, ?_⟩
    by_cases he : b f ≤ b' f
    · simpa only [l, min_eq_left he, sub_self] using hΔ
    · dsimp only [l]
      rw [min_eq_right (le_of_not_ge he)]
      linarith only [(abs_le.mp (hDiff f hf)).1]
  have hInto' (f : TransitionFace d) (hf : f ∈ I) : l f ≤ b' f ∧ b' f - l f ≤ Δ := by
    refine ⟨min_le_right _ _, ?_⟩
    by_cases he : b f ≤ b' f
    · simpa only [l, min_eq_left he] using (abs_le.mp (hDiff f hf)).2
    · simpa only [l, min_eq_right (le_of_not_ge he), sub_self] using hΔ
  have hA : p' ≤ Real.exp T * p :=
    (transitionRectangle_gaussianExit_antitone F (fun f hf => (hInto' f hf).1)).trans
      (transitionRectangle_gaussianExit_inwardShift_le F hF hx hΔ hb hInto)
  have hA' : p ≤ Real.exp T * p' :=
    (transitionRectangle_gaussianExit_antitone F (fun f hf => (hInto f hf).1)).trans
      (transitionRectangle_gaussianExit_inwardShift_le F hF hx hΔ hb' hInto')
  change |Real.log (p' / p)| ≤ T
  rw [Real.log_div hp'.ne' hp.ne']
  apply abs_le.mpr
  constructor
  · have hh := Real.log_le_log hp hA'
    rw [Real.log_mul (Real.exp_ne_zero _) hp'.ne', Real.log_exp] at hh
    linarith only [hh]
  · have hh := Real.log_le_log hp' hA
    rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp] at hh
    linarith only [hh]

end

end ModerateDeviations
