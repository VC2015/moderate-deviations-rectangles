import ModerateDeviations.HeterogeneousOuterDerivatives

/-!
# Derivatives of the two-family cutoff on an affine ray

The lower test uses coefficients `(1, 0)` and offset `1`.
The upper test uses coefficients `(-1, 2)` and offset `-2`.
The derivatives of a fixed smooth cutoff contribute only their
fixed derivative bounds.
-/

noncomputable section

namespace ModerateDeviations

open scoped BigOperators

theorem groupedOuterRay_contDiffAt {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℝ) (offset gain base slope : ι → ℝ) {x : ℝ} {m : WithTop ℕ∞}
    (hBase : ∀ j, base j + slope j * x ≠ 0) :
    ContDiffAt ℝ m (groupedOuterRay τ offset gain base slope) x := by
  let E : ι → ℝ → ℝ := fun j y =>
    Real.exp (outerLogRay (offset j) (gain j) (base j) (slope j) y / τ)
  have hE (j : ι) : ContDiffAt ℝ m (E j) x :=
    Real.contDiff_exp.contDiffAt.comp x ((outerLogRay_contDiffAt (hBase j)).div_const τ)
  let N : ℝ → ℝ := fun y => ∑ j, E j y
  have hN : ContDiffAt ℝ m N x := ContDiffAt.sum (fun j _ => hE j)
  have hNpos : 0 < N x := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hNpos.ne').comp x hN)

/-- The affine combination of the two smooth maxima fed to the cutoff. -/
def outerCutoffArgument (f g : ℝ → ℝ) (τ offset a b x : ℝ) : ℝ :=
  offset + (a * f x + b * g x) / τ

private theorem cutoffIteratedDeriv_div_const
    {f : ℝ → ℝ} {m : ℕ} {x : ℝ} (hf : ContDiffAt ℝ m f x) (v : ℝ) :
    iteratedDeriv m (fun y => f y / v) x = iteratedDeriv m f x / v := by
  simpa only [div_eq_mul_inv, mul_comm v⁻¹] using iteratedDeriv_const_mul hf v⁻¹

private theorem outerCutoffArgument_iteratedDeriv_le
    {f g : ℝ → ℝ} {m : ℕ} {x τ offset a b D : ℝ} (hm : 0 < m)
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) (hτ : 0 < τ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 2)
    (hF : |iteratedDeriv m f x| ≤ D) (hG : |iteratedDeriv m g x| ≤ D) :
    |iteratedDeriv m (outerCutoffArgument f g τ offset a b) x| ≤ 3 * D / τ := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hF
  let F : ℝ → ℝ := fun y => a * f y
  let G : ℝ → ℝ := fun y => b * g y
  have hFdiff : ContDiffAt ℝ m F x := contDiffAt_const.mul hf
  have hGdiff : ContDiffAt ℝ m G x := contDiffAt_const.mul hg
  change |iteratedDeriv m (fun y => offset + (F + G) y / τ) x| ≤ _
  rw [iteratedDeriv_const_add hm, cutoffIteratedDeriv_div_const (f := F + G) (hFdiff.add hGdiff),
    iteratedDeriv_add hFdiff hGdiff]
  simp only [F, G, iteratedDeriv_const_mul hf, iteratedDeriv_const_mul hg,
    abs_div, abs_of_pos hτ]
  apply div_le_div_of_nonneg_right _ hτ.le
  calc
    _ ≤ |a * iteratedDeriv m f x| + |b * iteratedDeriv m g x| := abs_add _ _
    _ ≤ 1 * D + 2 * D := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul ha hF (abs_nonneg _) zero_le_one)
        (mul_le_mul hb hG (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Applying the fixed cutoff to the two smooth maxima gives the stated
directional powers of the smoothing scale. -/
theorem outerCutoffRay_deriv_bounds
    {f g χ : ℝ → ℝ} {x τ offset a b d K₁ K₂ K₃ : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x)
    (hχ : ContDiff ℝ 3 χ) (hτ : 0 < τ) (hd : 0 ≤ d) (ha : |a| ≤ 1) (hb : |b| ≤ 2)
    (hF : |deriv f x| ≤ 2 * d ∧ |iteratedDeriv 2 f x| ≤ 12 * d ^ 2 / τ ∧
      |iteratedDeriv 3 f x| ≤ 112 * d ^ 3 / τ ^ 2)
    (hG : |deriv g x| ≤ 2 * d ∧ |iteratedDeriv 2 g x| ≤ 12 * d ^ 2 / τ ∧
      |iteratedDeriv 3 g x| ≤ 112 * d ^ 3 / τ ^ 2)
    (hχ₁ : ∀ y, |deriv χ y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 χ y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 χ y| ≤ K₃) :
    let Ψ := χ ∘ outerCutoffArgument f g τ offset a b
    let r := d / τ
    |deriv Ψ x| ≤ 6 * K₁ * r ∧
    |iteratedDeriv 2 Ψ x| ≤ (36 * K₂ + 36 * K₁) * r ^ 2 ∧
    |iteratedDeriv 3 Ψ x| ≤ (216 * K₃ + 648 * K₂ + 336 * K₁) * r ^ 3 := by
  let S := outerCutoffArgument f g τ offset a b
  let r := d / τ
  have hr : 0 ≤ r := div_nonneg hd hτ.le
  have hf₁ : ContDiffAt ℝ 1 f x := hf.of_le (by decide)
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have hf₂ : ContDiffAt ℝ 2 f x := hf.of_le (by decide)
  have hg₂ : ContDiffAt ℝ 2 g x := hg.of_le (by decide)
  have hS : ContDiffAt ℝ 3 S x :=
    contDiffAt_const.add (((contDiffAt_const.mul hf).add (contDiffAt_const.mul hg)).div_const τ)
  have hS₂ : ContDiffAt ℝ 2 S x := hS.of_le (by decide)
  have hs₁ : |deriv S x| ≤ 6 * r := by
    have h := outerCutoffArgument_iteratedDeriv_le (offset := offset) (D := 2 * d)
      (by decide : 0 < (1 : ℕ)) hf₁ hg₁ hτ ha hb
      (by simpa only [iteratedDeriv_one] using hF.1)
      (by simpa only [iteratedDeriv_one] using hG.1)
    rw [iteratedDeriv_one] at h
    exact h.trans_eq (by dsimp [r]; ring)
  have hs₂ : |iteratedDeriv 2 S x| ≤ 36 * r ^ 2 :=
    (outerCutoffArgument_iteratedDeriv_le (offset := offset) (by decide)
      hf₂ hg₂ hτ ha hb hF.2.1 hG.2.1).trans_eq
      (by dsimp [r]; field_simp [hτ.ne'] <;> ring)
  have hs₃ : |iteratedDeriv 3 S x| ≤ 336 * r ^ 3 :=
    (outerCutoffArgument_iteratedDeriv_le (offset := offset) (by decide)
      hf hg hτ ha hb hF.2.2 hG.2.2).trans_eq
      (by dsimp [r]; field_simp [hτ.ne'] <;> ring)
  have hk₂ : 0 ≤ K₂ := (abs_nonneg _).trans (hχ₂ (S x))
  have hk₃ : 0 ≤ K₃ := (abs_nonneg _).trans (hχ₃ (S x))
  change |deriv (χ ∘ S) x| ≤ 6 * K₁ * r ∧
    |iteratedDeriv 2 (χ ∘ S) x| ≤ (36 * K₂ + 36 * K₁) * r ^ 2 ∧
    |iteratedDeriv 3 (χ ∘ S) x| ≤ (216 * K₃ + 648 * K₂ + 336 * K₁) * r ^ 3
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hχ.contDiffAt (x := S x)).differentiableAt (by decide)).hasDerivAt.comp x
        ((hS.differentiableAt (by decide)).hasDerivAt)).deriv
    rw [h, abs_mul]
    exact (mul_le_mul (hχ₁ (S x)) hs₁ (abs_nonneg _)
      ((abs_nonneg _).trans (hχ₁ (S x)))).trans_eq (by ring)
  · have hd₂ : ContDiffAt ℝ 2 χ (S x) := (hχ.of_le (by decide)).contDiffAt
    rw [iteratedDeriv_comp_two hd₂ hS₂]
    calc
      _ ≤ |iteratedDeriv 2 χ (S x) * deriv S x ^ 2| + |deriv χ (S x) * iteratedDeriv 2 S x| :=
        abs_add _ _
      _ ≤ K₂ * (6 * r) ^ 2 + K₁ * (36 * r ^ 2) := by
        simp only [abs_mul, abs_pow]
        exact add_le_add
          (mul_le_mul (hχ₂ (S x)) (pow_le_pow_left₀ (abs_nonneg _) hs₁ 2)
            (pow_nonneg (abs_nonneg _) _) hk₂)
          (mul_le_mul (hχ₁ (S x)) hs₂ (abs_nonneg _) ((abs_nonneg _).trans (hχ₁ (S x))))
      _ = _ := by ring
  · rw [iteratedDeriv_comp_three (hχ.contDiffAt) hS]
    calc
      _ ≤ |iteratedDeriv 3 χ (S x) * deriv S x ^ 3| +
          |3 * iteratedDeriv 2 χ (S x) * iteratedDeriv 2 S x * deriv S x| +
          |deriv χ (S x) * iteratedDeriv 3 S x| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ ≤ K₃ * (6 * r) ^ 3 + 3 * K₂ * (36 * r ^ 2) * (6 * r) +
          K₁ * (336 * r ^ 3) := by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hmiddle : 0 ≤ 3 * K₂ := mul_nonneg (by norm_num) hk₂
        exact add_le_add
          (add_le_add
            (mul_le_mul (hχ₃ (S x)) (pow_le_pow_left₀ (abs_nonneg _) hs₁ 3)
              (pow_nonneg (abs_nonneg _) _) hk₃)
            (mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left (hχ₂ (S x)) (by norm_num))
                hs₂ (abs_nonneg _) hmiddle)
              hs₁ (abs_nonneg _) (by positivity)))
          (mul_le_mul (hχ₁ (S x)) hs₃ (abs_nonneg _) ((abs_nonneg _).trans (hχ₁ (S x))))
      _ = _ := by ring

end ModerateDeviations
