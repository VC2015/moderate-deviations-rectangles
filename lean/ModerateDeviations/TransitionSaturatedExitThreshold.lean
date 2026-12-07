import ModerateDeviations.TransitionSaturatedExitScalar
import ModerateDeviations.TransitionLocalFaceComplete

/-! The globally regular threshold map and its agreement on the corridor. -/

namespace ModerateDeviations

open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators

noncomputable section

/-- The clipped comparison's signed threshold in the standardized
Gaussian coordinates. Here `σ` contains the marginal standard deviations. -/
def transitionSaturatedThreshold {d m : ℕ}
    (r x : ℝ) (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m)
    (v : Vector d × Vector d) : Vector m :=
  fun j => (b j * transitionVarianceSaturation r (v.2 (i j) / (1 + x)) -
    s j * transitionSaturation (r * x) (v.1 (i j))) / σ j

/-- The actual Gaussian exit as a function of the saturated mean and
second-moment increments. -/
def transitionSaturatedExit {d m n : ℕ}
    (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
    (r x : ℝ) (b σ : Vector m) (v : Vector d × Vector d) : ℝ :=
  gaussianFaceExit (fun j => s j • U (i j)) (transitionSaturatedThreshold r x b σ i s v)

theorem transitionVarianceSaturation_abs_sub_one_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2)
    (t : ℝ) : |transitionVarianceSaturation r t - 1| ≤ 2 * r := by
  let a := transitionSaturation r t
  let z := transitionVarianceSaturation r t
  have hR := transitionVarianceSaturation_radicand_pos hr hr' t
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz₂ : z ^ 2 = 1 + a := Real.sq_sqrt hR.le
  have hId : (z - 1) * (z + 1) = a := by linarith only [hz₂, show (z-1)*(z+1) = z^2-1 by ring]
  have hAbs := congrArg abs hId
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ z + 1)] at hAbs
  calc
    |z - 1| = |z - 1| * 1 := by ring
    _ ≤ |z - 1| * (z + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |a| := hAbs
    _ ≤ 2 * r := transitionSaturation_abs_le hr t

/-- The base threshold and the standard deviation can spend separate
parts of the local Gaussian band budget. -/
theorem transitionSaturatedThreshold_mem_band_of_budget {d m : ℕ}
    {r x c bRadius σRadius : ℝ} (hr : 0 < r) (hx : 0 < x) (hc : c ≤ 1)
    (hbr : 0 ≤ bRadius) (hσr : 0 ≤ σRadius) (hBudget : bRadius + 6 * r + σRadius ≤ c / 24)
    (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m)
    (hb : ∀ j, |b j - x| ≤ bRadius * x) (hσ : ∀ j, |σ j - 1| ≤ σRadius)
    (hs : ∀ j, |s j| = 1) (v : Vector d × Vector d) (j : Fin m) :
    |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x := by
  let q := transitionVarianceSaturation r (v.2 (i j) / (1 + x))
  let w := transitionSaturation (r * x) (v.1 (i j))
  have hr' : r < 1 / 2 := by linarith only [hBudget, hc, hbr, hσr]
  have hσ' : (1 / 2 : ℝ) ≤ σ j := by
    linarith only [hBudget, hbr, hr, hc, (abs_le.mp (hσ j)).1]
  have hσ₀ : 0 < σ j := (by norm_num : (0 : ℝ) < 1/2).trans_le hσ'
  have hq : |q - 1| ≤ 2 * r := transitionVarianceSaturation_abs_sub_one_le hr.le hr' _
  have hw : |w| ≤ 2 * (r * x) := transitionSaturation_abs_le (mul_nonneg hr.le hx.le) _
  have hb₀ : |b j| ≤ 2 * x := by
    calc
      _ = |(b j - x) + x| := by ring_nf
      _ ≤ |b j - x| + |x| := abs_add_le _ _
      _ ≤ 2 * x := by
        rw [abs_of_pos hx]
        have h := mul_le_mul_of_nonneg_right
          (show bRadius ≤ 1 by linarith only [hBudget, hr, hc, hσr]) hx.le
        linarith only [h, hb j]
  have hOne : |b j * (q - 1)| ≤ 4 * r * x := by
    rw [abs_mul]
    calc
      _ ≤ (2 * x) * (2 * r) := mul_le_mul hb₀ hq (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hTwo : |s j * w| ≤ 2 * r * x := by
    rw [abs_mul, hs, one_mul]
    exact hw.trans_eq (by ring)
  have hThree : |(σ j - 1) * x| ≤ σRadius * x := by
    rw [abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (hσ j) hx.le
  have hRewrite : (b j * q - s j * w) / σ j - x =
      (b j * (q - 1) + (b j - x) - s j * w - (σ j - 1) * x) / σ j := by
    field_simp [hσ₀.ne']
    ring
  change |(b j * q - s j * w) / σ j - x| ≤ _
  rw [hRewrite, abs_div, abs_of_pos hσ₀]
  apply (div_le_iff₀ hσ₀).mpr
  have hCap : |b j * (q - 1) + (b j - x) - s j * w - (σ j - 1) * x| ≤ (bRadius + 6 * r + σRadius) * x := by
    have h := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hOne (hb j))) hTwo)) hThree)
    linarith only [h]
  refine hCap.trans ?_
  have h₀ : 0 ≤ c / 12 * x := by
    have : 0 ≤ c := by linarith only [hBudget, hbr, hr, hσr]
    positivity
  calc
    _ ≤ (c / 12 * x) * (1 / 2) := by
      have h := mul_le_mul_of_nonneg_right hBudget hx.le
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hσ' h₀

/-- The original common radius budget is a special case of the separate
threshold and standard-deviation budgets. -/
theorem transitionSaturatedThreshold_mem_band {d m : ℕ}
    {r x c : ℝ} (hr : 0 < r) (hx : 0 < x) (hc : c ≤ 1) (hrc : r ≤ c / 192)
    (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m)
    (hb : ∀ j, |b j - x| ≤ r * x) (hσ : ∀ j, |σ j - 1| ≤ r)
    (hs : ∀ j, |s j| = 1) (v : Vector d × Vector d) (j : Fin m) :
    |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x :=
  transitionSaturatedThreshold_mem_band_of_budget hr hx hc hr.le hr.le
    (by linarith only [hrc]) b σ i s hb hσ hs v j

/-- Within the corridor the threshold is the unmodified Gaussian
threshold for the conditional means and diagonal second moments. -/
theorem transitionSaturatedThreshold_eq_of_corridor {d m : ℕ}
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (b σ : Vector m) (i : Fin m → Fin d) (s : Vector m)
    (v : Vector d × Vector d) (h₁ : ∀ j, |v.1 j| ≤ r * x)
    (h₂ : ∀ j, |v.2 j| ≤ r * (1 + x)) (j : Fin m) :
    transitionSaturatedThreshold r x b σ i s v j =
      (b j * Real.sqrt (1 + v.2 (i j) / (1 + x)) - s j * v.1 (i j)) / σ j := by
  have hz : 0 < 1 + x := by positivity
  have h₂' : |v.2 (i j) / (1 + x)| ≤ r := by
    rw [abs_div, abs_of_pos hz]
    exact (div_le_iff₀ hz).mpr (h₂ _)
  simp only [transitionSaturatedThreshold, transitionVarianceSaturation,
    transitionSaturation_eq (mul_pos hr hx) (h₁ _), transitionSaturation_eq hr h₂']

end

end ModerateDeviations
