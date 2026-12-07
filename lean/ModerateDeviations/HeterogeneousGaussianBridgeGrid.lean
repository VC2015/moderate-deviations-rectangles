import ModerateDeviations.HeterogeneousGaussianBridgeEntropy
import ModerateDeviations.HeterogeneousHighBandCount

/-!
# The dyadic bridge energy budget for the high bands

Each populated high band can use the bridge energy at the upper end of its
assigned time interval. The geometric step from there uses three quarters
of the remaining time, and all these steps share the terminal entropy budget.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal

/-- The upper endpoint of the high band's remaining-time interval. -/
def gaussianHighBandBridgeRemaining (k : ℕ) : ℝ := ((4 : ℝ) ^ k)⁻¹ / 8

theorem gaussianHighBandBridgeRemaining_pos (k : ℕ) : 0 < gaussianHighBandBridgeRemaining k := by
  unfold gaussianHighBandBridgeRemaining
  positivity

theorem gaussianHighBandBridgeRemaining_le_eighth (k : ℕ) : gaussianHighBandBridgeRemaining k ≤ 1 / 8 := by
  unfold gaussianHighBandBridgeRemaining
  have h : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hInv : ((4 : ℝ) ^ k)⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one h
  exact div_le_div_of_nonneg_right hInv (by norm_num)

theorem gaussianHighBandBridgeRemaining_mem_time (k : ℕ) :
    gaussianHighBandBridgeRemaining k ∈ gaussianHighBandTime k := by
  refine ⟨?_, le_rfl⟩
  change ((4 : ℝ) ^ k)⁻¹ / 16 ≤ ((4 : ℝ) ^ k)⁻¹ / 8
  linarith only [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 ^ k)]

private theorem gaussianHighBandBridgeRemaining_succ (k : ℕ) :
    gaussianHighBandBridgeRemaining (k + 1) = gaussianHighBandBridgeRemaining k / 4 := by
  unfold gaussianHighBandBridgeRemaining
  rw [pow_succ, mul_inv_rev]
  ring

private def gaussianHighBandBridgeGrid : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 - gaussianHighBandBridgeRemaining k

private theorem gaussianHighBandBridgeGrid_step (k : ℕ) :
    0 ≤ gaussianHighBandBridgeGrid k ∧
      gaussianHighBandBridgeGrid k < gaussianHighBandBridgeGrid (k + 1) ∧
      gaussianHighBandBridgeGrid (k + 1) ≤ 1 := by
  cases k with
  | zero =>
      refine ⟨le_rfl, ?_, ?_⟩
      · change 0 < 1 - gaussianHighBandBridgeRemaining 0
        linarith only [gaussianHighBandBridgeRemaining_le_eighth 0]
      · change 1 - gaussianHighBandBridgeRemaining 0 ≤ 1
        linarith only [gaussianHighBandBridgeRemaining_pos 0]
  | succ k =>
      change 0 ≤ 1 - gaussianHighBandBridgeRemaining k ∧
        1 - gaussianHighBandBridgeRemaining k < 1 - gaussianHighBandBridgeRemaining (k + 1) ∧
        1 - gaussianHighBandBridgeRemaining (k + 1) ≤ 1
      rw [gaussianHighBandBridgeRemaining_succ]
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith only [gaussianHighBandBridgeRemaining_pos k, gaussianHighBandBridgeRemaining_le_eighth k]

/-- The weighted squared bridge drift at the high band's selected time. -/
def gaussianHighBandBridgeEnergy {d : ℕ} (K : Set (Vector d)) (k : ℕ) : ℝ :=
  let t := gaussianHighBandBridgeRemaining k
  t * ∫ y, (∑ j, (gaussianBridgeDrift y t K j) ^ 2)
    ∂gaussianBridgeFirstPoint (0 : Vector d) (1 - t) t K

/-- The squared drift defining a high band's energy is integrable under
the actual terminal-conditioned one-time bridge law. -/
theorem gaussianHighBandBridgeEnergy_integrable {d : ℕ} {K : Set (Vector d)} (hK : MeasurableSet K)
    (hK₀ : standardGaussian d K ≠ 0) (k : ℕ) :
    let t := gaussianHighBandBridgeRemaining k
    Integrable (fun y => ∑ j, (gaussianBridgeDrift y t K j) ^ 2)
      (gaussianBridgeFirstPoint (0 : Vector d) (1 - t) t K) := by
  intro t
  have hs : 0 ≤ 1 - t := by dsimp only [t]; linarith only [gaussianHighBandBridgeRemaining_le_eighth k]
  have ht : 0 < t := gaussianHighBandBridgeRemaining_pos k
  have hΔ : 0 < 3 / 4 * t := mul_pos (by norm_num) ht
  have hEnd : 1 - t + 3 / 4 * t ≤ 1 := by linarith only [ht]
  have hI := (gaussianBridge_step_driftEnergy_budget hs hΔ hEnd hK hK₀).1
  simpa only [show 1 - (1 - t) = t by ring] using hI

/-- Arbitrary finite populated high bands share the normalized terminal
entropy budget, with coefficient `8/3` from the geometric interval length. -/
theorem gaussianHighBandBridgeEnergy_sum_le {d : ℕ} {K : Set (Vector d)} (hK : MeasurableSet K)
    (hK₀ : standardGaussian d K ≠ 0) (bands : Finset ℕ) :
    (∑ k ∈ bands, gaussianHighBandBridgeEnergy K k) ≤
      (8 / 3) * (-Real.log ((standardGaussian d K).toReal)) := by
  let s := gaussianHighBandBridgeGrid
  let n := bands.sup (fun k => k + 1)
  let A (i : ℕ) := ((s (i + 1) - s i) / 2) *
    ∫ y, (∑ j, (gaussianBridgeDrift y (1 - s i) K j) ^ 2)
      ∂gaussianBridgeFirstPoint (0 : Vector d) (s i) (1 - s i) K
  have hGrid := gaussianBridge_grid_driftEnergy_le_log_inv_event hK hK₀ (n + 1) s rfl
    (fun i _ => gaussianHighBandBridgeGrid_step i)
  change (∑ i ∈ Finset.range (n + 1), A i) ≤ _ at hGrid
  have hA₀ : 0 ≤ A 0 := mul_nonneg (div_nonneg (sub_nonneg.mpr
    (gaussianHighBandBridgeGrid_step 0).2.1.le) (by norm_num))
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBand (k : ℕ) : A (k + 1) = (3 / 8 : ℝ) * gaussianHighBandBridgeEnergy K k := by
    let t := gaussianHighBandBridgeRemaining k
    have ht : 1 - (1 - t) = t := by ring
    change ((1 - gaussianHighBandBridgeRemaining (k + 1) - (1 - t)) / 2) *
      (∫ y, (∑ j, (gaussianBridgeDrift y (1 - (1 - t)) K j) ^ 2)
        ∂gaussianBridgeFirstPoint (0 : Vector d) (1 - t) (1 - (1 - t)) K) = _
    rw [ht, gaussianHighBandBridgeRemaining_succ]
    change ((1 - t / 4 - (1 - t)) / 2) * _ = (3 / 8 : ℝ) * (t * _)
    ring
  have hNonneg (k : ℕ) : 0 ≤ gaussianHighBandBridgeEnergy K k := mul_nonneg
    (gaussianHighBandBridgeRemaining_pos k).le
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hSub : bands ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.le_sup (f := fun k => k + 1) hk)
  have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun k _ _ => hNonneg k)
  rw [Finset.sum_range_succ', show (fun k => A (k + 1)) =
    (fun k => (3 / 8 : ℝ) * gaussianHighBandBridgeEnergy K k) from funext hBand,
    ← Finset.mul_sum] at hGrid
  have hRange : (3 / 8 : ℝ) * (∑ k ∈ Finset.range n, gaussianHighBandBridgeEnergy K k) ≤
      -Real.log ((standardGaussian d K).toReal) := by linarith only [hGrid, hA₀]
  linarith only [hLe, hRange]

end ModerateDeviations
