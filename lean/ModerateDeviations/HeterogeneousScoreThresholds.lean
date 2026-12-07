import ModerateDeviations.HeterogeneousGaussianSmoothing

/-! Converting shifted score sublevels into physical Gaussian face constraints. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

private theorem replacementScore_root (t : ℝ) :
    Real.sqrt (replacementScore t) = (t + Real.sqrt (1 + t ^ 2)) / 2 := by
  have h : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hPlus : 0 < t + Real.sqrt (1 + t ^ 2) := by linarith [neg_le_abs t]
  rw [replacementScore, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hPlus.le,
    show Real.sqrt 4 = 2 by norm_num]

theorem replacementScore_strictlyPositive (t : ℝ) : 0 < replacementScore t := by
  have h : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  unfold replacementScore
  exact div_pos (sq_pos_of_pos (by linarith [neg_le_abs t])) (by norm_num)

/-- Inverse of the increasing replacement score on its positive range. -/
def replacementScoreThreshold (u : ℝ) : ℝ :=
  Real.sqrt u - (4 * Real.sqrt u)⁻¹

theorem replacementScoreThreshold_leftInverse (t : ℝ) :
    replacementScoreThreshold (replacementScore t) = t := by
  let s := Real.sqrt (1 + t ^ 2)
  let w := (t + s) / 2
  have hs : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hw : 0 < w := by
    rw [← show Real.sqrt (replacementScore t) = w from replacementScore_root t]
    exact Real.sqrt_pos.mpr (replacementScore_strictlyPositive t)
  have hInv : (4 * w)⁻¹ = (s - t) / 2 := by
    have hn : (4 * w : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn]
    dsimp only [w]
    nlinarith only [hs]
  unfold replacementScoreThreshold
  rw [replacementScore_root, show (t + Real.sqrt (1 + t ^ 2)) / 2 = w from rfl, hInv]
  dsimp only [w]
  ring

theorem replacementScoreThreshold_rightInverse {u : ℝ} (hu : 0 < u) :
    replacementScore (replacementScoreThreshold u) = u := by
  let w := Real.sqrt u
  let v := (4 * w)⁻¹
  have hw : 0 < w := Real.sqrt_pos.mpr hu
  have hv : 0 ≤ v := inv_nonneg.mpr (by positivity)
  have hMul : w * v = 1 / 4 := by
    dsimp only [v]
    field_simp [hw.ne']
    ring
  have hRoot : Real.sqrt (1 + (w - v) ^ 2) = w + v := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hMul]
  change replacementScore (w - v) = u
  rw [replacementScore, hRoot, show w - v + (w + v) = 2 * w by ring,
    mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_cancel_left₀ _ (by norm_num),
    Real.sq_sqrt hu.le]

theorem replacementScore_strictMono : StrictMono replacementScore :=
  replacementScore_monotone.strictMono_of_injective fun _ _ h =>
    (replacementScoreThreshold_leftInverse _).symm.trans
      ((congrArg replacementScoreThreshold h).trans (replacementScoreThreshold_leftInverse _))

/-- A nonempty grouped score sublevel is contained in every corresponding
physical signed halfspace at an explicitly adjusted threshold. -/
theorem groupedScoreMaximum_event_thresholds
    {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (group : C → Finset (Fin d))
    (hgroup : ∀ c, (group c).Nonempty) (sign bound : C → Vector d)
    (s : ℝ) :
    let K := {ω : Vector d | groupedScoreMaximum group hgroup sign bound (F.mulVec ω) ≤ s}
    0 < (standardGaussian d).real K →
    ∀ c j, j ∈ group c →
      let b := replacementScoreThreshold (s + replacementScore (bound c j))
      replacementScore b = s + replacementScore (bound c j) ∧
        ∀ ω ∈ K, sign c j * F.mulVec ω j ≤ b := by
  intro K hMass c j hj
  have hK : K.Nonempty := by
    by_contra! hn
    rw [hn, measureReal_empty] at hMass
    exact (lt_irrefl _ hMass)
  have hF (ω : Vector d) (hω : ω ∈ K) :
      replacementScore (sign c j * F.mulVec ω j) ≤ s + replacementScore (bound c j) := by
    let score (a : Σ c, ↥(group c)) :=
      replacementScore (sign a.1 a.2 * F.mulVec ω a.2) - replacementScore (bound a.1 a.2)
    have hsup : (⨆ a, score a) ≤ s := by
      simpa only [K, Set.mem_setOf_eq, groupedScoreMaximum_eq_iSup_faces, score] using hω
    exact (sub_le_iff_le_add).mp
      ((le_ciSup (Finite.bddAbove_range score) ⟨c, ⟨j, hj⟩⟩).trans hsup)
  obtain ⟨ω₀, hω₀⟩ := hK
  have hPos : 0 < s + replacementScore (bound c j) :=
    (replacementScore_strictlyPositive _).trans_le (hF ω₀ hω₀)
  have hEq := replacementScoreThreshold_rightInverse hPos
  exact ⟨hEq, fun ω hω => replacementScore_strictMono.le_iff_le.mp (by rw [hEq]; exact hF ω hω)⟩

end

end ModerateDeviations
