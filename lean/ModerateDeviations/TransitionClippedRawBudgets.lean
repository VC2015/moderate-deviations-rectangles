import ModerateDeviations.TransitionClippedModel

/-! Raw row budgets used in the clipped comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- The original aggregate mean budget gives both the coordinate mean and
the sum of squared means used in the concentration and covariance bounds. -/
theorem transitionClipped_row_mean_budgets
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {v β : ℝ} (hv : 0 < v) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hMean : (∑ i, ‖fun j => ∫ ω, Y i ω j ∂μ‖) ≤ β / v ^ 2) (j : Fin d) :
    |∑ i, ∫ ω, Y i ω j ∂μ| ≤ β / v ^ 2 ∧
    (∑ i, (∫ ω, Y i ω j ∂μ) ^ 2) ≤ β / v := by
  let m (i : Fin n) : Vector d := fun k => ∫ ω, Y i ω k ∂μ
  have hCoordinate (i : Fin n) : |m i j| ≤ ‖m i‖ := norm_le_pi_norm (m i) j
  have hRow (i : Fin n) : |m i j| ≤ v := by
    have ha : ∀ᵐ ω ∂μ, |Y i ω j| ≤ v :=
      (hBound i).mono fun ω hω => (norm_le_pi_norm (Y i ω) j).trans hω
    have hMeas : Measurable (fun ω => Y i ω j) := (measurable_pi_apply j).comp (hY i)
    have hi : Integrable (fun ω => Y i ω j) μ :=
      (integrable_const v).mono' hMeas.aestronglyMeasurable ha
    exact abs_integral_le_integral_abs.trans
      (by simpa using integral_mono_ae hi.abs (integrable_const v) ha)
  constructor
  · exact ((Finset.abs_sum_le_sum_abs (fun i => m i j) _).trans
      (Finset.sum_le_sum fun i _ => hCoordinate i)).trans hMean
  · change (∑ i, m i j ^ 2) ≤ _
    calc
      _ ≤ ∑ i, v * ‖m i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs, pow_two]
        exact mul_le_mul (hRow i) (hCoordinate i) (abs_nonneg _) hv.le
      _ = v * ∑ i, ‖m i‖ := by rw [Finset.mul_sum]
      _ ≤ v * (β / v ^ 2) := mul_le_mul_of_nonneg_left hMean hv.le
      _ = _ := by field_simp [hv.ne']; ring

/-- With a unit raw-coordinate variance, a nonnegative third-moment budget
is strictly positive. This allows a positive inner cutoff. -/
theorem transitionClipped_third_budget_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {v β : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hThird : (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ β) (j : Fin d)
    (hSecond : (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1) : 0 < β := by
  by_contra! hβ
  have hNonneg (i : Fin n) : 0 ≤ ∫ ω, ‖Y i ω‖ ^ 3 ∂μ :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hZero (i : Fin n) : (∫ ω, ‖Y i ω‖ ^ 3 ∂μ) = 0 := by
    have hSingle : (∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ ∑ k, ∫ ω, ‖Y k ω‖ ^ 3 ∂μ :=
      Finset.single_le_sum (f := fun k => ∫ ω, ‖Y k ω‖ ^ 3 ∂μ)
        (fun k _ => hNonneg k) (Finset.mem_univ i)
    exact le_antisymm (hSingle.trans (hThird.trans hβ)) (hNonneg i)
  have hRow (i : Fin n) : (∫ ω, Y i ω j ^ 2 ∂μ) = 0 := by
    have hi : Integrable (fun ω => ‖Y i ω‖ ^ 3) μ := by
      apply (integrable_const (v ^ 3)).mono'
        ((hY i).norm.pow_const 3).aestronglyMeasurable
      filter_upwards [hBound i] with ω hω
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 3
    have hAE := (integral_eq_zero_iff_of_nonneg
      (fun ω => pow_nonneg (norm_nonneg (Y i ω)) 3) hi).1 (hZero i)
    have hSq : (fun ω => Y i ω j ^ 2) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hAE] with ω hω
      have hy : Y i ω = 0 := by
        apply norm_eq_zero.mp
        exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hω
      simp [hy]
    rw [integral_congr_ae hSq, integral_zero]
  simp only [hRow, Finset.sum_const_zero] at hSecond
  norm_num at hSecond

/-- The upper bound on one coordinate of each row and the unit aggregate
raw second moment force at least two rows when the outer cutoff is small. -/
theorem transitionClipped_rawUnit_sampleSize
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {v : ℝ} (hv : 0 ≤ v) (hv₄ : v ≤ 1 / 4)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v) (j : Fin d)
    (hSecond : (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1) : 2 ≤ n := by
  have hRow (i : Fin n) : (∫ ω, Y i ω j ^ 2 ∂μ) ≤ v ^ 2 := by
    have hMeas : Measurable (fun ω => Y i ω j) := (measurable_pi_apply j).comp (hY i)
    have ha : ∀ᵐ ω ∂μ, Y i ω j ^ 2 ≤ v ^ 2 := by
      filter_upwards [hBound i] with ω hω
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (Y i ω) j).trans hω) 2
    have hi : Integrable (fun ω => Y i ω j ^ 2) μ :=
      (integrable_const (v ^ 2)).mono' (hMeas.pow_const 2).aestronglyMeasurable
        (ha.mono fun ω hω => by
          rw [Real.norm_of_nonneg (sq_nonneg (Y i ω j))]
          exact hω)
    simpa using integral_mono_ae hi (integrable_const (v ^ 2)) ha
  have hOne : (1 : ℝ) ≤ (n : ℝ) * v ^ 2 := by
    rw [← hSecond]
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRow i)
  by_contra hn
  have hn₁ : n ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hn)
  have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn₁
  have hS := pow_le_pow_left₀ hv hv₄ 2
  have hSmall := (mul_le_mul_of_nonneg_right hnR (sq_nonneg v)).trans (by
    simpa only [one_mul] using hS)
  norm_num at hSmall
  linarith only [hOne, hSmall]

/-- The unit diagonal of the actual aggregate raw second moment supplies a
coordinate for both positivity and the sample-size bound. -/
theorem transitionClipped_rawUnit_positive_budgets
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} (hd : 0 < d) (Y : Fin n → Ω → Vector d) (hY : ∀ i, Measurable (Y i))
    {v β : ℝ} (hv : 0 ≤ v) (hv₄ : v ≤ 1 / 4) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ v)
    (hThird : (∑ i, ∫ ω, ‖Y i ω‖ ^ 3 ∂μ) ≤ β)
    (hDiag : ∀ j, transitionRawSecondMoment μ Y j j = 1) : 0 < β ∧ 2 ≤ n := by
  let j : Fin d := ⟨0, hd⟩
  have hSecond : (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1 := by
    simpa only [transitionRawSecondMoment, pow_two] using hDiag j
  exact ⟨transitionClipped_third_budget_pos Y hY hBound hThird j hSecond,
    transitionClipped_rawUnit_sampleSize Y hY hv hv₄ hBound j hSecond⟩

end

end ModerateDeviations
