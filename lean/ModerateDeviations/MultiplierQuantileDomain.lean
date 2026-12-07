import ModerateDeviations.MaximumCalibration
import ModerateDeviations.SignedContrastRelative
import ModerateDeviations.BoundedCalibrationAsymptotic

/-! The positive-domain cutoff agrees with the usual Gaussian multiplier quantile. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open Filter
open scoped NNReal
open scoped Asymptotics

noncomputable section

/-- The infimum over all real thresholds agrees with the positive-threshold
infimum if the tail stays above the level at every negative threshold. -/
theorem sInf_tail_eq_positive_of_negative_tail
    (p : ℝ → ℝ) (α : ℝ) (hAnti : Antitone p)
    (hNegative : ∀ x < 0, α < p x) :
    sInf {x | p x ≤ α} = sInf {x | 0 < x ∧ p x ≤ α} := by
  by_cases hZero : p 0 ≤ α
  · have hFull : {x | p x ≤ α} = Ici 0 := by
      ext x
      constructor
      · intro hx
        exact le_of_not_gt (fun hlt => not_le_of_gt (hNegative x hlt) hx)
      · intro hx
        exact (hAnti hx).trans hZero
    have hPositive : {x | 0 < x ∧ p x ≤ α} = Ioi 0 := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, (hAnti hx.le).trans hZero⟩⟩
    rw [hFull, hPositive, csInf_Ici, csInf_Ioi]
  · congr 1
    ext x
    constructor
    · intro hx
      exact ⟨lt_of_not_ge (fun hx₀ => hZero ((hAnti hx₀).trans hx)), hx⟩
    · exact fun hx => hx.2

private theorem centeredRealGaussian_nonnegative_half (v : ℝ≥0) :
    1 / 2 ≤ (gaussianReal 0 v).real (Ici 0) := by
  let ν := gaussianReal 0 v
  have hVariance : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    norm_num
  have hReflect : ν.map (fun x : ℝ => -x) = ν := by
    simpa only [ν, neg_one_mul, mul_zero, hVariance, one_mul] using
      (gaussianReal_map_const_mul (μ := 0) (v := v) (-1))
  have hPre : (fun x : ℝ => -x) ⁻¹' Ici 0 = Iic 0 := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_Iic, neg_nonneg]
  have hSame : ν.real (Iic 0) = ν.real (Ici 0) := by
    rw [← hPre, ← map_measureReal_apply measurable_neg measurableSet_Ici, hReflect]
  have hCover := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Ici (a := (0 : ℝ)))
  rw [compl_Ici, measureReal_univ_eq_one] at hCover
  have hLeft : ν.real (Iio 0) ≤ ν.real (Ici 0) := by
    rw [← hSame]
    exact measureReal_mono Iio_subset_Iic_self (measure_ne_top _ _)
  linarith only [hCover, hLeft]

private theorem gaussianMaximumExit_half_at_negative {d : ℕ} (hd : 0 < d)
    (kind : MaximumKind) (A : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : t < 0) :
    1 / 2 ≤ maximumExit kind (gaussianLaw A) id t := by
  let j : Fin d := ⟨0, hd⟩
  have hV : 0 ≤ (A * A.transpose) j j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let v : ℝ≥0 := ⟨(A * A.transpose) j j, hV⟩
  have hLaw := gaussianLaw_map_eval_eq_gaussianReal A j v rfl
  rw [maximumExit_eq_tail kind hd]
  calc
    1 / 2 ≤ (gaussianReal 0 v).real (Ici 0) := centeredRealGaussian_nonnegative_half v
    _ = (gaussianLaw A).real {z | 0 ≤ z j} := by
      rw [← hLaw, map_measureReal_apply (measurable_pi_apply j) measurableSet_Ici]
      rfl
    _ ≤ _ := measureReal_mono
      (fun z hz => (ht.trans_le hz).trans_le (kind.coordinate_le hd z j)) (measure_ne_top _ _)

/-- For either actual conditional Gaussian multiplier maximum, including
singular and zero covariance, the cutoff used in the calibration proofs
equals the ordinary conditional quantile at every nominal level below one half. -/
theorem positiveConditionalQuantile_multiplierMax_eq_real_inf
    {Ω : Type*} {n d : ℕ} (hd : 0 < d) (kind : MaximumKind)
    (centered standardized : Bool) (X : Fin n → Ω → Vector d)
    {α : ℝ} (hα : α < 1 / 2) (ω : Ω) :
    let p := fun z x => maximumExit kind (multiplierLaw centered standardized (fun i => X i z)) id x
    positiveConditionalQuantile p α ω = sInf {x | p ω x ≤ α} := by
  let sample := fun i => X i ω
  let p := maximumExit kind (multiplierLaw centered standardized sample) id
  change sInf {x | 0 < x ∧ p x ≤ α} = sInf {x | p x ≤ α}
  apply (sInf_tail_eq_positive_of_negative_tail p α ?_ ?_).symm
  · intro x y hxy
    unfold p
    rw [maximumExit_eq_tail kind hd, maximumExit_eq_tail kind hd]
    exact measureReal_mono (fun _ hy => hxy.trans_lt hy) (measure_ne_top _ _)
  · intro x hx
    apply hα.trans_le
    let B := multiplierCoefficients centered standardized sample
    have hPSD : (B * B.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose B
    obtain ⟨A, hGram⟩ := gaussianComparison_factor_exists hPSD
    unfold p
    rw [multiplierLaw_eq_gaussianLaw_of_gram centered standardized sample A hGram]
    exact gaussianMaximumExit_half_at_negative hd kind A hx

/-- Relative size validity for the usual conditional Gaussian maximum
quantile in the bounded arbitrary-covariance regime of Theorem 3.4. -/
theorem eventually_bounded_same_sample_relative_real_quantile_of_entrywise
    {d : ℕ → ℕ} {α : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hInputs : ∀ᶠ n in atTop, 0 < d n ∧ 0 < α n ∧ α n ≤ 1 / 4)
    (hGrowth : (fun n => rectangleLogScale n (d n) (α n)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → Vector (d n)) (h : Observations μ X),
      (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) →
      ∀ (statistic : MaximumStatistic) (kind : MaximumKind),
        let standardized := match statistic with
          | .ordinary => false
          | .selfNormalized => true
        let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
        |μ.real {ω | sInf {x | tail ω x ≤ α n} <
          kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε := by
  filter_upwards [hInputs, eventually_bounded_same_sample_relative_of_entrywise hB hInputs hGrowth hε]
    with n hN hRelative
  intro Ω _ μ _ X h hBound statistic kind
  let standardized := match statistic with
    | .ordinary => false
    | .selfNormalized => true
  let tail := fun ω x => maximumExit kind (multiplierLaw true standardized (fun i => X i ω)) id x
  have hLevel : α n < 1 / 2 := hN.2.2.trans_lt (by norm_num)
  have hCutoff (ω : Ω) : positiveConditionalQuantile tail (α n) ω = sInf {x | tail ω x ≤ α n} :=
    positiveConditionalQuantile_multiplierMax_eq_real_inf h.dimension kind true standardized X hLevel ω
  change |μ.real {ω | sInf {x | tail ω x ≤ α n} <
    kind.value h.dimension (statistic.vector X ω)} / α n - 1| ≤ ε
  simp_rw [← hCutoff]
  exact hRelative Ω μ X h hBound statistic kind

end

end ModerateDeviations
