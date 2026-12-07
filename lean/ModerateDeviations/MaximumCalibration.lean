import ModerateDeviations.HazardMaxima
import ModerateDeviations.MaximumReduction
import ModerateDeviations.SameSampleCalibration
import ModerateDeviations.Multipliers
import Mathlib.Probability.CDF

/-! Positive population brackets for the two Gaussian maximum statistics. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set Filter
open scoped Topology

noncomputable section

private theorem continuous_of_antitone_tail_ratio {p g : ℝ → ℝ}
    (hp : ∀ x, 0 < p x) (hg : ∀ x, 0 < g x)
    (hMono : Antitone p) (hCont : Continuous g)
    (hRatio : ∀ {x y}, x ≤ y → p x / p y ≤ g x / g y) :
    Continuous p := by
  rw [continuous_iff_continuousAt]
  intro x
  let q := fun y => p x * (g y / g x)
  have hqAt : q x = p x := by simp [q, (hg x).ne']
  have hq : Continuous q := continuous_const.mul (hCont.div_const _)
  have hLow (y : ℝ) : min (p x) (q y) ≤ p y := by
    rcases le_total y x with hyx | hxy
    · exact (min_le_left _ _).trans (hMono hyx)
    · apply (min_le_right _ _).trans
      have hCross := (div_le_div_iff₀ (hp y) (hg y)).mp (hRatio hxy)
      change p x * (g y / g x) ≤ p y
      rw [← mul_div_assoc, div_le_iff₀ (hg x)]
      simpa only [mul_comm (g x) (p y)] using hCross
  have hHigh (y : ℝ) : p y ≤ max (p x) (q y) := by
    rcases le_total y x with hyx | hxy
    · apply le_trans _ (le_max_right _ _)
      exact ((div_le_iff₀ (hp x)).mp (hRatio hyx)).trans_eq (mul_comm _ _)
    · exact (hMono hxy).trans (le_max_left _ _)
  have hqMin : Continuous fun y => min (p x) (q y) := continuous_const.min hq
  have hqMax : Continuous fun y => max (p x) (q y) := continuous_const.max hq
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [hqAt, min_self] using hqMin.continuousAt.tendsto (x := x))
    (by simpa only [hqAt, max_self] using hqMax.continuousAt.tendsto (x := x)) hLow hHigh

private theorem maximumExit_antitone {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Vector d) : Antitone (maximumExit kind μ Y) := by
  intro x y hxy
  rw [maximumExit_eq_tail kind hd, maximumExit_eq_tail kind hd]
  exact measureReal_mono (fun _ h => hxy.trans_lt h) (measure_ne_top _ _)

private theorem gaussianMaximumExit_ge_normalSurvival {d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) (t : ℝ) :
    normalSurvival t ≤ maximumExit kind (gaussianLaw A) id t :=
  gaussianMaximumExit_ge_standardUpperTail hd kind A hUnit (le_refl t)

theorem continuous_gaussianMaximumExit {d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) :
    Continuous (maximumExit kind (gaussianLaw A) id) := by
  apply continuous_of_antitone_tail_ratio
    (fun x => (normalSurvival_pos x).trans_le (gaussianMaximumExit_ge_normalSurvival kind hd A hUnit x))
    normalSurvival_pos (maximumExit_antitone kind hd _ id)
    (continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_normalSurvival x).continuousAt))
  intro x y hxy
  rw [maximumExit_eq_tail kind hd, maximumExit_eq_tail kind hd]
  cases kind
  · exact gaussianOneSidedMaximum_hazard_ratio hd A hUnit hxy
  · exact gaussianAbsoluteMaximum_hazard_ratio hd A hUnit hxy

theorem tendsto_gaussianMaximumExit_atTop {d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (maximumExit kind (gaussianLaw A) id) atTop (𝓝 0) := by
  let score := kind.value hd
  have hMeas : Measurable score := by
    apply measurable_of_Iic
    intro x
    convert (kind.rectangle d x).measurableSet_carrier using 1
    ext z
    exact (kind.mem_rectangle hd z x).symm
  let ν := (gaussianLaw A).map score
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hMeas.aemeasurable
  have hTail (x : ℝ) : maximumExit kind (gaussianLaw A) id x = 1 - cdf ν x := by
    rw [maximumExit_eq_tail kind hd, cdf_eq_real]
    change (gaussianLaw A).real (score ⁻¹' Ioi x) = 1 - ν.real (Iic x)
    rw [← map_measureReal_apply hMeas measurableSet_Ioi, ← compl_Iic,
      measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
  rw [funext hTail]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop ν)

/-- Both Gaussian maxima with unit marginal variances attain every tail level
strictly between zero and one half at a positive finite threshold. -/
theorem gaussianMaximumExit_exists_pos_eq {d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) {u : ℝ} (hu : 0 < u) (hu' : u < 1 / 2) :
    ∃ x : ℝ, 0 < x ∧ maximumExit kind (gaussianLaw A) id x = u := by
  let p := maximumExit kind (gaussianLaw A) id
  have hZero : u < p 0 := by
    apply hu'.trans_le
    rw [← normalSurvival_zero]
    exact gaussianMaximumExit_ge_normalSurvival kind hd A hUnit 0
  have hEventually : ∀ᶠ x in atTop, p x < u :=
    (tendsto_gaussianMaximumExit_atTop kind hd A).eventually_lt_const hu
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hEventually
  let b := max 1 x₀
  have hb : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  have hb' : p b < u := hx₀ b (le_max_right _ _)
  have hBetween : u ∈ Icc (p b) (p 0) := ⟨hb'.le, hZero.le⟩
  obtain ⟨x, hx, hEq⟩ := intermediate_value_Icc' hb
    (continuous_gaussianMaximumExit kind hd A hUnit).continuousOn hBetween
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hEq⟩
  intro h
  rw [← h] at hEq
  exact hZero.ne hEq.symm

/-- Uniform rectangle estimates at level `α/2` yield the same-sample size
bound for the actual Gaussian multiplier maximum, with positive population
brackets chosen from its matching Gaussian law. -/
theorem same_sample_maximum_relative_of_rectangle_errors
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (Y : Ω → Vector d)
    (kind : MaximumKind) (centered standardized : Bool) (bad : Set Ω)
    {α δ ε r β : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 4)
    (hδ : 0 ≤ δ) (hSlack : δ < ε) (hε : ε < 1 / 4) (hr : 0 ≤ r) (hBad : μ.real bad ≤ β)
    (hSampling : ∀ A : ClosedRectangle d, α / 2 ≤ gaussianExitProbability h.gaussianTarget A →
      |exitProbability μ Y A / gaussianExitProbability h.gaussianTarget A - 1| ≤ r)
    (hConditional : ∀ ω ∉ bad, ∀ A : ClosedRectangle d,
      α / 2 ≤ gaussianExitProbability h.gaussianTarget A →
      |gaussianExitProbability (multiplierLaw centered standardized (fun i => X i ω)) A /
        gaussianExitProbability h.gaussianTarget A - 1| ≤ δ) :
    let tail := fun ω x => maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x
    |μ.real {ω | positiveConditionalQuantile tail α ω < kind.value h.dimension (Y ω)} / α - 1| ≤
      (4 / 3) * (r + ε) + β / α := by
  let p := maximumExit kind h.gaussianTarget id
  let tail := fun ω x => maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x
  let minus := α / (1 - ε)
  let plus := α / (1 + ε)
  have hε₀ : 0 ≤ ε := hδ.trans hSlack.le
  have hDenMinus : 0 < 1 - ε := by linarith
  have hDenPlus : 0 < 1 + ε := by linarith
  have hMinus : 0 < minus := div_pos hα hDenMinus
  have hPlus : 0 < plus := div_pos hα hDenPlus
  have hMinusHalf : minus < 1 / 2 := (div_lt_iff₀ hDenMinus).mpr (by linarith)
  have hPlusHalf : plus < 1 / 2 := (div_lt_iff₀ hDenPlus).mpr (by linarith)
  have hFloorMinus : α / 2 ≤ minus := div_le_div_of_nonneg_left hα.le hDenMinus (by linarith)
  have hFloorPlus : α / 2 ≤ plus := div_le_div_of_nonneg_left hα.le hDenPlus (by linarith)
  have hUnit (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  obtain ⟨qMinus, hqMinus, hEqMinus⟩ := gaussianMaximumExit_exists_pos_eq kind h.dimension
    h.gaussianFactor hUnit hMinus hMinusHalf
  obtain ⟨qPlus, hqPlus, hEqPlus⟩ := gaussianMaximumExit_exists_pos_eq kind h.dimension
    h.gaussianFactor hUnit hPlus hPlusHalf
  change p qMinus = minus at hEqMinus
  change p qPlus = plus at hEqPlus
  apply same_sample_relative_size_of_slack_brackets μ (fun ω => kind.value h.dimension (Y ω))
    tail bad hα hδ hSlack hε hr hqMinus hqPlus hBad
  · intro ω _
    exact (maximumExit_antitone kind h.dimension (multiplierLaw centered standardized (fun i => X i ω))
      id).antitoneOn _
  · intro ω hω
    have hAt (x a : ℝ) (hx : p x = a) (ha : α / 2 ≤ a) : |tail ω x / a - 1| ≤ δ := by
      have hFloor : α / 2 ≤ gaussianExitProbability h.gaussianTarget (kind.rectangle d x) := by
        change α / 2 ≤ p x
        rwa [hx]
      have hHere := hConditional ω hω (kind.rectangle d x) hFloor
      change |tail ω x / p x - 1| ≤ δ at hHere
      rwa [hx] at hHere
    exact ⟨hAt qMinus minus hEqMinus hFloorMinus, hAt qPlus plus hEqPlus hFloorPlus⟩
  · rw [← maximumExit_eq_tail kind h.dimension]
    change |maximumExit kind μ Y qMinus / minus - 1| ≤ r
    rw [← hEqMinus]
    exact hSampling (kind.rectangle d qMinus) (by change α / 2 ≤ p qMinus; rwa [hEqMinus])
  · rw [← maximumExit_eq_tail kind h.dimension]
    change |maximumExit kind μ Y qPlus / plus - 1| ≤ r
    rw [← hEqPlus]
    exact hSampling (kind.rectangle d qPlus) (by change α / 2 ≤ p qPlus; rwa [hEqPlus])

end

end ModerateDeviations
