import ModerateDeviations.MaximumScales
import ModerateDeviations.MaximumSlepian
import ModerateDeviations.Multipliers

/-! The dimension reduction for conditional multiplier maxima. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

noncomputable section

theorem multiplierDraw_firstCoordinates {n m d : ℕ} (hmd : m ≤ d)
    (centered standardized : Bool) (sample : Fin n → Vector d) :
    multiplierDraw centered standardized (fun i => firstCoordinates hmd (sample i)) =
      firstCoordinates hmd ∘ multiplierDraw centered standardized sample := rfl

private theorem maximumExit_multiplierLaw_eq_draw {n d : ℕ} (kind : MaximumKind)
    (centered standardized : Bool) (sample : Fin n → Vector d) (x : ℝ) :
    maximumExit kind (multiplierLaw centered standardized sample) id x =
      maximumExit kind (standardGaussian n) (multiplierDraw centered standardized sample) x := by
  rw [maximumExit, maximumExit, exitProbability, exitProbability, multiplierLaw, Set.preimage_id]
  simp only [Measure.real, Measure.map_apply (measurable_multiplierDraw_fixed centered standardized sample)
    ((kind.rectangle d x).measurableSet_carrier.compl), Set.preimage_compl]

theorem maximumExit_multiplierLaw_firstCoordinates_le {n m d : ℕ} (kind : MaximumKind)
    (hm : 0 < m) (hmd : m ≤ d) (centered standardized : Bool)
    (sample : Fin n → Vector d) (x : ℝ) :
    maximumExit kind
        (multiplierLaw centered standardized (fun i => firstCoordinates hmd (sample i))) id x ≤
      maximumExit kind (multiplierLaw centered standardized sample) id x := by
  rw [maximumExit_multiplierLaw_eq_draw, maximumExit_multiplierLaw_eq_draw,
    multiplierDraw_firstCoordinates]
  exact maximumExit_firstCoordinates_le kind hm hmd (standardGaussian n) _ x

/-- The conditional rectangle comparison is needed only on the first
`min d m` coordinates, where `m` is the cutoff from Corollary 2.4. Its common
sample event also works for both full maxima and all four multiplier laws
in Corollary 3.6. -/
theorem boundedMultiplierMaximum_relative_of_rectangleEvent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {b c β ε : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hGap : c ≤ oneSidedGap (correlation μ X))
    (hε : 0 ≤ ε)
    (hRectangleEvent : ∀ (q : ℕ) (hq : 0 < q) (hqd : q ≤ d),
      q = min d (maximumDimensionCutoff n b c) →
      ∃ E : Set Ω, MeasurableSet E ∧ 1 - β ≤ μ.real E ∧
        ∀ ω ∈ E, ∀ (centered standardized : Bool) (A : ClosedRectangle q),
          (if d ≤ maximumDimensionCutoff n b c then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2) ≤
            gaussianExitProbability (h.firstObservations hq hqd).gaussianTarget A →
          |exitProbability (multiplierLaw centered standardized
              (fun i => firstCoordinates hqd (X i ω))) id A /
            gaussianExitProbability (h.firstObservations hq hqd).gaussianTarget A - 1| ≤ ε) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - β ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (centered standardized : Bool) (kind : MaximumKind) (x : ℝ), x ≤ b →
        |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
          maximumExit kind h.gaussianTarget id x - 1| ≤ 2 * (1 / (n : ℝ) ^ 2 + ε) := by
  let m := maximumDimensionCutoff n b c
  let δ := 1 / (n : ℝ) ^ 2
  have hm : 0 < m := maximumDimensionCutoff_pos n b c
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn₂ 2]
  by_cases hdm : d ≤ m
  · obtain ⟨E, hE, hProb, hOn⟩ := hRectangleEvent d h.dimension le_rfl (min_eq_left hdm).symm
    refine ⟨E, hE, hProb, ?_⟩
    intro ω hω centered standardized kind x hxb
    have hTail := gaussianMaximumExit_ge_standardUpperTail h.dimension kind h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal]) hxb
    have hAt := hOn ω hω centered standardized (kind.rectangle d x)
    change (if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2) ≤
        maximumExit kind h.gaussianTarget id x →
      |maximumExit kind (multiplierLaw centered standardized (fun i => X i ω)) id x /
        maximumExit kind h.gaussianTarget id x - 1| ≤ ε at hAt
    refine (hAt (by simpa only [if_pos hdm] using hTail)).trans ?_
    change ε ≤ 2 * (δ + ε)
    linarith
  · have hmd : m ≤ d := (lt_of_not_ge hdm).le
    obtain ⟨E, hE, hProb, hOn⟩ := hRectangleEvent m hm hmd (min_eq_right hmd).symm
    refine ⟨E, hE, hProb, ?_⟩
    intro ω hω centered standardized kind x hxb
    let hProj := h.firstObservations hm hmd
    obtain ⟨hc₁, hPair⟩ := (le_oneSidedGap_iff (correlation μ X) c).mp hGap
    have hOne := h.maximumExit_saturation_at_cutoff slepianEquicorrelatedInput_proved
      hb hc hc₁ hxb hPair hmd
    have hSat : 1 - δ ≤ maximumExit kind hProj.gaussianTarget id x := by
      cases kind
      · exact hOne
      · exact hOne.trans (maximumExit_oneSided_le_absolute hm hProj.gaussianTarget id x)
    have hFloor : (1 : ℝ) / 2 ≤ maximumExit kind hProj.gaussianTarget id x := by linarith
    have hdm' : ¬ d ≤ maximumDimensionCutoff n b c := hdm
    have hRel := hOn ω hω centered standardized (kind.rectangle m x)
      (by rw [if_neg hdm']; exact hFloor)
    exact maximum_relative_of_saturated_projection hδ hδhalf hε hSat
      (h.gaussianMaximumExit_firstObservations_le hm hmd kind x)
      (maximumExit_multiplierLaw_firstCoordinates_le kind hm hmd centered standardized
        (fun i => X i ω) x) measureReal_le_one measureReal_le_one hRel

end

end ModerateDeviations
