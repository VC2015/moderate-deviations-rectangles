import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Limit passage for decreasing polyhedral approximations

The geometric approximation and the comparisons on its finite stages are
inputs. The same deterministic passage applies to each fixed bootstrap
sample in the event built from the stagewise good events.
-/

namespace ModerateDeviations

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [MeasurableSpace E] {P : ℕ → Set E}

theorem exitMass_tendsto_of_decreasing (ν : Measure E) [IsFiniteMeasure ν]
    (hP : Antitone P) :
    Tendsto (fun m => ν.real (P m)ᶜ) atTop (𝓝 (ν.real (⋂ m, P m)ᶜ)) := by
  have hIncreasing : Monotone (fun m => (P m)ᶜ) :=
    fun _ _ h => compl_subset_compl.2 (hP h)
  have hMeasure := tendsto_measure_iUnion_atTop (μ := ν) hIncreasing
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top ν (⋃ m, (P m)ᶜ))).comp hMeasure
  simpa only [Function.comp_def, Measure.real, compl_iInter] using hReal

theorem eventual_half_level_of_decreasing (ν : Measure E) [IsFiniteMeasure ν]
    (hP : Antitone P) {α : ℝ} (hα : 0 < α) (hTail : α ≤ ν.real (⋂ m, P m)ᶜ) :
    ∀ᶠ m in atTop, α / 2 ≤ ν.real (P m)ᶜ :=
  ((exitMass_tendsto_of_decreasing ν hP).eventually_const_lt
    ((half_lt_self hα).trans_le hTail)).mono (fun _ h => h.le)

private theorem relativeExitError_tendsto_of_decreasing (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hP : Antitone P)
    (hTail : 0 < ν.real (⋂ m, P m)ᶜ) :
    Tendsto (fun m => |μ.real (P m)ᶜ / ν.real (P m)ᶜ - 1|) atTop
      (𝓝 |μ.real (⋂ m, P m)ᶜ / ν.real (⋂ m, P m)ᶜ - 1|) := by
  have hm := exitMass_tendsto_of_decreasing μ hP
  have hn := exitMass_tendsto_of_decreasing ν hP
  exact ((hm.div hn hTail.ne').sub tendsto_const_nhds).abs

/-- A uniform stagewise relative bound at level α/2 passes to the
intersection when the limiting Gaussian exit probability is at least α. -/
theorem relativeExitError_of_decreasing (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hP : Antitone P)
    {α error : ℝ} (hα : 0 < α) (hTail : α ≤ ν.real (⋂ m, P m)ᶜ)
    (hCompare : ∀ m, α / 2 ≤ ν.real (P m)ᶜ →
      |μ.real (P m)ᶜ / ν.real (P m)ᶜ - 1| ≤ error) :
    |μ.real (⋂ m, P m)ᶜ / ν.real (⋂ m, P m)ᶜ - 1| ≤ error :=
  le_of_tendsto (relativeExitError_tendsto_of_decreasing μ ν hP (hα.trans_le hTail))
    ((eventual_half_level_of_decreasing ν hP hα hTail).mono hCompare)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common bound on the stagewise exceptional probabilities also bounds
the exceptional probability for belonging to infinitely many good events. -/
theorem exists_frequent_goodSamples (dataLaw : Measure Ω) [IsFiniteMeasure dataLaw]
    (good : ℕ → Set Ω) (hMeas : ∀ m, MeasurableSet (good m)) {β : ℝ}
    (hBad : ∀ᶠ m in atTop, dataLaw.real (good m)ᶜ ≤ β) :
    ∃ S : Set Ω, MeasurableSet S ∧ dataLaw.real Sᶜ ≤ β ∧
      ∀ ω ∈ S, ∃ᶠ m in atTop, ω ∈ good m := by
  let tail (N : ℕ) := ⋃ m ≥ N, good m
  have hTailMem (N : ℕ) (ω : Ω) : ω ∈ tail N ↔ ∃ m ≥ N, ω ∈ good m := by
    simp only [tail, mem_iUnion, exists_prop]
  have hAntitone : Antitone tail := by
    intro N M hNM ω hω
    obtain ⟨m, hm, hg⟩ := (hTailMem M ω).mp hω
    exact (hTailMem N ω).mpr ⟨m, hNM.trans hm, hg⟩
  have hTailMeas (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun _ => hMeas m))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hBad
  have hTailBound (N : ℕ) : dataLaw.real (tail N)ᶜ ≤ β := by
    let m := max N N₀
    have hSubset : good m ⊆ tail N :=
      fun ω hω => (hTailMem N ω).mpr ⟨m, le_max_left _ _, hω⟩
    exact (measureReal_mono (μ := dataLaw) (compl_subset_compl.2 hSubset)).trans
      (hN₀ m (le_max_right _ _))
  refine ⟨⋂ N, tail N, MeasurableSet.iInter hTailMeas, ?_, ?_⟩
  · exact le_of_tendsto' (exitMass_tendsto_of_decreasing dataLaw hAntitone) hTailBound
  · intro ω hω
    exact frequently_atTop.2 (fun N => (hTailMem N ω).1 (mem_iInter.1 hω N))

/-- The conditional comparison passes to the intersection on a single
measurable sample event when the stagewise comparisons have a common bound. -/
theorem conditional_relativeExitError_of_decreasing
    (dataLaw : Measure Ω) [IsFiniteMeasure dataLaw]
    (sampleLaw : Ω → Measure E) [∀ ω, IsFiniteMeasure (sampleLaw ω)]
    (ν : Measure E) [IsFiniteMeasure ν] (hP : Antitone P)
    (good : ℕ → Set Ω) (hMeas : ∀ m, MeasurableSet (good m))
    {α β error : ℝ} (hα : 0 < α) (hTail : α ≤ ν.real (⋂ m, P m)ᶜ)
    (hBad : ∀ᶠ m in atTop, dataLaw.real (good m)ᶜ ≤ β)
    (hCompare : ∀ m, α / 2 ≤ ν.real (P m)ᶜ → ∀ ω ∈ good m,
      |(sampleLaw ω).real (P m)ᶜ / ν.real (P m)ᶜ - 1| ≤ error) :
    ∃ S : Set Ω, MeasurableSet S ∧ dataLaw.real Sᶜ ≤ β ∧
      ∀ ω ∈ S, |(sampleLaw ω).real (⋂ m, P m)ᶜ / ν.real (⋂ m, P m)ᶜ - 1| ≤ error := by
  obtain ⟨S, hS, hMeasure, hFrequent⟩ := exists_frequent_goodSamples dataLaw good hMeas hBad
  refine ⟨S, hS, hMeasure, ?_⟩
  intro ω hω
  have hLevel := eventual_half_level_of_decreasing ν hP hα hTail
  have hGood := (hFrequent ω hω).and_eventually hLevel
  exact le_of_tendsto_of_frequently
    (relativeExitError_tendsto_of_decreasing (sampleLaw ω) ν hP (hα.trans_le hTail))
    (hGood.mono (fun m hm => hCompare m hm.2 ω hm.1))

end ModerateDeviations
