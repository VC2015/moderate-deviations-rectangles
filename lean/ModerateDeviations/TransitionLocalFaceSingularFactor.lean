import ModerateDeviations.HazardSingular
import RectangleCLTCompanion.SplitV4.LogisticNormalRegularization

/-! Positive-rank approximations preserving both signs of every coordinate. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Filter
open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators Topology

/-- The actual padded projection is onto for every nonzero noise scale. -/
theorem localFace_paddedNormals_surjective {r d : ℕ} (U : Fin d → Vector r)
    {p : ℝ} (hp : p ≠ 0) :
    Function.Surjective (fun z : Vector (r + d) => fun j => faceDot (logisticPaddedNormals U p j) z) := by
  intro y
  refine ⟨Fin.append 0 (fun j => y j / p), ?_⟩
  funext j
  change faceDot (logisticPaddedNormals U p j) (Fin.append 0 (fun j => y j / p)) = y j
  rw [padded_faceDot_append U p ((0 : Vector r), fun j => y j / p) j]
  simp only [faceDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, zero_add]
  exact mul_div_cancel₀ _ hp

/-- Adding independent coordinate noise and retaining unit marginal
variances preserves an absolute gap between any two unsigned coordinates. -/
theorem localFace_paddedNormals_gap {r d : ℕ} (U : Fin d → Vector r)
    {p c : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1)
    (hGap : ∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) :
    ∀ j l, j ≠ l →
      |faceDot (logisticPaddedNormals U p j) (logisticPaddedNormals U p l)| ≤ 1 - c := by
  intro j l hjl
  have hFactor : faceDot (logisticPaddedNormals U p j) (logisticPaddedNormals U p l) =
      logisticRegularizationScale p ^ 2 * faceDot (U j) (U l) := by
    simp only [logisticPaddedNormals, faceDot, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, Pi.smul_apply, smul_eq_mul, pow_two, Finset.mul_sum]
    simp [Pi.single_apply, Ne.symm hjl, mul_assoc, mul_left_comm]
  rw [hFactor, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hs₂ : logisticRegularizationScale p ^ 2 ≤ 1 := by
    unfold logisticRegularizationScale
    rw [Real.sq_sqrt (by nlinarith)]
    nlinarith
  exact (mul_le_of_le_one_left (abs_nonneg _) hs₂).trans (hGap j l hjl)

/-- If noise is attached to an unsigned coordinate before its sign is
chosen, all signed rectangle probabilities converge to the original law. -/
theorem tendsto_localFace_signedExit_padded {r d m : ℕ}
    (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ) (b : Vector m)
    (hU : ∀ j, vectorNormSq (U j) = 1) (hs : ∀ j, |s j| = 1)
    (p : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun N => gaussianFaceExit (fun j => s j • logisticPaddedNormals U (p N) (i j)) b)
      atTop (𝓝 (gaussianFaceExit (fun j => s j • U (i j)) b)) := by
  let law := (standardGaussian r).prod (standardGaussian d)
  let u (j : Fin m) := s j • U (i j)
  let UN (N : ℕ) (j : Fin m) := s j • logisticPaddedNormals U (p N) (i j)
  let app : Vector r × Vector d → Vector (r + d) := fun g => Fin.append g.1 g.2
  let e {k : ℕ} (v : Fin m → Vector k) : Set (Vector k) := {g | ∃ j, b j < faceDot (v j) g}
  let E (N : ℕ) := app ⁻¹' e (UN N)
  let E₀ : Set (Vector r × Vector d) := Prod.fst ⁻¹' e u
  have hApp : MeasurePreserving app law (standardGaussian (r + d)) :=
    append_measurePreserving_standardGaussian r d
  have hFst : MeasurePreserving (Prod.fst : Vector r × Vector d → Vector r) law (standardGaussian r) :=
    ⟨measurable_fst, by simp [law, Measure.map_fst_prod]⟩
  have hMeas {k : ℕ} (v : Fin m → Vector k) : MeasurableSet (e v) := by
    unfold e
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_thresholdDot _))
  have hEMeas (N : ℕ) : MeasurableSet (E N) := (hMeas (UN N)).preimage hApp.measurable
  have hE₀Meas : MeasurableSet E₀ := (hMeas u).preimage measurable_fst
  have hExit (N : ℕ) : gaussianFaceExit (UN N) b = ∫ g, (E N).indicator (fun _ => (1 : ℝ)) g ∂law :=
    (hApp.measureReal_preimage (hMeas (UN N)).nullMeasurableSet).symm.trans
      (integral_indicator_one (hEMeas N)).symm
  have hExit₀ : gaussianFaceExit u b = ∫ g, E₀.indicator (fun _ => (1 : ℝ)) g ∂law :=
    (hFst.measureReal_preimage (hMeas u).nullMeasurableSet).symm.trans (integral_indicator_one hE₀Meas).symm
  change Tendsto (fun N => gaussianFaceExit (UN N) b) atTop (𝓝 (gaussianFaceExit u b))
  simp_rw [hExit, hExit₀]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun N => (measurable_const.indicator (hEMeas N)).aestronglyMeasurable
  · exact Eventually.of_forall fun N => ae_of_all _ fun g => by
      by_cases h : g ∈ E N <;> simp [h]
  · exact integrable_const _
  · have hUNe (j : Fin m) : U (i j) ≠ 0 := by
      intro h
      have h' := hU (i j)
      simp [h, vectorNormSq] at h'
    have hsNe (j : Fin m) : s j ≠ 0 := by
      intro h
      simpa [h] using hs j
    have hNoBoundary : ∀ᵐ g ∂law, ∀ j, faceDot (u j) g.1 ≠ b j := by
      apply hFst.quasiMeasurePreserving.ae (p := fun z : Vector r => ∀ j, faceDot (u j) z ≠ b j)
      simpa only [Finset.mem_univ, forall_true_left] using
        gaussianFiniteThresholdEvent_ae_no_boundary Finset.univ u
          (fun j _ => smul_ne_zero (hsNe j) (hUNe j)) b
    filter_upwards [hNoBoundary] with g hg
    have hDot (j : Fin m) : Tendsto (fun N => faceDot (UN N j) (app g)) atTop
        (𝓝 (faceDot (u j) g.1)) := by
      simp only [app, u, UN, threshold_faceDot_smul_left, padded_faceDot_append]
      exact (by simpa only [one_mul, zero_mul, add_zero] using
        (((logisticRegularizationScale_tendsto hp).mul_const (faceDot (U (i j)) g.1)).add
          (hp.mul_const (g.2 (i j)))).const_mul (s j))
    have hEventually : ∀ᶠ N in atTop, ∀ j,
        (b j < faceDot (UN N j) (app g) ↔ b j < faceDot (u j) g.1) := by
      apply Filter.eventually_all.mpr
      intro j
      rcases lt_or_gt_of_ne (hg j) with hLt | hGt
      · filter_upwards [hDot j (Iio_mem_nhds hLt)] with N hN
        exact ⟨fun h => (not_lt_of_ge (le_of_lt hN) h).elim, fun h => (not_lt_of_ge hLt.le h).elim⟩
      · filter_upwards [hDot j (Ioi_mem_nhds hGt)] with N hN
        exact ⟨fun _ => hGt, fun _ => hN⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hEventually] with N hN
    have hMem : g ∈ E N ↔ g ∈ E₀ := by
      change (∃ j, b j < faceDot (UN N j) (app g)) ↔ ∃ j, b j < faceDot (u j) g.1
      exact exists_congr hN
    by_cases hg₀ : g ∈ E₀
    · simp [hg₀, hMem.mpr hg₀]
    · have hn : g ∉ E N := fun h => hg₀ (hMem.mp h)
      simp only [indicator_of_not_mem hn, indicator_of_not_mem hg₀]

end ModerateDeviations
