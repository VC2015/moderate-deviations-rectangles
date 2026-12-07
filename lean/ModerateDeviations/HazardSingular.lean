import ModerateDeviations.HazardPath
import RectangleCLTCompanion.SplitV4.LogisticNormalRegularization

/-! Passage to singular Gaussian factors for the rectangle hazard comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Filter
open RectangleCLT RectangleCLT.Companion.SplitV4
open scoped BigOperators Topology

noncomputable section

/-- Appending two independent standard Gaussian vectors is measure-preserving. -/
theorem append_measurePreserving_standardGaussian (r m : ℕ) :
    MeasurePreserving (fun g : Vector r × Vector m => Fin.append g.1 g.2)
      ((standardGaussian r).prod (standardGaussian m)) (standardGaussian (r + m)) := by
  let append : Vector r × Vector m → Vector (r + m) := fun g => Fin.append g.1 g.2
  have hAppend : Measurable append := by
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [append, Fin.append_left] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : Vector r × Vector m → Vector r))
    · simpa only [append, Fin.append_right] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : Vector r × Vector m → Vector m))
  refine ⟨hAppend, ?_⟩
  change ((standardGaussian r).prod (standardGaussian m)).map append =
    Measure.pi (fun _ : Fin (r + m) => gaussianReal 0 1)
  refine (Measure.pi_eq (μ := fun _ : Fin (r + m) => gaussianReal 0 1) ?_).symm
  intro S hS
  have hPre : append ⁻¹' Set.univ.pi S =
      (Set.univ.pi (fun i : Fin r => S (Fin.castAdd m i))) ×ˢ
        (Set.univ.pi (fun j : Fin m => S (Fin.natAdd r j))) := by
    ext g
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [append, Fin.append_left] using h (Fin.castAdd m i),
        fun j => by simpa only [append, Fin.append_right] using h (Fin.natAdd r j)⟩
    · rintro ⟨hLeft, hRight⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [append, Fin.append_left] using hLeft j
      · simpa only [append, Fin.append_right] using hRight j
  rw [Measure.map_apply hAppend (MeasurableSet.univ_pi hS), hPre, Measure.prod_prod]
  simp only [standardGaussian, Measure.pi_pi, Fin.prod_univ_add]

private theorem gaussianThresholdCDF_eq_finite {m r : ℕ} (u : Fin m → Vector r) (b : Vector m) :
    gaussianThresholdCDF u b = gaussianFiniteThresholdCDF Finset.univ u b := by
  simp [gaussianThresholdCDF, gaussianFiniteThresholdCDF, gaussianFiniteThresholdEvent]

/-- A padded face projection is the scaled original projection plus its own noise. -/
theorem padded_faceDot_append {m r : ℕ} (u : Fin m → Vector r) (padding : ℝ)
    (g : Vector r × Vector m) (j : Fin m) :
    faceDot (logisticPaddedNormals u padding j) (Fin.append g.1 g.2) =
      logisticRegularizationScale padding * faceDot (u j) g.1 + padding * g.2 j := by
  simp only [logisticPaddedNormals, faceDot, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  simp [Pi.single_apply, ite_mul]

/-- Positive padding tends to the original signed-face exit probability,
even when the original Gaussian target is singular. -/
theorem tendsto_gaussianFaceExit_padded {m r : ℕ}
    (u : Fin m → Vector r) (hu : ∀ j, vectorNormSq (u j) = 1) (b : Vector m)
    (padding : ℕ → ℝ) (hPadding : Tendsto padding atTop (𝓝 0)) :
    Tendsto (fun n => gaussianFaceExit (logisticPaddedNormals u (padding n)) b) atTop
      (𝓝 (gaussianFaceExit u b)) := by
  let law := (standardGaussian r).prod (standardGaussian m)
  let append : Vector r × Vector m → Vector (r + m) := fun g => Fin.append g.1 g.2
  let E (n : ℕ) : Set (Vector r × Vector m) :=
    append ⁻¹' gaussianFiniteThresholdEvent Finset.univ (logisticPaddedNormals u (padding n)) b
  let E₀ : Set (Vector r × Vector m) :=
    Prod.fst ⁻¹' gaussianFiniteThresholdEvent Finset.univ u b
  have hAppend : MeasurePreserving append law (standardGaussian (r + m)) :=
    append_measurePreserving_standardGaussian r m
  have hFst : MeasurePreserving (Prod.fst : Vector r × Vector m → Vector r)
      law (standardGaussian r) := ⟨measurable_fst, by simp [law, Measure.map_fst_prod]⟩
  have hEMeas (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_gaussianFiniteThresholdEvent _ _ _).preimage hAppend.measurable
  have hCdf (n : ℕ) : gaussianThresholdCDF (logisticPaddedNormals u (padding n)) b =
      ∫ g, (E n).indicator (fun _ => (1 : ℝ)) g ∂law := by
    rw [gaussianThresholdCDF_eq_finite, gaussianFiniteThresholdCDF]
    exact (hAppend.measureReal_preimage
      (measurableSet_gaussianFiniteThresholdEvent Finset.univ
        (logisticPaddedNormals u (padding n)) b).nullMeasurableSet).symm.trans
        (integral_indicator_one (hEMeas n)).symm
  have hCdf₀ : gaussianThresholdCDF u b = ∫ g, E₀.indicator (fun _ => (1 : ℝ)) g ∂law := by
    rw [gaussianThresholdCDF_eq_finite, gaussianFiniteThresholdCDF]
    exact (hFst.measureReal_preimage
      (measurableSet_gaussianFiniteThresholdEvent Finset.univ u b).nullMeasurableSet).symm.trans
      (integral_indicator_one
        ((measurableSet_gaussianFiniteThresholdEvent Finset.univ u b).preimage measurable_fst)).symm
  have hLimit :
      Tendsto (fun n => gaussianThresholdCDF (logisticPaddedNormals u (padding n)) b)
        atTop (𝓝 (gaussianThresholdCDF u b)) := by
    simp_rw [hCdf, hCdf₀]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun n =>
        (measurable_const.indicator (hEMeas n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun g => by
        by_cases hg : g ∈ E n <;> simp [hg]
    · exact integrable_const _
    · have hNonzero (j : Fin m) : u j ≠ 0 := by
        intro h
        have hj := hu j
        simp [h, vectorNormSq] at hj
      have hNoBoundary : ∀ᵐ g ∂law, ∀ j, faceDot (u j) g.1 ≠ b j := by
        apply hFst.quasiMeasurePreserving.ae (p := fun x : Vector r => ∀ j, faceDot (u j) x ≠ b j)
        simpa only [Finset.mem_univ, forall_true_left] using
          gaussianFiniteThresholdEvent_ae_no_boundary Finset.univ u
            (fun j _ => hNonzero j) b
      filter_upwards [hNoBoundary] with g hg
      have hDot (j : Fin m) :
          Tendsto (fun n => faceDot (logisticPaddedNormals u (padding n) j) (append g))
            atTop (𝓝 (faceDot (u j) g.1)) := by
        simp only [append, padded_faceDot_append]
        simpa only [one_mul, zero_mul, add_zero] using
          ((logisticRegularizationScale_tendsto hPadding).mul_const (faceDot (u j) g.1)).add
            (hPadding.mul_const (g.2 j))
      have hEventually : ∀ᶠ n in atTop, ∀ j,
          (faceDot (logisticPaddedNormals u (padding n) j) (append g) ≤ b j ↔
            faceDot (u j) g.1 ≤ b j) := by
        apply Filter.eventually_all.mpr
        intro j
        rcases lt_or_gt_of_ne (hg j) with hLt | hGt
        · filter_upwards [hDot j (Iio_mem_nhds hLt)] with n hn
          change faceDot (logisticPaddedNormals u (padding n) j) (append g) < b j at hn
          exact ⟨fun _ => hLt.le, fun _ => hn.le⟩
        · filter_upwards [hDot j (Ioi_mem_nhds hGt)] with n hn
          change b j < faceDot (logisticPaddedNormals u (padding n) j) (append g) at hn
          exact ⟨fun h => (not_le_of_gt hn h).elim, fun h => (not_le_of_gt hGt h).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hEventually] with n hn
      have hMem : g ∈ E n ↔ g ∈ E₀ := by
        simp only [E, E₀, mem_preimage, gaussianFiniteThresholdEvent, mem_setOf_eq,
          Finset.mem_univ, forall_true_left]
        exact forall_congr' hn
      by_cases hg₀ : g ∈ E₀
      · simp only [Set.indicator_of_mem hg₀, Set.indicator_of_mem (hMem.mpr hg₀)]
      · simp only [Set.indicator_of_not_mem hg₀,
          Set.indicator_of_not_mem (fun h => hg₀ (hMem.mp h))]
  simp_rw [gaussianFaceExit_eq_one_sub_CDF]
  exact tendsto_const_nhds.sub hLimit

/-- Gaussian rectangle hazard comparison for unit normals, without a rank assumption. -/
theorem gaussianFaceExit_le_exp_mul_of_hazardBudget_singular {m r : ℕ}
    (u : Fin m → Vector r) (hu : ∀ j, vectorNormSq (u j) = 1)
    (b b' : Vector m) {z : ℝ} (hz : 0 < z)
    (hLower : ∀ j, b' j ≤ b j)
    (hBudget : ∀ j, normalCumulativeHazard (b j) - normalCumulativeHazard (b' j) ≤ z) :
    gaussianFaceExit u b' ≤ Real.exp z * gaussianFaceExit u b := by
  cases m with
  | zero => simp [gaussianFaceExit]
  | succ m =>
    let padding : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hPadding : Tendsto padding atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [padding, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using h
    apply le_of_tendsto_of_tendsto' (tendsto_gaussianFaceExit_padded u hu b' padding hPadding)
      ((tendsto_gaussianFaceExit_padded u hu b padding hPadding).const_mul (Real.exp z))
    intro n
    have hPos : 0 < padding n := by dsimp [padding]; positivity
    have hLt : padding n < 1 := by
      dsimp [padding]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    let padded : Fin (m + 1) → Vector ((r + m) + 1) :=
      logisticPaddedNormals (r := r) (m := m + 1) u (padding n)
    have hUnit : ∀ j, vectorNormSq (padded j) = 1 :=
      logisticPaddedNormals_unit u hu hPos.le hLt
    have hIndependent : LinearIndependent ℝ padded :=
      logisticPaddedNormals_linearIndependent u hPos.ne'
    exact gaussianFaceExit_le_exp_mul_of_hazardBudget padded hUnit hIndependent b b' hz hLower hBudget

private theorem gaussianLaw_real_exit_eq_faceExit {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Vector d) :
    (gaussianLaw A).real {g | ∃ j, b j < g j} = gaussianFaceExit A b := by
  have hExit : MeasurableSet {g : Vector d | ∃ j, b j < g j} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  exact map_measureReal_apply (μ := standardGaussian d) (measurable_mulVec A) hExit

/-- Lemma 2.10. The actual centered Gaussian law may have singular covariance. -/
theorem gaussianRectangleHazard {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) (b b' : Vector d) {z : ℝ} (hz : 0 < z)
    (hLower : ∀ j, b' j ≤ b j)
    (hBudget : ∀ j, normalCumulativeHazard (b j) - normalCumulativeHazard (b' j) ≤ z) :
    (gaussianLaw A).real {g | ∃ j, b' j < g j} ≤
      Real.exp z * (gaussianLaw A).real {g | ∃ j, b j < g j} := by
  rw [gaussianLaw_real_exit_eq_faceExit, gaussianLaw_real_exit_eq_faceExit]
  exact gaussianFaceExit_le_exp_mul_of_hazardBudget_singular A
    (fun j => by simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
      using hUnit j) b b' hz hLower hBudget

end
end ModerateDeviations
