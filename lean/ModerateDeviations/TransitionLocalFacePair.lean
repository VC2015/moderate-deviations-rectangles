import ModerateDeviations.HazardFaces
import RectangleCLTArxivV1.SupplementalHPositiveEdgeSum

/-! A relative bound for the sum of the genuine two-face densities. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface RectangleCLTArxivV1
open scoped BigOperators InnerProductSpace

noncomputable section

/-- Quantitative pair gap for all distinct faces other than opposite faces. -/
def LocalFacePairGap {m r : ℕ} (u : Fin m → Vector r) (c : ℝ) : Prop :=
  ∀ j l, j ≠ l → u l = -u j ∨ |faceDot (u j) (u l)| ≤ 1 - c

private theorem localFace_project_opposite {r : ℕ} {u v : Vector r} (h : v = -u) :
    projectionEuclideanVector u + projectionEuclideanVector v = 0 := by
  rw [h]
  ext k
  change u k + -u k = 0
  linarith

theorem localFace_pair_frame_gap {r : ℕ} {u v : Vector r} {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hu : vectorNormSq u = 1) (hv : vectorNormSq v = 1)
    (hGap : |faceDot u v| ≤ 1 - c) :
    c ≤ ‖projectionEuclideanVector u + projectionEuclideanVector v‖ ∧
      c ≤ ‖projectionEuclideanVector u - projectionEuclideanVector v‖ ∧
      c ≤ Real.sqrt (1 - faceDot u v ^ 2) := by
  let U := projectionEuclideanVector u
  let V := projectionEuclideanVector v
  have hU : ‖U‖ = 1 := thresholdEuclideanNormal_unit _ hu
  have hV : ‖V‖ = 1 := thresholdEuclideanNormal_unit _ hv
  have hInner : ⟪U, V⟫_ℝ = faceDot u v := (faceDot_eq_euclidean_inner u v).symm
  have hp : ‖U + V‖ ^ 2 = 2 + 2 * faceDot u v := by
    rw [norm_add_sq_real, hU, hV, hInner]
    ring
  have hm : ‖U - V‖ ^ 2 = 2 - 2 * faceDot u v := by
    rw [norm_sub_sq_real, hU, hV, hInner]
    ring
  have hc₂ : c ^ 2 ≤ c := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc₁)]
  have hCorr := abs_le.mp hGap
  refine ⟨(sq_le_sq₀ hc.le (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ hc.le (norm_nonneg _)).mp ?_, Real.le_sqrt_of_sq_le ?_⟩
  · rw [hp]
    linarith only [hCorr.1, hc, hc₂]
  · rw [hm]
    linarith only [hCorr.2, hc, hc₂]
  · have h := (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr hc₁)).mpr hGap
    rw [sq_abs] at h
    nlinarith only [h, hc₂]

private theorem localFace_pair_normal_point_le {m r : ℕ}
    (u : Fin m → Vector r) (b : Vector m) (j l : Fin m) {B c : ℝ}
    (hc : 0 < c) (hb : ∀ k, |b k| ≤ B)
    (hp : c ≤ ‖projectionEuclideanVector (u j) + projectionEuclideanVector (u l)‖)
    (hm : c ≤ ‖projectionEuclideanVector (u j) - projectionEuclideanVector (u l)‖) :
    ‖fourthRidgeNormalPoint u b j l‖ ≤ 4 * B / c := by
  let U := projectionEuclideanVector (u j)
  let V := projectionEuclideanVector (u l)
  have hp' : U + V ≠ 0 := norm_pos_iff.mp (hc.trans_le hp)
  have hm' : U - V ≠ 0 := norm_pos_iff.mp (hc.trans_le hm)
  have hFirst : |thresholdPairFirstLevel u b j l| ≤ 2 * B / c := by
    rw [thresholdPairFirstLevel, abs_div, abs_of_nonneg (norm_nonneg _)]
    have hnum : |b j + b l| ≤ 2 * B := (abs_add_le _ _).trans (by linarith only [hb j, hb l])
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by linarith only [hb j, abs_nonneg (b j)]) hc hp)
  have hSecond : |thresholdPairSecondLevel u b j l| ≤ 2 * B / c := by
    rw [thresholdPairSecondLevel, abs_div, abs_of_nonneg (norm_nonneg _)]
    have hnum : |b j - b l| ≤ 2 * B := (abs_sub _ _).trans (by linarith only [hb j, hb l])
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by linarith only [hb j, abs_nonneg (b j)]) hc hm)
  have he : ‖projectionEuclideanVector (thresholdPairBisector u j l)‖ = 1 :=
    norm_bisector U V hp'
  have hf : ‖projectionEuclideanVector (thresholdPairDifference u j l)‖ = 1 :=
    norm_differenceDirection U V hm'
  unfold fourthRidgeNormalPoint
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, he, hf, mul_one]
  calc
    _ ≤ 2 * B / c + 2 * B / c := add_le_add hFirst hSecond
    _ = _ := by ring

/-- For a positive correlation gap, the sum of all ordered actual ridge
densities is bounded by a constant times the Gaussian exit. The radius
is chosen deterministically, so the tube sum has no dimension factor. -/
theorem localFace_residualDensity_sum_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hreg : ∀ j, ResidualThresholdRegularity u b j)
    {B c : ℝ} (hB : 0 ≤ B) (hb : ∀ j, |b j| ≤ B)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hGap : LocalFacePairGap u c) :
    (∑ j, ∑ l, hardFacetResidualDensity u b j l) ≤
      (1024 * Real.pi * Real.exp (3 / 2) / (Real.arccos (1 - c) * c)) *
        (1 + 4 * B / c) ^ 2 * gaussianFaceExit u b := by
  let A := 1 + 4 * B / c
  let R : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun _ => A
  let C := 1024 * Real.pi * Real.exp (3 / 2)
  let v := Real.arccos (1 - c) * c
  have hA : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hB) hc.le)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv : 0 < v := mul_pos (Real.arccos_pos.mpr (by linarith)) hc
  have hR : ∀ z, 1 ≤ R z := fun _ => hA
  have hRa (z w : EuclideanSpace ℝ (Fin (n + 1))) : R (z + w) ≤ R z + ‖w‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hGap' (j l : Fin m) (hp : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0)
      (hm : projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0) :
      |faceDot (u j) (u l)| ≤ 1 - c := by
    have hjl : j ≠ l := fun h => hm (by simp [h])
    exact (hGap j l hjl).resolve_left (fun h => hp (localFace_project_opposite h))
  have hNormal (j l : Fin m)
      (hp : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) ≠ 0)
      (hm : projectionEuclideanVector (u j) - projectionEuclideanVector (u l) ≠ 0)
      (z : Vector (n + 1)) :
      ‖fourthRidgeNormalPoint u b j l‖ ≤ fourthTransportRadius R (gaussianPairBase u b j l z) := by
    obtain ⟨h₁, h₂, _⟩ := localFace_pair_frame_gap hc hc₁ (hu j) (hu l) (hGap' j l hp hm)
    exact (localFace_pair_normal_point_le u b j l hc hb h₁ h₂).trans (le_add_of_nonneg_left zero_le_one)
  have hWeighted := positiveEdgeTubeCoefficient_second_bound u b hu hreg R continuous_const hR hRa
    hNormal (by exact integrable_const (A ^ 2))
  have hIntegral : (∫ g, (fourthOuterLayer u b R).indicator
      (fun g => fourthTransportRadius R g ^ 2) g ∂standardGaussian (n + 1)) ≤
      A ^ 2 * gaussianFaceExit u b := by
    change (∫ g, (fourthOuterLayer u b R).indicator (fun _ => A ^ 2) g
      ∂standardGaussian (n + 1)) ≤ _
    rw [integral_indicator_const _ (measurableSet_fourthOuterLayer u b R continuous_const), smul_eq_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change z ∈ thresholdOuterLayer u b (1 / fourthTransportRadius R z) at hz
    have hout : ¬ ∀ j, faceDot (u j) z ≤ b j := hz.2
    simpa only [not_le] using not_forall.mp hout
  have hPoint (q : Fin m × Fin m) :
      v * hardFacetResidualDensity u b q.1 q.2 ≤ positiveEdgeTubeCoefficient u b 0 q := by
    by_cases hq : q.1 = q.2
    · have hzero : hardFacetResidualDensity u b q.1 q.2 = 0 := by
        rw [hq]
        unfold hardFacetResidualDensity
        rw [gaussianFiniteThresholdFirst_outside _ _ _ _ (by simp), mul_zero]
      simp only [positiveEdgeTubeCoefficient, if_pos hq, hzero, mul_zero, le_rfl]
    · rcases hGap q.1 q.2 hq with hopp | hcorr
      · have hz := localFace_project_opposite hopp
        have hp := (gaussianNormalProjection_pair_zero_of_parallel_unit u q.1 q.2
          (hu q.1) (hu q.2) (Or.inl hz)).1
        have hs := ((hreg q.1 q.2 (Finset.mem_erase.mpr ⟨Ne.symm hq, Finset.mem_univ _⟩)).1).resolve_left
          (not_not.mpr hp)
        have hzero := hardFacetResidualDensity_zero_of_parallel_slack u b q.1 q.2 hq hp hs
        simp [positiveEdgeTubeCoefficient, hq, hz, hzero]
      · obtain ⟨h₁, h₂, hS⟩ := localFace_pair_frame_gap hc hc₁ (hu q.1) (hu q.2) hcorr
        have hp := norm_pos_iff.mp (hc.trans_le h₁)
        have hm := norm_pos_iff.mp (hc.trans_le h₂)
        have ha : Real.arccos (1 - c) ≤
            Real.arccos ⟪projectionEuclideanVector (u q.1), projectionEuclideanVector (u q.2)⟫_ℝ := by
          have hi : ⟪projectionEuclideanVector (u q.1), projectionEuclideanVector (u q.2)⟫_ℝ =
              faceDot (u q.1) (u q.2) := (faceDot_eq_euclidean_inner (u q.1) (u q.2)).symm
          rw [hi]
          exact Real.arccos_le_arccos ((le_abs_self _).trans hcorr)
        simp only [positiveEdgeTubeCoefficient, if_neg hq, if_pos (And.intro hp hm), pow_zero, mul_one]
        rw [← hardFacetResidualDensity_eq_ridgeDensity u b q.1 q.2 hq (hu q.1) (hu q.2) hp hm (hreg q.1)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul ha hS hc.le (Real.arccos_nonneg _))
          (hardFacetResidualDensity_nonneg u b q.1 q.2 (hreg q.1))
  have hPointSum : v * (∑ j, ∑ l, hardFacetResidualDensity u b j l) ≤
      ∑ q : Fin m × Fin m, positiveEdgeTubeCoefficient u b 0 q := by
    rw [← Fintype.sum_prod_type (fun q : Fin m × Fin m => hardFacetResidualDensity u b q.1 q.2),
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => hPoint q)
  have h := hPointSum.trans (hWeighted.trans (mul_le_mul_of_nonneg_left hIntegral hC))
  have h' := (le_div_iff₀ hv).mpr (by simpa only [mul_comm v] using h)
  exact h'.trans_eq (by dsimp [A, C, v]; ring)

end

end ModerateDeviations
