import ModerateDeviations.TransitionTripleDensity
import ModerateDeviations.TransitionTripleSmallDet
import RectangleCLTCompanion.SplitV4.Printed.GaussianOrthogonalIndependence

/-! Relative Gaussian probability control of the compatible rank-three face sums. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Matrix RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4
open scoped BigOperators InnerProductSpace Matrix

private theorem transitionTriple_outward_mass_sum_le_exit {m r : ℕ}
    (u : Fin m → Vector r) (b : Vector m) (hu : ∀ j, vectorNormSq (u j) = 1)
    {R : ℝ} (hR : 1 ≤ R) :
    (∑ F : IndependentNormalTriple u, (standardGaussian r).real
      (tripleIncidenceTransportEvent u b F.val F.property (fun i => hu (F.val i)) (fun _ => R))) ≤
      6 * (standardGaussian r).real (thresholdPolyhedron u b)ᶜ := by
  classical
  let μ := standardGaussian r
  let E (F : IndependentNormalTriple u) :=
    tripleIncidenceTransportEvent u b F.val F.property (fun i => hu (F.val i)) (fun _ => R)
  let L := fourthOuterLayer u b (fun _ => R)
  have hE (F : IndependentNormalTriple u) : MeasurableSet (E F) :=
    tripleIncidenceTransportEvent_measurableSet u b F.val F.property (fun i => hu (F.val i)) _ continuous_const
  have hL : MeasurableSet L := measurableSet_fourthOuterLayer u b _ continuous_const
  have hI := tripleIncidenceTransportEvent_integral_sum_le u b (fun _ => R) continuous_const
    (fun _ => hR) (fun _ d => le_add_of_nonneg_right (norm_nonneg d)) hu
    (integrable_const (R ^ 4))
  change (∑ F : IndependentNormalTriple u, ∫ g, (E F).indicator (fun _ => R ^ 4) g ∂μ) ≤
    6 * ∫ g, L.indicator (fun _ => R ^ 4) g ∂μ at hI
  simp_rw [show ∀ F, (∫ g, (E F).indicator (fun _ => R ^ 4) g ∂μ) = R ^ 4 * μ.real (E F) from
    (fun _ => by rw [integral_indicator_const _ (hE _), smul_eq_mul, mul_comm])] at hI
  rw [integral_indicator_const _ hL, smul_eq_mul, mul_comm (μ.real L), ← Finset.mul_sum] at hI
  have hI' : (∑ F : IndependentNormalTriple u, μ.real (E F)) ≤ 6 * μ.real L := by
    apply (le_of_mul_le_mul_left _ (show 0 < R ^ 4 by positivity))
    exact hI.trans_eq (by ring)
  exact hI'.trans (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz => hz.2) (by norm_num))

/-- The total strict face density from well-conditioned compatible triples is
bounded by the exit probability times the cube of the threshold scale. -/
theorem transitionTriple_largeDet_sum_le_exit {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (hu : ∀ j, vectorNormSq (u j) = 1)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hb : ∀ j, b j ≤ R) :
    ∑ F ∈ Finset.univ.filter (fun F : IndependentNormalTriple u =>
      δ < (transitionTripleThresholdGram u F.val).det),
      transitionTripleSectionDensity u b F.val F.property (fun i => hu (F.val i)) ≤
        (24576 * Real.exp 1 * R ^ 3 / δ) *
          (standardGaussian (n + 1)).real (thresholdPolyhedron u b)ᶜ := by
  classical
  let μ := standardGaussian (n + 1)
  let Q := (thresholdPolyhedron u b)ᶜ
  let s := Finset.univ.filter (fun F : IndependentNormalTriple u =>
    δ < (transitionTripleThresholdGram u F.val).det)
  let q (F : IndependentNormalTriple u) :=
    transitionTripleSectionDensity u b F.val F.property (fun i => hu (F.val i))
  let E (F : IndependentNormalTriple u) :=
    tripleIncidenceTransportEvent u b F.val F.property (fun i => hu (F.val i)) (fun _ => R)
  let B := Real.exp (-1) * (1 / (16 * R)) ^ 3
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hB : 0 < B := by dsimp only [B]; positivity
  have hPoint (F : IndependentNormalTriple u) (hF : F ∈ s) :
      (B * δ) * q F ≤ μ.real (E F) := by
    have hBnd := transitionTriple_section_mass_le_outwardTube u b F.val F.property
      (fun i => hu (F.val i)) hR (fun _ => hb _)
    obtain ⟨hG, hJac⟩ := transitionTriple_gram_posDef_and_jacobian u F.val F.property
      (fun i => hu (F.val i))
    let H := transitionTripleThresholdGram u F.val
    let T := Real.sqrt H.det
    change T = _ at hJac
    dsimp only at hBnd
    rw [← hJac] at hBnd
    have hT : 0 < T := Real.sqrt_pos_of_pos hG.det_pos
    have hD : δ ≤ H.det := (Finset.mem_filter.mp hF).2.le
    have hq₀ : 0 ≤ q F := by
      unfold q transitionTripleSectionDensity
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hT.le) (tripleEuclideanDensity_nonneg _))
        measureReal_nonneg
    have hEq : B * H.det * q F = (B * T * tripleEuclideanDensity
        (tripleIncidenceTransportPoint u b F.val)) *
          μ.real {g | ∀ k ∈ Finset.univ \ tripleFaceActive (tripleIncidenceTransportTuple u F.val F.property),
            faceDot (u k) (tripleTransportSection (tripleIncidenceTransportIsometry u F.val F.property
              (fun i => hu (F.val i))) (tripleIncidenceTransportPoint u b F.val) g) < b k} := by
      unfold q transitionTripleSectionDensity
      change B * H.det * (T⁻¹ * _ * _) = _
      rw [← Real.sq_sqrt hG.det_pos.le]
      change B * T ^ 2 * (T⁻¹ * _ * _) = _
      field_simp [hT.ne']
      ring
    calc
      _ ≤ (B * H.det) * q F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hB.le) hq₀
      _ ≤ _ := hEq.le.trans (by simpa only [B, μ, E] using hBnd)
  have hSum : (B * δ) * ∑ F ∈ s, q F ≤ 6 * μ.real Q := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hPoint).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun i _ _ => measureReal_nonneg)).trans
      (transitionTriple_outward_mass_sum_le_exit u b hu hR))
  calc
    _ ≤ (6 * μ.real Q) / (B * δ) := (le_div_iff₀ (mul_pos hB hδ)).mpr (by simpa [mul_comm] using hSum)
    _ = _ := by
      dsimp only [B]
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero 1, hR₀.ne', hδ.ne']
      ring

/-- The cube transport and the near-singular bound together control the
complete ordered strict rank-three face sum at a common positive threshold. -/
theorem transitionTriple_sectionDensity_sum_le_exit {m n d : ℕ}
    (hm : 0 < m) (hDim : m ≤ 2 * d) (u : Fin m → Vector (n + 1)) (b : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) {a c x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 < x)
    (hScale : a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2)
    (hBand : ∀ j, |b j - x| ≤ c / 12 * x)
    (hGap : ∀ F : IndependentNormalTriple u, ∀ i j, i ≠ j →
      faceDot (u (F.val i)) (u (F.val j)) ≤ 1 - c) :
    ∑ F : IndependentNormalTriple u, transitionTripleSectionDensity u b F.val F.property
      (fun i => hu (F.val i)) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * (c ^ 3 * a / 4)⁻¹ *
        (8 * Real.exp 2 / gaussianTailLowerConstant) +
        196608 * Real.exp 1 / transitionTripleSmallDetCutoff a c) *
      ((standardGaussian (n + 1)).real (thresholdPolyhedron u b)ᶜ * (1 + x) ^ 3) := by
  classical
  let μ := standardGaussian (n + 1)
  let P := μ.real (thresholdPolyhedron u b)ᶜ
  let δ := transitionTripleSmallDetCutoff a c
  let R := 2 * (1 + x)
  let N (F : IndependentNormalTriple u) := transitionTripleThresholdGram u F.val
  let q (F : IndependentNormalTriple u) :=
    transitionTripleSectionDensity u b F.val F.property (fun i => hu (F.val i))
  let good (F : IndependentNormalTriple u) := δ < (N F).det
  let s := Finset.univ.filter (fun F : IndependentNormalTriple u => (N F).det ≤ δ)
  let C := (Real.sqrt (2 * Real.pi))⁻¹ ^ 3
  let C₀ := C * (c ^ 3 * a / 4)⁻¹ * (8 * Real.exp 2 / gaussianTailLowerConstant)
  let C₁ := 196608 * Real.exp 1 / δ
  have hd : 0 < d := by omega
  have hδ : 0 < δ := transitionTripleSmallDetCutoff_pos ha hc
  have hR : 1 ≤ R := by dsimp [R]; linarith only [hx]
  have hB (j : Fin m) : b j ≤ (1 + c / 12) * x := by
    linarith only [(abs_le.mp (hBand j)).2]
  have hBR (j : Fin m) : b j ≤ R := (hB j).trans (by
    dsimp only [R]
    have h := mul_le_mul_of_nonneg_right (show 1 + c / 12 ≤ 2 by linarith only [hc₁]) hx.le
    linarith only [h])
  have hTail : (gaussianReal 0 1).real (Ioi ((1 + c / 12) * x)) ≤ P := by
    let j := (⟨0, hm⟩ : Fin m)
    have hMap := RectangleCLT.Companion.SplitV4.Printed.standardGaussian_map_unit_faceDot (u j) (hu j)
    rw [← hMap]
    rw [Measure.real, Measure.map_apply (measurable_thresholdDot _) measurableSet_Ioi]
    change μ.real ((fun g => faceDot (u j) g) ⁻¹' Ioi ((1 + c / 12) * x)) ≤ P
    refine measureReal_mono (fun g hg hgP => ?_) (measure_ne_top μ _)
    have h := hgP j
    exact (not_lt_of_ge (h.trans (hB j))) hg
  have hCard : s.card ≤ (2 * d) ^ 3 := by
    calc
      _ ≤ Fintype.card (IndependentNormalTriple u) := Finset.card_le_univ _
      _ ≤ Fintype.card (Fin 3 → Fin m) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = m ^ 3 := by simp
      _ ≤ _ := Nat.pow_le_pow_left hDim 3
  have hSmall : ∑ F ∈ s, q F ≤ C₀ * P := by
    refine transitionTriple_smallDet_sum_le_exit s hd hCard ha hc hc₁ hx hScale hTail (by positivity : 0 ≤ C)
      N (fun F i => b (F.val i)) q (fun F _ => (transitionTriple_gram_posDef_and_jacobian
        u F.val F.property (fun i => hu (F.val i))).1) ?_ (fun F _ => hGap F)
      (fun F _ j => hBand (F.val j)) (fun F hF => (Finset.mem_filter.mp hF).2)
      (fun F _ => transitionTriple_sectionDensity_le_marginal u b F.val F.property (fun i => hu (F.val i)))
    intro F _ j
    change faceDot (u (F.val j)) (u (F.val j)) = 1
    simpa only [faceDot, vectorNormSq, pow_two] using hu (F.val j)
  have hLarge : ∑ F ∈ Finset.univ.filter good, q F ≤ C₁ * (P * (1 + x) ^ 3) := by
    refine (transitionTriple_largeDet_sum_le_exit u b hu hR hδ hBR).trans_eq ?_
    dsimp only [C₁, R]
    ring
  have hSplit : (∑ F : IndependentNormalTriple u, q F) =
      (∑ F ∈ Finset.univ.filter good, q F) + ∑ F ∈ s, q F := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ good q
    rw [show s = Finset.univ.filter (fun F => ¬good F) by ext F; simp [s, good]]
    exact h.symm
  have hP : 0 ≤ P := measureReal_nonneg
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀, C]
    exact mul_nonneg (by positivity) (div_nonneg (by positivity) gaussianTailLowerConstant_pos.le)
  have hx₃ : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right hx.le)
  change (∑ F : IndependentNormalTriple u, q F) ≤ (C₀ + C₁) * (P * (1 + x) ^ 3)
  rw [hSplit]
  calc
    _ ≤ C₁ * (P * (1 + x) ^ 3) + C₀ * P := add_le_add hLarge hSmall
    _ ≤ C₁ * (P * (1 + x) ^ 3) + C₀ * (P * (1 + x) ^ 3) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hP hx₃) hC₀) _
    _ = _ := by ring

end ModerateDeviations
