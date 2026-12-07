import ModerateDeviations.TransitionTripleTransport
import ModerateDeviations.TransitionLocalFaceRidgeDerivative
import RectangleCLTArxivV1.SupplementalHRidgeTripleTransport

/-! Agreement of the pair-first derivative density with the strict transported triple section. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Matrix RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4
open scoped BigOperators InnerProductSpace Matrix

private theorem transitionTriple_gram_jacobian_eq_pair_residual {m r : ℕ}
    (u : Fin m → Vector r) (j l k : Fin m)
    (hi : LinearIndependent ℝ (fun i : Fin 3 => u (![k,j,l] i)))
    (hu : ∀ i, vectorNormSq (u i) = 1) :
    let F : Fin 3 → Fin m := ![k,j,l]
    let e := thresholdPairBisector u j l
    let f := thresholdPairDifference u j l
    Real.sqrt (transitionTripleThresholdGram u F).det =
      Real.sqrt (1 - faceDot (u j) (u l) ^ 2) * hardPairThirdScale u e f k := by
  intro F e f
  let E := projectionEuclideanVector e
  let G := projectionEuclideanVector f
  let h := hardPairThirdDirection u e f k
  let J := projectionEuclideanVector h
  let U := projectionEuclideanVector (u j)
  let V := projectionEuclideanVector (u l)
  let Z := projectionEuclideanVector (u k)
  let A := thresholdPairFirstCoefficient u j l
  let B := thresholdPairSecondCoefficient u j l
  let σ := hardPairThirdScale u e f k
  let es := tripleIncidenceTransportBasis u F hi (fun i => hu (F i))
  let W := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (fun i => es i)
  have hp' := (tripleIncidence_pair_nondegenerate u F hi 0).1
  have hm' := (tripleIncidence_pair_nondegenerate u F hi 0).2
  have hp : U + V ≠ 0 := hp'
  have hm : U - V ≠ 0 := hm'
  have hP := tripleIncidence_pair_geometry u F hi (fun i => hu (F i)) 0
  have hThird : hardPairResidualNormal e f (u k) ≠ 0 :=
    tripleIncidence_third_residual_ne_zero u F hi (fun i => hu (F i)) 0
  have hThirdOrtho := hardPairThirdDirection_geometry u e f hP.1 hP.2.1 hP.2.2 k hThird
  have hEU : ‖E‖ = 1 := thresholdEuclideanNormal_unit _ hP.1
  have hGU : ‖G‖ = 1 := thresholdEuclideanNormal_unit _ hP.2.1
  have hEG : ⟪E, G⟫_ℝ = 0 := (faceDot_eq_euclidean_inner _ _).symm.trans hP.2.2
  have hGE : ⟪G, E⟫_ℝ = 0 := by rw [real_inner_comm, hEG]
  have hJE : ⟪J, E⟫_ℝ = 0 := (real_inner_comm _ _).trans
    ((faceDot_eq_euclidean_inner _ _).symm.trans hThirdOrtho.2.1)
  have hJG : ⟪J, G⟫_ℝ = 0 := (real_inner_comm _ _).trans
    ((faceDot_eq_euclidean_inner _ _).symm.trans hThirdOrtho.2.2)
  have hJZ : ⟪J, Z⟫_ℝ = σ := by
    rw [real_inner_comm]
    exact (faceDot_eq_euclidean_inner _ _).symm.trans
      (hardPairThirdDirection_own_pairing u e f hP.1 hP.2.1 hP.2.2 k hThird)
  have hUE : U = A • E + B • G := by
    have he := congrArg projectionEuclideanVector (thresholdPair_left_expansion u j l hp hm)
    exact he
  have hVE : V = A • E - B • G := by
    have he := congrArg projectionEuclideanVector (thresholdPair_right_expansion u j l hp hm)
    exact he
  have hLeft : ⟪E, U⟫_ℝ = A ∧ ⟪G, U⟫_ℝ = B ∧ ⟪J, U⟫_ℝ = 0 := by
    rw [hUE]
    simp only [inner_add_right, real_inner_smul_right, hEG, hGE, hJE, hJG, real_inner_self_eq_norm_sq,
      hEU, hGU, one_pow, mul_one, mul_zero, add_zero, zero_add, and_self]
  have hRight : ⟪E, V⟫_ℝ = A ∧ ⟪G, V⟫_ℝ = -B ∧ ⟪J, V⟫_ℝ = 0 := by
    rw [hVE]
    simp only [inner_sub_right, real_inner_smul_right, hEG, hGE, hJE, hJG, real_inner_self_eq_norm_sq,
      hEU, hGU, one_pow, mul_one, mul_zero, sub_zero, zero_sub, and_self]
  have hW (i j : Fin 3) : W i j = ⟪tripleIncidenceFrame u F 0 i, tripleIncidenceOriginalNormals u F j⟫_ℝ := by
    change es j i = _
    rw [tripleIncidenceTransportBasis_apply]
    rfl
  have hM : W = !![⟪E, Z⟫_ℝ, A, A; ⟪G, Z⟫_ℝ, B, -B; σ, 0, 0] := by
    ext i j
    rw [hW]
    fin_cases i <;> fin_cases j
    · rfl
    · exact hLeft.1
    · exact hRight.1
    · rfl
    · exact hLeft.2.1
    · exact hRight.2.1
    · exact hJZ
    · exact hLeft.2.2
    · exact hRight.2.2
  have hA : 0 < A := div_pos (norm_pos_iff.mpr hp) (by norm_num)
  have hB : 0 < B := div_pos (norm_pos_iff.mpr hm) (by norm_num)
  have hσ : 0 < σ := hardPairThirdScale_pos u e f k hThird
  have hJac : Real.sqrt (transitionTripleThresholdGram u F).det = |W.det| :=
    (transitionTriple_gram_posDef_and_jacobian u F hi (fun i => hu (F i))).2
  have hDet : W.det = -(2 * A * B * σ) := by
    rw [hM, Matrix.det_fin_three]
    simp
    ring
  have hPair : Real.sqrt (1 - faceDot (u j) (u l) ^ 2) = 2 * A * B := by
    rw [← gaussianThresholdResidualScale_eq_sqrt_of_unit u j l (hu j) (hu l)]
    exact thresholdPair_residualScale_eq u j l (hu j) (hu l) hp hm
  rw [hJac, hDet, abs_neg, abs_of_nonneg (by positivity), hPair]

/-- The exact pair-first third derivative density is the strict-section
density used in the relative transport estimate. -/
theorem transitionTriple_localFaceTripleDensity_eq_section {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l k : Fin m)
    (hi : LinearIndependent ℝ (fun i : Fin 3 => u (![k,j,l] i)))
    (hu : ∀ i, vectorNormSq (u i) = 1) (hreg : LocalFacePairResidualRegularity u b) :
    localFaceTripleDensity u b j l k =
      transitionTripleSectionDensity u b ![k,j,l] hi (fun i => hu (![k,j,l] i)) := by
  let F : Fin 3 → Fin m := ![k,j,l]
  let e := thresholdPairBisector u j l
  let f := thresholdPairDifference u j l
  let σ := hardPairThirdScale u e f k
  let J := Real.sqrt (1 - faceDot (u j) (u l) ^ 2)
  let D := tripleIncidenceBoundaryDensity u b F 0
  let M := tripleIncidenceCommonMass u b F
  have hLocal : TripleIncidenceRegularity u b F :=
    fun i => hreg (tripleIncidenceLeft F i) (tripleIncidenceRight F i)
      (tripleIncidence_pair_nondegenerate u F hi i).1 (tripleIncidence_pair_nondegenerate u F hi i).2
  have hMass : σ * D = M := tripleIncidence_scaled_density_eq_common u b F hi (fun i => hu (F i)) hLocal 0
  have hStrict : transitionTripleSectionDensity u b F hi (fun i => hu (F i)) =
      (Real.sqrt (transitionTripleThresholdGram u F).det)⁻¹ * M := by
    rw [show M = _ from tripleIncidenceCommonMass_eq_strict_transport u b F hi (fun i => hu (F i)) hLocal]
    unfold transitionTripleSectionDensity
    ring
  have hJac : Real.sqrt (transitionTripleThresholdGram u F).det = J * σ :=
    transitionTriple_gram_jacobian_eq_pair_residual u j l k hi hu
  have hσ : 0 < σ := hardPairThirdScale_pos u e f k
    (tripleIncidence_third_residual_ne_zero u F hi (fun i => hu (F i)) 0)
  have hJ : J ≠ 0 := by
    intro h
    have hD := Real.sqrt_pos_of_pos
      (transitionTriple_gram_posDef_and_jacobian u F hi (fun i => hu (F i))).1.det_pos
    rw [hJac, h, zero_mul] at hD
    exact lt_irrefl _ hD
  change D / J = transitionTripleSectionDensity u b F hi (fun i => hu (F i))
  rw [hStrict, hJac, ← hMass]
  field_simp [hJ, hσ.ne']
  ring

/-- A dependent tuple contributes zero to the ordered third derivative
density, including repeated and geometrically incompatible faces. -/
theorem transitionTriple_localFaceTripleDensity_zero_of_dependent {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l k : Fin m)
    (hi : ¬LinearIndependent ℝ (fun i : Fin 3 => u (![k,j,l] i)))
    (hu : ∀ i, vectorNormSq (u i) = 1) (hreg : LocalFacePairResidualRegularity u b) :
    localFaceTripleDensity u b j l k = 0 := by
  let S := (Finset.univ.erase j).erase l
  let e := thresholdPairBisector u j l
  let f := thresholdPairDifference u j l
  let a := thresholdPairFirstLevel u b j l
  let d := thresholdPairSecondLevel u b j l
  let U := projectionEuclideanVector (u j)
  let V := projectionEuclideanVector (u l)
  let A := thresholdPairFirstCoefficient u j l
  let B := thresholdPairSecondCoefficient u j l
  have hAB := thresholdPair_coefficients_sq u j l (hu j) (hu l)
  change A ^ 2 + B ^ 2 = 1 ∧ A ^ 2 - B ^ 2 = _ at hAB
  have hA : 0 ≤ A := by dsimp [A, thresholdPairFirstCoefficient]; positivity
  have hB : 0 ≤ B := by dsimp [B, thresholdPairSecondCoefficient]; positivity
  have hPair : Real.sqrt (1 - faceDot (u j) (u l) ^ 2) = 2 * A * B := by
    have hEq : 1 - faceDot (u j) (u l) ^ 2 = (2 * A * B) ^ 2 := by
      rw [← hAB.2]
      calc
        _ = (A ^ 2 + B ^ 2) ^ 2 - (A ^ 2 - B ^ 2) ^ 2 := by rw [hAB.1, one_pow]
        _ = _ := by ring
    rw [hEq, Real.sqrt_sq (by positivity)]
  unfold localFaceTripleDensity
  rw [hPair]
  by_cases hp : U + V = 0
  · have hZero : A = 0 := by
      change ‖U + V‖ / 2 = 0
      rw [hp, norm_zero, zero_div]
    simp [hZero]
  by_cases hm : U - V = 0
  · have hZero : B = 0 := by
      change ‖U - V‖ / 2 = 0
      rw [hm, norm_zero, zero_div]
    simp [hZero]
  by_cases hk : k ∈ S
  · have hRes : hardPairResidualNormal e f (u k) = 0 := by
      by_contra hne
      exact hi (tripleIncidence_independent_of_third_residual_ne_zero u ![k,j,l]
        (fun i => hu _) 0 hp hm hne)
    rw [hardGaussianPairThirdBoundaryDensity_zero_of_zero_residual S u b e f a d k hk hRes (hreg j l hp hm),
      zero_div]
  · unfold hardGaussianPairThirdBoundaryDensity
    rw [gaussianFiniteThresholdFirst_outside _ _ _ _ hk, mul_zero, zero_div]

/-- Every ordered third face density is nonnegative, including the
zero densities of the dependent tuples. -/
theorem transitionTriple_localFaceTripleDensity_nonneg {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l k : Fin m)
    (hu : ∀ i, vectorNormSq (u i) = 1) (hreg : LocalFacePairResidualRegularity u b) :
    0 ≤ localFaceTripleDensity u b j l k := by
  by_cases hi : LinearIndependent ℝ (fun i : Fin 3 => u (![k,j,l] i))
  · rw [transitionTriple_localFaceTripleDensity_eq_section u b j l k hi hu hreg]
    unfold transitionTripleSectionDensity
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (tripleEuclideanDensity_nonneg _)) measureReal_nonneg
  · rw [transitionTriple_localFaceTripleDensity_zero_of_dependent u b j l k hi hu hreg]

/-- The complete ordered third derivative face-density sum takes only the
threshold-scale and one-sided compatible-gap constants. -/
theorem transitionTriple_localFaceTripleDensity_sum_le_exit {m n d : ℕ}
    (hm : 0 < m) (hDim : m ≤ 2 * d) (u : Fin m → Vector (n + 1)) (b : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) (hreg : LocalFacePairResidualRegularity u b)
    {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 < x)
    (hScale : a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2)
    (hBand : ∀ j, |b j - x| ≤ c / 12 * x)
    (hGap : ∀ F : IndependentNormalTriple u, ∀ i j, i ≠ j →
      faceDot (u (F.val i)) (u (F.val j)) ≤ 1 - c) :
    (∑ j, ∑ l, ∑ k, localFaceTripleDensity u b j l k) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * (c ^ 3 * a / 4)⁻¹ *
        (8 * Real.exp 2 / gaussianTailLowerConstant) +
        196608 * Real.exp 1 / transitionTripleSmallDetCutoff a c) *
      ((standardGaussian (n + 1)).real (thresholdPolyhedron u b)ᶜ * (1 + x) ^ 3) := by
  rw [← sum_cube_cycle (localFaceTripleDensity u b)]
  have hRep (F : Fin 3 → Fin m) : ![F 0, F 1, F 2] = F := by
    funext i
    fin_cases i <;> rfl
  rw [sum_cube_eq_independent_triples u (fun k j l => localFaceTripleDensity u b j l k)
    (fun F hF => transitionTriple_localFaceTripleDensity_zero_of_dependent u b (F 1) (F 2) (F 0)
      (by simpa only [hRep] using hF) hu hreg)]
  have hSum : (∑ F : IndependentNormalTriple u, localFaceTripleDensity u b (F.val 1) (F.val 2) (F.val 0)) =
      ∑ F : IndependentNormalTriple u, transitionTripleSectionDensity u b F.val F.property (fun i => hu (F.val i)) := by
    apply Finset.sum_congr rfl
    intro F _
    have hI : LinearIndependent ℝ (fun i : Fin 3 => u (![F.val 0,F.val 1,F.val 2] i)) := by
      simpa only [hRep] using F.property
    simpa only [hRep] using transitionTriple_localFaceTripleDensity_eq_section u b
      (F.val 1) (F.val 2) (F.val 0) hI hu hreg
  rw [hSum]
  exact transitionTriple_sectionDensity_sum_le_exit hm hDim u b hu ha hc hc₁ hx hScale hBand hGap

end ModerateDeviations
