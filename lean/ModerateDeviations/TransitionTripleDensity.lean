import ModerateDeviations.TransitionTripleCone
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-! The coordinates, Gram determinant and normal density of an actual compatible triple. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Matrix RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4
open scoped BigOperators InnerProductSpace Matrix

/-- The Gram matrix of the three original face normals. -/
def transitionTripleThresholdGram {m r : ℕ} (u : Fin m → Vector r)
    (F : Fin 3 → Fin m) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => faceDot (u (F i)) (u (F j))

/-- The Gaussian density in the three threshold coordinates, restricted to
the strict section cut out by the remaining faces. -/
def transitionTripleSectionDensity {m r : ℕ} (u : Fin m → Vector r) (b : Vector m)
    (F : Fin 3 → Fin m) (hi : LinearIndependent ℝ (fun i => u (F i)))
    (hu : ∀ i, vectorNormSq (u (F i)) = 1) : ℝ :=
  let L := tripleIncidenceTransportIsometry u F hi hu
  let Z := tripleIncidenceTransportPoint u b F
  let s := Finset.univ \ tripleFaceActive (tripleIncidenceTransportTuple u F hi)
  (Real.sqrt (transitionTripleThresholdGram u F).det)⁻¹ * tripleEuclideanDensity Z *
    (standardGaussian r).real {g | ∀ k ∈ s, faceDot (u k) (tripleTransportSection L Z g) < b k}

private theorem transitionTriple_gram_eq_transpose_mul {m r : ℕ} (u : Fin m → Vector r)
    (F : Fin 3 → Fin m) (hi : LinearIndependent ℝ (fun i => u (F i)))
    (hu : ∀ i, vectorNormSq (u (F i)) = 1) :
    let e := tripleIncidenceTransportBasis u F hi hu
    let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let W := o.toMatrix (fun i => e i)
    transitionTripleThresholdGram u F = Wᵀ * W := by
  intro e o W
  let L := tripleIncidenceTransportIsometry u F hi hu
  ext i j
  have he (j : Fin 3) : L (e j) = projectionEuclideanVector (u (F j)) :=
    tripleIncidenceTransportIsometry_basis u F hi hu j
  change faceDot (u (F i)) (u (F j)) = (Wᵀ * W) i j
  rw [faceDot_eq_euclidean_inner]
  change ⟪projectionEuclideanVector (u (F i)), projectionEuclideanVector (u (F j))⟫_ℝ = _
  rw [← he i, ← he j, LinearIsometry.inner_map_map]
  rw [Matrix.mul_apply]
  change ⟪e i, e j⟫_ℝ = ∑ k, e i k * e j k
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact Finset.sum_congr rfl (fun k _ => by change e j k * e i k = _; ring)

/-- In a genuinely rank-three section, the original threshold Gram matrix
is positive definite and its square root determinant is the cone Jacobian. -/
theorem transitionTriple_gram_posDef_and_jacobian {m r : ℕ} (u : Fin m → Vector r)
    (F : Fin 3 → Fin m) (hi : LinearIndependent ℝ (fun i => u (F i)))
    (hu : ∀ i, vectorNormSq (u (F i)) = 1) :
    let e := tripleIncidenceTransportBasis u F hi hu
    let H := transitionTripleThresholdGram u F
    H.PosDef ∧ Real.sqrt H.det =
      |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i => e i)| := by
  intro e H
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let W := o.toMatrix (fun i => e i)
  have hW : IsUnit W.det := (o.isUnit_det e)
  have hGram : H = Wᵀ * W := transitionTriple_gram_eq_transpose_mul u F hi hu
  rw [hGram, Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]
  refine ⟨?_, rfl⟩
  letI : Invertible W := Matrix.invertibleOfIsUnitDet W hW
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial W, ← Matrix.mul_one Wᴴ]
  exact Matrix.PosDef.conjTranspose_mul_mul_same Matrix.PosDef.one (Matrix.mulVec_injective_of_invertible W)

/-- The squared norm of the section's normal point is the marginal
Mahalanobis quadratic form in the original threshold coordinates. -/
theorem transitionTriple_normalPoint_norm_sq {m r : ℕ} (u : Fin m → Vector r)
    (b : Vector m) (F : Fin 3 → Fin m) (hi : LinearIndependent ℝ (fun i => u (F i)))
    (hu : ∀ i, vectorNormSq (u (F i)) = 1) :
    let H := transitionTripleThresholdGram u F
    let Z := tripleIncidenceTransportPoint u b F
    let t := fun i => b (F i)
    ‖Z‖ ^ 2 = dotProduct t (H⁻¹ *ᵥ t) := by
  intro H Z t
  let e := tripleIncidenceTransportBasis u F hi hu
  let L := tripleIncidenceTransportIsometry u F hi hu
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let W := o.toMatrix (fun i => e i)
  let z := fun i => Z i
  have hW : IsUnit W.det := o.isUnit_det e
  have hWT : IsUnit Wᵀ.det := Matrix.isUnit_det_transpose _ hW
  have hGram : H = Wᵀ * W := transitionTriple_gram_eq_transpose_mul u F hi hu
  have hLevel : t = Wᵀ *ᵥ z := by
    funext i
    have h := tripleIncidenceTransport_supporting_levels u b F hi hu i
    change ⟪tripleIncidenceOriginalNormals u F i, L Z⟫_ℝ = t i at h
    rw [← tripleIncidenceTransportIsometry_basis u F hi hu i] at h
    change ⟪L (e i), L Z⟫_ℝ = t i at h
    rw [LinearIsometry.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h.symm
  have hInv : W * H⁻¹ * Wᵀ = 1 := by
    rw [hGram, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hW,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hWT]
  have hQ : ‖Z‖ ^ 2 = dotProduct z z := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [hQ, hLevel]
  rw [Matrix.mulVec_transpose W z, ← Matrix.dotProduct_mulVec z W]
  rw [Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose W z, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

/-- The unrestricted triple marginal density bounds the actual restricted
Gaussian section density. -/
theorem transitionTriple_sectionDensity_le_marginal {m r : ℕ} (u : Fin m → Vector r)
    (b : Vector m) (F : Fin 3 → Fin m) (hi : LinearIndependent ℝ (fun i => u (F i)))
    (hu : ∀ i, vectorNormSq (u (F i)) = 1) :
    let H := transitionTripleThresholdGram u F
    let t := fun i => b (F i)
    transitionTripleSectionDensity u b F hi hu ≤
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * (Real.sqrt H.det)⁻¹ *
        Real.exp (-(dotProduct t (H⁻¹ *ᵥ t)) / 2) := by
  intro H t
  have hNorm := transitionTriple_normalPoint_norm_sq u b F hi hu
  dsimp only [transitionTripleSectionDensity]
  calc
    _ ≤ (Real.sqrt H.det)⁻¹ * tripleEuclideanDensity (tripleIncidenceTransportPoint u b F) * 1 :=
      mul_le_mul_of_nonneg_left measureReal_le_one
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (tripleEuclideanDensity_nonneg _))
    _ = _ := by
      unfold tripleEuclideanDensity RectangleCLT.Companion.SignedSurface.gaussianKernel
      rw [hNorm]
      ring

end ModerateDeviations
