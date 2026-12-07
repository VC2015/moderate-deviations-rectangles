import ModerateDeviations.MixtureTransfer
import RectangleCLT.GaussianMoments

/-! The common angular law and radial fourth-moment budget in Section 3.1. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators ENNReal

noncomputable section

/-- Mixing independent radii with a common angular law leaves the radius
and direction independent and leaves the angular marginal unchanged. -/
theorem equalWeightMixture_prod_common_right
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {n : ℕ}
    (P : Fin n → Measure A) (Q : Measure B) [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure Q] [NeZero n] :
    equalWeightMixture (fun i => (P i).prod Q) = (equalWeightMixture P).prod Q := by
  ext S hS
  rw [Measure.prod_apply_symm hS, equalWeightMixture_apply]
  simp_rw [Measure.prod_apply_symm hS, equalWeightMixture_apply]
  have hMeas (i : Fin n) := measurable_measure_prodMk_right (μ := P i) hS
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hMeas i)),
    lintegral_finset_sum _ (fun i _ => hMeas i)]

/-- A row with a given radius, direction and the common shape factor. -/
def ellipticalRow {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (rθ : ℝ × Vector m) : Vector d :=
  rθ.1 • A.mulVec rθ.2

theorem measurable_ellipticalRow {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    Measurable (ellipticalRow A) :=
  measurable_fst.smul ((continuous_const.matrix_mulVec continuous_id).measurable.comp measurable_snd)

/-- The actual mixture of elliptical observation laws has the original
shape and angular law and the equal-weight mixture of the radial laws. -/
theorem equalWeightMixture_ellipticalRow {m d n : ℕ} [NeZero n]
    (A : Matrix (Fin d) (Fin m) ℝ) (P : Fin n → Measure ℝ)
    (Q : Measure (Vector m)) [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q] :
    equalWeightMixture (fun i => ((P i).prod Q).map (ellipticalRow A)) =
      ((equalWeightMixture P).prod Q).map (ellipticalRow A) := by
  rw [← map_equalWeightMixture _ (measurable_ellipticalRow A),
    equalWeightMixture_prod_common_right]

/-- The radius in the mixed elliptical sample has the printed fourth-moment
coefficient after division by the square of the latent dimension. -/
theorem ellipticalMixture_normalized_radial_fourth_moment {n m : ℕ} [NeZero n]
    (P : Fin n → Measure ℝ) (hP : ∀ i, Integrable (fun r : ℝ => r ^ 4) (P i)) :
    (∫ r : ℝ, r ^ 4 ∂equalWeightMixture P) / (m : ℝ) ^ 2 =
      (∑ i, ∫ r : ℝ, r ^ 4 ∂P i) / ((n : ℝ) * (m : ℝ) ^ 2) := by
  rw [integral_equalWeightMixture P hP]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The ordinary second moments of an elliptical row factor into the radial
second moment and the signed shape products. The angular moment condition is
the second-moment identity of a uniform direction on the unit sphere. -/
theorem ellipticalRow_integral_coordinate_product {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (P : Measure ℝ) (Q : Measure (Vector m))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : ∀ i l : Fin m, Integrable (fun θ : Vector m => θ i * θ l) Q)
    (hMom : ∀ i l : Fin m,
      (∫ θ : Vector m, θ i * θ l ∂Q) = if i = l then (m : ℝ)⁻¹ else 0)
    (j k : Fin d) :
    (∫ z, z j * z k ∂(P.prod Q).map (ellipticalRow A)) =
      (∫ r : ℝ, r ^ 2 ∂P) * ((m : ℝ)⁻¹ * (A * A.transpose) j k) := by
  classical
  have hMeas : Measurable (fun z : Vector d => z j * z k) :=
    (measurable_pi_apply j).mul (measurable_pi_apply k)
  rw [integral_map (measurable_ellipticalRow A).aemeasurable hMeas.aestronglyMeasurable]
  have hPoint : (fun z : ℝ × Vector m => ellipticalRow A z j * ellipticalRow A z k) =
      (fun z => z.1 ^ 2 * (A.mulVec z.2 j * A.mulVec z.2 k)) := by
    funext z
    simp only [ellipticalRow, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hPoint, integral_prod_mul (fun r : ℝ => r ^ 2)
    (fun θ : Vector m => A.mulVec θ j * A.mulVec θ k)]
  congr 1
  have hExpand (θ : Vector m) : A.mulVec θ j * A.mulVec θ k =
      ∑ i, ∑ l, (A j i * A k l) * (θ i * θ l) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hInt (i l : Fin m) :
      Integrable (fun θ : Vector m => (A j i * A k l) * (θ i * θ l)) Q :=
    (hQ i l).const_mul _
  simp_rw [hExpand]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun l _ => hInt i l))]
  simp_rw [integral_finset_sum _ (fun l _ => hInt _ l), integral_const_mul, hMom]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Under the paper's radial normalization, the second-moment matrix of
the actual mixture equals the Gram matrix of the common elliptical shape. -/
theorem ellipticalMixture_integral_coordinate_product {m d n : ℕ} [NeZero n] (hm : 0 < m)
    (A : Matrix (Fin d) (Fin m) ℝ) (P : Fin n → Measure ℝ) (Q : Measure (Vector m))
    [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (hP : ∀ i, Integrable (fun r : ℝ => r ^ 2) (P i))
    (hNorm : (n : ℝ)⁻¹ * (∑ i, ∫ r : ℝ, r ^ 2 ∂P i) = (m : ℝ))
    (hQ : ∀ i l : Fin m, Integrable (fun θ : Vector m => θ i * θ l) Q)
    (hMom : ∀ i l : Fin m,
      (∫ θ : Vector m, θ i * θ l ∂Q) = if i = l then (m : ℝ)⁻¹ else 0)
    (j k : Fin d) :
    (∫ z, z j * z k ∂equalWeightMixture (fun i => ((P i).prod Q).map (ellipticalRow A))) =
      (A * A.transpose) j k := by
  rw [equalWeightMixture_ellipticalRow, ellipticalRow_integral_coordinate_product A _ Q hQ hMom,
    integral_equalWeightMixture P hP, hNorm, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

end

end ModerateDeviations
