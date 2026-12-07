import RectangleCLT.GaussianMoments
import RectangleCLT.GaussianComparisonLaw
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Scaled and paired row laws for the dyadic replacement of Appendix D.2. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

variable {d : ℕ}

/-- The law of a row multiplied by a deterministic scalar. -/
def transitionScaledLaw (c : ℝ) (P : Measure (Vector d)) : Measure (Vector d) :=
  P.map (fun x => c • x)

/-- The law of the normalized sum of two independent copies of a row. -/
def transitionPairedLaw (P : Measure (Vector d)) : Measure (Vector d) :=
  (P.prod P).map (fun z => (Real.sqrt 2)⁻¹ • (z.1 + z.2))

private theorem measurable_transitionScale (c : ℝ) :
    Measurable (fun x : Vector d => c • x) :=
  measurable_const.smul measurable_id

private theorem measurable_transitionPair :
    Measurable (fun z : Vector d × Vector d => (Real.sqrt 2)⁻¹ • (z.1 + z.2)) :=
  measurable_const.smul (measurable_fst.add measurable_snd)

instance (c : ℝ) (P : Measure (Vector d)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (transitionScaledLaw c P) :=
  isProbabilityMeasure_map (measurable_transitionScale c).aemeasurable

instance (P : Measure (Vector d)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (transitionPairedLaw P) :=
  isProbabilityMeasure_map measurable_transitionPair.aemeasurable

theorem transitionScaledLaw_ae_norm_le (c : ℝ) (P : Measure (Vector d)) {t : ℝ}
    (hBound : ∀ᵐ x ∂P, ‖x‖ ≤ t) :
    ∀ᵐ x ∂transitionScaledLaw c P, ‖x‖ ≤ |c| * t := by
  rw [transitionScaledLaw, ae_map_iff (measurable_transitionScale c).aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [hBound] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem transitionScaledLaw_integrable_cubic (c : ℝ) (P : Measure (Vector d))
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) :
    Integrable (fun x : Vector d => ‖x‖ ^ 3) (transitionScaledLaw c P) := by
  change Integrable _ (P.map (fun x => c • x))
  apply (integrable_map_measure ((continuous_norm.pow 3).aestronglyMeasurable)
    (measurable_transitionScale c).aemeasurable).mpr
  change Integrable (fun x : Vector d => ‖c • x‖ ^ 3) P
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow]
  exact hP.const_mul (|c| ^ 3)

theorem transitionScaledLaw_cubic (c : ℝ) (P : Measure (Vector d)) :
    (∫ x, ‖x‖ ^ 3 ∂transitionScaledLaw c P) = |c| ^ 3 * ∫ x, ‖x‖ ^ 3 ∂P := by
  unfold transitionScaledLaw
  rw [integral_map (measurable_transitionScale c).aemeasurable (continuous_norm.pow 3).aestronglyMeasurable]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, integral_const_mul]

theorem transitionScaledLaw_mean (c : ℝ) (P : Measure (Vector d)) (j : Fin d) :
    (∫ x, x j ∂transitionScaledLaw c P) = c * ∫ x, x j ∂P := by
  unfold transitionScaledLaw
  rw [integral_map (measurable_transitionScale c).aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem transitionScaledLaw_second (c : ℝ) (P : Measure (Vector d)) (j k : Fin d) :
    (∫ x, x j * x k ∂transitionScaledLaw c P) = c ^ 2 * ∫ x, x j * x k ∂P := by
  have hm : Measurable (fun x : Vector d => x j * x k) := (measurable_pi_apply j).mul (measurable_pi_apply k)
  unfold transitionScaledLaw
  rw [integral_map (measurable_transitionScale c).aemeasurable hm.aestronglyMeasurable]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ x : Vector d, (c * x j) * (c * x k) = c ^ 2 * (x j * x k) by intro x; ring,
    integral_const_mul]

private theorem transition_pair_factor_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem transition_pair_factor_le_one : (Real.sqrt 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))

/-- The normalized pair remains bounded on the product of the row's support. -/
theorem transitionPairedLaw_ae_norm_le (P : Measure (Vector d)) {t : ℝ}
    (hBound : ∀ᵐ x ∂P, ‖x‖ ≤ t) :
    ∀ᵐ x ∂transitionPairedLaw P, ‖x‖ ≤ 2 * t := by
  rw [transitionPairedLaw, ae_map_iff measurable_transitionPair.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBound,
    Measure.quasiMeasurePreserving_snd.ae hBound] with z h₁ h₂
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc
    _ ≤ ‖z.1 + z.2‖ := mul_le_of_le_one_left (norm_nonneg _) transition_pair_factor_le_one
    _ ≤ ‖z.1‖ + ‖z.2‖ := norm_add_le _ _
    _ ≤ 2 * t := by linarith

private theorem transition_pair_cubic_bound (z : Vector d × Vector d) :
    ‖(Real.sqrt 2)⁻¹ • (z.1 + z.2)‖ ^ 3 ≤ 2 * (‖z.1‖ ^ 3 + ‖z.2‖ ^ 3) := by
  have hc : ((Real.sqrt 2)⁻¹) ^ 3 ≤ (1 / 2 : ℝ) := by
    rw [pow_succ, transition_pair_factor_sq]
    exact mul_le_of_le_one_right (by norm_num) transition_pair_factor_le_one
  have hSum : (‖z.1‖ + ‖z.2‖) ^ 3 ≤ 4 * (‖z.1‖ ^ 3 + ‖z.2‖ ^ 3) := by
    nlinarith only [mul_nonneg (show 0 ≤ ‖z.1‖ + ‖z.2‖ by positivity) (sq_nonneg (‖z.1‖ - ‖z.2‖))]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖z.1‖ + ‖z.2‖) ^ 3 :=
      mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _) (by positivity) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (4 * (‖z.1‖ ^ 3 + ‖z.2‖ ^ 3)) :=
      mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ = _ := by ring

private theorem integrable_transition_prod_fst (P : Measure (Vector d)) [IsProbabilityMeasure P]
    {f : Vector d → ℝ} (h : Integrable f P) :
    Integrable (fun z : Vector d × Vector d => f z.1) (P.prod P) := by
  simpa only [mul_one] using h.mul_prod (integrable_const (μ := P) (1 : ℝ))

private theorem integrable_transition_prod_snd (P : Measure (Vector d)) [IsProbabilityMeasure P]
    {f : Vector d → ℝ} (h : Integrable f P) :
    Integrable (fun z : Vector d × Vector d => f z.2) (P.prod P) := by
  simpa only [one_mul] using (integrable_const (μ := P) (1 : ℝ)).mul_prod h

private theorem integrable_transition_pair_cubic_on_prod (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) :
    Integrable (fun z : Vector d × Vector d => ‖(Real.sqrt 2)⁻¹ • (z.1 + z.2)‖ ^ 3) (P.prod P) := by
  have hM := (measurable_norm.comp (measurable_transitionPair (d := d))).pow_const (3 : ℕ)
  refine (((integrable_transition_prod_fst P hP).add (integrable_transition_prod_snd P hP)).const_mul 2).mono'
    hM.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact transition_pair_cubic_bound z

theorem transitionPairedLaw_integrable_cubic (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) :
    Integrable (fun x : Vector d => ‖x‖ ^ 3) (transitionPairedLaw P) := by
  unfold transitionPairedLaw
  exact (integrable_map_measure (continuous_norm.pow 3).aestronglyMeasurable
    measurable_transitionPair.aemeasurable).mpr (integrable_transition_pair_cubic_on_prod P hP)

theorem transitionPairedLaw_cubic_le (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) :
    (∫ x, ‖x‖ ^ 3 ∂transitionPairedLaw P) ≤ 4 * ∫ x, ‖x‖ ^ 3 ∂P := by
  unfold transitionPairedLaw
  rw [integral_map measurable_transitionPair.aemeasurable (continuous_norm.pow 3).aestronglyMeasurable]
  have hL := integrable_transition_prod_fst P hP
  have hR := integrable_transition_prod_snd P hP
  calc
    _ ≤ ∫ z : Vector d × Vector d, 2 * (‖z.1‖ ^ 3 + ‖z.2‖ ^ 3) ∂P.prod P :=
      integral_mono (integrable_transition_pair_cubic_on_prod P hP) ((hL.add hR).const_mul 2)
        transition_pair_cubic_bound
    _ = _ := by
      rw [integral_const_mul, integral_add hL hR,
        integral_fun_fst (fun x : Vector d => ‖x‖ ^ 3),
        integral_fun_snd (fun x : Vector d => ‖x‖ ^ 3)]
      simp only [measureReal_univ_eq_one, one_smul]
      ring

private theorem integrable_transition_coordinate (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) (j : Fin d) :
    Integrable (fun x : Vector d => x j) P := by
  refine ((integrable_const (μ := P) (1 : ℝ)).add hP).mono'
    (measurable_pi_apply j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  apply (norm_le_pi_norm x j).trans
  by_cases hx : ‖x‖ ≤ 1
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  · have ht : (1 : ℝ) ≤ ‖x‖ ^ 2 := one_le_pow₀ (le_of_not_ge hx)
    have hl := mul_le_mul_of_nonneg_left ht (norm_nonneg x)
    simp only [mul_one, ← pow_succ'] at hl
    exact hl.trans (le_add_of_nonneg_left (by norm_num))

private theorem integrable_transition_coordinate_product (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) (j k : Fin d) :
    Integrable (fun x : Vector d => x j * x k) P := by
  refine ((integrable_const (μ := P) (1 : ℝ)).add hP).mono'
    ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hprod : ‖x j * x k‖ ≤ ‖x‖ ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (norm_le_pi_norm x j) (norm_le_pi_norm x k) (norm_nonneg _) (norm_nonneg _)
  apply hprod.trans
  by_cases hx : ‖x‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
  · have hl := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sq_nonneg ‖x‖)
    simp only [mul_one, ← pow_succ] at hl
    exact hl.trans (le_add_of_nonneg_left (by norm_num))

theorem transitionPairedLaw_mean_zero (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) (hCenter : ∀ j, (∫ x, x j ∂P) = 0)
    (j : Fin d) :
    (∫ x, x j ∂transitionPairedLaw P) = 0 := by
  have hCoord := integrable_transition_coordinate P hP j
  unfold transitionPairedLaw
  rw [integral_map measurable_transitionPair.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, integral_const_mul]
  rw [integral_add (integrable_transition_prod_fst P hCoord) (integrable_transition_prod_snd P hCoord),
    integral_fun_fst (fun x : Vector d => x j), integral_fun_snd (fun x : Vector d => x j), hCenter]
  simp

/-- Centering cancels both cross terms, so pairing preserves the second-moment matrix. -/
theorem transitionPairedLaw_second (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) (hCenter : ∀ j, (∫ x, x j ∂P) = 0)
    (j k : Fin d) :
    (∫ x, x j * x k ∂transitionPairedLaw P) = ∫ x, x j * x k ∂P := by
  have hm : Measurable (fun x : Vector d => x j * x k) := (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hj := integrable_transition_coordinate P hP j
  have hk := integrable_transition_coordinate P hP k
  have hP₂ := integrable_transition_coordinate_product P hP j k
  unfold transitionPairedLaw
  rw [integral_map measurable_transitionPair.aemeasurable hm.aestronglyMeasurable]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  simp_rw [show ∀ z : Vector d × Vector d,
    (Real.sqrt 2)⁻¹ * (z.1 j + z.2 j) * ((Real.sqrt 2)⁻¹ * (z.1 k + z.2 k)) =
      ((Real.sqrt 2)⁻¹) ^ 2 * ((z.1 j * z.1 k + z.2 j * z.2 k) +
        (z.1 j * z.2 k + z.1 k * z.2 j)) by intro z; ring,
    integral_const_mul]
  have h₁ := integrable_transition_prod_fst P hP₂
  have h₂ := integrable_transition_prod_snd P hP₂
  have h₃ := hj.mul_prod hk
  have h₄ := hk.mul_prod hj
  have hAdd := integral_add (h₁.add h₂) (h₃.add h₄)
  simp only [Pi.add_apply] at hAdd
  rw [hAdd, integral_add h₁ h₂, integral_add h₃ h₄,
    integral_fun_fst (fun x : Vector d => x j * x k),
    integral_fun_snd (fun x : Vector d => x j * x k),
    integral_prod_mul (fun x : Vector d => x j) (fun x : Vector d => x k),
    integral_prod_mul (fun x : Vector d => x k) (fun x : Vector d => x j)]
  simp only [hCenter, measureReal_univ_eq_one, one_smul, mul_zero, add_zero, transition_pair_factor_sq]
  ring

@[simp] theorem transitionScaledLaw_one (P : Measure (Vector d)) :
    transitionScaledLaw 1 P = P := by
  unfold transitionScaledLaw
  simp

theorem transitionScaledLaw_mul (c b : ℝ) (P : Measure (Vector d)) :
    transitionScaledLaw c (transitionScaledLaw b P) = transitionScaledLaw (c * b) P := by
  unfold transitionScaledLaw
  rw [Measure.map_map (measurable_transitionScale c) (measurable_transitionScale b)]
  congr 1
  funext x
  exact smul_smul c b x

/-- Replacing each row by a normalized independent pair is exactly the
sum law on the doubled index set with each constituent row scaled. -/
theorem transitionPairedLaw_pi_sum {ι : Type*} [Fintype ι]
    (P : ι → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)] :
    (Measure.pi (fun i : ι ⊕ ι => transitionScaledLaw (Real.sqrt 2)⁻¹ (P (i.elim id id)))).map
      (fun x => ∑ i, x i) =
    (Measure.pi (fun i : ι => transitionPairedLaw (P i))).map (fun x => ∑ i, x i) := by
  let ρ := (Real.sqrt 2)⁻¹
  let U : ι ⊕ ι → Measure (Vector d) := fun i => P (i.elim id id)
  letI (i : ι ⊕ ι) : IsProbabilityMeasure (U i) := inferInstanceAs (IsProbabilityMeasure (P (i.elim id id)))
  let fold := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => Vector d)
  let split := MeasurableEquiv.arrowProdEquivProdArrow (Vector d) (Vector d) ι
  let pair : Vector d × Vector d → Vector d := fun z => ρ • (z.1 + z.2)
  have hScale : MeasurePreserving (fun (a : (ι ⊕ ι) → Vector d) i => ρ • a i)
      (Measure.pi U) (Measure.pi (fun i => transitionScaledLaw ρ (U i))) :=
    measurePreserving_pi U (fun _ => _) (fun _ => ⟨measurable_transitionScale ρ, rfl⟩)
  have hFold : MeasurePreserving fold (Measure.pi U) ((Measure.pi P).prod (Measure.pi P)) :=
    measurePreserving_sumPiEquivProdPi U
  have hSplit : MeasurePreserving split.symm ((Measure.pi P).prod (Measure.pi P))
      (Measure.pi (fun i => (P i).prod (P i))) :=
    (measurePreserving_arrowProdEquivProdArrow (Vector d) (Vector d) ι P P).symm
  have hPair : MeasurePreserving (fun (z : ι → Vector d × Vector d) i => pair (z i))
      (Measure.pi (fun i => (P i).prod (P i))) (Measure.pi fun i => transitionPairedLaw (P i)) :=
    measurePreserving_pi (fun i => (P i).prod (P i)) (fun i => transitionPairedLaw (P i))
      (fun _ => ⟨measurable_transitionPair, rfl⟩)
  have hAll := hPair.comp (hSplit.comp hFold)
  change (Measure.pi (fun i => transitionScaledLaw ρ (U i))).map (fun x => ∑ i, x i) =
    (Measure.pi (fun i => transitionPairedLaw (P i))).map (fun x => ∑ i, x i)
  have hSumDoubled : Measurable (fun a : (ι ⊕ ι) → Vector d => ∑ i, a i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hSum : Measurable (fun a : ι → Vector d => ∑ i, a i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  rw [← hScale.map_eq, ← hAll.map_eq, Measure.map_map hSumDoubled hScale.measurable,
    Measure.map_map hSum hAll.measurable]
  congr 1
  funext x
  change (∑ i, ρ • x i) = ∑ i, ρ • (x (.inl i) + x (.inr i))
  rw [Fintype.sum_sum_type]
  simp only [smul_add, Finset.sum_add_distrib]

/-- A normalized independent Gaussian pair has the original law, even for
a singular covariance factor. -/
theorem transitionPairedLaw_gaussianLaw (A : Matrix (Fin d) (Fin d) ℝ) :
    transitionPairedLaw (gaussianLaw A) = gaussianLaw A := by
  let ρ := (Real.sqrt 2)⁻¹
  have hc : ρ ^ 2 = (1 / 2 : ℝ) := transition_pair_factor_sq
  have hGram : A * A.transpose = ρ ^ 2 • (A * A.transpose) + ρ ^ 2 • (A * A.transpose) := by
    rw [← add_smul, hc, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have h := gaussianLaw_scaled_sum A A A ρ ρ hGram
  change ((gaussianLaw A).prod (gaussianLaw A)).map (fun z => ρ • (z.1 + z.2)) = gaussianLaw A
  rw [show (fun z : Vector d × Vector d => ρ • (z.1 + z.2)) = gaussianScaledSum ρ ρ by
    funext z
    exact smul_add _ _ _]
  exact h

end

end ModerateDeviations
