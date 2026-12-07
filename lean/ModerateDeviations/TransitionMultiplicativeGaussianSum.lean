import RectangleCLT.GaussianComparisonLaw
import RectangleCLT.GaussianMaximum
import Mathlib.MeasureTheory.Integral.Pi

/-! The centered Gaussian law matching the independent shifted rows. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- A finite independent Gaussian sum has the sum of the covariance matrices. -/
theorem transition_gaussianLaw_pi_sum_of_gram {ι : Type*} [Fintype ι] {d : ℕ}
    (G : ι → Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (hGram : C * C.transpose = ∑ i, G i * (G i).transpose) :
    (Measure.pi (fun i => gaussianLaw (G i))).map (fun x => ∑ i, x i) = gaussianLaw C := by
  let E : ι → Type := fun _ => Vector d
  let spaces : ∀ i, MeasureSpace (E i) := fun i => ⟨gaussianLaw (G i)⟩
  have hFinite (i : ι) : SigmaFinite (@MeasureTheory.MeasureSpace.volume (E i) (spaces i)) := by
    change SigmaFinite (gaussianLaw (G i))
    infer_instance
  let W := fun x : ι → Vector d => ∑ i, x i
  have hM : Measurable W :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  letI : IsProbabilityMeasure ((Measure.pi (fun i => gaussianLaw (G i))).map W) :=
    isProbabilityMeasure_map hM.aemeasurable
  change ((Measure.pi (fun i => gaussianLaw (G i))).map W) = gaussianLaw C
  apply measure_eq_of_vectorFourier_eq
  intro t
  have hKernel (x : ι → Vector d) :
      vectorFourierKernel t (W x) = ∏ i, vectorFourierKernel t (x i) := by
    simp only [W, vectorFourierKernel, ← Complex.exp_sum]
    rw [show dotProduct (∑ i, x i) t = ∑ i, dotProduct (x i) t by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm]
    rw [Complex.ofReal_sum, Finset.sum_mul]
  have hQuad : dotProduct t ((C * C.transpose).mulVec t) =
      ∑ i, dotProduct t ((G i * (G i).transpose).mulVec t) := by
    simp only [hGram, dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    let f := fun j k i => t j * ((G i * (G i).transpose) j k * t k)
    change (∑ j, ∑ k, ∑ i, f j k i) = _
    calc
      _ = ∑ j, ∑ i, ∑ k, f j k i := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hProd :=
    @integral_fintype_prod_eq_prod ℂ _ ι _ E (fun _ => vectorFourierKernel t) spaces hFinite
  change (∫ x : ι → Vector d, ∏ i, vectorFourierKernel t (x i)
      ∂Measure.pi (fun i => gaussianLaw (G i))) =
    ∏ i, ∫ x, vectorFourierKernel t x ∂gaussianLaw (G i) at hProd
  unfold vectorFourier
  rw [integral_map hM.aemeasurable (measurable_vectorFourierKernel t).aestronglyMeasurable]
  simp_rw [hKernel]
  rw [hProd]
  change (∏ i, vectorFourier (gaussianLaw (G i)) t) = vectorFourier (gaussianLaw C) t
  simp_rw [vectorFourier_gaussianLaw, hQuad, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- The sup-norm cubic moment is finite for every centered Gaussian factor. -/
theorem transition_gaussianLaw_integrable_cubic {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x : Vector d => ‖x‖ ^ 3) (gaussianLaw G) := by
  by_cases hd : 0 < d
  · refine ((gaussianLaw_integrable_exp_norm hd G 1).const_mul 6).mono'
      (continuous_norm.pow 3).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    have h := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 3
    norm_num [Nat.factorial] at h
    linarith only [h]
  · have hd' : d = 0 := by omega
    subst d
    apply (integrable_const (μ := gaussianLaw G) (0 : ℝ)).congr
    refine ae_of_all _ (fun x => ?_)
    change (0 : ℝ) = ‖x‖ ^ 3
    rw [show x = 0 from Subsingleton.elim _ _, norm_zero, zero_pow (by decide)]

end

end ModerateDeviations
