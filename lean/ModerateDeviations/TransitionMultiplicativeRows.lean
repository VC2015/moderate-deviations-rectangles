import ModerateDeviations.TransitionMultiplicativeReplacement
import RectangleCLT.ProxyGaussianData

/-! Passing from the original independent shifts to their actual row laws. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

/-- Independence identifies the joint row law with the product of its
actual marginals, so both integrations use the same sum. -/
theorem transitionProductValue_of_independent {ι : Type*} [Fintype ι] [IsProbabilityMeasure μ]
    (F : Vector d → ℝ) (hF : Continuous F) (D : ι → Ω → Vector d)
    (hD : ∀ i, Measurable (D i)) (hInd : iIndepFun D μ) (v : Vector d) :
    transitionProductValue F (fun i => μ.map (D i)) v = ∫ ω, F (v + ∑ i, D i ω) ∂μ := by
  have hLaw := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hD i).aemeasurable)).mp hInd
  have hJoint : Measurable (fun ω i => D i ω) := measurable_pi_iff.mpr hD
  have hM : Measurable (fun x : ι → Vector d => F (v + ∑ i, x i)) :=
    hF.measurable.comp (measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
  unfold transitionProductValue
  rw [← hLaw, integral_map hJoint.aemeasurable hM.aestronglyMeasurable]

theorem transitionRowLaw_ae_norm_le {D : Ω → Vector d} (hD : Measurable D) {t : ℝ}
    (hBound : ∀ᵐ ω ∂μ, ‖D ω‖ ≤ t) :
    ∀ᵐ x ∂μ.map D, ‖x‖ ≤ t :=
  (ae_map_iff hD.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr hBound

theorem transitionRowLaw_integrable_cubic [IsProbabilityMeasure μ]
    {D : Ω → Vector d} (hD : Measurable D) {t : ℝ}
    (hBound : ∀ᵐ ω ∂μ, ‖D ω‖ ≤ t) :
    Integrable (fun x : Vector d => ‖x‖ ^ 3) (μ.map D) := by
  apply (integrable_map_measure (continuous_norm.pow 3).aestronglyMeasurable hD.aemeasurable).mpr
  refine (integrable_const (t ^ 3)).mono'
    ((measurable_norm.comp hD).pow_const (3 : ℕ)).aestronglyMeasurable ?_
  filter_upwards [hBound] with ω hω
  change ‖‖D ω‖ ^ 3‖ ≤ t ^ 3
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 3

theorem transitionRowLaw_integral_coordinate {D : Ω → Vector d} (hD : Measurable D) (j : Fin d) :
    (∫ x : Vector d, x j ∂μ.map D) = ∫ ω, D ω j ∂μ :=
  integral_map hD.aemeasurable (measurable_pi_apply j).aestronglyMeasurable

theorem transitionRowLaw_integral_coordinate_product {D : Ω → Vector d} (hD : Measurable D)
    (j k : Fin d) :
    (∫ x : Vector d, x j * x k ∂μ.map D) = ∫ ω, D ω j * D ω k ∂μ :=
  integral_map hD.aemeasurable ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable

/-- Choose individual Gaussian factors and one for the actual covariance
of the unnormalized sum. Their Gram matrices add without any rank assumption. -/
theorem transition_boundedRows_gaussianFactors [IsProbabilityMeasure μ] {n : ℕ}
    {D : Fin n → Ω → Vector d} {t : ℝ} (h : BoundedIndependentHypotheses μ D t) :
    ∃ (G : Fin n → Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin d) ℝ),
      (∀ i j k, (G i * (G i).transpose) j k = ∫ ω, D i ω j * D i ω k ∂μ) ∧
      C * C.transpose = covariance μ (sumVector D) ∧
      C * C.transpose = ∑ i, G i * (G i).transpose := by
  classical
  have hRow (i : Fin n) : ∃ A, A * A.transpose = covariance μ (D i) := by
    let Y : Fin 1 → Ω → Vector d := fun _ => D i
    have hY : BoundedIndependentHypotheses μ Y t :=
      ⟨fun _ => h.measurable i, iIndepFun.of_subsingleton, fun _ j => h.centered i j,
        fun _ => h.bounded i, h.delta_nonneg⟩
    have hSum : sumVector Y = D i := by
      funext ω
      simp [sumVector, Y]
    rw [← hSum]
    exact gaussianComparison_factor_exists hY.covariance_posSemidef
  choose G hG using hRow
  have hRaw (i : Fin n) (j k : Fin d) : (G i * (G i).transpose) j k =
      ∫ ω, D i ω j * D i ω k ∂μ := by
    rw [hG, covariance, h.centered i j, zero_mul, sub_zero]
  obtain ⟨C, hC⟩ := gaussianComparison_factor_exists h.covariance_posSemidef
  have hLp (i : Fin n) (j : Fin d) : MemLp (fun ω => D i ω j) 2 μ := by
    refine MemLp.of_bound ((measurable_pi_apply j).comp (h.measurable i)).aestronglyMeasurable t ?_
    filter_upwards [h.bounded i] with ω hω
    exact (norm_le_pi_norm (D i ω) j).trans hω
  have hInt (i : Fin n) (j : Fin d) : Integrable (fun ω => D i ω j) μ :=
    (hLp i j).integrable (by norm_num)
  have hProd (i l : Fin n) (j k : Fin d) : Integrable (fun ω => D i ω j * D l ω k) μ :=
    (hLp i j).integrable_mul (hLp l k)
  refine ⟨G, C, hRaw, hC, ?_⟩
  ext j k
  rw [hC, covariance_sum_of_centered_cross hInt hProd h.centered
    (independent_centered_cross_zero h.independent hInt h.centered), Matrix.sum_apply]
  simp_rw [hRaw]

end

end ModerateDeviations
