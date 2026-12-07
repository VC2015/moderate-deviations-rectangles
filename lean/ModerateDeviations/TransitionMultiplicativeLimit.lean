import ModerateDeviations.TransitionMultiplicativeReplacement
import ModerateDeviations.TransitionMultiplicativeDyadic

/-! Dyadic splitting and the Gaussian limit of bounded-row replacement. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Topology

noncomputable section

private def splitIndex (n : ℕ) : ℕ → Type
  | 0 => Fin n
  | j + 1 => splitIndex n j ⊕ splitIndex n j

private instance {n : ℕ} (j : ℕ) : Fintype (splitIndex n j) := by
  induction j with
  | zero => exact Fin.fintype n
  | succ j ih =>
    letI : Fintype (splitIndex n j) := ih
    change Fintype (splitIndex n j ⊕ splitIndex n j)
    infer_instance

private def splitLabel (n : ℕ) : (j : ℕ) → splitIndex n j → Fin n
  | 0 => id
  | j + 1 => Sum.elim (splitLabel n j) (splitLabel n j)

private def splitScale : ℝ := (Real.sqrt 2)⁻¹

private theorem splitScale_pos : 0 < splitScale := by unfold splitScale; positivity

private theorem splitScale_lt_one : splitScale < 1 := by
  unfold splitScale
  exact inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))

private theorem splitScale_cubic : 2 * splitScale ^ 3 = splitScale := by
  have hSq : splitScale ^ 2 = 1 / 2 := by
    unfold splitScale
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [pow_succ, hSq]
  ring

private def splitLaw {n d : ℕ} (P : Fin n → Measure (Vector d)) (k : ℕ)
    (i : splitIndex n k) : Measure (Vector d) :=
  transitionScaledLaw (splitScale ^ k) (P (splitLabel n k i))

private instance {n d : ℕ} (P : Fin n → Measure (Vector d))
    [∀ i, IsProbabilityMeasure (P i)] (k : ℕ) (i : splitIndex n k) :
    IsProbabilityMeasure (splitLaw P k i) := by unfold splitLaw; infer_instance

private theorem splitLaw_zero {n d : ℕ} (P : Fin n → Measure (Vector d)) :
    (fun i => splitLaw P 0 i) = P := by
  funext i
  simp [splitLaw, splitLabel, transitionScaledLaw_one]

private theorem splitLaw_succ {n d : ℕ} (P : Fin n → Measure (Vector d)) (k : ℕ)
    (i : splitIndex n k ⊕ splitIndex n k) :
    splitLaw P (k + 1) i = transitionScaledLaw splitScale (splitLaw P k (i.elim id id)) := by
  cases i <;> simp [splitLaw, splitLabel, transitionScaledLaw_mul, pow_succ, mul_comm]

private theorem splitLaw_cubic_sum {n d : ℕ} (P : Fin n → Measure (Vector d)) (k : ℕ) :
    (∑ i : splitIndex n k, ∫ x, ‖x‖ ^ 3 ∂splitLaw P k i) =
      splitScale ^ k * ∑ i, ∫ x, ‖x‖ ^ 3 ∂P i := by
  induction k with
  | zero => simp only [pow_zero, one_mul, splitLaw_zero]; rfl
  | succ k ih =>
    change (∑ i : splitIndex n k ⊕ splitIndex n k, ∫ x, ‖x‖ ^ 3 ∂splitLaw P (k + 1) i) = _
    simp only [splitLaw_succ, transitionScaledLaw_cubic, abs_of_pos splitScale_pos,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id_eq, ← Finset.mul_sum]
    rw [← two_mul, ← mul_assoc, mul_comm (splitScale ^ 3) (2 : ℝ),
      splitScale_cubic, ih, pow_succ]
    ring

private theorem splitValue_succ {n d : ℕ} {F : Vector d → ℝ} (hF : Continuous F)
    (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)] (v : Vector d) (k : ℕ) :
    transitionProductValue F (fun i => splitLaw P (k + 1) i) v =
      transitionProductValue F (fun i => transitionPairedLaw (splitLaw P k i)) v := by
  let S : (splitIndex n (k + 1) → Vector d) → Vector d := fun x => ∑ i, x i
  let S' : (splitIndex n k → Vector d) → Vector d := fun x => ∑ i, x i
  have hS : Measurable S := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hS' : Measurable S' := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hMap := transitionPairedLaw_pi_sum (fun i => splitLaw P k i)
  change (Measure.pi (fun i => transitionScaledLaw splitScale (splitLaw P k (i.elim id id)))).map S =
    (Measure.pi (fun i => transitionPairedLaw (splitLaw P k i))).map S' at hMap
  simp only [← splitLaw_succ] at hMap
  have hTest : AEStronglyMeasurable (fun x : Vector d => F (v + x))
        ((Measure.pi (fun i => splitLaw P (k + 1) i)).map S) :=
    (hF.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  unfold transitionProductValue
  change (∫ x, F (v + S x) ∂Measure.pi (fun i => splitLaw P (k + 1) i)) =
    ∫ x, F (v + S' x) ∂Measure.pi (fun i => transitionPairedLaw (splitLaw P k i))
  rw [← integral_map hS.aemeasurable hTest, hMap]
  have hTest' : AEStronglyMeasurable (fun x : Vector d => F (v + x))
      ((Measure.pi (fun i => transitionPairedLaw (splitLaw P k i))).map S') :=
    (hF.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  exact integral_map hS'.aemeasurable hTest'

private theorem splitLaw_gaussian {n d : ℕ} (G : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (i : splitIndex n k) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, splitLaw (fun j => gaussianLaw (G j)) k i = gaussianLaw A := by
  refine ⟨splitScale ^ k • G (splitLabel n k i), ?_⟩
  let A := G (splitLabel n k i)
  let c := splitScale ^ k
  change ((standardGaussian d).map A.mulVec).map (fun x => c • x) =
    (standardGaussian d).map (c • A).mulVec
  rw [Measure.map_map (show Measurable (fun x : Vector d => c • x) from measurable_const.smul measurable_id)
    (measurable_mulVec A)]
  congr 1
  funext x
  exact (Matrix.smul_mulVec_assoc _ _ _).symm

private theorem splitValue_gaussian_const {n d : ℕ} {F : Vector d → ℝ} (hF : Continuous F)
    (G : Fin n → Matrix (Fin d) (Fin d) ℝ) (v : Vector d) (k : ℕ) :
    transitionProductValue F (fun i => splitLaw (fun j => gaussianLaw (G j)) k i) v =
      transitionProductValue F (fun j => gaussianLaw (G j)) v := by
  induction k with
  | zero => rw [splitLaw_zero]
  | succ k ih =>
    rw [splitValue_succ hF]
    have hSame (i : splitIndex n k) :
        transitionPairedLaw (splitLaw (fun j => gaussianLaw (G j)) k i) =
          splitLaw (fun j => gaussianLaw (G j)) k i := by
      obtain ⟨A, hA⟩ := splitLaw_gaussian G k i
      rw [hA, transitionPairedLaw_gaussianLaw]
    simp only [hSame, ih]

private theorem transition_tendsto_of_absolute_error {p : ℕ → ℝ} {a C : ℝ}
    (h : ∀ j, |p j - a| ≤ C * splitScale ^ j) : Tendsto p atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun j => by simpa only [Real.dist_eq] using h j)
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one splitScale_pos.le splitScale_lt_one).const_mul C

private theorem transition_log_telescope_geom {p : ℕ → ℝ} {C : ℝ}
    (h : ∀ j, |p j - p (j + 1)| ≤ C * splitScale ^ j) :
    ∀ k, |p 0 - p k| ≤ C * (1 - splitScale ^ k) / (1 - splitScale) := by
  have hDenom : 0 < 1 - splitScale := sub_pos.mpr splitScale_lt_one
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ |p 0 - p k| + |p k - p (k + 1)| := abs_sub_le _ _ _
      _ ≤ C * (1 - splitScale ^ k) / (1 - splitScale) + C * splitScale ^ k :=
        add_le_add ih (h k)
      _ = _ := by rw [pow_succ]; field_simp [hDenom.ne']; ring

/-- The bounded-row replacement estimate with specified matched Gaussian
row factors. An absolute Taylor estimate on the small replicated summands
certifies the Gaussian limit. -/
theorem transitionMultiplicativeReplacement_product {n d : ℕ}
    {F : Vector d → ℝ} {A₁ A₃ t C₀ : ℝ}
    (hF : ContDiff ℝ 3 F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃ * F w)
    (hA₁ : 0 ≤ A₁) (hA₃ : 0 ≤ A₃) (ht : 0 ≤ t) (hC₀ : A₁ * t ≤ C₀)
    (P : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    (G : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ i, Integrable (fun x : Vector d => ‖x‖ ^ 3) (P i))
    (hG : ∀ i, Integrable (fun x : Vector d => ‖x‖ ^ 3) (gaussianLaw (G i)))
    (hBound : ∀ i, ∀ᵐ x ∂P i, ‖x‖ ≤ t)
    (hMean : ∀ i j, (∫ x, x j ∂P i) = 0)
    (hMatch : ∀ i j k, (∫ x, x j * x k ∂P i) = (G i * (G i).transpose) j k)
    (v : Vector d) :
    |Real.log (transitionProductValue F P v / transitionProductValue F (fun i => gaussianLaw (G i)) v)| ≤
      (5 * Real.exp (4 * C₀) / (6 * (1 - (Real.sqrt 2)⁻¹))) * A₃ *
        ∑ i, ∫ x, ‖x‖ ^ 3 ∂P i := by
  classical
  let β := ∑ i, ∫ x, ‖x‖ ^ 3 ∂P i
  let γ := ∑ i, ∫ x, ‖x‖ ^ 3 ∂gaussianLaw (G i)
  let a := fun k => transitionProductValue F (fun i => splitLaw P k i) v
  let b := transitionProductValue F (fun i => gaussianLaw (G i)) v
  let C := (5 * Real.exp (4 * C₀) / 6) * A₃ * β
  have hC : 0 ≤ C :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => by positivity)))
  have hNorm k (i : splitIndex n k) :
      ∀ᵐ x ∂splitLaw P k i, ‖x‖ ≤ t := by
    have hh := transitionScaledLaw_ae_norm_le (splitScale ^ k) _ (hBound (splitLabel n k i))
    refine hh.mono (fun x hx => hx.trans ?_)
    rw [abs_of_nonneg (pow_nonneg splitScale_pos.le _)]
    exact mul_le_of_le_one_left ht (pow_le_one₀ splitScale_pos.le splitScale_lt_one.le)
  have hCenter k (i : splitIndex n k) (j : Fin d) :
      (∫ x, x j ∂splitLaw P k i) = 0 := by
    rw [splitLaw, transitionScaledLaw_mean, hMean, mul_zero]
  have hCubic k (i : splitIndex n k) : Integrable (fun x : Vector d => ‖x‖ ^ 3) (splitLaw P k i) :=
    transitionScaledLaw_integrable_cubic _ _ (hP _)
  have hPosA k : 0 < a k := transitionProductValue_pos hF.continuous hPos hUnit _ _
  have hPosB : 0 < b := transitionProductValue_pos hF.continuous hPos hUnit _ _
  have hRel k : |Real.log (a k) - Real.log (a (k + 1))| ≤ C * splitScale ^ k := by
    let e := (Fintype.equivFin (splitIndex n k)).symm
    let W : splitIndex n k → ℝ := fun i =>
      A₃ * Real.exp (2 * A₁ * (2 * t)) / 6 *
        ((∫ x, ‖x‖ ^ 3 ∂splitLaw P k i) +
          ∫ x, ‖x‖ ^ 3 ∂transitionPairedLaw (splitLaw P k i))
    have hStep := transitionProductValue_log_abs_sub_le_sum hF.continuous hPos hUnit
      (fun i => splitLaw P k (e i)) (fun i => transitionPairedLaw (splitLaw P k (e i))) v
      (fun i => W (e i)) (fun i w =>
        transition_bounded_incoming_comparison hF hPos hUnit h₁ h₃ hA₁ hA₃ _ _
          (hCubic k (e i)) (transitionPairedLaw_integrable_cubic _ (hCubic k (e i)))
          ((hNorm k (e i)).mono fun _ hx => hx.trans (by linarith only [ht]))
          (transitionPairedLaw_ae_norm_le _ (hNorm k (e i)))
          (fun j => (hCenter k (e i) j).trans
            (transitionPairedLaw_mean_zero _ (hCubic k (e i)) (hCenter k (e i)) j).symm)
          (fun j l => (transitionPairedLaw_second _ (hCubic k (e i)) (hCenter k (e i)) j l).symm) w)
    rw [transitionProductValue_reindex F (fun i => splitLaw P k i) v e,
      transitionProductValue_reindex F (fun i => transitionPairedLaw (splitLaw P k i)) v e,
      ← splitValue_succ hF.continuous P v k, Equiv.sum_comp e W] at hStep
    apply hStep.trans
    have hExp : Real.exp (2 * A₁ * (2 * t)) ≤ Real.exp (4 * C₀) :=
      Real.exp_le_exp.mpr (by nlinarith only [hC₀])
    calc
      _ ≤ ∑ i : splitIndex n k, (5 * Real.exp (4 * C₀) / 6) * A₃ *
          ∫ x, ‖x‖ ^ 3 ∂splitLaw P k i := by
        apply Finset.sum_le_sum
        intro i _
        have hE := transitionPairedLaw_cubic_le _ (hCubic k i)
        have hRow : 0 ≤ (∫ x, ‖x‖ ^ 3 ∂splitLaw P k i) := integral_nonneg (fun _ => by positivity)
        dsimp only [W]
        calc
          _ ≤ A₃ * Real.exp (4 * C₀) / 6 * (5 * ∫ x, ‖x‖ ^ 3 ∂splitLaw P k i) := by
            apply mul_le_mul
            · gcongr
            · linarith only [hE]
            · exact add_nonneg hRow (integral_nonneg fun _ => by positivity)
            · positivity
          _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum, splitLaw_cubic_sum]; dsimp only [C]; ring
  have hAbs k : |a k - b| ≤ (A₃ / 6 * (β + γ)) * splitScale ^ k := by
    let e := (Fintype.equivFin (splitIndex n k)).symm
    let Q := fun i => gaussianLaw (G i)
    let W : splitIndex n k → ℝ := fun i => A₃ / 6 *
      ((∫ x, ‖x‖ ^ 3 ∂splitLaw P k i) + ∫ x, ‖x‖ ^ 3 ∂splitLaw Q k i)
    have hMatch₀ (i : splitIndex n k) (j : Fin d) :
        (∫ x, x j ∂splitLaw P k i) = ∫ x, x j ∂splitLaw Q k i := by
      rw [splitLaw, splitLaw, transitionScaledLaw_mean, transitionScaledLaw_mean, hMean,
        gaussianLaw_integral_coordinate]
    have hMatch₂ (i : splitIndex n k) (j l : Fin d) :
        (∫ x, x j * x l ∂splitLaw P k i) = ∫ x, x j * x l ∂splitLaw Q k i := by
      rw [splitLaw, splitLaw, transitionScaledLaw_second, transitionScaledLaw_second,
        hMatch, gaussianLaw_integral_coordinate_product]
    have hUniform (w : Vector d) : ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃ :=
      (h₃ w).trans (mul_le_of_le_one_right hA₃ (hUnit w))
    have hStep := transitionProductValue_abs_sub_le_sum hF.continuous
      (fun w => (abs_of_pos (hPos w)).symm ▸ hUnit w)
      (fun i => splitLaw P k (e i)) (fun i => splitLaw Q k (e i)) v (fun i => W (e i))
      (fun i w => transition_absolute_incoming_comparison hF hPos hUnit hUniform _ _ (hCubic k (e i))
        (transitionScaledLaw_integrable_cubic _ _ (hG _)) (hMatch₀ (e i)) (hMatch₂ (e i)) w)
    rw [transitionProductValue_reindex F (fun i => splitLaw P k i) v e,
      transitionProductValue_reindex F (fun i => splitLaw Q k i) v e,
      splitValue_gaussian_const hF.continuous G v k, Equiv.sum_comp e W] at hStep
    refine hStep.trans_eq ?_
    dsimp only [W]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, splitLaw_cubic_sum, splitLaw_cubic_sum]
    dsimp only [Q, β, γ]
    ring
  have hLim := transition_tendsto_of_absolute_error hAbs
  have hLogLim := (hLim.log hPosB.ne')
  have hBoundAll (k : ℕ) : |Real.log (a 0) - Real.log (a k)| ≤ C / (1 - splitScale) := by
    apply (transition_log_telescope_geom hRel k).trans
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr splitScale_lt_one.le)
    exact mul_le_of_le_one_right hC (sub_le_self _ (pow_nonneg splitScale_pos.le _))
  have hLimitBound := le_of_tendsto ((tendsto_const_nhds.sub hLogLim).abs)
    (Eventually.of_forall hBoundAll)
  rw [Real.log_div (transitionProductValue_pos hF.continuous hPos hUnit P v).ne' hPosB.ne']
  have ha0 : a 0 = transitionProductValue F P v := by simp only [a, splitLaw_zero]
  rw [← ha0]
  exact hLimitBound.trans_eq (by
    have hc : 1 - splitScale ≠ 0 := (sub_pos.mpr splitScale_lt_one).ne'
    change C / (1 - splitScale) = (5 * Real.exp (4 * C₀) / (6 * (1 - splitScale))) * A₃ * β
    dsimp only [C]
    field_simp [hc])

end

end ModerateDeviations
