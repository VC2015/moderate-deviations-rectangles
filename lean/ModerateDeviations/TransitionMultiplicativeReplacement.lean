import ModerateDeviations.HeterogeneousReplacementTelescope
import ModerateDeviations.TransitionMultiplicativeTaylor
import RectangleCLTCompanion.SubexponentialGaussian

/-! Moment cancellation and bounded-row replacement for a positive smooth test. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

private theorem sum_smul_single {d : ℕ} (x : Vector d) :
    (∑ j, x j • (Pi.single j 1 : Vector d)) = x := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem multilinear_eq_sum_coordinate_products {d k : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vector d) ℝ) (x : Fin k → Vector d) :
    B x = ∑ a : Fin k → Fin d, (∏ l, x l (a l)) * B (fun l => Pi.single (a l) 1) := by
  classical
  conv_lhs => rw [show x = fun l => ∑ j, x l j • (Pi.single j 1 : Vector d) from
    funext fun l => (sum_smul_single (x l)).symm]
  change B.toMultilinearMap (fun l => ∑ j, x l j • (Pi.single j 1 : Vector d)) = _
  rw [MultilinearMap.map_sum]
  congr 1 with a
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- The printed sum of absolute coordinate derivatives dominates the
multilinear operator norm for incoming rows in the supremum norm. -/
theorem transition_iteratedFDeriv_norm_le_of_coordinate_sum {d k : ℕ} {F : Vector d → ℝ}
    (w : Vector d) {C : ℝ}
    (hC : (∑ a : Fin k → Fin d, |iteratedFDeriv ℝ k F w (fun l => Pi.single (a l) 1)|) ≤ C) :
    ‖iteratedFDeriv ℝ k F w‖ ≤ C := by
  let B := iteratedFDeriv ℝ k F w
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hC
  apply ContinuousMultilinearMap.opNorm_le_bound hC0
  intro x
  rw [multilinear_eq_sum_coordinate_products, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a : Fin k → Fin d, (∏ l, ‖x l‖) * |B (fun l => Pi.single (a l) 1)| := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, Finset.abs_prod]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun l _ => by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm _ _)
    _ ≤ C * ∏ l, ‖x l‖ := by
      rw [← Finset.mul_sum, mul_comm C]
      exact mul_le_mul_of_nonneg_left hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)


/-- The order-one version in the linear derivative convention. -/
theorem transition_fderiv_norm_le_of_coordinate_sum {d : ℕ} {F : Vector d → ℝ}
    (w : Vector d) {C : ℝ}
    (hC : (∑ j : Fin d, |fderiv ℝ F w (Pi.single j 1)|) ≤ C) :
    ‖fderiv ℝ F w‖ ≤ C := by
  let L := fderiv ℝ F w
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hC
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro x
  have hExpand : L x = ∑ j, x j * L (Pi.single j 1) := by
    conv_lhs => rw [← sum_smul_single x]
    simp only [map_sum, map_smul, smul_eq_mul]
  change ‖L x‖ ≤ _
  rw [hExpand, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖x‖ * |L (Pi.single j 1)| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm _ _) (abs_nonneg _)
    _ ≤ C * ‖x‖ := by
      rw [← Finset.mul_sum, mul_comm C]
      exact mul_le_mul_of_nonneg_left hC (norm_nonneg _)

private theorem norm_sq_sub_one_le {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 1 + x ^ 3 := by
  by_cases h : x ≤ 1
  · have hx₂ := pow_le_pow_left₀ hx h 2
    nlinarith [pow_nonneg hx 3]
  · exact le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) |>.trans' <| by
      simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg x)

private theorem integrable_coordinate_products_of_cubic {d : ℕ}
    (P : Measure (Vector d)) [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P) :
    (∀ j, Integrable (fun x : Vector d => x j) P) ∧
    (∀ j k, Integrable (fun x : Vector d => x j * x k) P) := by
  have hSq : Integrable (fun x : Vector d => ‖x‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hP).mono' ((continuous_norm.pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_sub_one_le (norm_nonneg _))
  have hLin (j : Fin d) : Integrable (fun x : Vector d => x j) P :=
    ((integrable_const (1 : ℝ)).add hSq).mono' (measurable_pi_apply j).aestronglyMeasurable
      (ae_of_all _ fun x =>
        (norm_le_pi_norm _ _).trans (show ‖x‖ ≤ 1 + ‖x‖ ^ 2 by
          nlinarith only [sq_nonneg (‖x‖ - 1 / 2)]))
  refine ⟨hLin, fun j k => hSq.mono' ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable ?_⟩
  apply ae_of_all
  intro x
  rw [norm_mul, pow_two]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

private theorem integral_transition_linear_eq {d : ℕ}
    (P Q : Measure (Vector d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P)
    (hQ : Integrable (fun x : Vector d => ‖x‖ ^ 3) Q)
    (hMean : ∀ j, (∫ x, x j ∂P) = ∫ x, x j ∂Q)
    (L : Vector d →L[ℝ] ℝ) :
    (∫ x, L x ∂P) = (∫ x, L x ∂Q) := by
  have hExpand (x : Vector d) : L x = ∑ j, x j * L (Pi.single j 1) := by
    conv_lhs => rw [← sum_smul_single x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [show (fun x => L x) = (fun x => ∑ j, x j * L (Pi.single j 1)) from funext hExpand]
  rw [integral_finset_sum _ (fun j _ =>
      ((integrable_coordinate_products_of_cubic P hP).1 j).mul_const _),
    integral_finset_sum _ (fun j _ => ((integrable_coordinate_products_of_cubic Q hQ).1 j).mul_const _)]
  simp_rw [integral_mul_const, hMean]

private theorem transition_quadratic_eq {d : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vector d) ℝ) (x : Vector d) :
    B (fun _ => x) = ∑ a : Fin 2 → Fin d, (x (a 0) * x (a 1)) *
      B (fun l => Pi.single (a l) 1) := by
  rw [multilinear_eq_sum_coordinate_products]
  simp only [Fin.prod_univ_two]

private theorem integral_transition_quadratic_eq {d : ℕ}
    (P Q : Measure (Vector d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P)
    (hQ : Integrable (fun x : Vector d => ‖x‖ ^ 3) Q)
    (hSecond : ∀ j k, (∫ x, x j * x k ∂P) = ∫ x, x j * x k ∂Q)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vector d) ℝ) :
    (∫ x, B (fun _ => x) ∂P) = (∫ x, B (fun _ => x) ∂Q) := by
  rw [show (fun x => B (fun _ => x)) = _ from funext (transition_quadratic_eq B)]
  rw [integral_finset_sum _ (fun a _ =>
      ((integrable_coordinate_products_of_cubic P hP).2 (a 0) (a 1)).mul_const _),
    integral_finset_sum _ (fun a _ => ((integrable_coordinate_products_of_cubic Q hQ).2 (a 0) (a 1)).mul_const _)]
  simp_rw [integral_mul_const, hSecond]

/-- Matching first and second moments cancels the polynomial terms of an
incoming-row comparison. The two remainder bounds can use different constants. -/
theorem transition_integral_sub_le_of_cubic {d : ℕ} {F : Vector d → ℝ}
    (hF : Continuous F) (hUnit : ∀ x, |F x| ≤ 1)
    (P Q : Measure (Vector d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P)
    (hQ : Integrable (fun x : Vector d => ‖x‖ ^ 3) Q)
    (hMean : ∀ j, (∫ x, x j ∂P) = ∫ x, x j ∂Q)
    (hSecond : ∀ j k, (∫ x, x j * x k ∂P) = ∫ x, x j * x k ∂Q)
    (w : Vector d) (L : Vector d →L[ℝ] ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vector d) ℝ) {cP cQ : ℝ}
    (hRemP : ∀ᵐ x ∂P, |F (w + x) - F w - L x - B (fun _ => x) / 2| ≤ cP * ‖x‖ ^ 3)
    (hRemQ : ∀ᵐ x ∂Q, |F (w + x) - F w - L x - B (fun _ => x) / 2| ≤ cQ * ‖x‖ ^ 3) :
    |(∫ x, F (w + x) ∂P) - ∫ x, F (w + x) ∂Q| ≤
      cP * (∫ x, ‖x‖ ^ 3 ∂P) + cQ * (∫ x, ‖x‖ ^ 3 ∂Q) := by
  let f := fun x => F (w + x)
  let g := fun x : Vector d => B (fun _ => x) / 2
  let r := fun x => f x - F w - L x - g x
  have hInt (M : Measure (Vector d)) [IsProbabilityMeasure M]
      (hM : Integrable (fun x : Vector d => ‖x‖ ^ 3) M) :
      Integrable r M ∧ (∫ x, r x ∂M) =
        (∫ x, f x ∂M) - F w - (∫ x, L x ∂M) - (∫ x, B (fun _ => x) ∂M) / 2 := by
    have hFI : Integrable f M := (integrable_const (1 : ℝ)).mono'
      (hF.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x => hUnit (w + x))
    have hLI : Integrable (fun x => L x) M := by
      have hCoord := (integrable_coordinate_products_of_cubic M hM).1
      have hExpand (x : Vector d) : L x = ∑ j, x j * L (Pi.single j 1) := by
        conv_lhs => rw [← sum_smul_single x]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [show (fun x => L x) = _ from funext hExpand]
      exact integrable_finset_sum _ (fun j _ => (hCoord j).mul_const _)
    have hBI : Integrable (fun x : Vector d => B (fun _ => x)) M := by
      have hCoord := (integrable_coordinate_products_of_cubic M hM).2
      rw [show (fun x => B (fun _ => x)) = _ from funext (transition_quadratic_eq B)]
      exact integrable_finset_sum _ (fun a _ => (hCoord (a 0) (a 1)).mul_const _)
    have hGI : Integrable g M := hBI.div_const _
    refine ⟨((hFI.sub (integrable_const _)).sub hLI).sub hGI, ?_⟩
    change (∫ x, ((f x - F w) - L x) - g x ∂M) = _
    have hF0 : Integrable (fun x => f x - F w) M := hFI.sub (integrable_const _)
    have hFL : Integrable (fun x => f x - F w - L x) M := hF0.sub hLI
    rw [integral_sub hFL hGI, integral_sub hF0 hLI, integral_sub hFI (integrable_const _),
      integral_const, measureReal_univ_eq_one, one_smul]
    rw [show (∫ x, g x ∂M) = _ from integral_div _ _]
  obtain ⟨hPRI, hPR⟩ := hInt P hP
  obtain ⟨hQRI, hQR⟩ := hInt Q hQ
  have hEq : (∫ x, f x ∂P) - (∫ x, f x ∂Q) =
      (∫ x, r x ∂P) - (∫ x, r x ∂Q) := by
    rw [hPR, hQR, integral_transition_linear_eq P Q hP hQ hMean L,
      integral_transition_quadratic_eq P Q hP hQ hSecond B]
    ring
  rw [hEq]
  have hError (M : Measure (Vector d)) (hM : Integrable (fun x : Vector d => ‖x‖ ^ 3) M)
      (hRI : Integrable r M) {c : ℝ} (hRem : ∀ᵐ x ∂M, |r x| ≤ c * ‖x‖ ^ 3) :
      |∫ x, r x ∂M| ≤ c * ∫ x, ‖x‖ ^ 3 ∂M := by
    calc
      _ ≤ ∫ x, |r x| ∂M := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := M) r
      _ ≤ ∫ x, c * ‖x‖ ^ 3 ∂M := integral_mono_ae hRI.abs (hM.const_mul _) hRem
      _ = _ := integral_const_mul _ _
  exact (abs_sub _ _).trans (add_le_add (hError P hP hPRI hRemP) (hError Q hQ hQRI hRemQ))

private theorem transition_integrable_test {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hM : Measurable f)
    (hUnit : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hUnit x)

private theorem transition_integral_test_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hI : Integrable f μ)
    (hPos : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hPos x).le) hI]
  have he : Function.support f = Set.univ := Set.eq_univ_of_forall (fun x => (hPos x).ne')
  rw [he, measure_univ]
  exact zero_lt_one

/-- A uniform two-sided multiplicative comparison for two bounded incoming
rows with matching first and second moments. -/
theorem transition_bounded_incoming_comparison {d : ℕ} {F : Vector d → ℝ} {A₁ A₃ r : ℝ}
    (hF : ContDiff ℝ 3 F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (h₁ : ∀ w, ‖fderiv ℝ F w‖ ≤ A₁ * F w)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃ * F w)
    (hA₁ : 0 ≤ A₁) (hA₃ : 0 ≤ A₃)
    (P Q : Measure (Vector d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P)
    (hQ : Integrable (fun x : Vector d => ‖x‖ ^ 3) Q)
    (hBP : ∀ᵐ x ∂P, ‖x‖ ≤ r) (hBQ : ∀ᵐ x ∂Q, ‖x‖ ≤ r)
    (hMean : ∀ j, (∫ x, x j ∂P) = ∫ x, x j ∂Q)
    (hSecond : ∀ j k, (∫ x, x j * x k ∂P) = ∫ x, x j * x k ∂Q)
    (w : Vector d) :
    let e := A₃ * Real.exp (2 * A₁ * r) / 6 *
      ((∫ x, ‖x‖ ^ 3 ∂P) + ∫ x, ‖x‖ ^ 3 ∂Q)
    (∫ x, F (w + x) ∂P) ≤ (1 + e) * (∫ x, F (w + x) ∂Q) ∧
    (∫ x, F (w + x) ∂Q) ≤ (1 + e) * (∫ x, F (w + x) ∂P) := by
  let e := A₃ * Real.exp (2 * A₁ * r) / 6 *
    ((∫ x, ‖x‖ ^ 3 ∂P) + ∫ x, ‖x‖ ^ 3 ∂Q)
  let c := A₃ * Real.exp (A₁ * r) * F w / 6
  have hAbs w' : |F w'| ≤ 1 := (abs_of_pos (hPos w')).symm ▸ hUnit w'
  have hR (x : Vector d) (hx : ‖x‖ ≤ r) :
      |F (w + x) - F w - fderiv ℝ F w x -
        iteratedFDeriv ℝ 2 F w (fun _ => x) / 2| ≤ c * ‖x‖ ^ 3 := by
    have hTaylor := transition_taylor_abs_le hF hPos h₁ h₃ w x
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hA₁)
    refine hTaylor.trans ?_
    calc
      _ ≤ A₃ * Real.exp (A₁ * r) * ‖x‖ ^ 3 * F w / 6 := by
        gcongr
        exact (hPos w).le
      _ = _ := by dsimp only [c]; ring
  have hLower (M : Measure (Vector d)) [IsProbabilityMeasure M] (hB : ∀ᵐ x ∂M, ‖x‖ ≤ r) :
      F w ≤ Real.exp (A₁ * r) * ∫ x, F (w + x) ∂M := by
    have hI : Integrable (fun x => F (w + x)) M :=
      transition_integrable_test (hF.continuous.comp (continuous_const.add continuous_id)).measurable
        (fun x => hAbs (w + x))
    have hLow := integral_mono_ae (integrable_const (Real.exp (-(A₁ * r)) * F w)) hI (by
      filter_upwards [hB] with x hx
      have hp := (transition_test_exp_bounds (hF.differentiable (by norm_num)) hPos h₁ w x).1
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left hx hA₁))) (hPos w).le).trans hp)
    rw [integral_const, measureReal_univ_eq_one, one_smul, Real.exp_neg] at hLow
    rw [inv_mul_eq_div] at hLow
    exact (div_le_iff₀ (Real.exp_pos _)).mp hLow |>.trans_eq (mul_comm _ _)
  have hCross := transition_integral_sub_le_of_cubic hF.continuous hAbs P Q hP hQ hMean hSecond
    w (fderiv ℝ F w) (iteratedFDeriv ℝ 2 F w) (hBP.mono hR) (hBQ.mono hR)
  have hId : c * (∫ x, ‖x‖ ^ 3 ∂P) + c * (∫ x, ‖x‖ ^ 3 ∂Q) =
      (A₃ * Real.exp (A₁ * r) / 6 *
        ((∫ x, ‖x‖ ^ 3 ∂P) + ∫ x, ‖x‖ ^ 3 ∂Q)) * F w := by dsimp only [c]; ring
  rw [hId] at hCross
  have hConstant : 0 ≤ A₃ * Real.exp (A₁ * r) / 6 *
      ((∫ x, ‖x‖ ^ 3 ∂P) + ∫ x, ‖x‖ ^ 3 ∂Q) :=
    mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity))
  have hUpper (M : Measure (Vector d)) [IsProbabilityMeasure M] (hB : ∀ᵐ x ∂M, ‖x‖ ≤ r) :
      |(∫ x, F (w + x) ∂P) - ∫ x, F (w + x) ∂Q| ≤ e * ∫ x, F (w + x) ∂M := by
    refine hCross.trans ((mul_le_mul_of_nonneg_left (hLower M hB) hConstant).trans_eq ?_)
    have hE : Real.exp (2 * A₁ * r) = Real.exp (A₁ * r) * Real.exp (A₁ * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [e]
    rw [hE]
    ring
  change (∫ x, F (w + x) ∂P) ≤ (1 + e) * (∫ x, F (w + x) ∂Q) ∧
      (∫ x, F (w + x) ∂Q) ≤ (1 + e) * (∫ x, F (w + x) ∂P)
  constructor
  · have hU := le_abs_self _ |>.trans (hUpper Q hBQ)
    linarith only [hU]
  · have hU := neg_abs_le _ |> (fun hneg => le_trans (neg_le_neg (hUpper P hBP)) hneg)
    linarith only [hU]

/-- An absolute incoming comparison valid for unbounded rows with cubic
moments. This estimates the error at the last dyadic generation. -/
theorem transition_absolute_incoming_comparison {d : ℕ} {F : Vector d → ℝ} {A₃ : ℝ}
    (hF : ContDiff ℝ 3 F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (h₃ : ∀ w, ‖iteratedFDeriv ℝ 3 F w‖ ≤ A₃)
    (P Q : Measure (Vector d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x : Vector d => ‖x‖ ^ 3) P)
    (hQ : Integrable (fun x : Vector d => ‖x‖ ^ 3) Q)
    (hMean : ∀ j, (∫ x, x j ∂P) = ∫ x, x j ∂Q)
    (hSecond : ∀ j k, (∫ x, x j * x k ∂P) = ∫ x, x j * x k ∂Q)
    (w : Vector d) :
    |(∫ x, F (w + x) ∂P) - ∫ x, F (w + x) ∂Q| ≤
      A₃ / 6 * ((∫ x, ‖x‖ ^ 3 ∂P) + ∫ x, ‖x‖ ^ 3 ∂Q) := by
  have hR (x : Vector d) := transition_taylor_uniform_abs_le hF h₃ w x
  have hRem (x : Vector d) :
      |F (w + x) - F w - fderiv ℝ F w x -
        iteratedFDeriv ℝ 2 F w (fun _ => x) / 2| ≤ A₃ / 6 * ‖x‖ ^ 3 :=
    (hR x).trans_eq (by ring)
  simpa only [mul_add] using transition_integral_sub_le_of_cubic hF.continuous
    (fun x => (abs_of_pos (hPos x)).symm ▸ hUnit x) P Q hP hQ hMean hSecond w
      (fderiv ℝ F w) (iteratedFDeriv ℝ 2 F w) (ae_of_all _ hRem) (ae_of_all _ hRem)

/-- Test expectation of a translated sum under the product of the incoming laws. -/
def transitionProductValue {ι : Type*} [Fintype ι] {d : ℕ} (F : Vector d → ℝ)
    (P : ι → Measure (Vector d)) (v : Vector d) : ℝ :=
  ∫ x : ι → Vector d, F (v + ∑ i, x i) ∂Measure.pi P

private theorem transition_mixedProduct_integral_sections {n d : ℕ} {F : Vector d → ℝ}
    (hF : Continuous F) (hUnit : ∀ w, |F w| ≤ 1)
    (P Q : Fin (n + 1) → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (v : Vector d) (i : Fin (n + 1)) :
    let ν := mixedRetainedProduct P Q i
    let test := fun x : Fin (n + 1) → Vector d => F (v + ∑ j, x j)
    let state := fun x : Fin n → Vector d => v + ∑ j, x j
    (∫ x, test x ∂mixedRowProduct P Q i.val) =
      (∫ x, ∫ y, F (state x + y) ∂P i ∂ν) ∧
    (∫ x, test x ∂mixedRowProduct P Q (i.val + 1)) =
      (∫ x, ∫ y, F (state x + y) ∂Q i ∂ν) := by
  let ν := mixedRetainedProduct P Q i
  let test := fun x : Fin (n + 1) → Vector d => F (v + ∑ j, x j)
  let state := fun x : Fin n → Vector d => v + ∑ j, x j
  have hEq (z : (Fin n → Vector d) × Vector d) :
      test (i.insertNth z.2 z.1) = F (state z.1 + z.2) := by
    change F (v + ∑ j, i.insertNth z.2 z.1 j) = F ((v + ∑ j, z.1 j) + z.2)
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove, add_assoc, add_comm z.2]
  have hInt (M : Measure (Vector d)) [IsProbabilityMeasure M] :
      Integrable (fun z : (Fin n → Vector d) × Vector d => F (state z.1 + z.2)) (ν.prod M) := by
    apply transition_integrable_test _ (fun z => hUnit _)
    exact hF.measurable.comp ((measurable_const.add (Finset.measurable_sum _ (fun j _ =>
      (measurable_pi_apply j).comp measurable_fst))).add measurable_snd)
  obtain ⟨hP, hQ⟩ := mixedRowProduct_integral_adjacent P Q i test
  have hFn : (fun z : (Fin n → Vector d) × Vector d => test (i.insertNth z.2 z.1)) =
      (fun z => F (state z.1 + z.2)) := funext hEq
  rw [hFn] at hP hQ
  exact ⟨hP.trans (integral_prod _ (hInt (P i))), hQ.trans (integral_prod _ (hInt (Q i)))⟩

private theorem transition_log_abs_sub_le_of_multiplicative {a b e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hAB : a ≤ (1 + e) * b) (hBA : b ≤ (1 + e) * a) :
    |Real.log a - Real.log b| ≤ e := by
  have h₁ := (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans
    (show a / b - 1 ≤ e by linarith only [(div_le_iff₀ hb).mpr hAB])
  have h₂ := (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans
    (show b / a - 1 ≤ e by linarith only [(div_le_iff₀ ha).mpr hBA])
  rw [Real.log_div ha.ne' hb.ne'] at h₁
  rw [Real.log_div hb.ne' ha.ne'] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], h₁⟩

/-- The multiplicative incoming comparison telescopes on the actual
independent product. -/
theorem transitionProductValue_log_abs_sub_le_sum {n d : ℕ} {F : Vector d → ℝ}
    (hF : Continuous F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (P Q : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (v : Vector d) (e : Fin n → ℝ)
    (hStep : ∀ i w,
      (∫ x, F (w + x) ∂P i) ≤ (1 + e i) * (∫ x, F (w + x) ∂Q i) ∧
        (∫ x, F (w + x) ∂Q i) ≤ (1 + e i) * (∫ x, F (w + x) ∂P i)) :
    |Real.log (transitionProductValue F P v) - Real.log (transitionProductValue F Q v)| ≤ ∑ i, e i := by
  cases n with
  | zero =>
    have he : P = Q := funext fun i => Fin.elim0 i
    simp [he]
  | succ n =>
    let test := fun x : Fin (n + 1) → Vector d => F (v + ∑ j, x j)
    let val := fun k => ∫ x, test x ∂mixedRowProduct P Q k
    have hAbs w : |F w| ≤ 1 := (abs_of_pos (hPos w)).symm ▸ hUnit w
    have hPositive (k : ℕ) : 0 < val k := by
      letI (j : Fin (n + 1)) : IsProbabilityMeasure (mixedRowMarginal P Q k j) :=
        isProbabilityMeasure_mixedRowMarginal P Q k j
      letI : IsProbabilityMeasure (mixedRowProduct P Q k) := by unfold mixedRowProduct; infer_instance
      exact transition_integral_test_pos
        (transition_integrable_test (hF.measurable.comp (measurable_const.add
          (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)))) (fun _ => hAbs _))
        (fun _ => hPos _)
    have hEach (i : Fin (n + 1)) :
        |Real.log (val i.val) - Real.log (val (i.val + 1))| ≤ e i := by
      obtain ⟨hP, hQ⟩ := transition_mixedProduct_integral_sections hF hAbs P Q v i
      let ν := mixedRetainedProduct P Q i
      let state := fun x : Fin n → Vector d => v + ∑ j, x j
      let f (M : Measure (Vector d)) := fun x => ∫ y, F (state x + y) ∂M
      have hf (M : Measure (Vector d)) [IsProbabilityMeasure M] : Integrable (f M) ν := by
        have hInt : Integrable (fun z : (Fin n → Vector d) × Vector d => F (state z.1 + z.2))
            (ν.prod M) :=
          transition_integrable_test (hF.measurable.comp ((measurable_const.add
            (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst))).add
            measurable_snd)) (fun _ => hAbs _)
        exact hInt.integral_prod_left
      apply transition_log_abs_sub_le_of_multiplicative (hPositive _) (hPositive _)
      · change val i.val ≤ (1 + e i) * val (i.val + 1)
        rw [show val i.val = ∫ x, f (P i) x ∂ν from hP,
          show val (i.val + 1) = ∫ x, f (Q i) x ∂ν from hQ, ← integral_const_mul]
        exact integral_mono (hf _) ((hf _).const_mul _) (fun x => (hStep i (state x)).1)
      · change val (i.val + 1) ≤ (1 + e i) * val i.val
        rw [show val i.val = ∫ x, f (P i) x ∂ν from hP,
          show val (i.val + 1) = ∫ x, f (Q i) x ∂ν from hQ, ← integral_const_mul]
        exact integral_mono (hf _) ((hf _).const_mul _) (fun x => (hStep i (state x)).2)
    let L := fun k => Real.log (val k)
    have hTel : (∑ i : Fin (n + 1), (L i.val - L (i.val + 1))) = L 0 - L (n + 1) := by
      rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' L (n + 1)]
      exact Finset.sum_congr rfl (fun i hi => dif_pos (Finset.mem_range.mp hi))
    calc
      _ = |L 0 - L (n + 1)| := by simp [L, val, test, transitionProductValue]
      _ ≤ ∑ i : Fin (n + 1), |L i.val - L (i.val + 1)| := by
        rw [← hTel]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => hEach i

/-- The actual independent sum under a bounded positive test has positive expectation. -/
theorem transitionProductValue_pos {ι : Type*} [Fintype ι] {d : ℕ}
    {F : Vector d → ℝ} (hF : Continuous F) (hPos : ∀ w, 0 < F w) (hUnit : ∀ w, F w ≤ 1)
    (P : ι → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)] (v : Vector d) :
    0 < transitionProductValue F P v := by
  exact transition_integral_test_pos
    (transition_integrable_test (hF.measurable.comp (measurable_const.add
      (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j))))
      (fun x => (abs_of_pos (hPos (v + ∑ j, x j))).symm ▸ hUnit _))
    (fun _ => hPos _)

/-- The independent product sum also telescopes incoming absolute comparisons. -/
theorem transitionProductValue_abs_sub_le_sum {n d : ℕ} {F : Vector d → ℝ}
    (hF : Continuous F) (hUnit : ∀ w, |F w| ≤ 1)
    (P Q : Fin n → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (v : Vector d) (e : Fin n → ℝ)
    (hStep : ∀ i w, |(∫ x, F (w + x) ∂P i) - ∫ x, F (w + x) ∂Q i| ≤ e i) :
    |transitionProductValue F P v - transitionProductValue F Q v| ≤ ∑ i, e i := by
  cases n with
  | zero =>
    have he : P = Q := funext fun i => Fin.elim0 i
    simp [he]
  | succ n =>
    let test := fun x : Fin (n + 1) → Vector d => F (v + ∑ j, x j)
    change |(∫ x, test x ∂Measure.pi P) - ∫ x, test x ∂Measure.pi Q| ≤ _
    apply integral_pi_sub_integral_pi_le_sum_replacements _ _ test e
    intro i
    obtain ⟨hP, hQ⟩ := mixedRowProduct_integral_adjacent P Q i test
    obtain ⟨hPI, hQI⟩ := transition_mixedProduct_integral_sections hF hUnit P Q v i
    rw [← hP, ← hQ]
    let ν := mixedRetainedProduct P Q i
    let state := fun x : Fin n → Vector d => v + ∑ j, x j
    let f (M : Measure (Vector d)) := fun x => ∫ y, F (state x + y) ∂M
    change |(∫ x, test x ∂mixedRowProduct P Q i.val) - ∫ x, test x ∂mixedRowProduct P Q (i.val + 1)| ≤ _
    rw [show (∫ x, test x ∂mixedRowProduct P Q i.val) = ∫ x, f (P i) x ∂ν from hPI,
      show (∫ x, test x ∂mixedRowProduct P Q (i.val + 1)) = ∫ x, f (Q i) x ∂ν from hQI]
    have hf (M : Measure (Vector d)) [IsProbabilityMeasure M] : Integrable (f M) ν := by
      have hInt : Integrable (fun z : (Fin n → Vector d) × Vector d => F (state z.1 + z.2))
          (ν.prod M) :=
        transition_integrable_test (hF.measurable.comp ((measurable_const.add
          (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst))).add
          measurable_snd)) (fun _ => hUnit _)
      exact hInt.integral_prod_left
    have hDelta : Integrable (fun x => f (P i) x - f (Q i) x) ν := (hf _).sub (hf _)
    rw [← integral_sub (hf (P i)) (hf (Q i))]
    calc
      _ ≤ ∫ x, |f (P i) x - f (Q i) x| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := ν) (fun x => f (P i) x - f (Q i) x)
      _ ≤ ∫ _ : Fin n → Vector d, e i ∂ν :=
        integral_mono hDelta.abs (integrable_const _) (fun x => hStep i (state x))
      _ = _ := by simp

/-- Reindexing an independent finite family leaves its test expectation unchanged. -/
theorem transitionProductValue_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (F : Vector d → ℝ) (P : κ → Measure (Vector d)) [∀ i, IsProbabilityMeasure (P i)]
    (v : Vector d) (e : ι ≃ κ) :
    transitionProductValue F (fun i => P (e i)) v = transitionProductValue F P v := by
  let test := fun x : ι → Vector d => F (v + ∑ i, x i)
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Vector d) e
  have hMap : MeasurePreserving E (Measure.pi (fun i => P (e i))) (Measure.pi P) :=
    measurePreserving_piCongrLeft P e
  have hPres := (hMap.symm E).integral_comp' (g := test)
  have hTest (x : κ → Vector d) : test (E.symm x) = F (v + ∑ i, x i) := by
    change F (v + ∑ i, x (e i)) = F (v + ∑ i, x i)
    rw [Equiv.sum_comp e]
  change (∫ x, test x ∂Measure.pi (fun i => P (e i))) = _
  rw [← hPres]
  exact integral_congr_ae (ae_of_all _ hTest)

end

end ModerateDeviations
