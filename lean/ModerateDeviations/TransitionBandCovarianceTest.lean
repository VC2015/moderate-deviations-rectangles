import ModerateDeviations.TransitionBandCovarianceShift
import ModerateDeviations.TransitionModel
import ModerateDeviations.HazardPath
import RectangleCLT.GaussianMarginalCoupling

/-! The exit test obtained by translating an independent Gaussian vector. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators Matrix

noncomputable section

private def upperCoord {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (j : Fin d) (y : ℝ) : ℝ :=
  if (j, true) ∈ I then 1 - normalSurvival ((b (j, true) - y) / s) else 1

private def lowerCoord {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (j : Fin d) (y : ℝ) : ℝ :=
  if (j, false) ∈ I then 1 - normalSurvival ((-b (j, false) - y) / s) else 0

private def baselineCoordinate {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (j : Fin d) (y : ℝ) : ℝ :=
  upperCoord s I b j y - lowerCoord s I b j y

/-- The Gaussian exit probability after translating independent coordinates
with standard deviation `s`. -/
def transitionGaussianBaseline {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (x : Vector d) : ℝ :=
  1 - ∏ j, baselineCoordinate s I b j (x j)

private theorem gaussianReal_real_Iic_eq (u : ℝ) :
    (gaussianReal 0 1).real (Iic u) = 1 - normalSurvival u := by
  rw [normalSurvival, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one, sub_sub_cancel]

private theorem gaussianReal_real_Iio_eq (u : ℝ) :
    (gaussianReal 0 1).real (Iio u) = 1 - normalSurvival u := by
  have he : Iio u = Iic u \ {u} := by
    ext t
    simp only [mem_Iio, mem_diff, mem_Iic, mem_singleton_iff, lt_iff_le_and_ne]
  rw [he, measureReal_diff_null, gaussianReal_real_Iic_eq]
  have hNull : (gaussianReal 0 1) {u} = 0 :=
    (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) (by simp)
  simp only [measureReal_def, hNull, ENNReal.toReal_zero]

private def baselineCoordSet {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (j : Fin d) (y : ℝ) : Set ℝ :=
  (if (j, true) ∈ I then Iic ((b (j, true) - y) / s) else univ) \
    (if (j, false) ∈ I then Iio ((-b (j, false) - y) / s) else ∅)

private theorem baselineCoordinate_eq_measure {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hb : ∀ f ∈ I, 0 < b f)
    (j : Fin d) (y : ℝ) :
    baselineCoordinate s I b j y = (gaussianReal 0 1).real (baselineCoordSet s I b j y) := by
  let U := if (j, true) ∈ I then Iic ((b (j, true) - y) / s) else univ
  let L := if (j, false) ∈ I then Iio ((-b (j, false) - y) / s) else ∅
  have hL : MeasurableSet L := by unfold L; split_ifs <;> measurability
  have hUL : L ⊆ U := by
    unfold L U
    split_ifs with hlo hhi
    · exact Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr
        (div_le_div_of_nonneg_right (by linarith only [hb (j, false) hlo, hb (j, true) hhi]) hs.le))
    · exact subset_univ _
    · exact empty_subset _
    · exact empty_subset _
  change baselineCoordinate s I b j y = (gaussianReal 0 1).real (U \ L)
  rw [measureReal_diff hUL hL]
  unfold baselineCoordinate upperCoord lowerCoord U L
  split_ifs <;> simp only [gaussianReal_real_Iic_eq, gaussianReal_real_Iio_eq, measureReal_univ_eq_one, measureReal_empty]

private theorem baselineCoordSet_mem {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (j : Fin d) (y z : ℝ) :
    z ∈ baselineCoordSet s I b j y ↔ ((j, true) ∈ I → y + s * z ≤ b (j, true)) ∧
      ((j, false) ∈ I → -(y + s * z) ≤ b (j, false)) := by
  unfold baselineCoordSet
  by_cases hu : (j, true) ∈ I <;> by_cases hl : (j, false) ∈ I <;>
    simp only [hu, hl, if_true, if_false, mem_diff, mem_Iic, mem_Iio, mem_univ, mem_empty_iff_false,
      not_false_eq_true, true_implies, false_implies, and_true, true_and, not_lt, le_div_iff₀ hs, div_le_iff₀ hs]
  · constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]

/-- The baseline is exactly the strict signed-rectangle exit on the product
standard Gaussian space after translation and scaling. -/
theorem transitionGaussianBaseline_eq_probability {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hb : ∀ f ∈ I, 0 < b f)
    (x : Vector d) :
    transitionGaussianBaseline s I b x =
      (standardGaussian d).real {z | ∃ f ∈ I, b f < transitionSignedValue f (x + s • z)} := by
  let S (j : Fin d) := baselineCoordSet s I b j (x j)
  have hS (j : Fin d) : MeasurableSet (S j) := by
    unfold S baselineCoordSet
    apply MeasurableSet.diff <;> split_ifs <;> measurability
  have hIn : {z : Vector d | ∃ f ∈ I, b f < transitionSignedValue f (x + s • z)} =
      (univ.pi S)ᶜ := by
    ext z
    simp only [mem_setOf_eq, mem_compl_iff, mem_univ_pi, S, baselineCoordSet_mem hs]
    constructor
    · rintro ⟨⟨j, sign⟩, hf, hz⟩ hAll
      cases sign
      · exact (not_lt_of_ge ((hAll j).2 hf)) hz
      · exact (not_lt_of_ge ((hAll j).1 hf)) hz
    · intro hn
      by_contra he
      apply hn
      intro j
      constructor <;> intro hj
      · exact le_of_not_gt (fun h => he ⟨(j, true), hj, h⟩)
      · exact le_of_not_gt (fun h => he ⟨(j, false), hj, h⟩)
  rw [hIn, measureReal_compl ((measurableSet_pi (Set.to_countable _)).mpr (Or.inl (fun j _ => hS j))),
    measureReal_univ_eq_one]
  unfold transitionGaussianBaseline
  congr 1
  change _ = ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (univ.pi S)).toReal
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun j _ => baselineCoordinate_eq_measure hs I b hb j (x j))

private theorem normalSurvival_contDiff_two : ContDiff ℝ 2 normalSurvival := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_normalSurvival x).differentiableAt, by simp, ?_⟩
  have h : deriv normalSurvival = fun x => -(gaussianPDFReal 0 1 x) :=
    funext (fun x => (hasDerivAt_normalSurvival x).deriv)
  rw [h, contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_standardRealGaussian_density x).neg.differentiableAt, ?_⟩
  simp_rw [funext fun x => (hasDerivAt_standardRealGaussian_density x).neg.deriv]
  exact (continuous_neg.mul (continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_standardRealGaussian_density x).continuousAt)).neg

private theorem gaussianDensity_abs_mul_le_two (t : ℝ) : |t| * gaussianPDFReal 0 1 t ≤ 2 := by
  rcases le_or_gt |t| 2 with ht | ht
  · have p := gaussianPDFReal_nonneg 0 1 t
    exact (mul_le_mul ht (standardRealGaussian_density_le_one t) p (by norm_num)).trans_eq (by ring)
  · have hSq : |t| ≤ t ^ 2 / 2 := by
      rw [← sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_left ht.le (abs_nonneg t)]
    have hExp : |t| ≤ Real.exp (t ^ 2 / 2) :=
      hSq.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hDen : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).mpr (Real.le_sqrt_of_sq_le (by nlinarith [Real.two_le_pi]))
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm, show -(t ^ 2) / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    have h := (div_le_one (Real.exp_pos _)).mpr hExp
    exact (mul_le_mul hDen h (by positivity) (by norm_num)).trans (by norm_num)

private def baselineScalarCDF (s t y : ℝ) : ℝ := 1 - normalSurvival ((t - y) / s)

private theorem baselineScalarCDF_contDiff (s t : ℝ) : ContDiff ℝ 2 (baselineScalarCDF s t) :=
  contDiff_const.sub (normalSurvival_contDiff_two.comp ((contDiff_const.sub contDiff_id).div_const s))

private theorem baselineScalarCDF_hasDerivAt (s t y : ℝ) :
    HasDerivAt (baselineScalarCDF s t) (-(gaussianPDFReal 0 1 ((t - y) / s) / s)) y := by
  have h := ((hasDerivAt_normalSurvival ((t - y) / s)).comp y
    (((hasDerivAt_id y).const_sub t).div_const s)).const_sub (1 : ℝ)
  convert h using 1
  ring

private theorem baselineScalarCDF_deriv_hasDerivAt (s t y : ℝ) :
    HasDerivAt (deriv (baselineScalarCDF s t))
      (-(((t - y) / s) * gaussianPDFReal 0 1 ((t - y) / s)) / s ^ 2) y := by
  simp_rw [funext fun y => (baselineScalarCDF_hasDerivAt s t y).deriv]
  have h := (((hasDerivAt_standardRealGaussian_density ((t - y) / s)).comp y
    (((hasDerivAt_id y).const_sub t).div_const s)).div_const s).neg
  convert h using 1
  ring

private theorem baselineScalarCDF_deriv_bounds {s : ℝ} (hs : 0 < s) (t y : ℝ) :
    ‖deriv (baselineScalarCDF s t) y‖ ≤ 1 / s ∧
      ‖deriv (deriv (baselineScalarCDF s t)) y‖ ≤ 2 / s ^ 2 := by
  rw [(baselineScalarCDF_hasDerivAt s t y).deriv, (baselineScalarCDF_deriv_hasDerivAt s t y).deriv]
  simp only [Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_of_pos hs, abs_of_pos (sq_pos_of_pos hs)]
  exact ⟨div_le_div_of_nonneg_right (standardRealGaussian_density_le_one _) hs.le,
    div_le_div_of_nonneg_right (by
      simpa only [abs_div, abs_of_pos hs] using gaussianDensity_abs_mul_le_two ((t - y) / s)) (sq_nonneg s)⟩

private theorem differentiable_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)

private theorem baselineCoordinate_contDiff {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (j : Fin d) : ContDiff ℝ 2 (baselineCoordinate s I b j) := by
  apply ContDiff.sub
  · unfold upperCoord
    by_cases h : (j, true) ∈ I
    · simpa only [if_pos h] using baselineScalarCDF_contDiff s (b (j, true))
    · simpa only [if_neg h] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (1 : ℝ)))
  · unfold lowerCoord
    by_cases h : (j, false) ∈ I
    · simpa only [if_pos h] using baselineScalarCDF_contDiff s (-b (j, false))
    · simpa only [if_neg h] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)))

private theorem baselineCoordinate_deriv_bounds {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (j : Fin d) (y : ℝ) :
    ‖deriv (baselineCoordinate s I b j) y‖ ≤ 2 / s ∧
      ‖deriv (deriv (baselineCoordinate s I b j)) y‖ ≤ 4 / s ^ 2 := by
  have hGen (F G : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
      (hF₁ : ‖deriv F y‖ ≤ 1 / s) (hG₁ : ‖deriv G y‖ ≤ 1 / s)
      (hF₂ : ‖deriv (deriv F) y‖ ≤ 2 / s ^ 2) (hG₂ : ‖deriv (deriv G) y‖ ≤ 2 / s ^ 2) :
      ‖deriv (fun x => F x - G x) y‖ ≤ 2 / s ∧
        ‖deriv (deriv (fun x => F x - G x)) y‖ ≤ 4 / s ^ 2 := by
    have he : deriv (fun x => F x - G x) = fun x => deriv F x - deriv G x :=
      funext (fun x => deriv_sub (hF.differentiable (by norm_num) x) (hG.differentiable (by norm_num) x))
    rw [he, deriv_sub (differentiable_deriv_of_contDiff_two hF y) (differentiable_deriv_of_contDiff_two hG y)]
    exact ⟨(norm_sub_le _ _).trans ((add_le_add hF₁ hG₁).trans_eq (by ring)),
      (norm_sub_le _ _).trans ((add_le_add hF₂ hG₂).trans_eq (by ring))⟩
  unfold baselineCoordinate upperCoord lowerCoord
  by_cases hj : (j, true) ∈ I <;> by_cases hk : (j, false) ∈ I
  · simpa only [if_pos hj, if_pos hk] using hGen _ _ (baselineScalarCDF_contDiff s (b (j, true)))
      (baselineScalarCDF_contDiff s (-b (j, false))) (baselineScalarCDF_deriv_bounds hs _ _).1
      (baselineScalarCDF_deriv_bounds hs _ _).1 (baselineScalarCDF_deriv_bounds hs _ _).2
      (baselineScalarCDF_deriv_bounds hs _ _).2
  · simpa only [if_pos hj, if_neg hk] using hGen _ (fun _ => (0 : ℝ))
      (baselineScalarCDF_contDiff s (b (j, true))) contDiff_const
      (baselineScalarCDF_deriv_bounds hs _ _).1 (by simp; positivity)
      (baselineScalarCDF_deriv_bounds hs _ _).2 (by simp; positivity)
  · simpa only [if_neg hj, if_pos hk] using hGen (fun _ => (1 : ℝ)) _ contDiff_const
      (baselineScalarCDF_contDiff s (-b (j, false))) (by simp; positivity)
      (baselineScalarCDF_deriv_bounds hs _ _).1 (by simp; positivity) (baselineScalarCDF_deriv_bounds hs _ _).2
  · simpa only [if_neg hj, if_neg hk] using hGen (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
      contDiff_const contDiff_const (by simp; positivity) (by simp; positivity)
      (by simp; positivity) (by simp; positivity)

/-- The baseline is `C²` in the translated vector. -/
theorem transitionGaussianBaseline_contDiff {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) : ContDiff ℝ 2 (transitionGaussianBaseline s I b) := by
  unfold transitionGaussianBaseline
  apply contDiff_const.sub
  exact contDiff_prod fun j _ => (baselineCoordinate_contDiff s I b j).comp (contDiff_apply ℝ ℝ j)

private theorem fderiv_apply_single_eq_deriv_update {d : ℕ} {F : Vector d → ℝ}
    (hF : Differentiable ℝ F) (x : Vector d) (j : Fin d) :
    fderiv ℝ F x (Pi.single j 1) = deriv (fun t : ℝ => F (Function.update x j t)) (x j) := by
  have hp : HasDerivAt (fun t : ℝ => Function.update x j t) (Pi.single j (1 : ℝ)) (x j) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases h : k = j
    · subst k
      simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id (x j)
    · simpa only [Function.update_of_ne h, Pi.single_eq_of_ne h] using hasDerivAt_const (x j) (x k)
  exact ((hF x).hasFDerivAt.comp_hasDerivAt_of_eq (x j) hp (Function.update_eq_self _ _).symm).deriv.symm

private theorem baselineCoordinate_norm_le_one {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hb : ∀ f ∈ I, 0 < b f)
    (j : Fin d) (y : ℝ) : ‖baselineCoordinate s I b j y‖ ≤ 1 := by
  rw [baselineCoordinate_eq_measure hs I b hb, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem baselineCoordinate_prod_norm_le_one {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hb : ∀ f ∈ I, 0 < b f)
    (S : Finset (Fin d)) (x : Vector d) : ‖∏ j ∈ S, baselineCoordinate s I b j (x j)‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one
  · exact fun j _ => norm_nonneg _
  · exact fun j _ => baselineCoordinate_norm_le_one hs I b hb j (x j)

private theorem transitionGaussianBaseline_first_eq {d : ℕ} (s : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (x : Vector d) (j : Fin d) :
    fderiv ℝ (transitionGaussianBaseline s I b) x (Pi.single j 1) =
      -(deriv (baselineCoordinate s I b j) (x j) *
        ∏ l ∈ Finset.univ.erase j, baselineCoordinate s I b l (x l)) := by
  rw [fderiv_apply_single_eq_deriv_update ((transitionGaussianBaseline_contDiff s I b).differentiable (by norm_num))]
  have hEq (t : ℝ) : transitionGaussianBaseline s I b (Function.update x j t) =
      1 - baselineCoordinate s I b j t * (∏ l ∈ Finset.univ.erase j, baselineCoordinate s I b l (x l)) := by
    unfold transitionGaussianBaseline
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  simp_rw [hEq]
  have hB := (((baselineCoordinate_contDiff s I b j).differentiable (by norm_num) (x j)).hasDerivAt.mul_const
    (∏ l ∈ Finset.univ.erase j, baselineCoordinate s I b l (x l))).const_sub (1 : ℝ)
  exact hB.deriv.trans (by ring)

/-- The independent baseline test has uniformly bounded coordinate
first and second derivatives at every translated vector. -/
theorem transitionGaussianBaseline_derivative_bounds {d : ℕ} {s : ℝ} (hs : 0 < s)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) (hb : ∀ f ∈ I, 0 < b f)
    (x : Vector d) (j k : Fin d) :
    ‖fderiv ℝ (transitionGaussianBaseline s I b) x (Pi.single j 1)‖ ≤ 2 / s ∧
    ‖iteratedFDeriv ℝ 2 (transitionGaussianBaseline s I b) x
      (Fin.cons (Pi.single k 1) fun _ => Pi.single j 1)‖ ≤ 4 / s ^ 2 := by
  let G := transitionGaussianBaseline s I b
  let q := baselineCoordinate s I b
  have hProd (S : Finset (Fin d)) : ‖∏ l ∈ S, q l (x l)‖ ≤ 1 :=
    baselineCoordinate_prod_norm_le_one hs I b hb S x
  have hCoord (l : Fin d) := baselineCoordinate_deriv_bounds hs I b l (x l)
  refine ⟨?_, ?_⟩
  · rw [transitionGaussianBaseline_first_eq, norm_neg, norm_mul]
    exact (mul_le_mul (hCoord j).1 (hProd _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [← transition_gaussianHessian_eq_fderiv (transitionGaussianBaseline_contDiff s I b)]
  have hPartial : Differentiable ℝ (fun y => fderiv ℝ G y (Pi.single j 1)) := by
    have h : ContDiff ℝ 1 (fun y => fderiv ℝ G y (Pi.single j 1)) :=
      ((transitionGaussianBaseline_contDiff s I b).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    exact h.differentiable (by norm_num)
  rw [fderiv_apply_single_eq_deriv_update hPartial]
  change ‖deriv (fun t : ℝ => fderiv ℝ (transitionGaussianBaseline s I b) (Function.update x k t)
    (Pi.single j 1)) (x k)‖ ≤ _
  simp_rw [transitionGaussianBaseline_first_eq]
  by_cases hjk : j = k
  · subst k
    have hEq (t : ℝ) :
        -(deriv (q j) (Function.update x j t j) * ∏ l ∈ Finset.univ.erase j, q l (Function.update x j t l)) =
        -(deriv (q j) t * ∏ l ∈ Finset.univ.erase j, q l (x l)) := by
      rw [Function.update_self]
      congr 2
      exact Finset.prod_congr rfl (fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])
    change ‖deriv (fun t => -(deriv (q j) (Function.update x j t j) *
      ∏ l ∈ Finset.univ.erase j, q l (Function.update x j t l))) (x j)‖ ≤ _
    simp_rw [hEq]
    have hD := (differentiable_deriv_of_contDiff_two (baselineCoordinate_contDiff s I b j)
      (x j)).hasDerivAt
    have hDer := (hD.mul_const (∏ l ∈ Finset.univ.erase j, q l (x l))).neg
    rw [hDer.deriv, norm_neg, norm_mul]
    exact (mul_le_mul (hCoord j).2 (hProd _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
    let S := (Finset.univ.erase j).erase k
    have hEq (t : ℝ) :
        -(deriv (q j) (Function.update x k t j) * ∏ l ∈ Finset.univ.erase j, q l (Function.update x k t l)) =
        -(deriv (q j) (x j) * (q k t * ∏ l ∈ S, q l (x l))) := by
      rw [Function.update_of_ne hjk, ← Finset.mul_prod_erase _ _ hk, Function.update_self]
      congr 3
      exact Finset.prod_congr rfl (fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])
    change ‖deriv (fun t => -(deriv (q j) (Function.update x k t j) *
      ∏ l ∈ Finset.univ.erase j, q l (Function.update x k t l))) (x k)‖ ≤ _
    simp_rw [hEq]
    have hD := ((baselineCoordinate_contDiff s I b k).differentiable (by norm_num)
      (x k)).hasDerivAt
    have hDer := ((hD.mul_const (∏ l ∈ S, q l (x l))).const_mul (deriv (q j) (x j))).neg
    rw [hDer.deriv, norm_neg, norm_mul, norm_mul]
    calc
      _ ≤ (2 / s) * ((2 / s) * 1) := mul_le_mul (hCoord j).1
        (mul_le_mul (hCoord k).1 (hProd _) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring

end

end ModerateDeviations
