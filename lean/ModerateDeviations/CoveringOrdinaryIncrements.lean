import ModerateDeviations.OrliczClipping
import ModerateDeviations.CoveringTransfer

/-! The sub-Gaussian increment bounds for the ordinary normalized sum in Appendix D. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators NNReal

noncomputable section

private theorem exp_le_centered_quadratic (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (x ^ 2) := by
  have hExp : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hSq : x ^ 2 ≤ x ^ 2 * Real.exp (x ^ 2) := le_mul_of_one_le_right (sq_nonneg _) hExp
  by_cases h : |x| ≤ 1
  · have hT := (le_abs_self (Real.exp x - 1 - x)).trans (Real.abs_exp_sub_one_sub_id_le h)
    linarith only [hT, hSq]
  · rcases le_or_gt 0 x with hx | hx
    · have hx₁ : 1 ≤ x := by rw [abs_of_nonneg hx] at h; exact (lt_of_not_ge h).le
      have hxq : x ≤ x ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right hx hx₁
      have hE : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr hxq
      have h₂ : Real.exp (x ^ 2) ≤ x ^ 2 * Real.exp (x ^ 2) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (hx₁.trans hxq)
      linarith only [hx, hE, h₂]
    · have hneg : 1 ≤ -x := by rw [abs_of_neg hx] at h; exact (lt_of_not_ge h).le
      have hxq : -x ≤ x ^ 2 := by
        rw [← neg_sq]
        simpa only [pow_two] using le_mul_of_one_le_right (neg_nonneg.mpr hx.le) hneg
      have hE : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
      linarith only [hxq, hSq, hE]

private theorem weibullEnergy_two_eq {K x : ℝ} : weibullEnergy K 2 x = (x / K) ^ 2 := by
  rw [weibullEnergy, Real.rpow_two, div_pow, sq_abs, div_pow]

private theorem exp_mul_le_square_tilt {K : ℝ} (hK : K ≠ 0) (t x : ℝ) :
    Real.exp (t * x) ≤ Real.exp ((t * K) ^ 2 / 4) * Real.exp ((x / K) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hProd : (t * K) * (x / K) = t * x := by
    field_simp [hK]
    ring
  rw [← hProd]
  nlinarith only [sq_nonneg (x / K - (t * K) / 2)]

private theorem exp_mul_le_centered_square_tilt {K t : ℝ} (hK : K ≠ 0)
    (ht : (t * K) ^ 2 ≤ 1 / 2) (x : ℝ) :
    Real.exp (t * x) ≤ 1 + t * x + (t * K) ^ 2 * (2 * Real.exp ((x / K) ^ 2)) := by
  let w := (t * K) ^ 2
  let s := (x / K) ^ 2
  have hPow : (t * x) ^ 2 = w * s := by
    dsimp only [w, s]
    have hProd : (t * K) * (x / K) = t * x := by
      field_simp [hK]
      ring
    rw [← mul_pow, hProd]
  have hExp : Real.exp ((t * x) ^ 2) ≤ Real.exp (s / 2) := by
    rw [hPow]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq (by ring))
  have hs : s ≤ 2 * Real.exp (s / 2) := by linarith only [Real.add_one_le_exp (s / 2)]
  have hProduct : s * Real.exp ((t * x) ^ 2) ≤ 2 * Real.exp s := by
    calc
      _ ≤ s * Real.exp (s / 2) := mul_le_mul_of_nonneg_left hExp (sq_nonneg _)
      _ ≤ (2 * Real.exp (s / 2)) * Real.exp (s / 2) :=
        mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, add_halves]
  refine (exp_le_centered_quadratic (t * x)).trans ?_
  apply add_le_add_left
  calc
    (t * x) ^ 2 * Real.exp ((t * x) ^ 2) = w * (s * Real.exp ((t * x) ^ 2)) := by
      rw [← mul_assoc, ← hPow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hProduct (sq_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The centered ψ₂ exponential-square condition yields an MGF variance proxy of `8 K²`. -/
theorem OrliczMomentBound.hasSubgaussianMGF_two {X : Ω → ℝ} {K : ℝ≥0}
    (h : OrliczMomentBound μ X K 2) (hInt : Integrable X μ) (hMean : ∫ ω, X ω ∂μ = 0) :
    HasSubgaussianMGF X (8 * K ^ 2) μ := by
  let F (ω : Ω) := Real.exp ((X ω / (K : ℝ)) ^ 2)
  have hF : Integrable F μ := by simpa only [F, weibullEnergy_two_eq] using h.integrable_exp
  have hF₂ : (∫ ω, F ω ∂μ) ≤ 2 := by simpa only [F, weibullEnergy_two_eq] using h.integral_exp_le
  have hK : (K : ℝ) ≠ 0 := h.scale_pos.ne'
  have hIntExp (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    apply (hF.const_mul (Real.exp ((t * (K : ℝ)) ^ 2 / 4))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul h.measurable)).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      change ‖Real.exp (t * X ω)‖ ≤ _
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_mul_le_square_tilt hK t (X ω))
  refine ⟨hIntExp, fun t => ?_⟩
  let w := (t * (K : ℝ)) ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  have hTarget : Real.exp (((8 * K ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) = Real.exp (4 * w) := by
    push_cast
    congr 1
    unfold w
    ring
  rw [hTarget, mgf]
  by_cases ht : w ≤ 1 / 2
  · have hLin : Integrable (fun ω => 1 + t * X ω) μ :=
      (integrable_const _).add (hInt.const_mul t)
    have hSq : Integrable (fun ω => w * (2 * F ω)) μ := (hF.const_mul 2).const_mul w
    calc
      _ ≤ ∫ ω, (1 + t * X ω) + w * (2 * F ω) ∂μ :=
        integral_mono (hIntExp t) (hLin.add hSq) (fun ω => exp_mul_le_centered_square_tilt hK ht (X ω))
      _ = 1 + w * (2 * (∫ ω, F ω ∂μ)) := by
        rw [integral_add hLin hSq, integral_add (integrable_const _) (hInt.const_mul t)]
        simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul,
          integral_const_mul, hMean, mul_zero, add_zero]
      _ ≤ 1 + 4 * w := by
        have h₂ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hF₂ (by norm_num : (0 : ℝ) ≤ 2)) hw
        linarith only [h₂]
      _ ≤ Real.exp (4 * w) := Real.add_one_le_exp _ |>.trans_eq' (by ring)
  · calc
      _ ≤ ∫ ω, Real.exp (w / 4) * F ω ∂μ :=
        integral_mono (hIntExp t) (hF.const_mul _) (fun ω => exp_mul_le_square_tilt hK t (X ω))
      _ ≤ Real.exp (w / 4) * 2 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hF₂ (Real.exp_nonneg _)
      _ ≤ Real.exp (w / 4) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
      _ = Real.exp (w / 4 + 1) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [le_of_not_ge ht])

omit [IsProbabilityMeasure μ] in
private theorem subgaussianMGF_const_mul {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (a : ℝ) :
    HasSubgaussianMGF (fun ω => a * X ω) ((a ^ 2).toNNReal * c) μ := by
  constructor
  · intro t
    simpa only [mul_assoc] using h.integrable_exp_mul (t * a)
  · intro t
    unfold mgf
    simp only [← mul_assoc]
    refine (h.mgf_le (t * a)).trans_eq ?_
    congr 1
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg a)]
    ring

omit [IsProbabilityMeasure μ] in
theorem subgaussianMGF_mono {X : Ω → ℝ} {c c' : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hcc : c ≤ c') : HasSubgaussianMGF X c' μ := by
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (c : ℝ) ≤ (c' : ℝ) by exact_mod_cast hcc) (sq_nonneg t)) (by norm_num)

variable {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The `n⁻¹ᐟ²`-normalized ordinary increment has proxy eight times the average of
the squared ψ₂ scales. A vanishing row increment may be assigned scale zero. -/
theorem Observations.ordinarySum_increment_hasSubgaussianMGF (h : Observations μ X)
    (j l : Fin d) (K : Fin n → ℝ≥0)
    (hK : ∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (K i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0)) :
    HasSubgaussianMGF (fun ω => ordinarySum X ω j - ordinarySum X ω l)
      (8 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0))) μ := by
  let D (i : Fin n) (ω : Ω) := X i ω j - X i ω l
  have hi : iIndepFun D μ := h.independent.comp (fun _ x => x j - x l)
    (fun _ => (measurable_pi_apply j).sub (measurable_pi_apply l))
  have hI (i : Fin n) (r : Fin d) : Integrable (fun ω => X i ω r) μ :=
    (h.squareIntegrable i r).integrable (by norm_num)
  have hRow (i : Fin n) : HasSubgaussianMGF (D i) (8 * (K i) ^ 2) μ := by
    rcases hK i with hBound | hZero
    · exact hBound.hasSubgaussianMGF_two ((hI i j).sub (hI i l)) (by
        rw [integral_sub (hI i j) (hI i l), h.centered, h.centered, sub_zero])
    · exact subgaussianMGF_mono (HasSubgaussianMGF.fun_zero.congr hZero.symm) bot_le
  have hSum := HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ) (fun i _ => hRow i)
  let a := (Real.sqrt (n : ℝ))⁻¹
  have hScaled := subgaussianMGF_const_mul hSum a
  have hProxy : (a ^ 2).toNNReal * (∑ i, 8 * (K i) ^ 2) =
      8 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0)) := by
    have ha : (a ^ 2).toNNReal = (n : ℝ≥0)⁻¹ := by
      apply NNReal.eq
      simp only [Real.coe_toNNReal _ (sq_nonneg a), NNReal.coe_inv, NNReal.coe_natCast]
      unfold a
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [ha, ← Finset.mul_sum, div_eq_mul_inv]
    ring
  rw [hProxy] at hScaled
  apply hScaled.congr
  exact ae_of_all _ (fun ω => by
    simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, D, a, ← mul_sub, Finset.sum_sub_distrib])

/-- Any linkwise upper bound on the average squared ψ₂ scales supplies the MGF
hypothesis in `finite_coordinate_chain_oscillation`, with proxy `8 * variance`. -/
theorem Observations.ordinarySum_chain_link_MGFs (h : Observations μ X) {L : ℕ}
    (links : ℕ → Finset (Fin d × Fin d)) (variance : ℕ → ℝ≥0)
    (K : (Fin d × Fin d) → Fin n → ℝ≥0)
    (hK : ∀ l ∈ Finset.range L, ∀ e ∈ links l, ∀ i,
      OrliczMomentBound μ (fun ω => X i ω e.1 - X i ω e.2) (K e i) 2 ∨
        (fun ω => X i ω e.1 - X i ω e.2) =ᵐ[μ] (fun _ => 0))
    (hVar : ∀ l ∈ Finset.range L, ∀ e ∈ links l,
      (∑ i, (K e i) ^ 2) / (n : ℝ≥0) ≤ variance l) :
    ∀ l ∈ Finset.range L, ∀ e ∈ links l,
      HasSubgaussianMGF (fun ω => ordinarySum X ω e.1 - ordinarySum X ω e.2) (8 * variance l) μ := by
  intro l hl e he
  exact subgaussianMGF_mono (h.ordinarySum_increment_hasSubgaussianMGF e.1 e.2 (K e) (hK l hl e he))
    (mul_le_mul_left' (hVar l hl e he) 8)

/-- The same increment bound holds for a single block in the replicated array. -/
theorem Observations.ordinarySum_copyArray_increment_hasSubgaussianMGF (h : Observations μ X)
    {k : ℕ} (r : Fin k) (j l : Fin d) (K : Fin n → ℝ≥0)
    (hK : ∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (K i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0)) :
    HasSubgaussianMGF (fun x => ordinarySum (copyArray (k := k) X) x (finProdFinEquiv (r, j)) -
      ordinarySum (copyArray (k := k) X) x (finProdFinEquiv (r, l)))
      (8 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0))) (copyMeasure k μ) := by
  have hPush : HasSubgaussianMGF (fun ω => ordinarySum X ω j - ordinarySum X ω l)
      (8 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0)))
        ((copyMeasure k μ).map (fun ω : Fin k → Ω => ω r)) := by
    rw [map_copy_eval]
    exact h.ordinarySum_increment_hasSubgaussianMGF j l K hK
  apply (HasSubgaussianMGF.of_map (measurable_pi_apply r).aemeasurable hPush).congr
  exact ae_of_all _ (fun x => by simp only [Function.comp_apply, ordinarySum_copyArray_apply])

/-- Appendix D's finite-chain probability bound applied to the actual ordinary normalized sum. -/
theorem Observations.ordinarySum_finite_coordinate_chain_oscillation (h : Observations μ X)
    {L : ℕ} (representative : Fin d → Fin d) (chain : ℕ → Fin d → Fin d)
    (links : ℕ → Finset (Fin d × Fin d)) (radius : ℕ → ℝ) (variance : ℕ → ℝ≥0)
    (K : (Fin d × Fin d) → Fin n → ℝ≥0)
    (hStart : ∀ j, chain 0 j = representative j) (hEnd : ∀ j, chain L j = j)
    (hLinks : ∀ l ∈ Finset.range L, ∀ j, (chain (l + 1) j, chain l j) ∈ links l)
    (hRadius : ∀ l ∈ Finset.range L, 0 ≤ radius l)
    (hK : ∀ l ∈ Finset.range L, ∀ e ∈ links l, ∀ i,
      OrliczMomentBound μ (fun ω => X i ω e.1 - X i ω e.2) (K e i) 2 ∨
        (fun ω => X i ω e.1 - X i ω e.2) =ᵐ[μ] (fun _ => 0))
    (hVar : ∀ l ∈ Finset.range L, ∀ e ∈ links l,
      (∑ i, (K e i) ^ 2) / (n : ℝ≥0) ≤ variance l) :
    μ.real {ω | ∃ j, (∑ l ∈ Finset.range L, radius l) <
      |ordinarySum X ω j - ordinarySum X ω (representative j)|} ≤
      ∑ l ∈ Finset.range L, (links l).card *
        (2 * Real.exp (-(radius l) ^ 2 / (2 * ((8 * variance l : ℝ≥0) : ℝ)))) :=
  finite_coordinate_chain_oscillation (ordinarySum X) representative chain links radius
    (fun l => 8 * variance l) hStart hEnd hLinks hRadius
    (h.ordinarySum_chain_link_MGFs links variance K hK hVar)

end

end ModerateDeviations
