import ModerateDeviations.CoveringOrdinaryIncrements
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The empirical second-moment increments and finite-chain tail in Appendix D. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem weibullEnergy_two {K x : ℝ} : weibullEnergy K 2 x = (x / K) ^ 2 := by
  rw [weibullEnergy, Real.rpow_two, div_pow, sq_abs, div_pow]

private theorem psiTwo_of_abs_domination {X Y : Ω → ℝ} {K C : ℝ}
    (h : OrliczMomentBound μ X K 2) (hC : 0 < C) (hMeas : Measurable Y)
    (hDom : ∀ᵐ ω ∂μ, |Y ω| ≤ C * |X ω|) : OrliczMomentBound μ Y (C * K) 2 := by
  have hCK := mul_pos hC h.scale_pos
  have hExp : ∀ᵐ ω ∂μ, Real.exp (weibullEnergy (C * K) 2 (Y ω)) ≤
      Real.exp (weibullEnergy K 2 (X ω)) := by
    filter_upwards [hDom] with ω hω
    apply Real.exp_le_exp.mpr
    simp only [weibullEnergy, Real.rpow_two]
    apply pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hCK.le) _ 2
    exact (div_le_iff₀ hCK).mpr (hω.trans_eq (by field_simp [h.scale_pos.ne']; ring))
  have hInt : Integrable (fun ω => Real.exp (weibullEnergy (C * K) 2 (Y ω))) μ := by
    refine h.integrable_exp.mono' ?_ (hExp.mono (fun ω hh => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hh))
    simp only [weibullEnergy_two]
    exact (Real.continuous_exp.measurable.comp ((hMeas.div_const _).pow_const 2)).aestronglyMeasurable
  exact ⟨hMeas, hCK, hInt, (integral_mono_ae hInt h.integrable_exp hExp).trans h.integral_exp_le⟩

private theorem exp_centered_square_le (K x y : ℝ) :
    Real.exp (((x - y) / (2 * K)) ^ 2) ≤
      (1 / 2) * (Real.exp ((x / K) ^ 2) + Real.exp ((y / K) ^ 2)) := by
  have hScale : (x - y) / (2 * K) = (x / K - y / K) / 2 := by
    rw [← sub_div, div_div, mul_comm K]
  rw [hScale]
  have hSquare : ((x / K - y / K) / 2) ^ 2 ≤
      (1 / 2 : ℝ) * (x / K) ^ 2 + (1 / 2 : ℝ) * (y / K) ^ 2 := by
    nlinarith only [sq_nonneg (x / K + y / K)]
  refine (Real.exp_le_exp.mpr hSquare).trans ?_
  have hHalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hSum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hConv := convexOn_exp.2 (mem_univ ((x / K) ^ 2)) (mem_univ ((y / K) ^ 2))
    hHalf hHalf hSum
  simp only [smul_eq_mul] at hConv
  exact hConv.trans_eq (by ring)

variable [IsProbabilityMeasure μ]

/-- Centering costs at most a factor of two in the exponential-square certificate. -/
theorem OrliczMomentBound.centered_two {Y : Ω → ℝ} {K : ℝ}
    (h : OrliczMomentBound μ Y K 2) (hI : Integrable Y μ) :
    OrliczMomentBound μ (fun ω => Y ω - ∫ z, Y z ∂μ) (2 * K) 2 := by
  let m := ∫ ω, Y ω ∂μ
  let U (ω : Ω) := Y ω / K
  let W (ω : Ω) := Real.exp ((U ω) ^ 2)
  let F (ω : Ω) := Real.exp (((Y ω - m) / (2 * K)) ^ 2)
  have hU : Measurable U := h.measurable.div_const _
  have hUI : Integrable U μ := by
    simpa only [U, div_eq_mul_inv] using hI.mul_const K⁻¹
  have hW : Integrable W μ := by simpa only [W, U, weibullEnergy_two] using h.integrable_exp
  have hW₂ : (∫ ω, W ω ∂μ) ≤ 2 := by
    simpa only [W, U, weibullEnergy_two] using h.integral_exp_le
  have hSqInt : Integrable (fun ω => U ω ^ 2) μ := by
    apply hW.mono' (hU.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hJensenSquare : (∫ ω, U ω ∂μ) ^ 2 ≤ ∫ ω, U ω ^ 2 ∂μ :=
    (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even (2 : ℕ))).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ (fun _ => trivial)) hUI hSqInt
  have hJensenExp : Real.exp (∫ ω, U ω ^ 2 ∂μ) ≤ ∫ ω, W ω ∂μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ (fun _ => trivial)) hSqInt hW
  have hMean : Real.exp ((m / K) ^ 2) ≤ ∫ ω, W ω ∂μ := by
    have hEq : (∫ ω, U ω ∂μ) = m / K := integral_div K Y
    rw [← hEq]
    exact (Real.exp_le_exp.mpr hJensenSquare).trans hJensenExp
  have hDom (ω : Ω) : F ω ≤ (1 / 2 : ℝ) * (W ω + Real.exp ((m / K) ^ 2)) :=
    exp_centered_square_le K (Y ω) m
  have hDomInt : Integrable (fun ω => (1 / 2 : ℝ) * (W ω + Real.exp ((m / K) ^ 2))) μ :=
    (hW.add (integrable_const _)).const_mul _
  have hF : Integrable F μ := by
    have hFMeas : Measurable F := Real.continuous_exp.measurable.comp
      (((h.measurable.sub_const _).div_const _).pow_const 2)
    exact hDomInt.mono' hFMeas.aestronglyMeasurable (ae_of_all _ (fun ω => by
      rw [Real.norm_of_nonneg (show 0 ≤ F ω from Real.exp_nonneg _)]; exact hDom ω))
  refine ⟨h.measurable.sub_const _, mul_pos (by norm_num) h.scale_pos, ?_, ?_⟩
  · simpa only [weibullEnergy_two] using hF
  · simp only [weibullEnergy_two]
    change (∫ ω, F ω ∂μ) ≤ 2
    calc
      _ ≤ ∫ ω, (1 / 2 : ℝ) * (W ω + Real.exp ((m / K) ^ 2)) ∂μ :=
        integral_mono hF hDomInt hDom
      _ = (1 / 2 : ℝ) * ((∫ ω, W ω ∂μ) + Real.exp ((m / K) ^ 2)) := by
        rw [integral_const_mul, integral_add hW (integrable_const _)]
        simp
      _ ≤ 2 := by linarith only [hMean, hW₂]

variable {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- The actual empirical second-moment increment is sub-Gaussian. Its variance proxy is
`128 B²` times the average squared ψ₂ scale of an observation difference, divided by `n`. -/
theorem Observations.empiricalSecondMoment_increment_hasSubgaussianMGF (h : Observations μ X)
    {B : ℝ≥0} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ))
    (j l : Fin d) (K : Fin n → ℝ≥0)
    (hK : ∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (K i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0)) :
    HasSubgaussianMGF (fun ω => empiricalSecondMoment X ω j - empiricalSecondMoment X ω l)
      (128 * B ^ 2 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0)) / (n : ℝ≥0)) μ := by
  let Q (i : Fin n) (ω : Ω) := X i ω j ^ 2 - X i ω l ^ 2
  let m (i : Fin n) := ∫ ω, Q i ω ∂μ
  let Z (i : Fin n) (ω : Ω) := Q i ω - m i
  have hB : 0 < (B : ℝ) := zero_lt_one.trans_le (boundedEnvelope_one_le h hBound)
  have hXMeas (i : Fin n) (p : Fin d) : Measurable (fun ω => X i ω p) :=
    (measurable_pi_apply p).comp (h.measurable i)
  have hQMeas (i : Fin n) : Measurable (Q i) :=
    ((hXMeas i j).pow_const 2).sub ((hXMeas i l).pow_const 2)
  have hXI (i : Fin n) (p : Fin d) : Integrable (fun ω => X i ω p ^ 2) μ := by
    simpa only [pow_two] using (h.squareIntegrable i p).integrable_mul (h.squareIntegrable i p)
  have hQI (i : Fin n) : Integrable (Q i) μ := (hXI i j).sub (hXI i l)
  have hMean (i : Fin n) : (∫ ω, Z i ω ∂μ) = 0 := by
    unfold Z
    rw [integral_sub (hQI i) (integrable_const _)]
    simp [m]
  have hSqCoordinate (p : Fin d) : Measurable (fun x : Vector d => x p ^ 2) :=
    (measurable_pi_apply p).pow_const 2
  have hInd : iIndepFun Z μ :=
    h.independent.comp (fun i (x : Vector d) => x j ^ 2 - x l ^ 2 - m i)
      (fun i => ((hSqCoordinate j).sub (hSqCoordinate l)).sub_const (m i))
  have hRow (i : Fin n) : HasSubgaussianMGF (Z i) (8 * (4 * B * K i) ^ 2) μ := by
    rcases hK i with hK' | hZero
    · have hDom : ∀ᵐ ω ∂μ, |Q i ω| ≤ (2 * (B : ℝ)) * |X i ω j - X i ω l| := by
        filter_upwards [hBound i] with ω hω
        have hAbs (p : Fin d) : |X i ω p| ≤ (B : ℝ) := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm _ _).trans hω
        calc
          |Q i ω| = |X i ω j + X i ω l| * |X i ω j - X i ω l| := by
            rw [← abs_mul]
            unfold Q
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((abs_add_le _ _).trans (by linarith only [hAbs j, hAbs l])) (abs_nonneg _)
      have hRaw := psiTwo_of_abs_domination hK' (by positivity : 0 < 2 * (B : ℝ)) (hQMeas i) hDom
      have hCert : OrliczMomentBound μ (Z i) (4 * B * K i : ℝ≥0) 2 := by
        convert hRaw.centered_two (hQI i) using 1
        push_cast
        ring
      exact hCert.hasSubgaussianMGF_two ((hQI i).sub (integrable_const _)) (hMean i)
    · have hQZero : Q i =ᵐ[μ] (fun _ => 0) := by
        filter_upwards [hZero] with ω hω
        have heq : X i ω j = X i ω l := sub_eq_zero.mp hω
        simp [Q, heq]
      have hm : m i = 0 := (integral_congr_ae hQZero).trans (by simp)
      have hZZero : Z i =ᵐ[μ] (fun _ => 0) := by
        filter_upwards [hQZero] with ω hω
        simpa only [Z, hm, sub_zero] using hω
      exact subgaussianMGF_mono (HasSubgaussianMGF.fun_zero.congr hZZero.symm) bot_le
  have hSum := HasSubgaussianMGF.sum_of_iIndepFun hInd (s := Finset.univ) (fun i _ => hRow i)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hSumMean : (∑ i, m i) = 0 := by
    have hEqual : (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) = ∑ i, ∫ ω, X i ω l ^ 2 ∂μ :=
      mul_left_cancel₀ (one_div_ne_zero hn.ne') ((h.aggregateVariance j).trans (h.aggregateVariance l).symm)
    simp_rw [m, Q, integral_sub (hXI _ j) (hXI _ l), Finset.sum_sub_distrib, hEqual, sub_self]
  have hSumActual (ω : Ω) : (∑ i, Z i ω) / (n : ℝ) =
      empiricalSecondMoment X ω j - empiricalSecondMoment X ω l := by
    simp only [Z, Finset.sum_sub_distrib, hSumMean, sub_zero, Q, empiricalSecondMoment, one_div,
      div_eq_mul_inv, mul_sub, mul_comm, mul_one]
  have hExpArg (t : ℝ) (ω : Ω) :
      t * (empiricalSecondMoment X ω j - empiricalSecondMoment X ω l) =
        (t / (n : ℝ)) * (∑ i, Z i ω) := by
    rw [← hSumActual]
    ring
  constructor
  · intro t
    simpa only [hExpArg] using hSum.integrable_exp_mul (t / (n : ℝ))
  · intro t
    unfold mgf
    simp only [hExpArg]
    refine (hSum.mgf_le (t / (n : ℝ))).trans_eq ?_
    congr 1
    push_cast
    have hScale : (∑ i : Fin n, 8 * (4 * (B : ℝ) * (K i : ℝ)) ^ 2) =
        128 * (B : ℝ) ^ 2 * ∑ i : Fin n, (K i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hScale]
    simp only [div_eq_mul_inv, mul_pow]
    ring

/-- The empirical second-moment increment within a single replicated block. -/
theorem Observations.empiricalSecondMoment_copyArray_increment_hasSubgaussianMGF
    (h : Observations μ X) {B : ℝ≥0} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ))
    {k : ℕ} (r : Fin k) (j l : Fin d) (K : Fin n → ℝ≥0)
    (hK : ∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (K i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0)) :
    HasSubgaussianMGF (fun x =>
      empiricalSecondMoment (copyArray (k := k) X) x (finProdFinEquiv (r, j)) -
      empiricalSecondMoment (copyArray (k := k) X) x (finProdFinEquiv (r, l)))
      (128 * B ^ 2 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0)) / (n : ℝ≥0)) (copyMeasure k μ) := by
  have hPush : HasSubgaussianMGF (fun ω => empiricalSecondMoment X ω j - empiricalSecondMoment X ω l)
      (128 * B ^ 2 * ((∑ i, (K i) ^ 2) / (n : ℝ≥0)) / (n : ℝ≥0))
      ((copyMeasure k μ).map (fun ω : Fin k → Ω => ω r)) := by
    rw [map_copy_eval]
    exact h.empiricalSecondMoment_increment_hasSubgaussianMGF hBound j l K hK
  apply (HasSubgaussianMGF.of_map (measurable_pi_apply r).aemeasurable hPush).congr
  exact ae_of_all _ (fun x => by simp only [Function.comp_apply, empiricalSecondMoment, copyArray_apply])

/-- The finite-chain oscillation bound for the actual empirical second moments. -/
theorem Observations.empiricalSecondMoment_finite_coordinate_chain_oscillation
    (h : Observations μ X) {B : ℝ≥0} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ))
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
      |empiricalSecondMoment X ω j - empiricalSecondMoment X ω (representative j)|} ≤
      ∑ l ∈ Finset.range L, (links l).card *
        (2 * Real.exp (-(radius l) ^ 2 / (2 * ((128 * B ^ 2 * variance l / (n : ℝ≥0) : ℝ≥0) : ℝ)))) := by
  apply finite_coordinate_chain_oscillation (empiricalSecondMoment X) representative chain links
    radius (fun l => 128 * B ^ 2 * variance l / (n : ℝ≥0)) hStart hEnd hLinks hRadius
  intro l hl e he
  refine subgaussianMGF_mono
    (h.empiricalSecondMoment_increment_hasSubgaussianMGF hBound e.1 e.2 (K e) (hK l hl e he)) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_right' (mul_le_mul_left' (hVar l hl e he) _) _

end

end ModerateDeviations
