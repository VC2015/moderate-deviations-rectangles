import ModerateDeviations.OrliczClipping
import RectangleCLTCompanion.SubexponentialReduction
import Mathlib.Probability.Moments.Basic

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {K γ a : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem OrliczMomentBound.clipResidual_memLp {X : Ω → ℝ}
    (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    MemLp (fun ω => clipResidual (orliczClipThreshold K γ a) (X ω)) 2 μ :=
  (memLp_two_iff_integrable_sq (((clipResidual_continuous _).measurable.comp
    h.measurable).aestronglyMeasurable)).mpr (h.integrable_residual_sq hγ ha)

/-- The mean of the discarded magnitude is exponentially small in the clipping exponent. -/
theorem OrliczMomentBound.integral_abs_residual_le {X : Ω → ℝ}
    (h : OrliczMomentBound μ X K γ) (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    (∫ ω, |clipResidual (orliczClipThreshold K γ a) (X ω)| ∂μ) ≤
      K * (2 * Real.exp 1 * Real.exp (-a)) := by
  let Y := fun ω => |clipResidual (orliczClipThreshold K γ a) (X ω)|
  have hY : Integrable Y μ := ((h.clipResidual_memLp hγ ha).integrable (by norm_num)).norm
  have hExp := h.integrable_exp_residual hγ ha
  have hb := integral_mono (hY.div_const K) (hExp.sub (integrable_const (1 : ℝ))) (fun ω => by
    change Y ω / K ≤ Real.exp (Y ω / K) - 1
    linarith [Real.add_one_le_exp (Y ω / K)])
  simp only [Pi.sub_apply] at hb
  rw [integral_div, integral_sub hExp (integrable_const (1 : ℝ)), integral_const,
    measureReal_univ_eq_one, one_smul] at hb
  exact (div_le_iff₀ h.scale_pos).mp (hb.trans (by linarith [h.integral_exp_residual_le hγ ha])) |>.trans_eq (mul_comm _ _)

/-- Laplace bound for the sum of the discarded magnitudes in one coordinate. -/
theorem orliczAbsResidualSum_mgf_le (X : Fin n → Ω → ℝ)
    (hX : ∀ i, OrliczMomentBound μ (X i) K γ) (hind : iIndepFun X μ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) :
    let T := orliczClipThreshold K γ a
    let Y := fun ω => ∑ i, |clipResidual T (X i ω)|
    Integrable (fun ω => Real.exp ((1 / K) * Y ω)) μ ∧
      mgf Y μ (1 / K) ≤ Real.exp ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))) := by
  let T := orliczClipThreshold K γ a
  let Y : Fin n → Ω → ℝ := fun i ω => |clipResidual T (X i ω)|
  let b := 2 * Real.exp 1 * Real.exp (-a)
  have hmeas : ∀ i, Measurable (Y i) := fun i =>
    continuous_abs.measurable.comp ((clipResidual_continuous T).measurable.comp (hX i).measurable)
  have hi : iIndepFun Y μ := hind.comp (fun _ x => |clipResidual T x|)
    (fun _ => continuous_abs.measurable.comp (clipResidual_continuous T).measurable)
  have hint (i : Fin n) : Integrable (fun ω => Real.exp ((1 / K) * Y i ω)) μ := by
    simpa only [Y, one_div_mul_eq_div] using (hX i).integrable_exp_residual hγ ha
  have hsum := hi.integrable_exp_mul_sum hmeas (s := Finset.univ) (fun i _ => hint i)
  refine ⟨?_, ?_⟩
  · simpa only [Finset.sum_apply] using hsum
  · have heq : (fun ω => ∑ i, |clipResidual T (X i ω)|) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i := by ext ω; simp [Y]
    change mgf (fun ω => ∑ i, |clipResidual T (X i ω)|) μ (1 / K) ≤ _
    rw [heq, hi.mgf_sum hmeas Finset.univ]
    calc
      _ ≤ ∏ _i : Fin n, Real.exp b := by
        apply Finset.prod_le_prod (fun _ _ => mgf_nonneg)
        intro i _
        have hm : mgf (Y i) μ (1 / K) ≤ 1 + b := by
          simpa only [mgf, Y, one_div_mul_eq_div] using (hX i).integral_exp_residual_le hγ ha
        exact hm.trans (by linarith [Real.add_one_le_exp b])
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

private theorem orliczCenteredResidualSum_tail (X : Fin n → Ω → ℝ)
    (hK : 0 < K) (hX : ∀ i, OrliczMomentBound μ (X i) K γ) (hind : iIndepFun X μ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (s : ℝ) :
    let T := orliczClipThreshold K γ a
    let R := fun i ω => clipResidual T (X i ω) - ∫ w, clipResidual T (X i w) ∂μ
    μ.real {ω | K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) ≤
      |∑ i, R i ω|} ≤ Real.exp (-s) := by
  let T := orliczClipThreshold K γ a
  let b := (n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))
  let R := fun i ω => clipResidual T (X i ω) - ∫ w, clipResidual T (X i w) ∂μ
  let Y := fun ω => ∑ i, |clipResidual T (X i ω)|
  have hM (i : Fin n) : |∫ w, clipResidual T (X i w) ∂μ| ≤ K * (2 * Real.exp 1 * Real.exp (-a)) := by
    have hh := norm_integral_le_integral_norm (μ := μ) (fun w => clipResidual T (X i w))
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans ((hX i).integral_abs_residual_le hγ ha)
  have hMean : (∑ i, |∫ w, clipResidual T (X i w) ∂μ|) ≤ K * b :=
    (Finset.sum_le_sum (fun i _ => hM i)).trans_eq (by simp [b]; ring)
  have hAbs (ω : Ω) : |∑ i, R i ω| ≤ Y ω + K * b := by
    simp only [R, Finset.sum_sub_distrib]
    have h₁ := Finset.abs_sum_le_sum_abs (fun i : Fin n => clipResidual T (X i ω)) Finset.univ
    have h₂ := Finset.abs_sum_le_sum_abs (fun i : Fin n => ∫ w, clipResidual T (X i w) ∂μ) Finset.univ
    exact (abs_sub _ _).trans (add_le_add h₁ (h₂.trans hMean))
  change μ.real {ω | K * (s + 2 * b) ≤ |∑ i, R i ω|} ≤ _
  have hsub : {ω | K * (s + 2 * b) ≤ |∑ i, R i ω|} ⊆ {ω | K * (s + b) ≤ Y ω} := by
    intro ω hω
    have hh := hAbs ω
    dsimp only [Set.mem_setOf_eq] at hω ⊢
    nlinarith
  have hbound := orliczAbsResidualSum_mgf_le X hX hind hγ ha
  have hchernoff := measure_ge_le_exp_mul_mgf (X := Y) (t := 1 / K) (K * (s + b)) (by positivity) hbound.1
  apply (measureReal_mono hsub).trans (hchernoff.trans _)
  calc
    _ ≤ Real.exp (-(1 / K) * (K * (s + b))) * Real.exp b :=
      mul_le_mul_of_nonneg_left hbound.2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; field_simp [hK.ne']; ring

/-- A maximum-norm displacement bound for the centered clipping on the original sample space. -/
theorem orliczOrdinarySum_clipping_tail {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    let T := orliczClipThreshold K γ a
    let C := sumVector (normalizedClippedRows μ X T)
    μ.real {ω | K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ) <
      ‖ordinarySum X ω - C ω‖} ≤ (d : ℝ) * Real.exp (-s) := by
  classical
  let T := orliczClipThreshold K γ a
  let C := sumVector (normalizedClippedRows μ X T)
  let b := K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a))))
  let R := centeredResidualRows μ X T
  let r := b / Real.sqrt (n : ℝ)
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hr : 0 ≤ r := by dsimp [r, b]; positivity
  have hsub : {ω | r < ‖ordinarySum X ω - C ω‖} ⊆ ⋃ j : Fin d, {ω | b ≤ |∑ i, R i ω j|} := by
    intro ω hω
    by_contra hn
    have ht : ∀ j, |∑ i, R i ω j| < b := by
      intro j
      exact lt_of_not_ge (fun hh => hn (Set.mem_iUnion.mpr ⟨j, hh⟩))
    have he : ordinarySum X ω - C ω = sumVector (normalizedResidualRows μ X T) ω := by
      rw [ordinarySum_eq_clipped_add_residual h (orliczClipThreshold_nonneg hK.le ha) ω]
      change C ω + _ - C ω = _
      abel
    have hnorm : ‖ordinarySum X ω - C ω‖ ≤ r := by
      rw [he, pi_norm_le_iff_of_nonneg hr]
      intro j
      simp only [sumVector, Finset.sum_apply, normalizedResidualRows, Pi.smul_apply,
        smul_eq_mul, ← Finset.mul_sum, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsq.le)]
      exact (mul_le_mul_of_nonneg_left (ht j).le (inv_nonneg.mpr hsq.le)).trans_eq (by
        dsimp [r]; rw [div_eq_mul_inv, mul_comm])
    exact (not_lt_of_ge hnorm) hω
  change μ.real {ω | r < ‖ordinarySum X ω - C ω‖} ≤ _
  calc
    _ ≤ μ.real (⋃ j : Fin d, {ω | b ≤ |∑ i, R i ω j|}) := measureReal_mono hsub
    _ ≤ ∑ j : Fin d, μ.real {ω | b ≤ |∑ i, R i ω j|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin d, Real.exp (-s) := Finset.sum_le_sum (fun j _ =>
      orliczCenteredResidualSum_tail (fun i ω => X i ω j) hK (fun i => hX i j)
        (h.independent.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)) hγ ha s)
    _ = _ := by simp

/-- The original and clipped Gaussian laws are realized on the same standard
Gaussian space with a residual factor whose row lengths are controlled by the
actual discarded second moments. -/
theorem orliczClipped_gaussianCoupling {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hK : 0 ≤ K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) (AT : Matrix (Fin d) (Fin d) ℝ)
    (hAT : AT * AT.transpose = covariance μ
      (sumVector (normalizedClippedRows μ X (orliczClipThreshold K γ a)))) :
    ∃ L R : Matrix (Fin d) (Fin (d + d)) ℝ,
      (standardGaussian (d + d)).map L.mulVec = gaussianLaw AT ∧
      (standardGaussian (d + d)).map (L + R).mulVec = h.gaussianTarget ∧
      ∀ j, (∑ k, R j k ^ 2) ≤ orliczResidualDeviation K a ^ 2 := by
  let T := orliczClipThreshold K γ a
  let C := sumVector (normalizedClippedRows μ X T)
  let V := sumVector (normalizedResidualRows μ X T)
  let Q := jointSecondMoment μ C V
  have hT := orliczClipThreshold_nonneg (γ := γ) hK ha
  have hcRow (i : Fin n) (j : Fin d) : MemLp (fun ω => normalizedClippedRows μ X T i ω j) 2 μ :=
    normalizedClippedRows_coordinate_memLp_two h.measurable h.independent hT i j
  have hvRaw (i : Fin n) (j : Fin d) : MemLp (fun ω => clipResidual T (X i ω j)) 2 μ :=
    (hX i j).clipResidual_memLp hγ ha
  have hvRow (i : Fin n) (j : Fin d) : MemLp (fun ω => normalizedResidualRows μ X T i ω j) 2 μ :=
    ((hvRaw i j).sub (memLp_const _)).const_mul (Real.sqrt (n : ℝ))⁻¹
  have hvRowMean (i : Fin n) (j : Fin d) : (∫ ω, normalizedResidualRows μ X T i ω j ∂μ) = 0 := by
    simp only [normalizedResidualRows, centeredResidualRows, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_sub ((hvRaw i j).integrable (by norm_num)) (integrable_const _)]
    simp
  have hVMean (j : Fin d) : (∫ ω, V ω j ∂μ) = 0 := integral_sumVector_coordinate_zero
    (fun i j => (hvRow i j).integrable (by norm_num)) hvRowMean j
  have hL2 (b : JointIndex d) : MemLp (fun ω => jointValue C V ω b) 2 μ := by
    cases b with
    | inl j => exact memLp_sumVector_coordinate hcRow j
    | inr j => exact memLp_sumVector_coordinate hvRow j
  have hMean (b : JointIndex d) : (∫ ω, jointValue C V ω b ∂μ) = 0 := by
    cases b with
    | inl j =>
      exact integral_sumVector_coordinate_zero (fun i j => (hcRow i j).integrable (by norm_num))
        (normalizedClippedRows_boundedHypotheses h.measurable h.independent hT).centered j
    | inr j => exact hVMean j
  have hQ : Q.PosSemidef := jointSecondMoment_posSemidef hL2
  have hBlockC : covarianceBlock11 Q = covariance μ C := jointSecondMoment_block11 μ C V hMean
  have hBlockV : covarianceBlock22 Q = covariance μ V := jointSecondMoment_block22 μ C V hMean
  have hSum : ordinarySum X = C + V := funext (ordinarySum_eq_clipped_add_residual h hT)
  have hRestore : restoredCovariance Q = correlation μ X := by
    change restoredCovariance Q = covariance μ (ordinarySum X)
    rw [hSum]
    exact jointSecondMoment_restoredCovariance C V hL2 hMean
  obtain ⟨L, R, _, _, _, hRR, hLlaw, hZlaw⟩ := jointRestoration_gaussianCoupling_exists Q hQ AT
    h.gaussianFactor (hAT.trans hBlockC.symm) (h.gaussianFactor_covariance.trans hRestore.symm)
  refine ⟨L, R, hLlaw, hZlaw, fun j => ?_⟩
  have hGram : (R * R.transpose) j j = covariance μ V j j := by rw [hRR, hBlockV]
  have hEq : covariance μ V j j = ∫ ω, V ω j ^ 2 ∂μ := by
    simp only [covariance, hVMean, zero_mul, sub_zero, pow_two]
  calc
    _ = (R * R.transpose) j j := by simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    _ = _ := hGram.trans hEq
    _ ≤ 4 * Real.exp 1 * K ^ 2 * Real.exp (-a) := orliczNormalizedResidual_meanSquare_le h hX hγ ha j
    _ = _ := (Real.sq_sqrt (by positivity)).symm

/-- Additive comparison transfers from the actual centered clipped array to the
original, with explicit sample and Gaussian displacements at tail exponent `s`. -/
theorem orlicz_clipping_reduction {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hK : 0 < K) (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (ha : 0 ≤ a) {s : ℝ} (hs : 0 ≤ s)
    (AT : Matrix (Fin d) (Fin d) ℝ) {B : ℝ}
    (hAT : AT * AT.transpose = covariance μ
      (sumVector (normalizedClippedRows μ X (orliczClipThreshold K γ a))))
    (hcompare : ∀ A : Rect d,
      rectangleError μ (sumVector (normalizedClippedRows μ X (orliczClipThreshold K γ a))) AT A ≤ B)
    (A : Rect d) :
    let r₁ := K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ)
    let r₂ := orliczResidualDeviation K a * Real.sqrt (2 * s)
    rectangleError μ (ordinarySum X) h.gaussianFactor A ≤ B +
      12 * Real.exp (3 / 2 : ℝ) * (r₁ + r₂) * Real.sqrt (dimensionLog d) +
      (d : ℝ) * Real.exp (-s) + (2 * (d : ℝ)) * Real.exp (-s) := by
  let T := orliczClipThreshold K γ a
  let C := sumVector (normalizedClippedRows μ X T)
  let r₁ := K * (s + 2 * ((n : ℝ) * (2 * Real.exp 1 * Real.exp (-a)))) / Real.sqrt (n : ℝ)
  let r₂ := orliczResidualDeviation K a * Real.sqrt (2 * s)
  let ν := standardGaussian (d + d)
  obtain ⟨L, R, hLlaw, hZlaw, hRows⟩ := orliczClipped_gaussianCoupling h hK.le hX hγ ha AT hAT
  let Z := (L + R).mulVec
  let ZT := L.mulVec
  have hDiag (j : Fin d) : (h.gaussianFactor * h.gaussianFactor.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal j]
  have hCompare (A : Rect d) : |μ.real (C ⁻¹' A.carrier) - ν.real (ZT ⁻¹' A.carrier)| ≤ B := by
    rw [probability_eq_gaussian_of_map_eq ν ZT (measurable_rectangular_mulVec L) AT hLlaw A]
    exact hcompare A
  have hBadW : μ.real {ω | r₁ < ‖ordinarySum X ω - C ω‖} ≤ (d : ℝ) * Real.exp (-s) :=
    orliczOrdinarySum_clipping_tail h hK hX hγ ha hs
  have hBadZ : ν.real {z | r₂ < ‖ZT z - Z z‖} ≤ (2 * (d : ℝ)) * Real.exp (-s) := by
    have hd (z : Vector (d + d)) : ZT z - Z z = -(R.mulVec z) := by
      dsimp [ZT, Z]
      rw [Matrix.add_mulVec]
      abel
    simp_rw [hd, norm_neg]
    exact standardGaussian_rectangular_norm_tail R (Real.sqrt_nonneg _) hs hRows
  have hnNat : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  have hn : (0 : ℝ) < n := by exact_mod_cast hnNat
  have hr : 0 < r₁ + r₂ := by
    have h₁ : 0 < r₁ := by dsimp [r₁]; positivity
    have h₂ : 0 ≤ r₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  exact rectangleError_le_of_two_couplings h.dimension μ ν (ordinarySum X) C Z ZT
    h.measurable_ordinarySum (measurable_rectangular_mulVec (L + R)) h.gaussianFactor hZlaw hDiag
    hr hCompare hBadW hBadZ A

end

end ModerateDeviations
