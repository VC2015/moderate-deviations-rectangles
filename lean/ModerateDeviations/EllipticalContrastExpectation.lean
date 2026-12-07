import ModerateDeviations.IntrinsicRetainedMoments
import ModerateDeviations.EllipticalMixture
import ModerateDeviations.MontgomerySmithPruss
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Expected raw relative contrast error for the elliptical observations in
Section 3.1, conditional on the cited iid elliptical comparison. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators ENNReal

noncomputable section

universe u

/-- The second-moment matrix of the uncentered sample, also the conditional
covariance of its raw Gaussian multiplier. -/
def rawSampleSecondMomentMatrix {n d : ℕ} (x : Fin n → Vector d) : Matrix (Fin d) (Fin d) ℝ :=
  covariance (multiplierLaw false false x) id

theorem rawSampleSecondMomentMatrix_apply {n d : ℕ} (x : Fin n → Vector d) (j k : Fin d) :
    rawSampleSecondMomentMatrix x j k = (∑ i, x i j * x i k) / (n : ℝ) := by
  unfold rawSampleSecondMomentMatrix
  rw [multiplierLaw_covariance]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, multiplierCoefficients, multiplierDenominator,
    Bool.false_eq_true, if_false, div_mul_div_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_div, multiplierResidual]

private def rawSquaredContrastIndex (d : ℕ) := Fintype.equivFin (Fin d × Fin d)

/-- The class of standardized squared coordinate, sum and difference
contrasts. A population contrast with zero variance contributes zero. -/
def rawSquaredContrastFeature {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin (Fintype.card (Fin d × Fin d))) (x : Vector d) : ℝ :=
  contrastMomentCoordinate R ((rawSquaredContrastIndex d).symm a) x ^ 2

theorem measurable_rawSquaredContrastFeature {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin (Fintype.card (Fin d × Fin d))) : Measurable (rawSquaredContrastFeature R a) := by
  apply Measurable.pow_const _ 2
  apply Measurable.div_const
  unfold sampleContrast
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).add (measurable_pi_apply _)
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- Maximum empirical discrepancy over the squared standardized contrasts,
with target mean one on nonzero population contrasts and zero otherwise. -/
def rawSquaredContrastDiscrepancy {n d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → Vector d) : ℝ :=
  ‖fun a : Fin (Fintype.card (Fin d × Fin d)) =>
    (n : ℝ)⁻¹ * (∑ i, rawSquaredContrastFeature R a (x i)) -
      if 0 < sampleContrastVariance R ((rawSquaredContrastIndex d).symm a) then 1 else 0‖

private theorem rawSquaredContrastDiscrepancy_le_iff {n d : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → Vector d) {δ : ℝ} (hδ : 0 ≤ δ) :
    rawSquaredContrastDiscrepancy R x ≤ δ ↔ ∀ v,
      |scalarSampleSecondMoment (fun i => contrastMomentCoordinate R v (x i)) -
        if 0 < sampleContrastVariance R v then 1 else 0| ≤ δ := by
  unfold rawSquaredContrastDiscrepancy
  rw [pi_norm_le_iff_of_nonneg hδ]
  constructor
  · intro h v
    simpa only [rawSquaredContrastFeature, Equiv.symm_apply_apply, scalarSampleSecondMoment,
      div_eq_mul_inv, mul_comm, Real.norm_eq_abs] using h (rawSquaredContrastIndex d v)
  · intro h a
    simpa only [rawSquaredContrastFeature, scalarSampleSecondMoment,
      div_eq_mul_inv, mul_comm, Real.norm_eq_abs] using h ((rawSquaredContrastIndex d).symm a)

private theorem rawSquaredContrast_scaled {n d : ℕ} (hn : n ≠ 0)
    (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → Vector d) (v : Fin d × Fin d)
    (hv : 0 < sampleContrastVariance R v) :
    scalarSampleSecondMoment (fun i => contrastMomentCoordinate R v (x i)) =
      sampleContrastVariance (rawSampleSecondMomentMatrix x) v / sampleContrastVariance R v := by
  unfold rawSampleSecondMomentMatrix
  rw [multiplierLaw_sampleContrastVariance hn]
  simp only [Bool.false_eq_true, if_false, sub_zero, scalarSampleSecondMoment, contrastMomentCoordinate,
    div_pow, Real.sq_sqrt hv.le, ← Finset.sum_div]
  ring

/-- Exact finite error characterization, with the separate vanishing test
required when a population contrast variance is zero. -/
theorem rawSquaredContrastDiscrepancy_le_iff_signedContrastError {n d : ℕ} (hn : n ≠ 0)
    (R : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → Vector d)
    (hR : ∀ v, 0 ≤ sampleContrastVariance R v) {δ : ℝ} (hδ : 0 ≤ δ) :
    SignedContrastError (rawSampleSecondMomentMatrix x) R δ ↔
      rawSquaredContrastDiscrepancy R x ≤ δ ∧
        ∀ v, sampleContrastVariance R v = 0 → sampleContrastVariance (rawSampleSecondMomentMatrix x) v = 0 := by
  rw [signedContrastError_iff_sampleContrastVariance, rawSquaredContrastDiscrepancy_le_iff R x hδ]
  have hPositive (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance R v) :
      (|scalarSampleSecondMoment (fun i => contrastMomentCoordinate R v (x i)) -
        if 0 < sampleContrastVariance R v then 1 else 0| ≤ δ) ↔
      |sampleContrastVariance (rawSampleSecondMomentMatrix x) v - sampleContrastVariance R v| ≤
        δ * sampleContrastVariance R v := by
    rw [if_pos hv, rawSquaredContrast_scaled hn R x v hv, div_sub_one hv.ne', abs_div, abs_of_pos hv]
    exact div_le_iff₀ hv
  have hZero (v : Fin d × Fin d) (hv : sampleContrastVariance R v = 0) :
      |scalarSampleSecondMoment (fun i => contrastMomentCoordinate R v (x i)) -
        if 0 < sampleContrastVariance R v then 1 else 0| = 0 := by
    simp [hv, contrastMomentCoordinate, scalarSampleSecondMoment]
  constructor
  · intro h
    constructor
    · intro v
      rcases (hR v).eq_or_lt with hv | hv
      · rw [hZero v hv.symm]
        exact hδ
      · exact (hPositive v hv).mpr (h v)
    · intro v hv
      simpa [hv] using h v
  · rintro ⟨h, hz⟩ v
    rcases (hR v).eq_or_lt with hv | hv
    · simp only [hv.symm, hz v hv.symm, sub_zero, abs_zero, mul_zero, le_refl]
    · exact (hPositive v hv).mp (h v)

section Observations

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

/-- On the original sample, the squared contrast discrepancy is the least
nonnegative feasible contrast error, including for singular covariance. -/
theorem Observations.ae_isLeast_rawSignedContrastError (h : Observations μ X) :
    ∀ᵐ ω ∂μ,
      IsLeast {δ : ℝ | 0 ≤ δ ∧ SignedContrastError (rawSampleSecondMomentMatrix (fun i => X i ω))
        (correlation μ X) δ} (rawSquaredContrastDiscrepancy (correlation μ X) (fun i => X i ω)) := by
  filter_upwards [h.ae_sampleContrast_eq_zero] with ω hZero
  let x := fun i => X i ω
  let R := correlation μ X
  let D := rawSquaredContrastDiscrepancy R x
  have hn : n ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize).ne'
  have hV (v : Fin d × Fin d) (hv : sampleContrastVariance R v = 0) :
      sampleContrastVariance (rawSampleSecondMomentMatrix x) v = 0 := by
    unfold rawSampleSecondMomentMatrix
    rw [multiplierLaw_sampleContrastVariance hn]
    simp [scalarSampleSecondMoment, x, hZero v hv]
  have hD : 0 ≤ D := norm_nonneg _
  refine ⟨⟨hD, (rawSquaredContrastDiscrepancy_le_iff_signedContrastError hn R x
    h.sampleContrastVariance_nonneg hD).mpr ⟨le_rfl, hV⟩⟩, ?_⟩
  rintro δ ⟨hδ, hS⟩
  exact ((rawSquaredContrastDiscrepancy_le_iff_signedContrastError hn R x
    h.sampleContrastVariance_nonneg hδ).mp hS).1

/-- The manuscript's infimum agrees almost surely with the finite
squared-contrast discrepancy. -/
theorem Observations.ae_rawSignedContrastError_sInf_eq (h : Observations μ X) :
    ∀ᵐ ω ∂μ,
      sInf {δ : ℝ | 0 ≤ δ ∧ SignedContrastError (rawSampleSecondMomentMatrix (fun i => X i ω))
        (correlation μ X) δ} = rawSquaredContrastDiscrepancy (correlation μ X) (fun i => X i ω) :=
  h.ae_isLeast_rawSignedContrastError.mono fun _ hLeast => hLeast.csInf_eq

omit [IsProbabilityMeasure μ] in
private theorem Observations.integrable_rawSquaredContrastFeature (h : Observations μ X)
    (a : Fin (Fintype.card (Fin d × Fin d))) (i : Fin n) :
    Integrable (fun ω => rawSquaredContrastFeature (correlation μ X) a (X i ω)) μ := by
  let v := (rawSquaredContrastIndex d).symm a
  let σ := Real.sqrt (sampleContrastVariance (correlation μ X) v)
  have hZ : MemLp (fun ω => sampleContrast v (X i ω) / σ) 2 μ := by
    simpa only [div_eq_mul_inv, mul_comm] using (h.sampleContrast_memLp v i).const_mul σ⁻¹
  exact (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ

theorem Observations.integrable_rawSquaredContrastDiscrepancy (h : Observations μ X) :
    Integrable (fun ω => rawSquaredContrastDiscrepancy (correlation μ X) (fun i => X i ω)) μ := by
  let R := correlation μ X
  let F (a : Fin (Fintype.card (Fin d × Fin d))) (ω : Ω) :=
    (n : ℝ)⁻¹ * (∑ i, rawSquaredContrastFeature R a (X i ω)) -
      if 0 < sampleContrastVariance R ((rawSquaredContrastIndex d).symm a) then 1 else 0
  have hF (a : Fin (Fintype.card (Fin d × Fin d))) : Integrable (F a) μ :=
    ((integrable_finset_sum _ (fun i _ => h.integrable_rawSquaredContrastFeature a i)).const_mul _).sub
      (integrable_const _)
  have hMeas : Measurable (fun ω a => F a ω) := measurable_pi_iff.mpr (fun a =>
    ((Finset.measurable_sum _ (fun i _ => (measurable_rawSquaredContrastFeature R a).comp
      (h.measurable i))).const_mul _).sub_const _)
  change Integrable (fun ω => ‖fun a => F a ω‖) μ
  apply (integrable_finset_sum Finset.univ (fun a _ => (hF a).norm)).mono' hMeas.norm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => norm_nonneg (F a ω))).mpr
  intro a
  exact Finset.single_le_sum (fun b _ => norm_nonneg (F b ω)) (Finset.mem_univ a)

private theorem Observations.integral_rawSquaredContrastFeature_mixture (h : Observations μ X)
    (a : Fin (Fintype.card (Fin d × Fin d))) :
    (∫ x, rawSquaredContrastFeature (correlation μ X) a x ∂h.contrastMomentMixture) =
      if 0 < sampleContrastVariance (correlation μ X) ((rawSquaredContrastIndex d).symm a) then 1 else 0 := by
  let R := correlation μ X
  let v := (rawSquaredContrastIndex d).symm a
  let F := rawSquaredContrastFeature R a
  have hF : Measurable F := measurable_rawSquaredContrastFeature R a
  have hRow (i : Fin n) : Integrable F (μ.map (X i)) :=
    (integrable_map_measure hF.aestronglyMeasurable (h.measurable i).aemeasurable).mpr
      (h.integrable_rawSquaredContrastFeature a i)
  change (∫ x, F x ∂equalWeightMixture (fun i => μ.map (X i))) = _
  rw [integral_equalWeightMixture _ hRow]
  simp_rw [integral_map (h.measurable _).aemeasurable hF.aestronglyMeasurable]
  rcases (h.sampleContrastVariance_nonneg v).eq_or_lt with hZero | hPos
  · simp [F, R, v, ← hZero, rawSquaredContrastFeature, contrastMomentCoordinate]
  · rw [if_pos hPos]
    change (n : ℝ)⁻¹ * (∑ i, ∫ ω, (sampleContrast v (X i ω) /
      Real.sqrt (sampleContrastVariance (correlation μ X) v)) ^ 2 ∂μ) = 1
    simp only [div_pow, Real.sq_sqrt hPos.le, integral_div, ← Finset.sum_div, ← mul_div_assoc]
    rw [← div_eq_inv_mul, ← h.sampleContrastVariance_eq v, div_self hPos.ne']

private theorem Observations.rawSquaredContrastDiscrepancy_eq (h : Observations μ X) (x : Fin n → Vector d) :
    rawSquaredContrastDiscrepancy (correlation μ X) x =
      empiricalClassDiscrepancy h.contrastMomentMixture (rawSquaredContrastFeature (correlation μ X)) x := by
  unfold rawSquaredContrastDiscrepancy empiricalClassDiscrepancy
  simp_rw [h.integral_rawSquaredContrastFeature_mixture]

/-- The proved Montgomery–Smith–Pruss comparison transfers the expected raw
squared-contrast discrepancy from the actual iid mixture. -/
theorem Observations.integral_rawSquaredContrastDiscrepancy_mixture_le
    (h : Observations μ X) {C : ℝ} (hMSP : MontgomerySmithPrussInput.{u, 0} C) :
    (∫ ω, rawSquaredContrastDiscrepancy (correlation μ X) (fun i => X i ω) ∂μ) ≤
      C ^ 2 * ∫ y, rawSquaredContrastDiscrepancy (correlation μ X) y ∂copyMeasure n h.contrastMomentMixture := by
  letI : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize).ne'⟩
  simp_rw [h.rawSquaredContrastDiscrepancy_eq]
  exact integral_empiricalClassDiscrepancy_mixture_le h.measurable h.independent
    (rawSquaredContrastFeature (correlation μ X)) (measurable_rawSquaredContrastFeature _)
    h.integrable_rawSquaredContrastFeature hMSP

end Observations


/-- Uniform surface probability on the Euclidean unit sphere, represented
in the manuscript's coordinate vector space. -/
def ellipticalUnitSphereLaw (m : ℕ) : Measure (Vector m) :=
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
  (σ Set.univ)⁻¹ • σ.map (fun θ => (WithLp.equiv 2 (Vector m)) θ.val)

/-- The iid raw squared-contrast expectation bound from Chernozhukov and
Koike, Appendix F, stated on the common shape and spherical direction law. -/
def IidEllipticalRawContrastInput (D : ℝ) : Prop :=
  ∀ {n m d : ℕ} [NeZero n], 0 < m → 0 < d →
    ∀ (A : Matrix (Fin d) (Fin m) ℝ) (P : Measure ℝ) (Q : Measure (Vector m))
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    (∀ j, (A * A.transpose) j j = 1) → Q = ellipticalUnitSphereLaw m →
    (∀ᵐ r ∂P, 0 ≤ r) → Integrable (fun r : ℝ => r ^ 2) P →
    (∫ r, r ^ 2 ∂P) = (m : ℝ) → Integrable (fun r : ℝ => r ^ 4) P →
    let κ := (∫ r, r ^ 4 ∂P) / (m : ℝ)^2
    let s := standardizedSignedContrastWidth A
    (∫ y, rawSquaredContrastDiscrepancy (A * A.transpose) y ∂copyMeasure n ((P.prod Q).map (ellipticalRow A))) ≤
      D * (1 + s)^2 * Real.sqrt (κ / (n : ℝ))

/-- Under the radial normalization and spherical second moments, the
aggregate covariance of the actual observations is the shape Gram matrix. -/
theorem Observations.elliptical_correlation_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (hm : 0 < m) (A : Matrix (Fin d) (Fin m) ℝ)
    (P : Fin n → Measure ℝ) (Q : Measure (Vector m)) [∀ i, IsProbabilityMeasure (P i)]
    [IsProbabilityMeasure Q] (hRows : ∀ i, μ.map (X i) = ((P i).prod Q).map (ellipticalRow A))
    (hP : ∀ i, Integrable (fun r : ℝ => r ^ 2) (P i))
    (hNorm : (n : ℝ)⁻¹ * (∑ i, ∫ r : ℝ, r ^ 2 ∂P i) = (m : ℝ))
    (hQ : ∀ i l : Fin m, Integrable (fun θ : Vector m => θ i * θ l) Q)
    (hMom : ∀ i l : Fin m,
      (∫ θ : Vector m, θ i * θ l ∂Q) = if i = l then (m : ℝ)⁻¹ else 0) :
    correlation μ X = A * A.transpose := by
  letI : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize).ne'⟩
  ext j k
  have hMeas : Measurable (fun z : Vector d => z j * z k) :=
    (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hInt (i : Fin n) : Integrable (fun z : Vector d => z j * z k) (μ.map (X i)) :=
    (integrable_map_measure hMeas.aestronglyMeasurable (h.measurable i).aemeasurable).mpr
      ((h.squareIntegrable i j).integrable_mul (h.squareIntegrable i k))
  calc
    _ = (∫ z, z j * z k ∂equalWeightMixture (fun i => μ.map (X i))) := by
      rw [h.correlation_apply, integral_equalWeightMixture _ hInt]
      simp_rw [integral_map (h.measurable _).aemeasurable hMeas.aestronglyMeasurable]
      ring
    _ = _ := by
      simp_rw [hRows]
      exact ellipticalMixture_integral_coordinate_product hm A P Q hP hNorm hQ hMom j k

/-- The actual independent elliptical observations satisfy the printed
expected raw relative contrast rate under the cited iid bound. -/
theorem elliptical_rawContrast_expectation_of_iid {D : ℝ} (hD : 0 < D)
    (hIID : IidEllipticalRawContrastInput D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n m d : ℕ} {X : Fin n → Ω → Vector d}, Observations μ X → 0 < m →
        ∀ (A : Matrix (Fin d) (Fin m) ℝ) (P : Fin n → Measure ℝ) (Q : Measure (Vector m))
          [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q],
        (∀ i, μ.map (X i) = ((P i).prod Q).map (ellipticalRow A)) →
        Q = ellipticalUnitSphereLaw m → (∀ i, ∀ᵐ r ∂P i, 0 ≤ r) →
        (∀ i, Integrable (fun r : ℝ => r ^ 2) (P i)) →
        ((n : ℝ)⁻¹ * (∑ i, ∫ r : ℝ, r ^ 2 ∂P i) = (m : ℝ)) →
        (∀ i, Integrable (fun r : ℝ => r ^ 4) (P i)) →
        (∀ i l : Fin m, Integrable (fun θ : Vector m => θ i * θ l) Q) →
        (∀ i l : Fin m, (∫ θ : Vector m, θ i * θ l ∂Q) = if i = l then (m : ℝ)⁻¹ else 0) →
        let κ := (∑ i, ∫ r : ℝ, r ^ 4 ∂P i) / ((n : ℝ) * (m : ℝ)^2)
        let s := standardizedSignedContrastWidth A
        (∫ ω, sInf {δ : ℝ | 0 ≤ δ ∧ SignedContrastError
            (rawSampleSecondMomentMatrix (fun i => X i ω)) (correlation μ X) δ} ∂μ) ≤
          C * (1 + s)^2 * Real.sqrt (κ / (n : ℝ)) := by
  obtain ⟨M, hMSP⟩ := montgomerySmithPrussComparison.{u, 0}
  refine ⟨M^2 * D, mul_pos (sq_pos_of_pos (zero_lt_one.trans_le hMSP.1)) hD, ?_⟩
  intro Ω _ μ _ n m d X h hm A P Q _ _ hRows hSphere hNonneg hP hNorm hFourth hQ hMom
  rw [integral_congr_ae h.ae_rawSignedContrastError_sInf_eq]
  letI : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize).ne'⟩
  let ρ := equalWeightMixture P
  letI : IsProbabilityMeasure ρ := instIsProbabilityMeasureEqualWeightMixture P
  have hR := h.elliptical_correlation_eq hm A P Q hRows hP hNorm hQ hMom
  have hDiag (j : Fin d) : (A * A.transpose) j j = 1 := by rw [← hR, h.correlation_diagonal]
  have hMix : h.contrastMomentMixture = (ρ.prod Q).map (ellipticalRow A) := by
    unfold Observations.contrastMomentMixture
    simp_rw [hRows]
    exact equalWeightMixture_ellipticalRow A P Q
  have hρNonneg : ∀ᵐ r ∂ρ, 0 ≤ r := by
    rw [ae_iff]
    change equalWeightMixture P _ = 0
    rw [equalWeightMixture_apply]
    simp_rw [ae_iff] at hNonneg
    simp only [hNonneg, Finset.sum_const_zero, mul_zero]
  have hρInt {k : ℕ} (hk : ∀ i, Integrable (fun r : ℝ => r ^ k) (P i)) :
      Integrable (fun r : ℝ => r ^ k) ρ := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    exact integrable_finset_sum_measure.mpr fun i _ => hk i
  have hρNorm : (∫ r : ℝ, r ^ 2 ∂ρ) = (m : ℝ) := (integral_equalWeightMixture P hP).trans hNorm
  have hIid := hIID (n := n) hm h.dimension A ρ Q hDiag hSphere hρNonneg (hρInt hP) hρNorm (hρInt hFourth)
  have hTransfer := h.integral_rawSquaredContrastDiscrepancy_mixture_le hMSP
  rw [hMix, hR] at hTransfer
  rw [ellipticalMixture_normalized_radial_fourth_moment P hFourth] at hIid
  rw [hR]
  exact hTransfer.trans ((mul_le_mul_of_nonneg_left hIid (sq_nonneg M)).trans_eq (by ring))

end

end ModerateDeviations
