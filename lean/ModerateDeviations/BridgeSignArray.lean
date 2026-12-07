import ModerateDeviations.Additive
import ModerateDeviations.BridgeMoments
import ModerateDeviations.GaussianCopyLaw

/-! The signed observation array on the product of the sample and sign spaces. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators ENNReal

noncomputable section

private theorem independent_product_rows {ι Ω E V W : Type*}
    [Countable ι] [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν]
    {Y : ι → Ω → V} {Z : ι → E → W} (hY : ∀ i, Measurable (Y i))
    (hZ : ∀ i, Measurable (Z i)) (hiY : iIndepFun Y μ) (hiZ : iIndepFun Z ν) :
    iIndepFun (fun i (z : Ω × E) => (Y i z.1, Z i z.2)) (μ.prod ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s S hS
  let row (i : ι) (z : Ω × E) := (Y i z.1, Z i z.2)
  let f (i : ι) (y : V) := (ν.map (Z i)) (Prod.mk y ⁻¹' (if i ∈ s then S i else Set.univ))
  have hrow (i : ι) : Measurable (row i) :=
    ((hY i).comp measurable_fst).prodMk ((hZ i).comp measurable_snd)
  have hf (i : ι) : Measurable (f i) := by
    dsimp [f]
    apply measurable_measure_prodMk_left
    split_ifs with hi
    · exact hS i hi
    · exact MeasurableSet.univ
  have hsection (ω : Ω) :
      ν (Prod.mk ω ⁻¹' (⋂ i ∈ s, row i ⁻¹' S i)) = ∏ i ∈ s, f i (Y i ω) := by
    rw [show Prod.mk ω ⁻¹' (⋂ i ∈ s, row i ⁻¹' S i) =
      ⋂ i ∈ s, Z i ⁻¹' (Prod.mk (Y i ω) ⁻¹' S i) from by
        ext e
        simp [row]]
    rw [hiZ.measure_inter_preimage_eq_mul s
      (fun i hi => measurable_prodMk_left (hS i hi))]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [f, if_pos hi, Measure.map_apply (hZ i) (measurable_prodMk_left (hS i hi))]
  change (μ.prod ν) (⋂ i ∈ s, row i ⁻¹' S i) = ∏ i ∈ s, (μ.prod ν) (row i ⁻¹' S i)
  rw [Measure.prod_apply (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun hi => hrow i (hS i hi)), lintegral_congr hsection]
  have hFactor : (∫⁻ ω, ∏ i ∈ s, f i (Y i ω) ∂μ) =
      ∏ i ∈ s, ∫⁻ ω, f i (Y i ω) ∂μ :=
    lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i => f i ∘ Y i)
      (hiY.comp f hf) (fun i => (hf i).comp (hY i))
  rw [hFactor]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Measure.prod_apply (hrow i (hS i hi))]
  apply lintegral_congr
  intro ω
  simp only [Function.comp_apply, f, if_pos hi,
    Measure.map_apply (hZ i) (measurable_prodMk_left (hS i hi))]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {m n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Y : Fin n → Ω → Vector d}

private theorem measurable_signColumn (i : Fin n) :
    Measurable (fun e : Fin m → Vector n => fun r => e r i) :=
  measurable_pi_iff.mpr (fun r => (measurable_pi_apply i).comp (measurable_pi_apply r))

private theorem independent_signColumns :
    iIndepFun (fun i : Fin n => fun (e : Fin m → Vector n) (r : Fin m) => e r i)
      (bridgeSignLaw m n) := by
  let X (i : Fin n) (e : Vector n) : Vector 1 := fun _ => e i
  have hmeas (i : Fin n) : Measurable (X i) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply i)
  have hind : iIndepFun X (copyMeasure n rademacherLaw) :=
    (iIndepFun_copy_eval n rademacherLaw).comp (fun _ x (_ : Fin 1) => x)
      (fun _ => measurable_pi_iff.mpr (fun _ => measurable_id))
  have h := (independent_copyArray (k := m) hmeas hind).comp
    (fun _ (x : Vector (m * 1)) (r : Fin m) => x (finProdFinEquiv (r, 0)))
    (fun _ => measurable_pi_iff.mpr (fun r => measurable_pi_apply (finProdFinEquiv (r, 0))))
  change iIndepFun (fun i e r => copyArray X i e (finProdFinEquiv (r, 0)))
    (copyMeasure m (copyMeasure n rademacherLaw)) at h
  simpa only [copyArray_apply, X] using h

private theorem ae_abs_rademacherLaw : ∀ᵐ x ∂rademacherLaw, |x| = 1 := by
  rw [rademacherLaw, ae_add_measure_iff]
  constructor <;> apply Measure.ae_smul_measure <;> simp [ae_dirac_eq]

private theorem ae_abs_bridgeSignEval (r : Fin m) (i : Fin n) :
    ∀ᵐ e ∂bridgeSignLaw m n, |e r i| = 1 := by
  have hMeas : Measurable (fun e : Fin m → Vector n => e r i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply r)
  apply ae_of_ae_map (f := fun e : Fin m → Vector n => e r i) (p := fun x => |x| = 1)
    hMeas.aemeasurable
  rw [map_bridgeSignEval]
  exact ae_abs_rademacherLaw

private def signedBlockRow (y : Vector d) (e : Vector m) : Vector (m * d) :=
  fun a => y (blockIndex.symm a).2 * e (blockIndex.symm a).1

private theorem measurable_signedBlockRow :
    Measurable (fun z : Vector d × Vector m => signedBlockRow z.1 z.2) :=
  measurable_pi_iff.mpr (fun a =>
    ((measurable_pi_apply (blockIndex.symm a).2).comp measurable_fst).mul
      ((measurable_pi_apply (blockIndex.symm a).1).comp measurable_snd))

/-- The unnormalized signed row, with one block per replicate and the observed row shared
across all blocks. `ordinarySum` supplies the normalization by the square root of `n`. -/
def bridgeSignedArray (Y : Fin n → Ω → Vector d) (i : Fin n)
    (z : Ω × (Fin m → Vector n)) : Vector (m * d) :=
  signedBlockRow (Y i z.1) (fun r => z.2 r i)

omit [MeasurableSpace Ω] in
@[simp] theorem bridgeSignedArray_apply (Y : Fin n → Ω → Vector d) (i : Fin n)
    (z : Ω × (Fin m → Vector n)) (r : Fin m) (j : Fin d) :
    bridgeSignedArray Y i z (blockIndex (r, j)) = Y i z.1 j * z.2 r i := by
  simp [bridgeSignedArray, signedBlockRow]

theorem measurable_bridgeSignedArray (hY : ∀ i, Measurable (Y i)) (i : Fin n) :
    Measurable (bridgeSignedArray (m := m) Y i) :=
  measurable_signedBlockRow.comp
    (((hY i).comp measurable_fst).prodMk ((measurable_signColumn i).comp measurable_snd))

theorem independent_bridgeSignedArray (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ) :
    iIndepFun (bridgeSignedArray (m := m) Y) (μ.prod (bridgeSignLaw m n)) :=
  (independent_product_rows hY measurable_signColumn hInd independent_signColumns).comp
    (fun _ z => signedBlockRow z.1 z.2) (fun _ => measurable_signedBlockRow)

theorem bridgeSignedArray_centered (i : Fin n) (r : Fin m) (j : Fin d) :
    ∫ z, bridgeSignedArray Y i z (blockIndex (r, j)) ∂μ.prod (bridgeSignLaw m n) = 0 := by
  simp_rw [bridgeSignedArray_apply]
  rw [integral_prod_mul (fun ω => Y i ω j) (fun e : Fin m → Vector n => e r i)]
  change _ * (∫ e : Fin m → Vector n, id (e r i) ∂bridgeSignLaw m n) = 0
  rw [integral_bridgeSignEval r i id measurable_id]
  norm_num

theorem bridgeSignedArray_cross (i : Fin n) (r s : Fin m) (j k : Fin d) :
    (∫ z, bridgeSignedArray Y i z (blockIndex (r, j)) *
      bridgeSignedArray Y i z (blockIndex (s, k)) ∂μ.prod (bridgeSignLaw m n)) =
      if r = s then (∫ ω, Y i ω j * Y i ω k ∂μ) else 0 := by
  have hmul (z : Ω × (Fin m → Vector n)) :
      bridgeSignedArray Y i z (blockIndex (r, j)) * bridgeSignedArray Y i z (blockIndex (s, k)) =
        (Y i z.1 j * Y i z.1 k) * (z.2 r i * z.2 s i) := by
    simp only [bridgeSignedArray_apply]
    ac_rfl
  simp_rw [hmul]
  rw [integral_prod_mul (fun ω => Y i ω j * Y i ω k) (fun e : Fin m → Vector n => e r i * e s i),
    integral_bridgeSignEval_mul]
  split_ifs <;> simp

theorem ae_norm_bridgeSignedArray_le {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B) (i : Fin n) :
    ∀ᵐ z ∂μ.prod (bridgeSignLaw m n), ‖bridgeSignedArray Y i z‖ ≤ B := by
  have hData : ∀ᵐ z : Ω × (Fin m → Vector n) ∂μ.prod (bridgeSignLaw m n), ‖Y i z.1‖ ≤ B := by
    apply ae_of_ae_map (f := Prod.fst) (p := fun ω => ‖Y i ω‖ ≤ B) measurable_fst.aemeasurable
    simpa using hBound i
  have hSign (r : Fin m) :
      ∀ᵐ z : Ω × (Fin m → Vector n) ∂μ.prod (bridgeSignLaw m n), |z.2 r i| = 1 := by
    apply ae_of_ae_map (f := Prod.snd) (p := fun e : Fin m → Vector n => |e r i| = 1)
      measurable_snd.aemeasurable
    simpa using ae_abs_bridgeSignEval r i
  filter_upwards [hData, ae_all_iff.mpr hSign] with z hz he
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro a
  obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := m) (d := d)).surjective a
  rw [bridgeSignedArray_apply, Real.norm_eq_abs, abs_mul, he r, mul_one, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans hz

/-- Unit aggregate second moments suffice because the independent signs center the rows. -/
theorem observations_bridgeSignedArray (hm : 0 < m) (hn : 2 ≤ n) (hd : 0 < d)
    (hY : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y μ)
    (hVar : ∀ j, (1 / (n : ℝ)) * (∑ i, ∫ ω, Y i ω j ^ 2 ∂μ) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B) :
    Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y) := by
  refine ⟨hn, Nat.mul_pos hm hd, measurable_bridgeSignedArray hY,
    independent_bridgeSignedArray hY hInd, ?_, ?_, ?_⟩
  · intro i a
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := m) (d := d)).surjective a
    exact bridgeSignedArray_centered i r j
  · intro i a
    exact MemLp.of_bound (((measurable_pi_apply a).comp
      (measurable_bridgeSignedArray hY i)).aestronglyMeasurable) B
      ((ae_norm_bridgeSignedArray_le hB hBound i).mono fun _ h => (norm_le_pi_norm _ _).trans h)
  · intro a
    obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := m) (d := d)).surjective a
    simpa only [pow_two, bridgeSignedArray_cross, if_pos rfl] using hVar j

/-- The aggregate second-moment matrix before centering the data by the signs. -/
def bridgeSecondMoment (μ : Measure Ω) (Y : Fin n → Ω → Vector d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun j k => (1 / (n : ℝ)) * (∑ i, ∫ ω, Y i ω j * Y i ω k ∂μ)

theorem correlation_bridgeSignedArray
    (h : Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y))
    (a b : Fin m × Fin d) :
    correlation (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y) (blockIndex a) (blockIndex b) =
      blockDiagonal m (bridgeSecondMoment μ Y) a b := by
  rcases a with ⟨r, j⟩
  rcases b with ⟨s, k⟩
  rw [h.correlation_apply]
  simp only [bridgeSignedArray_cross, blockDiagonal, bridgeSecondMoment, Prod.fst, Prod.snd]
  split_ifs <;> simp

theorem bridgeSecondMoment_eq_correlation (h : Observations μ Y) :
    bridgeSecondMoment μ Y = correlation μ Y := by
  ext j k
  exact (h.correlation_apply j k).symm

omit [MeasurableSpace Ω] in
theorem ordinarySum_bridgeSignedArray_apply (Y : Fin n → Ω → Vector d)
    (z : Ω × (Fin m → Vector n)) (r : Fin m) (j : Fin d) :
    ordinarySum (bridgeSignedArray Y) z (blockIndex (r, j)) =
      multiplierDraw false false (fun i => Y i z.1) (z.2 r) j := by
  rw [← sum_bridgeSignRow_eq_draw]
  simp only [ordinarySum, normalizedObservationSum, sumVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    bridgeSignedArray_apply, bridgeSignRow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]

omit [IsProbabilityMeasure μ] in
theorem sharedRademacherNoExitProbability_eq_signedArray (Y : Fin n → Ω → Vector d)
    (A : ClosedRectangle d) :
    sharedRademacherNoExitProbability m μ Y A.carrier =
      (μ.prod (bridgeSignLaw m n)).real
        (ordinarySum (bridgeSignedArray Y) ⁻¹' (copyRectangle (k := m) A).carrier) := by
  unfold sharedRademacherNoExitProbability sharedSampleNoExitProbability bridgeSignLaw
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_setOf_eq, mem_copyRectangle]
  have hblock (r : Fin m) : (fun j : Fin d =>
      ordinarySum (bridgeSignedArray Y) z (finProdFinEquiv (r, j))) =
      multiplierDraw false false (fun i => Y i z.1) (z.2 r) := by
    funext j
    exact ordinarySum_bridgeSignedArray_apply Y z r j
  simp only [hblock]

theorem gaussianTarget_bridgeSignedArray
    (h : Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = bridgeSecondMoment μ Y) :
    h.gaussianTarget = gaussianLaw (gaussianBlockFactor m F) := by
  change gaussianLaw h.gaussianFactor = _
  apply gaussianLaw_eq_of_factor_covariance
  rw [h.gaussianFactor_covariance]
  ext a b
  obtain ⟨a, rfl⟩ := (blockIndex (k := m) (d := d)).surjective a
  obtain ⟨b, rfl⟩ := (blockIndex (k := m) (d := d)).surjective b
  rw [gaussianBlockFactor_gram_apply, hF]
  exact correlation_bridgeSignedArray h a b

theorem gaussianWidth_bridgeSignedArray_le (hm : 0 < m)
    (h : Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y))
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = bridgeSecondMoment μ Y) :
    h.gaussianWidth ≤ gaussianMaximumMean F + Real.sqrt (2 * Real.log (m : ℝ)) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hDiag (j : Fin d) : (F * F.transpose) j j = 1 := by
    let r : Fin m := ⟨0, hm⟩
    rw [hF, ← h.correlation_diagonal (blockIndex (r, j)), correlation_bridgeSignedArray h]
    simp [blockDiagonal]
  change gaussianMaximumMean h.gaussianFactor ≤ _
  unfold gaussianMaximumMean
  rw [show gaussianLaw h.gaussianFactor = gaussianLaw (gaussianBlockFactor m F) from
    gaussianTarget_bridgeSignedArray h F hF]
  exact gaussianMaximumMean_blockFactor_le F hDiag

/-- The unconditional bounded rectangle CLT for the shared-data signed draws in Appendix E. -/
theorem sharedRademacherNoExitProbability_additive (hm : 0 < m)
    (h : Observations (μ.prod (bridgeSignLaw m n)) (bridgeSignedArray Y))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : F * F.transpose = bridgeSecondMoment μ Y)
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ Y A.carrier -
      (1 - gaussianExitProbability (gaussianLaw F) A) ^ m| ≤
      intrinsicUniversalConstant *
        ((B * (gaussianMaximumMean F + Real.sqrt (2 * Real.log (m : ℝ))) *
          dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n)) := by
  let Q := copyRectangle (k := m) A
  have hCLT := (rectangleError_le_rectangleDistance _ (ordinarySum (bridgeSignedArray Y))
    h.gaussianFactor Q.toRect).trans
    (boundedOrdinary_rectangleDistance h (ae_norm_bridgeSignedArray_le hB hBound))
  change |(μ.prod (bridgeSignLaw m n)).real (ordinarySum (bridgeSignedArray Y) ⁻¹' Q.carrier) -
    h.gaussianTarget.real Q.carrier| ≤ _ at hCLT
  rw [← sharedRademacherNoExitProbability_eq_signedArray Y A,
    gaussianTarget_bridgeSignedArray h F hF, gaussianBlockFactor_survival] at hCLT
  exact hCLT.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (gaussianWidth_bridgeSignedArray_le hm h F hF) hB)
        (zero_le_one.trans (log_exp_mul_nat_ge_one h.dimension))) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) intrinsicUniversalConstant_pos.le)

/-- The population comparison for the bounded observations of Theorem 3.2. -/
theorem sharedRademacherNoExitProbability_additive_of_bounded (hm : 0 < m)
    (h : Observations μ Y) {B : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B)
    (A : ClosedRectangle d) :
    |sharedRademacherNoExitProbability m μ Y A.carrier -
      (1 - gaussianExitProbability h.gaussianTarget A) ^ m| ≤
      intrinsicUniversalConstant *
        ((B * (h.gaussianWidth + Real.sqrt (2 * Real.log (m : ℝ))) *
          dimensionLog (m * d) / Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n)) := by
  have hB := zero_le_one.trans (boundedEnvelope_one_le h hBound)
  exact sharedRademacherNoExitProbability_additive hm
    (observations_bridgeSignedArray hm h.sampleSize h.dimension h.measurable h.independent
      h.aggregateVariance hB hBound) hB hBound h.gaussianFactor
    (h.gaussianFactor_covariance.trans (bridgeSecondMoment_eq_correlation h).symm) A

end

end ModerateDeviations
