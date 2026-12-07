import ModerateDeviations.HeterogeneousReplacementAveraged
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mixed product laws in the heterogeneous replacement

The `k`th product law uses the matched Gaussian in rows before `k`
and the original marginal in the other rows. Two neighboring products
have exactly the same law on the retained rows. Splitting out their
single differing row gives the adjacent expectation comparisons.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators

/-- A marginal in the product after its first `k` replacements. -/
def mixedRowMarginal {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin n → Measure V) (k : ℕ) (j : Fin n) : Measure V :=
  if j.val < k then G j else P j

instance isProbabilityMeasure_mixedRowMarginal {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin n → Measure V) [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (G j)]
    (k : ℕ) (j : Fin n) : IsProbabilityMeasure (mixedRowMarginal P G k j) := by
  unfold mixedRowMarginal
  split <;> infer_instance

/-- The product law after its first `k` replacements. -/
def mixedRowProduct {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin n → Measure V) (k : ℕ) : Measure (Fin n → V) :=
  Measure.pi (mixedRowMarginal P G k)

/-- The common retained product at the step replacing row `i`. -/
def mixedRetainedProduct {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin (n + 1) → Measure V) (i : Fin (n + 1)) : Measure (Fin n → V) :=
  Measure.pi (fun j => mixedRowMarginal P G i.val (i.succAbove j))

instance isProbabilityMeasure_mixedRetainedProduct {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin (n + 1) → Measure V) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (G j)] (i : Fin (n + 1)) :
    IsProbabilityMeasure (mixedRetainedProduct P G i) := by
  unfold mixedRetainedProduct
  infer_instance

@[simp] theorem mixedRowProduct_zero {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin n → Measure V) : mixedRowProduct P G 0 = Measure.pi P := rfl

@[simp] theorem mixedRowProduct_all {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin n → Measure V) : mixedRowProduct P G n = Measure.pi G := by
  unfold mixedRowProduct
  congr 1
  funext j
  simp [mixedRowMarginal, j.isLt]

/-- Two adjacent mixed products agree on every marginal except the replaced row. -/
theorem mixedRowMarginal_succ_eq_of_ne {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin n → Measure V) {i j : Fin n} (hji : j ≠ i) :
    mixedRowMarginal P G (i.val + 1) j = mixedRowMarginal P G i.val j := by
  have hVal : j.val ≠ i.val := fun h => hji (Fin.ext h)
  have hSame : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp only [mixedRowMarginal, hSame]

/-- Split a row array into its retained rows and its incoming row. -/
def replacementRowSplit {n : ℕ} (V : Type*) [MeasurableSpace V] (i : Fin (n + 1)) :
    (Fin (n + 1) → V) ≃ᵐ (Fin n → V) × V :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => V) i).trans MeasurableEquiv.prodComm

/-- The inverse split inserts the distinguished row in its original position. -/
theorem replacementRowSplit_symm_apply {n : ℕ} {V : Type*} [MeasurableSpace V]
    (i : Fin (n + 1)) (v : (Fin n → V) × V) :
    (replacementRowSplit V i).symm v = i.insertNth v.2 v.1 := rfl

private theorem measurePreserving_replacementRowSplit {n : ℕ} {V : Type*} [MeasurableSpace V]
    (w : Fin (n + 1) → Measure V) [∀ j, IsProbabilityMeasure (w j)] (i : Fin (n + 1)) :
    MeasurePreserving (replacementRowSplit V i) (Measure.pi w)
      ((Measure.pi fun j => w (i.succAbove j)).prod (w i)) := by
  exact (Measure.measurePreserving_swap (μ := w i)
    (ν := Measure.pi fun j => w (i.succAbove j))).comp (measurePreserving_piFinSuccAbove w i)

/-- Immediately before replacement, the split product has the original incoming row. -/
theorem measurePreserving_mixedRowProduct_before {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin (n + 1) → Measure V) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (G j)] (i : Fin (n + 1)) :
    MeasurePreserving (replacementRowSplit V i) (mixedRowProduct P G i.val)
      ((mixedRetainedProduct P G i).prod (P i)) := by
  have h := measurePreserving_replacementRowSplit (mixedRowMarginal P G i.val) i
  simpa [mixedRowProduct, mixedRetainedProduct, mixedRowMarginal] using h

/-- Immediately after replacement, the same retained product is paired with
its matched Gaussian incoming row. -/
theorem measurePreserving_mixedRowProduct_after {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin (n + 1) → Measure V) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (G j)] (i : Fin (n + 1)) :
    MeasurePreserving (replacementRowSplit V i) (mixedRowProduct P G (i.val + 1))
      ((mixedRetainedProduct P G i).prod (G i)) := by
  have h := measurePreserving_replacementRowSplit (mixedRowMarginal P G (i.val + 1)) i
  have hRetained : (fun j : Fin n => mixedRowMarginal P G (i.val + 1) (i.succAbove j)) =
      (fun j => mixedRowMarginal P G i.val (i.succAbove j)) :=
    funext fun j => mixedRowMarginal_succ_eq_of_ne P G (i.succAbove_ne j)
  rw [hRetained] at h
  simpa [mixedRowProduct, mixedRetainedProduct, mixedRowMarginal] using h

/-- Both adjacent test integrals can be evaluated by inserting an original
or Gaussian row into the common retained rows. -/
theorem mixedRowProduct_integral_adjacent {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin (n + 1) → Measure V) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (G j)] (i : Fin (n + 1))
    (test : (Fin (n + 1) → V) → ℝ) :
    (∫ a, test a ∂mixedRowProduct P G i.val) =
      (∫ v, test (i.insertNth v.2 v.1) ∂(mixedRetainedProduct P G i).prod (P i)) ∧
    (∫ a, test a ∂mixedRowProduct P G (i.val + 1)) =
      (∫ v, test (i.insertNth v.2 v.1) ∂(mixedRetainedProduct P G i).prod (G i)) := by
  have hP := (measurePreserving_mixedRowProduct_before P G i).symm (replacementRowSplit V i)
  have hG := (measurePreserving_mixedRowProduct_after P G i).symm (replacementRowSplit V i)
  exact ⟨by simpa only [replacementRowSplit_symm_apply] using (hP.integral_comp' test).symm,
    by simpa only [replacementRowSplit_symm_apply] using (hG.integral_comp' test).symm⟩

private theorem abs_sub_le_sum_neighboring {n : ℕ} (f : ℕ → ℝ) :
    |f 0 - f n| ≤ ∑ i : Fin n, |f i.val - f (i.val + 1)| := by
  have hTel : (∑ i : Fin n, (f i.val - f (i.val + 1))) = f 0 - f n := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f n]
    exact Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_range.mp hi)
  rw [← hTel]
  exact Finset.abs_sum_le_sum_abs _ _

/-- The adjacent retained-state comparisons add over the mixed product path. -/
theorem integral_pi_sub_integral_pi_le_sum_replacements {n : ℕ} {V : Type*} [MeasurableSpace V]
    (P G : Fin (n + 1) → Measure V) [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (G j)] (test : (Fin (n + 1) → V) → ℝ)
    (cost : Fin (n + 1) → ℝ)
    (hStep : ∀ i, |(∫ v, test (i.insertNth v.2 v.1) ∂(mixedRetainedProduct P G i).prod (P i)) -
      ∫ v, test (i.insertNth v.2 v.1) ∂(mixedRetainedProduct P G i).prod (G i)| ≤ cost i) :
    |(∫ a, test a ∂Measure.pi P) - ∫ a, test a ∂Measure.pi G| ≤ ∑ i, cost i := by
  let value := fun k => ∫ a, test a ∂mixedRowProduct P G k
  calc
    _ = |value 0 - value (n + 1)| := by simp [value]
    _ ≤ ∑ i : Fin (n + 1), |value i.val - value (i.val + 1)| := abs_sub_le_sum_neighboring value
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      unfold value
      obtain ⟨hP, hG⟩ := mixedRowProduct_integral_adjacent P G i test
      rw [hP, hG]
      exact hStep i

private theorem selfNormalized_array_eq_sum_div {n d : ℕ} (hn : 0 < n)
    (a : Fin n → Vector d) (j : Fin d) :
    selfNormalizedSum (fun i (v : Fin n → Vector d) => v i) a j =
      (∑ i, a i j) / Real.sqrt (∑ i, a i j ^ 2) := by
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hc₀ : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have hc : 1 / (n : ℝ) = c ^ 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
  simp only [selfNormalizedSum, ordinarySum, normalizedObservationSum, sumVector,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, empiricalSecondMoment]
  change (c * ∑ i, a i j) / Real.sqrt ((1 / (n : ℝ)) * ∑ i, a i j ^ 2) = _
  rw [hc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc₀.le]
  exact mul_div_mul_left _ _ hc₀.ne'

/-- On a positive retained denominator, the coordinate of the full statistic
at an inserted row is the scalar update used by the replacement expansion. -/
theorem selfNormalizedSum_insertNth_eq_update {n d : ℕ} (i : Fin (n + 1))
    (y : Vector d) (s : Fin n → Vector d) (j : Fin d) (hQ : 0 < ∑ l, s l j ^ 2) :
    selfNormalizedSum (fun k (a : Fin (n + 1) → Vector d) => a k) (i.insertNth y s) j =
      addObservationRatio ((∑ l, s l j) / Real.sqrt (∑ l, s l j ^ 2))
        (y j / Real.sqrt (∑ l, s l j ^ 2)) := by
  let a : Fin (n + 1) → Vector d := i.insertNth y s
  have hNum : (∑ k, a k j) = y j + ∑ l, s l j := by
    simpa only [a, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
      Fin.sum_univ_succAbove (fun k => a k j) i
  have hDenom : (∑ k, a k j ^ 2) = y j ^ 2 + ∑ l, s l j ^ 2 := by
    simpa only [a, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
      Fin.sum_univ_succAbove (fun k => a k j ^ 2) i
  change selfNormalizedSum (fun k (a : Fin (n + 1) → Vector d) => a k) a j = _
  rw [selfNormalized_array_eq_sum_div (Nat.succ_pos n), addObservationRatio_eq_sum_div hQ,
    hNum, hDenom, add_comm (y j), add_comm (y j ^ 2)]

private theorem integral_prod_map_row_eq
    {S Ω V : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace V]
    (ν : Measure S) [SFinite ν] (μ : Measure Ω) [SFinite μ]
    (Y : Ω → V) (hY : Measurable Y) (f : S × V → ℝ) (hf : Measurable f) :
    (∫ v, f v ∂ν.prod (μ.map Y)) = ∫ v : S × Ω, f (v.1, Y v.2) ∂ν.prod μ := by
  have hMap := Measure.map_prod_map ν μ (measurable_id (α := S)) hY
  rw [Measure.map_id] at hMap
  rw [hMap]
  exact integral_map (measurable_id.prodMap hY).aemeasurable hf.aestronglyMeasurable

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}

/-- A Gaussian factor chosen separately for each incoming observation. -/
def matchedRowGaussianFactor (h : Observations μ X) (i : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  Classical.choose (h.exists_rowGaussianFactor i)

theorem matchedRowGaussianFactor_covariance (h : Observations μ X) (i : Fin n) :
    h.matchedRowGaussianFactor i * (h.matchedRowGaussianFactor i).transpose = covariance μ (X i) :=
  Classical.choose_spec (h.exists_rowGaussianFactor i)

/-- The product path for the actual independent observation laws and the
independent Gaussians with matching individual row covariance matrices. -/
def matchedRowHybrid (h : Observations μ X) (k : ℕ) : Measure (Fin n → Vector d) :=
  mixedRowProduct (fun i => μ.map (X i)) (fun i => gaussianLaw (h.matchedRowGaussianFactor i)) k

/-- The initial hybrid is exactly the law of the original row array. -/
theorem matchedRowHybrid_zero (h : Observations μ X) :
    h.matchedRowHybrid 0 = μ.map (fun ω i => X i ω) := by
  rw [matchedRowHybrid, mixedRowProduct_zero]
  exact ((iIndepFun_iff_map_fun_eq_pi_map (fun i => (h.measurable i).aemeasurable)).mp h.independent).symm

/-- The last hybrid is exactly the product of the matched Gaussian laws. -/
theorem matchedRowHybrid_all (h : Observations μ X) :
    h.matchedRowHybrid n = Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i)) := by
  rw [matchedRowHybrid, mixedRowProduct_all]

end Observations

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Fin (n + 1) → Ω → Vector d}

/-- The common law of the retained rows at a specified replacement. -/
def matchedRowRetainedLaw (h : Observations μ X) (i : Fin (n + 1)) : Measure (Fin n → Vector d) :=
  mixedRetainedProduct (fun j => μ.map (X j)) (fun j => gaussianLaw (h.matchedRowGaussianFactor j)) i

instance isProbabilityMeasure_matchedRowRetainedLaw (h : Observations μ X) (i : Fin (n + 1)) :
    IsProbabilityMeasure (h.matchedRowRetainedLaw i) := by
  letI : ∀ j, IsProbabilityMeasure (μ.map (X j)) :=
    fun j => isProbabilityMeasure_map (h.measurable j).aemeasurable
  unfold matchedRowRetainedLaw
  infer_instance

set_option maxHeartbeats 1000000 in
/-- Sum retained-state replacement estimates to compare the actual row array
with its independent, rowwise covariance-matched Gaussian product. The
original side of each one-row estimate may use the original probability
space, with the incoming row evaluated by `X i`. -/
theorem integral_sub_matchedGaussianProduct_le_sum_replacements
    (h : Observations μ X) (test : (Fin (n + 1) → Vector d) → ℝ)
    (hTest : Measurable test) (cost : Fin (n + 1) → ℝ)
    (hStep : ∀ i, |(∫ v : (Fin n → Vector d) × Ω,
      test (i.insertNth (X i v.2) v.1) ∂(h.matchedRowRetainedLaw i).prod μ) -
      ∫ v : (Fin n → Vector d) × Vector d, test (i.insertNth v.2 v.1)
        ∂(h.matchedRowRetainedLaw i).prod (gaussianLaw (h.matchedRowGaussianFactor i))| ≤ cost i) :
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
      ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤ ∑ i, cost i := by
  let P := fun i => μ.map (X i)
  let G := fun i => gaussianLaw (h.matchedRowGaussianFactor i)
  letI : ∀ i, IsProbabilityMeasure (P i) :=
    fun i => isProbabilityMeasure_map (h.measurable i).aemeasurable
  letI : ∀ i, IsProbabilityMeasure (G i) := fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianLaw _))
  have hOriginal : (∫ ω, test (fun i => X i ω) ∂μ) = ∫ a, test a ∂Measure.pi P := by
    have hArray : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr h.measurable
    have h₀ : Measure.pi P = μ.map (fun ω i => X i ω) := by
      simpa only [matchedRowHybrid, mixedRowProduct_zero, P] using h.matchedRowHybrid_zero
    rw [h₀]
    exact (integral_map hArray.aemeasurable hTest.aestronglyMeasurable).symm
  rw [hOriginal]
  apply integral_pi_sub_integral_pi_le_sum_replacements P G test cost
  intro i
  let f := fun v : (Fin n → Vector d) × Vector d => test (i.insertNth v.2 v.1)
  have hf : Measurable f := by
    simpa only [f, replacementRowSplit_symm_apply] using
      hTest.comp (replacementRowSplit (Vector d) i).symm.measurable
  change |(∫ v, f v ∂(h.matchedRowRetainedLaw i).prod (μ.map (X i))) -
    ∫ v, f v ∂(h.matchedRowRetainedLaw i).prod (gaussianLaw (h.matchedRowGaussianFactor i))| ≤ cost i
  rw [integral_prod_map_row_eq (h.matchedRowRetainedLaw i) μ (X i) (h.measurable i) f hf]
  exact hStep i


/-- The product replacement path for any bounded test with an integrated
one-row bound at every good retained state. -/
theorem integral_sub_matchedGaussianProduct_le_good_bad_of_rowErrors
    (h : Observations μ X) (test : (Fin (n + 1) → Vector d) → ℝ) (hTest : Measurable test)
    (hTestBound : ∀ a, |test a| ≤ 1)
    (good : Fin (n + 1) → Set (Fin n → Vector d)) (hGood : ∀ i, MeasurableSet (good i))
    (m : Fin (n + 1) → (Fin n → Vector d) → ℝ)
    (hm : ∀ i, IntegrableOn (m i) (good i) (h.matchedRowRetainedLaw i))
    (hPoint : ∀ i s, s ∈ good i →
      |(∫ ω, test (i.insertNth (X i ω) s) ∂μ) -
        ∫ z, test (i.insertNth z s) ∂gaussianLaw (h.matchedRowGaussianFactor i)| ≤ m i s) :
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
      ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤
      ∑ i, ((∫ s in good i, m i s ∂h.matchedRowRetainedLaw i) +
        2 * (h.matchedRowRetainedLaw i).real (good i)ᶜ) := by
  apply h.integral_sub_matchedGaussianProduct_le_sum_replacements test hTest
  intro i
  let ν := h.matchedRowRetainedLaw i
  let A := h.matchedRowGaussianFactor i
  let g := fun p : (Fin n → Vector d) × Vector d => test (i.insertNth p.2 p.1)
  let f := fun p : (Fin n → Vector d) × Ω => g (p.1, X i p.2)
  have hg : Measurable g := by
    simpa only [g, replacementRowSplit_symm_apply] using
      hTest.comp (replacementRowSplit (Vector d) i).symm.measurable
  have hf : Measurable f := hg.comp (measurable_fst.prodMk ((h.measurable i).comp measurable_snd))
  exact RetainedReplacementStep.integral_prod_rowTests_sub_le μ ν (X i) A
    (fun s z => test (i.insertNth z s)) (good i) (hGood i)
    (fun _ _ => hTestBound _) hf.aestronglyMeasurable hg.aestronglyMeasurable (m i) (hm i) (hPoint i)

set_option maxHeartbeats 1000000 in
/-- The full mixed-product comparison from good-state conditional Taylor
bounds. On bad states the full test only needs its global bound. -/
theorem integral_sub_matchedGaussianProduct_le_good_bad
    {C C' : Type*} [Fintype C] [Nonempty C] [Fintype C'] [Nonempty C']
    (h : Observations μ X) (test : (Fin (n + 1) → Vector d) → ℝ) (hTest : Measurable test)
    (hTestBound : ∀ a, |test a| ≤ 1)
    (R : Fin (n + 1) → (Fin n → Vector d) → RetainedReplacementStep C C' (Fin d))
    (good : Fin (n + 1) → Set (Fin n → Vector d)) (hGood : ∀ i, MeasurableSet (good i))
    {q K₁ K₂ K₃ : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hXq : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hSmooth : ∀ i s, s ∈ good i → (R i s).SmoothBounds K₁ K₂ K₃)
    (hCutoff : ∀ i s, s ∈ good i → ∀ y, |(R i s).parameters.cutoff y| ≤ 1)
    (hTestOnGood : ∀ i s, s ∈ good i → ∀ y, test (i.insertNth y s) = (R i s).updatedTest y)
    (m : Fin (n + 1) → (Fin n → Vector d) → ℝ)
    (hm : ∀ i, IntegrableOn (m i) (good i) (h.matchedRowRetainedLaw i))
    (hMoment : ∀ i s, s ∈ good i → (R i s).remainderConstant K₁ K₂ K₃ *
      ((∫ ω, (R i s).weightedMoment q (X i ω) ∂μ) +
        ∫ z, (R i s).weightedMoment q z ∂gaussianLaw (h.matchedRowGaussianFactor i)) ≤ m i s) :
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
      ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤
      ∑ i, ((∫ s in good i, m i s ∂h.matchedRowRetainedLaw i) +
        2 * (h.matchedRowRetainedLaw i).real (good i)ᶜ) := by
  apply h.integral_sub_matchedGaussianProduct_le_good_bad_of_rowErrors
    test hTest hTestBound good hGood m hm
  intro i s hs
  let A := h.matchedRowGaussianFactor i
  have hFibre : (∫ ω, test (i.insertNth (X i ω) s) ∂μ) =
      ∫ ω, (R i s).updatedTest (X i ω) ∂μ :=
    integral_congr_ae (ae_of_all μ fun ω => hTestOnGood i s hs (X i ω))
  have hGFibre : (∫ z, test (i.insertNth z s) ∂gaussianLaw A) =
      ∫ z, (R i s).updatedTest z ∂gaussianLaw A :=
    integral_congr_ae (ae_of_all _ fun z => hTestOnGood i s hs z)
  rw [hFibre, hGFibre]
  have hsmooth := hSmooth i s hs
  exact ((R i s).integral_updatedTest_sub_rowGaussian_le h i A
    (h.matchedRowGaussianFactor_covariance i) hsmooth.validFirst hsmooth.validSecond
    hq₂ hq₃ hsmooth.temperature_nonneg hsmooth.scale_pos hsmooth.scale_le_one
    hsmooth.firstCoefficient_le hsmooth.secondCoefficient_le hsmooth.firstGain_range
    hsmooth.secondGain_range hsmooth.contDiff_cutoff (hCutoff i s hs)
    hsmooth.cutoff_deriv_bound hsmooth.cutoff_second_bound hsmooth.cutoff_third_bound
    (hXq i)).trans (hMoment i s hs)

end Observations

end ModerateDeviations
