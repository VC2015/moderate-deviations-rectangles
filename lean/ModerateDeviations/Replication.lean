import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Integration

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The product law on copies of the whole sample space. -/
def copyMeasure (k : ℕ) (μ : Measure Ω) : Measure (Fin k → Ω) :=
  Measure.pi (fun _ : Fin k => μ)

instance instIsProbabilityMeasureCopy (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (copyMeasure k μ) := by
  unfold copyMeasure
  infer_instance

/-- Every copy has the original law. -/
theorem map_copy_eval (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Fin k) :
    (copyMeasure k μ).map (fun ω : Fin k → Ω => ω r) = μ := by
  classical
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply r) hs]
  let sides : Fin k → Set Ω := Function.update (fun _ => Set.univ) r s
  have hpreimage :
      (fun ω : Fin k → Ω => ω r) ⁻¹' s = Set.univ.pi sides := by
    ext ω
    constructor
    · intro hω
      apply Set.mem_univ_pi.mpr
      intro i
      by_cases hi : i = r
      · subst i
        simpa [sides] using hω
      · simp [sides, hi]
    · intro hω
      simpa [sides] using (Set.mem_univ_pi.mp hω r)
  rw [hpreimage, copyMeasure, Measure.pi_pi]
  calc
    (∏ i : Fin k, μ (sides i)) = ∏ i : Fin k, if i = r then μ s else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = r <;> simp [sides, hi]
    _ = μ s := Fintype.prod_ite_eq' r (fun _ => μ s)

/-- The sample-space projections are independent under the copy law. -/
theorem iIndepFun_copy_eval (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    iIndepFun (fun (r : Fin k) (ω : Fin k → Ω) => ω r) (copyMeasure k μ) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun r => (measurable_pi_apply r).aemeasurable)).2
  change Measure.map id (copyMeasure k μ) =
    Measure.pi (fun r : Fin k => (copyMeasure k μ).map (fun ω : Fin k → Ω => ω r))
  rw [Measure.map_id]
  simp only [map_copy_eval] <;> rfl

theorem integral_copy_eval (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Fin k) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ ω, f (ω r) ∂copyMeasure k μ) = ∫ ω, f ω ∂μ := by
  calc
    (∫ ω, f (ω r) ∂copyMeasure k μ) =
        ∫ x, f x ∂(copyMeasure k μ).map (fun ω : Fin k → Ω => ω r) :=
      (integral_map (measurable_pi_apply r).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [map_copy_eval]

/-- The real no-exit probability on the product is the power of the original survival
probability. The original exit event is the complement of the preimage of the set. -/
theorem copy_survival_probability {β : Type*} [MeasurableSpace β]
    (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → β} {A : Set β} (hf : Measurable f) (hA : MeasurableSet A) :
    (copyMeasure k μ).real {ω | ∀ r, f (ω r) ∈ A} =
      (1 - μ.real (f ⁻¹' A)ᶜ) ^ k := by
  have hset : {ω : Fin k → Ω | ∀ r, f (ω r) ∈ A} =
      Set.univ.pi (fun _ : Fin k => f ⁻¹' A) := by
    ext ω
    simp [Set.mem_univ_pi]
  have hprod : copyMeasure k μ (Set.univ.pi (fun _ : Fin k => f ⁻¹' A)) =
      μ (f ⁻¹' A) ^ k := by
    simp [copyMeasure]
  have hcomplement := measureReal_compl (μ := μ) (hf hA).compl
  rw [compl_compl, measureReal_univ_eq_one] at hcomplement
  rw [hset]
  change (copyMeasure k μ (Set.univ.pi (fun _ : Fin k => f ⁻¹' A))).toReal =
    (1 - μ.real (f ⁻¹' A)ᶜ) ^ k
  rw [hprod, ENNReal.toReal_pow]
  exact congrArg (fun t : ℝ => t ^ k) hcomplement

/-- View the copies of a vector as one vector indexed by copy and coordinate. -/
def copyCoordinates {ι : Type*} {k : ℕ} (Y : Ω → ι → ℝ)
    (ω : Fin k → Ω) (a : Fin k × ι) : ℝ :=
  Y (ω a.1) a.2

/-- The block matrix with one copy of the coordinate matrix per sample copy. -/
def blockDiagonal {ι : Type*} (k : ℕ) (R : ι → ι → ℝ) :
    (Fin k × ι) → (Fin k × ι) → ℝ :=
  fun a b => if a.1 = b.1 then R a.2 b.2 else 0

/-- Covariances of square-integrable coordinates, expressed using their product
integral and the product of their means. -/
def covarianceMatrix {ι : Type*} (μ : Measure Ω) (Y : Ω → ι → ℝ) : ι → ι → ℝ :=
  fun i j => (∫ ω, Y ω i * Y ω j ∂μ) - (∫ ω, Y ω i ∂μ) * (∫ ω, Y ω j ∂μ)

/-- Coordinates in different copies have zero covariance. Within any one copy,
the covariance agrees with that of the original vector. -/
theorem covarianceMatrix_copy {ι : Type*} (k : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} (hY : ∀ j, Measurable (fun ω => Y ω j)) :
    covarianceMatrix (copyMeasure k μ) (copyCoordinates Y) =
      blockDiagonal k (covarianceMatrix μ Y) := by
  funext a b
  obtain ⟨r, i⟩ := a
  obtain ⟨s, j⟩ := b
  by_cases hrs : r = s
  · subst s
    simp only [covarianceMatrix, copyCoordinates, blockDiagonal, if_pos rfl, if_true]
    rw [integral_copy_eval k μ r ((hY i).mul (hY j)),
      integral_copy_eval k μ r (hY i), integral_copy_eval k μ r (hY j)]
  · have hi : Measurable (fun ω : Fin k → Ω => Y (ω r) i) :=
      (hY i).comp (measurable_pi_apply r)
    have hj : Measurable (fun ω : Fin k → Ω => Y (ω s) j) :=
      (hY j).comp (measurable_pi_apply s)
    have hind : IndepFun (fun ω : Fin k → Ω => Y (ω r) i)
        (fun ω : Fin k → Ω => Y (ω s) j) (copyMeasure k μ) :=
      ((iIndepFun_copy_eval k μ).indepFun hrs).comp (hY i) (hY j)
    simp only [covarianceMatrix, copyCoordinates, blockDiagonal, if_neg hrs]
    rw [hind.integral_mul' hi.aestronglyMeasurable hj.aestronglyMeasurable, sub_self]

/-- The set whose supremum defines the one-sided correlation gap. -/
def offDiagonalValues {ι : Type*} (R : ι → ι → ℝ) : Set ℝ :=
  {x | x = 0 ∨ ∃ i j, i ≠ j ∧ R i j = x}

/-- One minus the largest positive cross-coordinate correlation, with zero
included so that this gap is at most one. -/
def oneSidedGap {ι : Type*} (R : ι → ι → ℝ) : ℝ :=
  1 - sSup (offDiagonalValues R)

/-- A lower bound on the capped one-sided gap bounds every off-diagonal entry. -/
theorem le_oneSidedGap_iff {ι : Type*} [Finite ι] (R : ι → ι → ℝ) (c : ℝ) :
    c ≤ oneSidedGap R ↔ c ≤ 1 ∧ ∀ j k, j ≠ k → R j k ≤ 1 - c := by
  have hFin : (offDiagonalValues R).Finite := by
    refine ((Set.finite_singleton 0).union (Set.finite_range (fun a : ι × ι => R a.1 a.2))).subset ?_
    rintro x (rfl | ⟨j, k, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(j, k), rfl⟩
  have hZero : (0 : ℝ) ∈ offDiagonalValues R := Or.inl rfl
  unfold oneSidedGap
  constructor
  · intro h
    have hSup : sSup (offDiagonalValues R) ≤ 1 - c := by linarith only [h]
    refine ⟨?_, fun j k hjk => ?_⟩
    · linarith only [(le_csSup hFin.bddAbove hZero).trans hSup]
    · exact (le_csSup hFin.bddAbove (Or.inr ⟨j, k, hjk, rfl⟩)).trans hSup
  · rintro ⟨hc, hR⟩
    have hSup := csSup_le ⟨0, hZero⟩ (show ∀ x ∈ offDiagonalValues R, x ≤ 1 - c by
      rintro x (rfl | ⟨j, k, hjk, rfl⟩)
      · exact sub_nonneg.mpr hc
      · exact hR j k hjk)
    linarith only [hSup]

/-- For symmetric matrices, considering both orders of distinct pairs gives
the printed definition using only increasing pairs. -/
theorem offDiagonalValues_eq_ordered {ι : Type*} [LinearOrder ι] {R : ι → ι → ℝ}
    (hR : ∀ i j, R i j = R j i) :
    offDiagonalValues R = {x | x = 0 ∨ ∃ i j, i < j ∧ R i j = x} := by
  ext x
  change (x = 0 ∨ ∃ i j, i ≠ j ∧ R i j = x) ↔
    (x = 0 ∨ ∃ i j, i < j ∧ R i j = x)
  constructor
  · rintro (hx | ⟨i, j, hij, hx⟩)
    · exact Or.inl hx
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr ⟨i, j, hlt, hx⟩
      · exact Or.inr ⟨j, i, hgt, (hR j i).trans hx⟩
  · rintro (hx | ⟨i, j, hij, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, j, hij.ne, hx⟩

/-- Inserting blocks adds only zero to the cross-coordinate values, and zero
was included in the gap's definition. -/
theorem offDiagonalValues_blockDiagonal {ι : Type*} {k : ℕ} (hk : 0 < k)
    (R : ι → ι → ℝ) :
    offDiagonalValues (blockDiagonal k R) = offDiagonalValues R := by
  ext x
  change (x = 0 ∨ ∃ a b, a ≠ b ∧ blockDiagonal k R a b = x) ↔
    (x = 0 ∨ ∃ i j, i ≠ j ∧ R i j = x)
  constructor
  · rintro (hx | ⟨⟨r, i⟩, ⟨s, j⟩, hab, hx⟩)
    · exact Or.inl hx
    · by_cases hrs : r = s
      · subst s
        exact Or.inr ⟨i, j, fun hij => hab (by simp [hij]),
          by simpa [blockDiagonal] using hx⟩
      · exact Or.inl (by simpa [blockDiagonal, hrs] using hx.symm)
  · rintro (hx | ⟨i, j, hij, hx⟩)
    · exact Or.inl hx
    · let r : Fin k := ⟨0, hk⟩
      exact Or.inr ⟨(r, i), (r, j), fun hab => hij (congrArg Prod.snd hab),
        by simpa [blockDiagonal] using hx⟩

theorem oneSidedGap_blockDiagonal {ι : Type*} {k : ℕ} (hk : 0 < k)
    (R : ι → ι → ℝ) :
    oneSidedGap (blockDiagonal k R) = oneSidedGap R := by
  simp only [oneSidedGap, offDiagonalValues_blockDiagonal hk]

end

end ModerateDeviations
