import ModerateDeviations.Replication
import ModerateDeviations.GaussianWidth
import RectangleCLTArxivV1.GaussianCalibration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory GenericChaining
open scoped BigOperators ENNReal

noncomputable section

variable {k d : ℕ}

/-- Identify a flattened coordinate by its copy index and its coordinate within that copy. -/
def blockIndex : Fin k × Fin d ≃ Fin (k * d) :=
  finProdFinEquiv

private theorem sum_blockIndex (f : Fin (k * d) → ℝ) :
    ∑ j, f j = ∑ r : Fin k, ∑ j : Fin d, f (blockIndex (r, j)) := by
  calc
    (∑ j, f j) = ∑ p : Fin k × Fin d, f (blockIndex p) :=
      ((blockIndex (k := k) (d := d)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- Embed a coefficient vector into a single block of the flattened Gaussian space. -/
def blockCoefficient (r : Fin k) (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (k * d)) :=
  (WithLp.equiv 2 (Fin (k * d) → ℝ)).symm
    (fun j => if (blockIndex.symm j).1 = r then a (blockIndex.symm j).2 else 0)

@[simp] theorem blockCoefficient_apply (r s : Fin k) (a : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : blockCoefficient r a (blockIndex (s, j)) = if s = r then a j else 0 := by
  change (if (blockIndex.symm (blockIndex (s, j))).1 = r then
    a (blockIndex.symm (blockIndex (s, j))).2 else 0) = (if s = r then a j else 0)
  rw [Equiv.symm_apply_apply]

theorem blockCoefficient_norm_sq (r : Fin k) (a : EuclideanSpace ℝ (Fin d)) :
    ‖blockCoefficient r a‖ ^ 2 = ‖a‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_blockIndex (k := k) (d := d)]
  simp only [blockCoefficient_apply]
  calc
    _ = ∑ s : Fin k, if s = r then (∑ j : Fin d, ‖a j‖ ^ 2) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s = r <;> simp [h]
    _ = _ := Fintype.sum_ite_eq' r _

theorem blockCoefficient_sub_same (r : Fin k) (a b : EuclideanSpace ℝ (Fin d)) :
    blockCoefficient r a - blockCoefficient r b = blockCoefficient r (a - b) := by
  ext i
  obtain ⟨⟨s, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective i
  by_cases h : s = r <;> simp [PiLp.sub_apply, h]

theorem blockCoefficient_sub_norm_sq_ne {r s : Fin k} (hrs : r ≠ s)
    (a b : EuclideanSpace ℝ (Fin d)) :
    ‖blockCoefficient r a - blockCoefficient s b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_blockIndex (k := k) (d := d)]
  simp only [PiLp.sub_apply, blockCoefficient_apply]
  calc
    _ = ∑ t : Fin k,
        ((if t = r then (∑ j : Fin d, ‖a j‖ ^ 2) else 0) +
         (if t = s then (∑ j : Fin d, ‖b j‖ ^ 2) else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases htr : t = r
      · subst t
        simp [hrs]
      · by_cases hts : t = s
        · subst t
          simp [hrs.symm]
        · simp [htr, hts]
    _ = _ := by rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

/-- Recover the Gaussian samples of each copy from the flattened vector. -/
def splitGaussianSample (g : Fin (k * d) → ℝ) (r : Fin k) (j : Fin d) : ℝ :=
  g (blockIndex (r, j))

theorem measurable_splitGaussianSample : Measurable (@splitGaussianSample k d) :=
  measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun j =>
    measurable_pi_apply (blockIndex (r, j))

theorem gaussianLinear_blockCoefficient (r : Fin k) (a : EuclideanSpace ℝ (Fin d))
    (g : Fin (k * d) → ℝ) :
    gaussianLinear (blockCoefficient r a) g = gaussianLinear a (splitGaussianSample g r) := by
  unfold gaussianLinear
  rw [sum_blockIndex (k := k) (d := d)]
  simp only [blockCoefficient_apply]
  calc
    _ = ∑ s : Fin k,
        if s = r then (∑ j : Fin d, g (blockIndex (r, j)) * a j) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s = r <;> simp [h]
    _ = _ := Fintype.sum_ite_eq' r _

/-- Splitting a standard Gaussian vector into blocks gives the independent
product law of the standard Gaussian samples in those blocks. -/
theorem map_splitGaussianSample :
    (standardGaussian (k * d)).map (@splitGaussianSample k d) =
      copyMeasure k (standardGaussian d) := by
  classical
  let boxes : Set (Set (Fin d → ℝ)) :=
    Set.pi Set.univ '' Set.univ.pi (fun _ : Fin d => {s : Set ℝ | MeasurableSet s})
  change (standardGaussian (k * d)).map (@splitGaussianSample k d) =
    Measure.pi (fun _ : Fin k => standardGaussian d)
  symm
  refine Measure.pi_eq_generateFrom (C := fun _ : Fin k => boxes)
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi
      (fun _ : Fin d => (gaussianReal 0 1).toFiniteSpanningSetsIn)) ?_
  intro s hs
  have hbox (r : Fin k) :
      ∃ t : Fin d → Set ℝ, (∀ j, MeasurableSet (t j)) ∧ Set.univ.pi t = s r := by
    rcases hs r with ⟨t, ht, heq⟩
    exact ⟨t, fun j => Set.mem_univ_pi.mp ht j, heq⟩
  choose t ht hts using hbox
  have hpreimage : (@splitGaussianSample k d) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun u : Fin (k * d) => t (blockIndex.symm u).1 (blockIndex.symm u).2) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h u
      obtain ⟨⟨r, j⟩, rfl⟩ := (blockIndex (k := k) (d := d)).surjective u
      have hr := h r
      rw [← hts r] at hr
      simpa [splitGaussianSample] using (Set.mem_univ_pi.mp hr j)
    · intro h r
      rw [← hts r]
      apply Set.mem_univ_pi.mpr
      intro j
      simpa [splitGaussianSample] using h (blockIndex (r, j))
  have hsmeas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun r => by rw [← hts r]; exact MeasurableSet.univ_pi (ht r)
  rw [Measure.map_apply measurable_splitGaussianSample hsmeas, hpreimage]
  calc
    _ = ∏ u : Fin (k * d), gaussianReal 0 1 (t (blockIndex.symm u).1 (blockIndex.symm u).2) :=
      Measure.pi_pi _ _
    _ = ∏ p : Fin k × Fin d, gaussianReal 0 1 (t p.1 p.2) := by
      simpa only [Equiv.symm_apply_apply] using
        ((blockIndex (k := k) (d := d)).prod_comp (fun u =>
          gaussianReal 0 1 (t (blockIndex.symm u).1 (blockIndex.symm u).2))).symm
    _ = ∏ r : Fin k, ∏ j : Fin d, gaussianReal 0 1 (t r j) := Fintype.prod_prod_type _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro r _
      rw [← hts r]
      exact (Measure.pi_pi _ _).symm

/-- The width of the block coefficient family integrates the maximum of
independent copies of the original Gaussian maximum. -/
theorem gaussianWidth_blockCoefficient_eq_copy_integral {I : Type*} [Fintype I] [Nonempty I]
    [Nonempty (Fin k)] (a : I → EuclideanSpace ℝ (Fin d)) :
    gaussianWidth (fun p : Fin k × I => blockCoefficient p.1 (a p.2)) =
      ∫ g, (⨆ r : Fin k, gaussianMaximum a (g r)) ∂copyMeasure k (standardGaussian d) := by
  have hmax (g : Fin (k * d) → ℝ) :
      gaussianMaximum (fun p : Fin k × I => blockCoefficient p.1 (a p.2)) g =
        ⨆ r : Fin k, gaussianMaximum a (splitGaussianSample g r) := by
    simp only [gaussianMaximum, gaussianLinear_blockCoefficient]
    let value (r : Fin k) (i : I) : ℝ := gaussianLinear (a i) (splitGaussianSample g r)
    change (⨆ p : Fin k × I, value p.1 p.2) = ⨆ r : Fin k, ⨆ i : I, value r i
    apply le_antisymm
    · apply ciSup_le
      intro p
      exact (le_ciSup (Finite.bddAbove_range (value p.1)) p.2).trans
        (le_ciSup (Finite.bddAbove_range (fun r : Fin k => ⨆ i : I, value r i)) p.1)
    · apply ciSup_le
      intro r
      apply ciSup_le
      intro i
      exact le_ciSup (Finite.bddAbove_range (fun p : Fin k × I => value p.1 p.2)) (r, i)
  have hm : Measurable (fun g : Fin k → Fin d → ℝ => ⨆ r : Fin k, gaussianMaximum a (g r)) :=
    Measurable.iSup fun r => (gaussianMaximum_measurable a).comp (measurable_pi_apply r)
  unfold gaussianWidth
  simp_rw [hmax]
  rw [← integral_map measurable_splitGaussianSample.aemeasurable hm.aestronglyMeasurable,
    map_splitGaussianSample]

/-- The flattened replicas preserve the original Gaussian width up to the
exact square-root logarithmic term. -/
theorem gaussianWidth_blockCoefficient_le {I : Type*} [Fintype I] [Nonempty I]
    [NeZero k] (a : I → EuclideanSpace ℝ (Fin d)) (ha : ∀ i, ‖a i‖ ^ 2 ≤ 1) :
    gaussianWidth (fun p : Fin k × I => blockCoefficient p.1 (a p.2)) ≤
      gaussianWidth a + Real.sqrt (2 * Real.log (k : ℝ)) := by
  refine gaussianWidth_le_of_block_increments a _ ?_ ?_
  · intro r i j
    rw [blockCoefficient_sub_same, blockCoefficient_norm_sq]
  · intro r s i j hrs
    rw [blockCoefficient_sub_norm_sq_ne hrs]
    nlinarith only [ha i, ha j]

/-- Expected maximum infinity norm on the actual product of (k) copies of
the same centered Gaussian law with unit coordinate variances. -/
theorem replicated_gaussianMaximumMean_le [NeZero k] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) :
    (∫ x, (⨆ r : Fin k, ‖x r‖) ∂copyMeasure k (RectangleCLT.gaussianLaw A)) ≤
      RectangleCLTArxivV1.gaussianMaximumMean A + Real.sqrt (2 * Real.log (k : ℝ)) := by
  let a := RectangleCLTArxivV1.signedVectors (RectangleCLTArxivV1.factorRows A)
  have hnorm (i : RectangleCLTArxivV1.SignedIndex d) : ‖a i‖ ^ 2 ≤ 1 := by
    cases i with
    | none => simp [a]
    | some p =>
      obtain ⟨b, j⟩ := p
      cases b <;> simp [a, RectangleCLTArxivV1.factorRows_norm_sq, hA]
  have hwidth := gaussianWidth_blockCoefficient_le (k := k) a hnorm
  rw [gaussianWidth_blockCoefficient_eq_copy_integral, show a =
    RectangleCLTArxivV1.signedVectors (RectangleCLTArxivV1.factorRows A) from rfl,
    RectangleCLTArxivV1.gaussianWidth_signedFactorRows] at hwidth
  have hproj (g : Fin d → ℝ) :
      gaussianMaximum (RectangleCLTArxivV1.signedVectors (RectangleCLTArxivV1.factorRows A)) g =
        ‖A.mulVec g‖ := by
    simp only [gaussianMaximum, RectangleCLTArxivV1.signedGaussianLinear,
      RectangleCLTArxivV1.gaussianLinear_factorRows, RectangleCLTArxivV1.signedMaximum_eq_norm]
  simp_rw [hproj] at hwidth
  have hproduct : MeasurePreserving (fun (g : Fin k → Fin d → ℝ) r => A.mulVec (g r))
      (copyMeasure k (standardGaussian d)) (copyMeasure k (RectangleCLT.gaussianLaw A)) := by
    unfold copyMeasure
    exact measurePreserving_pi (fun _ : Fin k => standardGaussian d)
      (fun _ : Fin k => RectangleCLT.gaussianLaw A)
      (f := fun _ => A.mulVec) (fun _ => ⟨RectangleCLT.measurable_mulVec A, rfl⟩)
  have hm : Measurable (fun x : Fin k → Fin d → ℝ => ⨆ r : Fin k, ‖x r‖) :=
    Measurable.iSup fun r => measurable_norm.comp (measurable_pi_apply r)
  rw [← hproduct.map_eq, integral_map hproduct.measurable.aemeasurable hm.aestronglyMeasurable]
  exact hwidth

end

end ModerateDeviations
