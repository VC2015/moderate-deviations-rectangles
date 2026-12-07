import Mathlib

/-!
# Linear face projections and a post-hoc discovery bound

The polyhedral reduction uses extended-real face thresholds and positive face scales.
The probability identities apply to the sampling law and the Gaussian law separately.
The discovery bound is deterministic and holds for any selected set.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ModerateDeviations

/-- The linear functional with coefficients `a`. -/
def faceDot {d : ℕ} (a x : Fin d → ℝ) : ℝ :=
  ∑ k, a k * x k

/-- The map taking a vector to its standardized face coordinates. -/
def standardizeFaces {d m : ℕ} (a : Fin m → Fin d → ℝ) (σ : Fin m → ℝ)
    (x : Fin d → ℝ) : Fin m → ℝ :=
  fun j => faceDot (a j) x / σ j

/-- The rectangle with lower and upper face thresholds, including infinite thresholds. -/
def faceRectangle {m : ℕ} (lower upper : Fin m → EReal) : Set (Fin m → ℝ) :=
  ⋂ j, (fun x : Fin m → ℝ => (x j : EReal)) ⁻¹' Set.Icc (lower j) (upper j)

/-- The polyhedron cut out by the given linear face functionals and thresholds. -/
def facePolyhedron {d m : ℕ} (a : Fin m → Fin d → ℝ) (lower upper : Fin m → EReal) :
    Set (Fin d → ℝ) :=
  ⋂ j, (fun x => (faceDot (a j) x : EReal)) ⁻¹' Set.Icc (lower j) (upper j)

private theorem continuous_faceDot {d : ℕ} (a : Fin d → ℝ) :
    Continuous (faceDot a) := by
  classical
  have hsum (s : Finset (Fin d)) :
      Continuous (fun x : Fin d → ℝ => ∑ k ∈ s, a k * x k) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa using (continuous_const : Continuous (fun _ : Fin d → ℝ => (0 : ℝ)))
    | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact (continuous_const.mul (continuous_apply k)).add ih
  exact hsum Finset.univ

theorem measurable_standardizeFaces {d m : ℕ} (a : Fin m → Fin d → ℝ) (σ : Fin m → ℝ) :
    Measurable (standardizeFaces a σ) := by
  refine measurable_pi_lambda _ fun j => ?_
  exact ((continuous_faceDot (a j)).div_const (σ j)).measurable

theorem measurableSet_faceRectangle {m : ℕ} (lower upper : Fin m → EReal) :
    MeasurableSet (faceRectangle lower upper) := by
  unfold faceRectangle
  apply MeasurableSet.iInter
  intro j
  exact (continuous_coe_real_ereal.measurable.comp (measurable_pi_apply j)) measurableSet_Icc

private theorem mem_rescaled_interval {x σ : ℝ} {lower upper : EReal} (hσ : 0 < σ) :
    ((x / σ : ℝ) : EReal) ∈ Set.Icc (lower / (σ : EReal)) (upper / (σ : EReal)) ↔
      (x : EReal) ∈ Set.Icc lower upper := by
  have hpos : (0 : EReal) < (σ : EReal) := EReal.coe_pos.mpr hσ
  have htop : (σ : EReal) ≠ ⊤ := EReal.coe_ne_top σ
  have hbot : (σ : EReal) ≠ ⊥ := EReal.coe_ne_bot σ
  have hzero : (σ : EReal) ≠ 0 := ne_of_gt hpos
  simp only [Set.mem_Icc, EReal.coe_div]
  have hlower : lower / (σ : EReal) ≤ (x : EReal) / (σ : EReal) ↔ lower ≤ (x : EReal) := by
    rw [EReal.div_le_iff_le_mul hpos htop, EReal.mul_div_cancel hbot htop hzero]
  have hupper : (x : EReal) / (σ : EReal) ≤ upper / (σ : EReal) ↔ (x : EReal) ≤ upper := by
    rw [EReal.le_div_iff_mul_le hpos htop, EReal.div_mul_cancel hbot htop hzero]
  exact and_congr hlower hupper

/-- A positive face rescaling sends the polyhedron constraints to rectangle constraints. -/
theorem standardizeFaces_preimage_faceRectangle {d m : ℕ} (a : Fin m → Fin d → ℝ)
    (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j) (lower upper : Fin m → EReal) :
    standardizeFaces a σ ⁻¹'
      faceRectangle (fun j => lower j / (σ j : EReal)) (fun j => upper j / (σ j : EReal)) =
      facePolyhedron a lower upper := by
  ext x
  simp only [Set.mem_preimage, faceRectangle, facePolyhedron, Set.mem_iInter, standardizeFaces]
  exact forall_congr' fun j => mem_rescaled_interval (hσ j)

/-- Projection commutes with the ordinary sum, including its common normalization. -/
theorem standardizeFaces_normalized_sum {n d m : ℕ} (a : Fin m → Fin d → ℝ)
    (σ : Fin m → ℝ) (X : Fin n → Fin d → ℝ) (c : ℝ) :
    standardizeFaces a σ (fun k => c * ∑ i, X i k) =
      fun j => c * ∑ i, standardizeFaces a σ (X i) j := by
  ext j
  simp only [standardizeFaces, faceDot]
  have hsum :
      (∑ k, a j k * (c * ∑ i, X i k)) = c * ∑ i, ∑ k, a j k * X i k := by
    calc
      _ = ∑ k, c * ∑ i, a j k * X i k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum]
        ring
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hsum, div_eq_mul_inv, mul_assoc, Finset.sum_mul]

/-- The projected law assigns the same exit mass to the rescaled rectangle. -/
theorem standardized_face_exit_mass {d m : ℕ} (μ : Measure (Fin d → ℝ))
    (a : Fin m → Fin d → ℝ) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (lower upper : Fin m → EReal) :
    (μ.map (standardizeFaces a σ))
      (faceRectangle (fun j => lower j / (σ j : EReal)) (fun j => upper j / (σ j : EReal)))ᶜ =
      μ (facePolyhedron a lower upper)ᶜ := by
  rw [Measure.map_apply (measurable_standardizeFaces a σ)
    (measurableSet_faceRectangle _ _).compl, Set.preimage_compl,
    standardizeFaces_preimage_faceRectangle a σ hσ lower upper]

/-- An exit-probability comparison transfers through the common face projection. -/
theorem standardized_face_relative_exit_error {d m : ℕ} (μ ν : Measure (Fin d → ℝ))
    (a : Fin m → Fin d → ℝ) (σ : Fin m → ℝ) (hσ : ∀ j, 0 < σ j)
    (lower upper : Fin m → EReal) :
    let P := facePolyhedron a lower upper
    let A := faceRectangle (fun j => lower j / (σ j : EReal))
      (fun j => upper j / (σ j : EReal))
    |((μ.map (standardizeFaces a σ)) Aᶜ).toReal /
        ((ν.map (standardizeFaces a σ)) Aᶜ).toReal - 1| =
      |(μ Pᶜ).toReal / (ν Pᶜ).toReal - 1| := by
  dsimp only
  rw [standardized_face_exit_mass μ a σ hσ lower upper,
    standardized_face_exit_mass ν a σ hσ lower upper]

/-- The self-normalized ratio of one column, with the zero-denominator convention. -/
def columnSelfNormalized {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / Real.sqrt (∑ i, (x i) ^ 2)

/-- Standardizing a projected column by a positive population scale preserves its ratio. -/
theorem columnSelfNormalized_mul_pos {n : ℕ} (x : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    columnSelfNormalized (fun i => c * x i) = columnSelfNormalized x := by
  have hsum : (∑ i, c * x i) = c * ∑ i, x i :=
    (Finset.mul_sum Finset.univ x c).symm
  have hsq : (∑ i, (c * x i) ^ 2) = c ^ 2 * ∑ i, (x i) ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  simp only [columnSelfNormalized, hsum, hsq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, abs_of_pos hc]
  exact mul_div_mul_left _ _ hc.ne'

/-- The simultaneous false-discovery count bound for one reference block. -/
theorem falseDiscoveryCount_le {ι : Type*} [DecidableEq ι]
    (selected trueNulls block : Finset ι) (bound : ℕ)
    (hblock : (block ∩ trueNulls).card ≤ bound) :
    (selected ∩ trueNulls).card ≤ min selected.card (bound + (selected \ block).card) := by
  apply le_min
  · apply Finset.card_le_card
    intro j hj
    exact (Finset.mem_inter.mp hj).1
  · calc
      _ ≤ ((block ∩ trueNulls) ∪ (selected \ block)).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hselected, hnull⟩ := Finset.mem_inter.mp hj
        by_cases hmem : j ∈ block
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hmem, hnull⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hselected, hmem⟩))
      _ ≤ (block ∩ trueNulls).card + (selected \ block).card := Finset.card_union_le _ _
      _ ≤ bound + (selected \ block).card := Nat.add_le_add_right hblock _

/-- Each valid reference-block count bound gives an FDP bound for every selected set. -/
theorem falseDiscoveryProportion_le {ι : Type*} [DecidableEq ι]
    (selected trueNulls block : Finset ι) (bound : ℕ)
    (hblock : (block ∩ trueNulls).card ≤ bound) :
    ((selected ∩ trueNulls).card : ℝ) / ((max 1 selected.card : ℕ) : ℝ) ≤
      ((min selected.card (bound + (selected \ block).card) : ℕ) : ℝ) /
        ((max 1 selected.card : ℕ) : ℝ) := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast falseDiscoveryCount_le selected trueNulls block bound hblock
  · positivity

end ModerateDeviations
