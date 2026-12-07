import ModerateDeviations.BoundedRelative
import ModerateDeviations.BridgeMoments
import ModerateDeviations.MultiplierNormalization
import RectangleCLTCompanion.SubexponentialGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trimming arbitrary rectangles for the marginal Orlicz bootstrap

Intersect a prescribed rectangle with a deterministic maximum-norm box.
A nonempty intersection has finite faces, and the change in each exit
probability is bounded by the probability of leaving the box.
-/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators

noncomputable section

/-- A nonempty intersection with the box `‖x‖ ≤ v` is a rectangle whose
finite lower and upper faces have absolute value at most `v`. -/
theorem ClosedRectangle.exists_boundedFaces_inter_norm {d : ℕ}
    (A : ClosedRectangle d) {v : ℝ} (hv : 0 ≤ v)
    (h : (A.carrier ∩ {x | ‖x‖ ≤ v}).Nonempty) :
    ∃ (Q : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, Q.lower j = (lo j : EReal)) ∧ (∀ j, Q.upper j = (hi j : EReal)) ∧
      (∀ j, |lo j| ≤ v ∧ |hi j| ≤ v) ∧
      Q.carrier = A.carrier ∩ {x | ‖x‖ ≤ v} := by
  let l : Fin d → EReal := fun j => max (A.lower j) ((-v : ℝ) : EReal)
  let u : Fin d → EReal := fun j => min (A.upper j) (v : EReal)
  obtain ⟨x, hxA, hxv⟩ := h
  have hCoord (z : Vector d) : ‖z‖ ≤ v ↔ ∀ j, -v ≤ z j ∧ z j ≤ v := by
    rw [pi_norm_le_iff_of_nonneg hv]
    simp only [Real.norm_eq_abs, abs_le]
  have hBetween (j : Fin d) : l j ≤ (x j : EReal) ∧ (x j : EReal) ≤ u j := by
    have hxa := (A.mem_carrier x).mp hxA j
    have hxj := (hCoord x).mp hxv j
    exact ⟨max_le hxa.1 (EReal.coe_le_coe_iff.mpr hxj.1),
      le_min hxa.2 (EReal.coe_le_coe_iff.mpr hxj.2)⟩
  have hOrder (j : Fin d) : l j ≤ u j := (hBetween j).1.trans (hBetween j).2
  have hLower (j : Fin d) : ((-v : ℝ) : EReal) ≤ l j := le_max_right _ _
  have hUpper (j : Fin d) : u j ≤ (v : EReal) := min_le_right _ _
  let Q : ClosedRectangle d := ⟨l, u, hOrder⟩
  let lo : Vector d := fun j => (l j).toReal
  let hi : Vector d := fun j => (u j).toReal
  have hlo (j : Fin d) : (lo j : EReal) = l j :=
    EReal.coe_toReal ((hOrder j).trans_lt ((hUpper j).trans_lt (EReal.coe_lt_top _))).ne
      ((EReal.bot_lt_coe _).trans_le (hLower j)).ne'
  have hhi (j : Fin d) : (hi j : EReal) = u j :=
    EReal.coe_toReal ((hUpper j).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le ((hLower j).trans (hOrder j))).ne'
  refine ⟨Q, lo, hi, fun j => (hlo j).symm, fun j => (hhi j).symm, fun j => ?_, ?_⟩
  · exact ⟨abs_le.mpr
      ⟨EReal.coe_le_coe_iff.mp (by rw [hlo]; exact hLower j),
        EReal.coe_le_coe_iff.mp (by rw [hlo]; exact (hOrder j).trans (hUpper j))⟩,
      abs_le.mpr
      ⟨EReal.coe_le_coe_iff.mp (by rw [hhi]; exact (hLower j).trans (hOrder j)),
        EReal.coe_le_coe_iff.mp (by rw [hhi]; exact hUpper j)⟩⟩
  · ext z
    rw [Set.mem_inter_iff, A.mem_carrier, Q.mem_carrier, Set.mem_setOf_eq, hCoord]
    simp only [Q, l, u, max_le_iff, le_min_iff, EReal.coe_le_coe_iff]
    constructor
    · intro hz
      exact ⟨fun j => ⟨(hz j).1.1, (hz j).2.1⟩, fun j => ⟨(hz j).1.2, (hz j).2.2⟩⟩
    · rintro ⟨hA, hB⟩ j
      exact ⟨⟨(hA j).1, (hB j).1⟩, ⟨(hA j).2, (hB j).2⟩⟩

private theorem trimmedExit_increment {d : ℕ} (P : Measure (Vector d))
    [IsProbabilityMeasure P] (S : Set (Vector d)) {v η : ℝ}
    (hBox : P.real {x | v < ‖x‖} ≤ η) :
    0 ≤ P.real (S ∩ {x | ‖x‖ ≤ v})ᶜ - P.real Sᶜ ∧
      P.real (S ∩ {x | ‖x‖ ≤ v})ᶜ - P.real Sᶜ ≤ η := by
  have hSet : (S ∩ {x | ‖x‖ ≤ v})ᶜ = Sᶜ ∪ {x | v < ‖x‖} := by
    ext x
    change ¬ (x ∈ S ∧ ‖x‖ ≤ v) ↔ x ∉ S ∨ v < ‖x‖
    rw [not_and_or, not_le]
  have hLow := measureReal_mono (μ := P) (Set.compl_subset_compl.mpr Set.inter_subset_left :
    Sᶜ ⊆ (S ∩ {x | ‖x‖ ≤ v})ᶜ)
  have hHigh := measureReal_union_le (μ := P) Sᶜ {x | v < ‖x‖}
  rw [← hSet] at hHigh
  exact ⟨sub_nonneg.mpr hLow, by linarith only [hHigh, hBox]⟩

/-- If the rectangle misses the box, its exit probability is at least
one minus the Gaussian box-tail budget. -/
theorem gaussianExit_ge_one_sub_boxTail_of_empty_inter {d : ℕ} (P : Measure (Vector d))
    [IsProbabilityMeasure P] (A : ClosedRectangle d) {v η : ℝ}
    (hEmpty : A.carrier ∩ {x | ‖x‖ ≤ v} = ∅) (hBox : P.real {x | v < ‖x‖} ≤ η) :
    1 - η ≤ gaussianExitProbability P A := by
  have h := (trimmedExit_increment P A.carrier hBox).2
  rw [hEmpty, Set.compl_empty, measureReal_univ_eq_one] at h
  change 1 - η ≤ P.real A.carrierᶜ
  linarith only [h]

private theorem relativeExit_of_box_inter {d : ℕ} (P G : Measure (Vector d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure G] (A : ClosedRectangle d)
    {v α η δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hTail : α ≤ G.real A.carrierᶜ)
    (hP : P.real {x | v < ‖x‖} ≤ η) (hG : G.real {x | v < ‖x‖} ≤ η)
    (hCompare : |P.real (A.carrier ∩ {x | ‖x‖ ≤ v})ᶜ /
      G.real (A.carrier ∩ {x | ‖x‖ ≤ v})ᶜ - 1| ≤ δ) :
    |P.real A.carrierᶜ / G.real A.carrierᶜ - 1| ≤ δ * (1 + η / α) + η / α := by
  let s := P.real A.carrierᶜ
  let p := G.real A.carrierᶜ
  let s' := P.real (A.carrier ∩ {x | ‖x‖ ≤ v})ᶜ
  let p' := G.real (A.carrier ∩ {x | ‖x‖ ≤ v})ᶜ
  have hp : 0 < p := hα.trans_le hTail
  have hη : 0 ≤ η := measureReal_nonneg.trans hP
  have hsDiff : 0 ≤ s' - s ∧ s' - s ≤ η := trimmedExit_increment P A.carrier hP
  have hpDiff : 0 ≤ p' - p ∧ p' - p ≤ η := trimmedExit_increment G A.carrier hG
  have hp' : 0 < p' := hp.trans_le (sub_nonneg.mp hpDiff.1)
  change |s' / p' - 1| ≤ δ at hCompare
  have hAbs : |s' - p'| ≤ δ * p' := by
    rwa [div_sub_one hp'.ne', abs_div, abs_of_pos hp', div_le_iff₀ hp'] at hCompare
  have hChange : |(p' - p) - (s' - s)| ≤ η :=
    abs_le.mpr ⟨by linarith only [hsDiff.2, hpDiff.1], by linarith only [hpDiff.2, hsDiff.1]⟩
  have hTotal : |s - p| ≤ δ * (p + η) + η := by
    calc
      _ = |(s' - p') + ((p' - p) - (s' - s))| := by congr 1; ring
      _ ≤ |s' - p'| + |(p' - p) - (s' - s)| := abs_add_le _ _
      _ ≤ _ := add_le_add
        (hAbs.trans (mul_le_mul_of_nonneg_left (by linarith only [hpDiff.2]) hδ)) hChange
  have hDiv : η / p ≤ η / α := div_le_div_of_nonneg_left hη hα hTail
  change |s / p - 1| ≤ _
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp]
  calc
    _ ≤ (δ * (p + η) + η) / p := div_le_div_of_nonneg_right hTotal hp.le
    _ = δ * (1 + η / p) + η / p := by field_simp [hp.ne']
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hDiv _) hδ) hDiv

/-- A comparison on bounded-face rectangles extends to a prescribed
arbitrary rectangle, using box-tail bounds for both measures. -/
theorem relativeExit_of_boundedFaces_and_boxTail {d : ℕ} (P G : Measure (Vector d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure G] (A : ClosedRectangle d)
    {v α η δ : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hδ : 0 ≤ δ)
    (hTail : α ≤ gaussianExitProbability G A)
    (hP : P.real {x | v < ‖x‖} ≤ η) (hG : G.real {x | v < ‖x‖} ≤ η)
    (hTrim : ∀ (Q : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, Q.lower j = (lo j : EReal)) → (∀ j, Q.upper j = (hi j : EReal)) →
      (∀ j, |lo j| ≤ v ∧ |hi j| ≤ v) → α ≤ gaussianExitProbability G Q →
      |gaussianExitProbability P Q / gaussianExitProbability G Q - 1| ≤ δ) :
    |gaussianExitProbability P A / gaussianExitProbability G A - 1| ≤
      δ * (1 + η / α) + η / α := by
  refine relativeExit_of_box_inter P G A hα hδ hTail hP hG ?_
  by_cases h : (A.carrier ∩ {x | ‖x‖ ≤ v}).Nonempty
  · obtain ⟨Q, lo, hi, hLo, hHi, hEnds, hQ⟩ := A.exists_boundedFaces_inter_norm hv h
    have hMono : gaussianExitProbability G A ≤ gaussianExitProbability G Q := by
      change G.real A.carrierᶜ ≤ G.real Q.carrierᶜ
      rw [hQ]
      exact measureReal_mono (Set.compl_subset_compl.mpr Set.inter_subset_left)
    rw [← hQ]
    exact hTrim Q lo hi hLo hHi hEnds (hTail.trans hMono)
  · have hEmpty : A.carrier ∩ {x | ‖x‖ ≤ v} = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simpa [hEmpty, measureReal_univ_eq_one] using hδ

/-- A probability bound for each deterministic bounded-face rectangle
suffices for the corresponding bound for a prescribed arbitrary rectangle.
Only the box-tail condition must hold at the same sample as the comparison. -/
theorem relativeExit_prob_of_boundedFaces_and_boxTail
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Measure (Vector d)) [∀ ω, IsProbabilityMeasure (P ω)]
    (G : Measure (Vector d)) [IsProbabilityMeasure G] (A : ClosedRectangle d)
    {v α η δ β βBox : ℝ} (hv : 0 ≤ v) (hα : 0 < α) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hTail : α ≤ gaussianExitProbability G A)
    (hG : G.real {x | v < ‖x‖} ≤ η)
    (hP : μ.real {ω | η < (P ω).real {x | v < ‖x‖}} ≤ βBox)
    (hTrim : ∀ (Q : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, Q.lower j = (lo j : EReal)) → (∀ j, Q.upper j = (hi j : EReal)) →
      (∀ j, |lo j| ≤ v ∧ |hi j| ≤ v) → α ≤ gaussianExitProbability G Q →
      μ.real {ω | δ < |gaussianExitProbability (P ω) Q / gaussianExitProbability G Q - 1|} ≤ β) :
    μ.real {ω | δ * (1 + η / α) + η / α <
      |gaussianExitProbability (P ω) A / gaussianExitProbability G A - 1|} ≤ β + βBox := by
  let S := A.carrier ∩ {x | ‖x‖ ≤ v}
  let E := {ω | δ < |(P ω).real Sᶜ / G.real Sᶜ - 1|}
  let F := {ω | η < (P ω).real {x | v < ‖x‖}}
  have hE : μ.real E ≤ β := by
    by_cases h : S.Nonempty
    · obtain ⟨Q, lo, hi, hLo, hHi, hEnds, hQ⟩ := A.exists_boundedFaces_inter_norm hv h
      have hMono : gaussianExitProbability G A ≤ gaussianExitProbability G Q := by
        change G.real A.carrierᶜ ≤ G.real Q.carrierᶜ
        rw [hQ]
        exact measureReal_mono (Set.compl_subset_compl.mpr Set.inter_subset_left)
      simpa only [gaussianExitProbability, exitProbability, Set.preimage_id, hQ] using
        hTrim Q lo hi hLo hHi hEnds (hTail.trans hMono)
    · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have hSet : E = ∅ := by ext ω; simp [E, hEmpty, measureReal_univ_eq_one, not_lt.mpr hδ]
      rwa [hSet, measureReal_empty]
  have hSub : {ω | δ * (1 + η / α) + η / α <
      |gaussianExitProbability (P ω) A / gaussianExitProbability G A - 1|} ⊆ E ∪ F := by
    intro ω hω
    by_contra hBad
    have hPc : (P ω).real {x | v < ‖x‖} ≤ η :=
      le_of_not_gt (fun hgt => hBad (Or.inr hgt))
    have hEc : |(P ω).real Sᶜ / G.real Sᶜ - 1| ≤ δ :=
      le_of_not_gt (fun hgt => hBad (Or.inl hgt))
    exact (not_lt_of_ge (relativeExit_of_box_inter (P ω) G A hα hδ hTail hPc hG hEc)) hω
  exact (measureReal_mono hSub).trans ((measureReal_union_le E F).trans (add_le_add hE hP))

/-- The actual rectangular factor law supplies the box-tail budget,
including singular covariances and zero row variances. -/
theorem rectangularGaussianLaw_norm_tail_of_row_sq_cap {d n : ℕ}
    (F : Matrix (Fin d) (Fin n) ℝ) {σ t v : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hRows : ∀ j, (∑ i, (F j i) ^ 2) ≤ σ ^ 2)
    (hv : σ * Real.sqrt (2 * t) ≤ v) :
    (rectangularGaussianLaw F).real {x | v < ‖x‖} ≤ 2 * (d : ℝ) * Real.exp (-t) := by
  rw [rectangularGaussianLaw, map_measureReal_apply (measurable_rectangular_mulVec F)
    (measurableSet_lt measurable_const measurable_norm)]
  exact (measureReal_mono (fun x hx => hv.trans_lt (show v < ‖F.mulVec x‖ from hx))).trans
    (standardGaussian_rectangular_norm_tail F hσ ht hRows)

/-- Transfer at a fixed sample, when the conditional and population
Gaussian factor rows both satisfy the specified variance cap. -/
theorem relativeExit_rectangularGaussian_of_boundedFaces {d n m : ℕ}
    (F : Matrix (Fin d) (Fin n) ℝ) (C : Matrix (Fin d) (Fin m) ℝ) (A : ClosedRectangle d)
    {v σ t α δ : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hv : σ * Real.sqrt (2 * t) ≤ v)
    (hα : 0 < α) (hδ : 0 ≤ δ)
    (hTail : α ≤ gaussianExitProbability (rectangularGaussianLaw C) A)
    (hF : ∀ j, (∑ i, (F j i) ^ 2) ≤ σ ^ 2) (hC : ∀ j, (∑ i, (C j i) ^ 2) ≤ σ ^ 2)
    (hTrim : ∀ (Q : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, Q.lower j = (lo j : EReal)) → (∀ j, Q.upper j = (hi j : EReal)) →
      (∀ j, |lo j| ≤ v ∧ |hi j| ≤ v) → α ≤ gaussianExitProbability (rectangularGaussianLaw C) Q →
      |gaussianExitProbability (rectangularGaussianLaw F) Q /
        gaussianExitProbability (rectangularGaussianLaw C) Q - 1| ≤ δ) :
    let η := 2 * (d : ℝ) * Real.exp (-t)
    |gaussianExitProbability (rectangularGaussianLaw F) A /
      gaussianExitProbability (rectangularGaussianLaw C) A - 1| ≤ δ * (1 + η / α) + η / α :=
  relativeExit_of_boundedFaces_and_boxTail (rectangularGaussianLaw F) (rectangularGaussianLaw C) A
    ((mul_nonneg hσ (Real.sqrt_nonneg _)).trans hv) hα hδ hTail
    (rectangularGaussianLaw_norm_tail_of_row_sq_cap F hσ ht hF hv)
    (rectangularGaussianLaw_norm_tail_of_row_sq_cap C hσ ht hC hv) hTrim

/-- Arbitrary-rectangle transfer for rectangular conditional Gaussian
factors. The sampled row variance cap can fail with probability `βRows`. -/
theorem relativeExit_prob_rectangularGaussian_of_boundedFaces
    {Ω : Type*} [MeasurableSpace Ω] {d n m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → Matrix (Fin d) (Fin n) ℝ) (C : Matrix (Fin d) (Fin m) ℝ) (A : ClosedRectangle d)
    {v σ t α δ β βRows : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hv : σ * Real.sqrt (2 * t) ≤ v)
    (hα : 0 < α) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hTail : α ≤ gaussianExitProbability (rectangularGaussianLaw C) A)
    (hC : ∀ j, (∑ i, (C j i) ^ 2) ≤ σ ^ 2)
    (hF : μ.real {ω | ∃ j, σ ^ 2 < ∑ i, (F ω j i) ^ 2} ≤ βRows)
    (hTrim : ∀ (Q : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, Q.lower j = (lo j : EReal)) → (∀ j, Q.upper j = (hi j : EReal)) →
      (∀ j, |lo j| ≤ v ∧ |hi j| ≤ v) → α ≤ gaussianExitProbability (rectangularGaussianLaw C) Q →
      μ.real {ω | δ < |gaussianExitProbability (rectangularGaussianLaw (F ω)) Q /
        gaussianExitProbability (rectangularGaussianLaw C) Q - 1|} ≤ β) :
    let η := 2 * (d : ℝ) * Real.exp (-t)
    μ.real {ω | δ * (1 + η / α) + η / α <
      |gaussianExitProbability (rectangularGaussianLaw (F ω)) A /
        gaussianExitProbability (rectangularGaussianLaw C) A - 1|} ≤ β + βRows := by
  have hV : 0 ≤ v := (mul_nonneg hσ (Real.sqrt_nonneg _)).trans hv
  refine relativeExit_prob_of_boundedFaces_and_boxTail μ (fun ω => rectangularGaussianLaw (F ω))
    (rectangularGaussianLaw C) A hV hα hδ hβ hTail
    (rectangularGaussianLaw_norm_tail_of_row_sq_cap C hσ ht hC hv) ?_ hTrim
  refine (measureReal_mono ?_).trans hF
  intro ω hω
  by_contra hBad
  have hRows (j : Fin d) : (∑ i, (F ω j i) ^ 2) ≤ σ ^ 2 :=
    le_of_not_gt (fun hgt => hBad ⟨j, hgt⟩)
  exact (not_lt_of_ge (rectangularGaussianLaw_norm_tail_of_row_sq_cap (F ω) hσ ht hRows hv)) hω

/-- An upper bound on the raw sample second moment also bounds every
coefficient row of the raw, centered, and standardized multipliers. -/
theorem multiplierCoefficients_row_sq_le_of_rawSecondMoment {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (centered standardized : Bool) (j : Fin d)
    {b : ℝ} (hb : 1 ≤ b)
    (hMoment : (1 / (n : ℝ)) * (∑ i, sample i j ^ 2) ≤ b) :
    (∑ i, (multiplierCoefficients centered standardized sample j i) ^ 2) ≤ b := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  cases standardized
  · have hResidual :
        (∑ i, multiplierResidual centered sample i j ^ 2) ≤ ∑ i, sample i j ^ 2 := by
      cases centered
      · exact le_rfl
      · let m := multiplierSampleMean sample j
        have hMean : (∑ i, sample i j) = (n : ℝ) * m := by
          dsimp only [m, multiplierSampleMean]
          rw [← mul_assoc, mul_inv_cancel₀ hn₀.ne', one_mul]
        change (∑ i, (sample i j - m) ^ 2) ≤ _
        have hSquare (x : ℝ) : (x - m) ^ 2 = x ^ 2 - 2 * m * x + m ^ 2 := by ring
        simp only [hSquare, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hMean]
        nlinarith only [mul_nonneg hn₀.le (sq_nonneg m)]
    calc
      _ = (∑ i, multiplierResidual centered sample i j ^ 2) / (n : ℝ) := by
        change (∑ i, (multiplierResidual centered sample i j / Real.sqrt (n : ℝ)) ^ 2) = _
        simp only [div_pow, Real.sq_sqrt hn₀.le]
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ (∑ i, sample i j ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hResidual hn₀.le
      _ ≤ _ := by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using hMoment
  · let D := multiplierDenominator centered true sample j
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    by_cases hD0 : D = 0
    · simpa only [multiplierCoefficients, show multiplierDenominator centered true sample j = 0
        from hD0, div_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
        zero_le_one.trans hb
    · have hGram := multiplierCoefficients_standardized_gram_diagonal centered sample j
        (lt_of_le_of_ne hD (Ne.symm hD0))
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at hGram
      exact hGram.le.trans hb

/-- Extend a prescribed bounded-face estimate to all rectangles for any
of the actual Gaussian multiplier laws. A variance cap of two for the
raw empirical second moments is sufficient for all centering choices. -/
theorem orliczMultiplier_relative_prob_of_boundedFaces
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (centered standardized : Bool) (A : ClosedRectangle d)
    {α δ β βVar : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hVar : μ.real {ω | ∃ j, 2 < empiricalSecondMoment X ω j} ≤ βVar)
    (hTrim : ∀ (Q : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, Q.lower j = (lo j : EReal)) → (∀ j, Q.upper j = (hi j : EReal)) →
      (let v := 2 * Real.sqrt (2 * rectangleLogScale n d α)
       ∀ j, |lo j| ≤ v ∧ |hi j| ≤ v) →
      α ≤ gaussianExitProbability h.gaussianTarget Q →
      μ.real {ω | δ < |multiplierConditionalExit centered standardized X Q.carrier ω /
        gaussianExitProbability h.gaussianTarget Q - 1|} ≤ β) :
    μ.real {ω | δ * (1 + 2 / (n : ℝ)) + 2 / (n : ℝ) <
      |multiplierConditionalExit centered standardized X A.carrier ω /
        gaussianExitProbability h.gaussianTarget A - 1|} ≤ β + βVar := by
  let H := rectangleLogScale n d α
  let v := 2 * Real.sqrt (2 * H)
  let F := fun ω => multiplierCoefficients centered standardized (fun i => X i ω)
  let C := h.gaussianFactor
  have hn : 0 < n := Nat.zero_lt_of_lt h.sampleSize
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr h.dimension
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hd₁ : (1 : ℝ) ≤ d := by
    exact_mod_cast (show 1 ≤ d from Nat.one_le_iff_ne_zero.mpr h.dimension.ne')
  have he₁ : (1 : ℝ) ≤ Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hArg : 0 < Real.exp 1 * (n : ℝ) * (d : ℝ) / α := by positivity
  have hH : 0 ≤ H := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hα).mpr
    simpa only [one_mul] using hα₁.trans
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he₁ hn₁) hd₁)
  have hC (j : Fin d) : (∑ i, (C j i) ^ 2) ≤ (2 : ℝ) ^ 2 := by
    have hDiag : (C * C.transpose) j j = 1 := by
      rw [show C = h.gaussianFactor from rfl, h.gaussianFactor_covariance, h.correlation_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at hDiag
    linarith only [hDiag]
  have hG : rectangularGaussianLaw C = h.gaussianTarget :=
    rectangularGaussianLaw_eq_gaussianLaw C h.gaussianFactor rfl
  have hF (ω : Ω) : rectangularGaussianLaw (F ω) =
      multiplierLaw centered standardized (fun i => X i ω) := rfl
  have hRows : μ.real {ω | ∃ j, (2 : ℝ) ^ 2 < ∑ i, (F ω j i) ^ 2} ≤ βVar := by
    refine (measureReal_mono ?_).trans hVar
    rintro ω ⟨j, hj⟩
    refine ⟨j, lt_of_not_ge (fun hle => ?_)⟩
    exact (not_lt_of_ge ((multiplierCoefficients_row_sq_le_of_rawSecondMoment hn
      (fun i => X i ω) centered standardized j (by norm_num : (1 : ℝ) ≤ 2) hle).trans
      (by norm_num : (2 : ℝ) ≤ 2 ^ 2))) hj
  have hBound := relativeExit_prob_rectangularGaussian_of_boundedFaces μ F C A
    (v := v) (σ := 2) (t := H) (by norm_num) hH le_rfl hα hδ hβ
    (by simpa only [hG] using hTail) hC hRows
    (fun Q lo hi hLo hHi hEnds hLevel => by
      simpa only [hG, hF, gaussianExitProbability, exitProbability, Set.preimage_id,
        multiplierConditionalExit] using hTrim Q lo hi hLo hHi hEnds
        (by simpa only [hG] using hLevel))
  have hRatio : (2 * (d : ℝ) * Real.exp (-H)) / α ≤ 2 / (n : ℝ) := by
    have hExact : (2 * (d : ℝ) * Real.exp (-H)) / α = 2 / (Real.exp 1 * (n : ℝ)) := by
      simp only [H, rectangleLogScale, Real.exp_neg, Real.exp_log hArg]
      field_simp [hn₀.ne', hd₀.ne', hα.ne', (Real.exp_pos 1).ne']
      ring
    rw [hExact]
    exact div_le_div_of_nonneg_left (by norm_num) hn₀
      (le_mul_of_one_le_left hn₀.le he₁)
  refine (measureReal_mono ?_).trans hBound
  intro ω hω
  change δ * (1 + (2 * (d : ℝ) * Real.exp (-H)) / α) +
    (2 * (d : ℝ) * Real.exp (-H)) / α <
      |gaussianExitProbability (rectangularGaussianLaw (F ω)) A /
        gaussianExitProbability (rectangularGaussianLaw C) A - 1|
  rw [hG, hF]
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hRatio _) hδ) hRatio).trans_lt hω

end

end ModerateDeviations
