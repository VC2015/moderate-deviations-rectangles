import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

noncomputable section

namespace ModerateDeviations

variable {ι : Type*} [Fintype ι]

/-- Benjamini–Hochberg's threshold at rank `r`. -/
def bhThreshold (ι : Type*) [Fintype ι] (q : ℝ) (r : ℕ) : ℝ :=
  q * (r : ℝ) / (Fintype.card ι : ℝ)

theorem bhThreshold_mono {q : ℝ} (hq : 0 ≤ q) : Monotone (bhThreshold ι q) := by
  intro r s hrs
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrs) hq)
    (Nat.cast_nonneg _)

/-- The hypotheses whose p-values are at most the rank-`r` threshold. -/
def bhRejectedAt (q : ℝ) (p : ι → ℝ) (r : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => p i ≤ bhThreshold ι q r)

@[simp] theorem mem_bhRejectedAt {q : ℝ} {p : ι → ℝ} {r : ℕ} {i : ι} :
    i ∈ bhRejectedAt q p r ↔ p i ≤ bhThreshold ι q r := by
  classical
  simp [bhRejectedAt]

private def bhRanks (q : ℝ) (p : ι → ℝ) : Finset ℕ :=
  (Finset.range (Fintype.card ι + 1)).filter (fun r => r ≤ (bhRejectedAt q p r).card)

private theorem mem_bhRanks {q : ℝ} {p : ι → ℝ} {r : ℕ} :
    r ∈ bhRanks q p ↔ r ≤ Fintype.card ι ∧ r ≤ (bhRejectedAt q p r).card := by
  simp [bhRanks, Nat.lt_succ_iff]

private theorem zero_mem_bhRanks (q : ℝ) (p : ι → ℝ) : 0 ∈ bhRanks q p :=
  mem_bhRanks.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The largest rank at which at least that many p-values pass the BH threshold. -/
def bhNumber (q : ℝ) (p : ι → ℝ) : ℕ :=
  (bhRanks q p).max' ⟨0, zero_mem_bhRanks q p⟩

theorem bhNumber_le_card (q : ℝ) (p : ι → ℝ) : bhNumber q p ≤ Fintype.card ι :=
  (mem_bhRanks.mp (Finset.max'_mem _ _ : bhNumber q p ∈ bhRanks q p)).1

theorem bhNumber_le_card_rejectedAt (q : ℝ) (p : ι → ℝ) :
    bhNumber q p ≤ (bhRejectedAt q p (bhNumber q p)).card :=
  (mem_bhRanks.mp (Finset.max'_mem _ _ : bhNumber q p ∈ bhRanks q p)).2

theorem le_bhNumber_of_le_card_rejectedAt {q : ℝ} {p : ι → ℝ} {r : ℕ}
    (hr : r ≤ (bhRejectedAt q p r).card) : r ≤ bhNumber q p := by
  exact Finset.le_max' _ _ (mem_bhRanks.mpr ⟨hr.trans (Finset.card_le_univ _), hr⟩)

/-- The p-value cutoff chosen by the BH step-up rule. -/
def bhCutoff (q : ℝ) (p : ι → ℝ) : ℝ := bhThreshold ι q (bhNumber q p)

/-- The rejected hypotheses at the chosen BH cutoff. -/
def bhRejected (q : ℝ) (p : ι → ℝ) : Finset ι := bhRejectedAt q p (bhNumber q p)

@[simp] theorem mem_bhRejected {q : ℝ} {p : ι → ℝ} {i : ι} :
    i ∈ bhRejected q p ↔ p i ≤ bhCutoff q p := mem_bhRejectedAt

theorem card_bhRejected {q : ℝ} (hq : 0 ≤ q) (p : ι → ℝ) :
    (bhRejected q p).card = bhNumber q p := by
  have h₁ : bhNumber q p ≤ (bhRejected q p).card := bhNumber_le_card_rejectedAt q p
  refine le_antisymm (le_bhNumber_of_le_card_rejectedAt ?_) h₁
  apply Finset.card_le_card
  intro i hi
  exact mem_bhRejectedAt.mpr
    ((mem_bhRejected.mp hi).trans (bhThreshold_mono hq h₁))

section LeaveOneOut

variable [DecidableEq ι]

private theorem bhRejectedAt_subset_update_zero {q : ℝ} {p : ι → ℝ} {i : ι}
    (hi : 0 ≤ p i) (r : ℕ) :
    bhRejectedAt q p r ⊆ bhRejectedAt q (Function.update p i 0) r := by
  intro j hj
  have hp := mem_bhRejectedAt.mp hj
  apply mem_bhRejectedAt.mpr
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    exact hi.trans hp
  · rw [Function.update_of_ne hji]
    exact hp

private theorem bhRejectedAt_update_zero_eq {q : ℝ} {p : ι → ℝ} {i : ι} {r : ℕ}
    (hi : 0 ≤ p i) (hpr : p i ≤ bhThreshold ι q r) :
    bhRejectedAt q (Function.update p i 0) r = bhRejectedAt q p r := by
  refine Finset.Subset.antisymm ?_ (bhRejectedAt_subset_update_zero hi r)
  intro j hj
  apply mem_bhRejectedAt.mpr
  by_cases hji : j = i
  · exact hji ▸ hpr
  · simpa only [Function.update_of_ne hji] using mem_bhRejectedAt.mp hj

/-- Replacing a nonnegative p-value by zero can only increase the BH count. -/
theorem bhNumber_le_update_zero {q : ℝ} {p : ι → ℝ} {i : ι} (hi : 0 ≤ p i) :
    bhNumber q p ≤ bhNumber q (Function.update p i 0) :=
  le_bhNumber_of_le_card_rejectedAt ((bhNumber_le_card_rejectedAt q p).trans
    (Finset.card_le_card (bhRejectedAt_subset_update_zero hi _)))

/-- The BH leave-one-out event at rank `r`, including ties at its cutoff. -/
theorem bhRejected_number_iff_update_zero {q : ℝ} (hq : 0 ≤ q) {p : ι → ℝ} {i : ι}
    (hi : 0 ≤ p i) (r : ℕ) :
    (i ∈ bhRejected q p ∧ bhNumber q p = r) ↔
      p i ≤ bhThreshold ι q r ∧ bhNumber q (Function.update p i 0) = r := by
  have hle := bhNumber_le_update_zero (q := q) hi
  constructor
  · rintro ⟨hrej, hr⟩
    have hpr : p i ≤ bhThreshold ι q (bhNumber q p) := mem_bhRejected.mp hrej
    have hsame := bhRejectedAt_update_zero_eq hi (hpr.trans (bhThreshold_mono hq hle))
    have hadmissible := bhNumber_le_card_rejectedAt q (Function.update p i 0)
    rw [hsame] at hadmissible
    exact ⟨hr ▸ hpr, (le_antisymm (le_bhNumber_of_le_card_rejectedAt hadmissible) hle).trans hr⟩
  · rintro ⟨hpr, hr⟩
    have hadmissible := bhNumber_le_card_rejectedAt q (Function.update p i 0)
    rw [hr, bhRejectedAt_update_zero_eq hi hpr] at hadmissible
    have hcount : bhNumber q p = r :=
      le_antisymm (hle.trans_eq hr) (le_bhNumber_of_le_card_rejectedAt hadmissible)
    exact ⟨mem_bhRejected.mpr (by simpa only [bhCutoff, hcount] using hpr), hcount⟩

/-- Rejection of one hypothesis can be checked against its leave-one-out cutoff. -/
theorem mem_bhRejected_iff_update_zero {q : ℝ} (hq : 0 ≤ q) {p : ι → ℝ} {i : ι}
    (hi : 0 ≤ p i) :
    i ∈ bhRejected q p ↔ p i ≤ bhCutoff q (Function.update p i 0) := by
  constructor
  · intro hrej
    obtain ⟨hp, hn⟩ := (bhRejected_number_iff_update_zero hq hi _).mp ⟨hrej, rfl⟩
    simpa only [bhCutoff, hn] using hp
  · intro hp
    exact ((bhRejected_number_iff_update_zero hq hi _).mpr ⟨hp, rfl⟩).1

end LeaveOneOut

end ModerateDeviations
