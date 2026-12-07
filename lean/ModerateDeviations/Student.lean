import Mathlib

open scoped BigOperators

noncomputable section

namespace ModerateDeviations

/-- The mean of one column of observations. -/
def columnMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / (n : ℝ)

/-- The sample variance, with denominator `n - 1`. -/
def columnSampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - columnMean x) ^ 2) / ((n : ℝ) - 1)

private theorem columnMean_mul_count {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (n : ℝ) * columnMean x = ∑ i, x i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [columnMean, mul_comm (n : ℝ), div_mul_cancel₀ _ hn']

private theorem sum_sq_sub_const {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, (x i - a) ^ 2) =
      (∑ i, (x i) ^ 2) - (2 * a) * (∑ i, x i) + (n : ℝ) * a ^ 2 := by
  calc
    _ = ∑ i, ((x i) ^ 2 - (2 * a) * x i + a ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Centering at the sample mean reduces the squared norm by its mean shift. -/
theorem centered_sample_sum_squares {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (μ : ℝ) :
    (∑ i, (x i - columnMean x) ^ 2) =
      (∑ i, (x i - μ) ^ 2) - (n : ℝ) * (columnMean x - μ) ^ 2 := by
  rw [sum_sq_sub_const x (columnMean x), sum_sq_sub_const x μ, ← columnMean_mul_count hn x]
  ring

/-- The first equality in the sample variance identity in Section 5.1. -/
theorem column_sample_variance_identity {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (μ : ℝ) :
    ((n : ℝ) - 1) * columnSampleVariance x =
      (∑ i, (x i - μ) ^ 2) - (n : ℝ) * (columnMean x - μ) ^ 2 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  rw [columnSampleVariance, mul_comm ((n : ℝ) - 1),
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hn'))]
  exact centered_sample_sum_squares (by omega) x μ

/-- The self-normalized ratio about the candidate mean, defined as zero at zero norm. -/
def columnRatioAbout {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  (∑ i, (x i - μ)) / Real.sqrt (∑ i, (x i - μ) ^ 2)

private theorem ratio_sq_mul_sum_squares {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) :
    (columnRatioAbout x μ) ^ 2 * (∑ i, (x i - μ) ^ 2) = (∑ i, (x i - μ)) ^ 2 := by
  let Q := ∑ i, (x i - μ) ^ 2
  let S := ∑ i, (x i - μ)
  change (S / Real.sqrt Q) ^ 2 * Q = S ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg (x i - μ)
  by_cases hz : Q = 0
  · have hS : S = 0 := by
      change (∑ i, (x i - μ)) = 0
      apply Finset.sum_eq_zero
      intro i hi
      have hi_le : (x i - μ) ^ 2 ≤ Q :=
        Finset.single_le_sum (f := fun j => (x j - μ) ^ 2)
          (fun j _ => sq_nonneg (x j - μ)) hi
      rw [hz] at hi_le
      exact sq_eq_zero_iff.mp (le_antisymm hi_le (sq_nonneg (x i - μ)))
    simp [hz, hS]
  · rw [div_pow, Real.sq_sqrt hQ, div_mul_cancel₀ _ hz]

/-- The second equality in the sample variance identity in Section 5.1. -/
theorem column_sample_variance_ratio_identity {n : ℕ} (hn : 1 < n)
    (x : Fin n → ℝ) (μ : ℝ) :
    ((n : ℝ) - 1) * columnSampleVariance x =
      (1 - (columnRatioAbout x μ) ^ 2 / (n : ℝ)) * (∑ i, (x i - μ) ^ 2) := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn0
  have hsum : (∑ i, (x i - μ)) = (n : ℝ) * (columnMean x - μ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← columnMean_mul_count hn0 x]
    ring
  rw [column_sample_variance_identity hn x μ]
  calc
    _ = (∑ i, (x i - μ) ^ 2) - (∑ i, (x i - μ)) ^ 2 / (n : ℝ) := by
      rw [hsum]
      field_simp [hn'] <;> ring
    _ = _ := by
      rw [← ratio_sq_mul_sum_squares x μ]
      simp only [div_eq_mul_inv]
      ring

end ModerateDeviations
