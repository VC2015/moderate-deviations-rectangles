import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! The replication count and scalar estimate in Lemma 2.1 (lem:root). -/

namespace ModerateDeviations

noncomputable section

/-- Number of independent copies used for a Gaussian exit probability. -/
def replicationCount (p : ℝ) : ℕ :=
  if p ≤ 1 / 2 then ⌊1 / p⌋₊ else 1

/-- The baseline survival probability on the replicated space is at least
one quarter in the branch where the replication count can exceed one. -/
private theorem survival_lower {p : ℝ} {k : ℕ}
    (hp : p ≤ 1 / 2) (hk : 2 ≤ k) (hkp : (k : ℝ) * p ≤ 1) :
    (1 / 4 : ℝ) ≤ (1 - p) ^ k := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase : (1 / 2 : ℝ) ≤ (1 - p) ^ ((k : ℝ) / 2) := by
    have hBernoulli : 1 + ((k : ℝ) / 2) * (-p) ≤ (1 - p) ^ ((k : ℝ) / 2) := by
      simpa only [sub_eq_add_neg] using
        (one_add_mul_self_le_rpow_one_add (s := -p) (p := (k : ℝ) / 2)
          (by linarith) (by linarith))
    exact (show (1 / 2 : ℝ) ≤ 1 + ((k : ℝ) / 2) * (-p) by
      nlinarith only [hkp]).trans hBernoulli
  have hp' : 0 < 1 - p := by linarith
  calc
    (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
    _ ≤ (1 - p) ^ ((k : ℝ) / 2) * (1 - p) ^ ((k : ℝ) / 2) :=
      mul_le_mul hbase hbase (by norm_num) (by positivity)
    _ = (1 - p) ^ k := by
      rw [← Real.rpow_add hp',
        show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring, Real.rpow_natCast]

/-- A difference of powers dominates the interval length times a lower bound
for the derivative of the power on that interval. -/
private theorem mul_sub_pow_le_sub_pow {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ha₁ : a ≤ 1) (k : ℕ) :
    (k : ℝ) * (b - a) * a ^ k ≤ b ^ k - a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgap : 0 ≤ b - a := sub_nonneg.mpr hab
    have hstep : a ^ (k + 1) ≤ a ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ha _) ha₁
    calc
      ((k + 1 : ℕ) : ℝ) * (b - a) * a ^ (k + 1) =
          (((k : ℝ) * (b - a)) * a ^ k) * a + (b - a) * a ^ (k + 1) := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      _ ≤ (b ^ k - a ^ k) * a + (b - a) * a ^ k :=
        add_le_add (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left hstep hgap)
      _ ≤ (b ^ k - a ^ k) * a + (b - a) * b ^ k :=
        add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab k) hgap) _
      _ = b ^ (k + 1) - a ^ (k + 1) := by
        simp only [pow_succ]
        ring

private theorem abs_pow_sub_lower {a b : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (ha' : 1 / 8 ≤ a ^ k) (hb' : 1 / 8 ≤ b ^ k) :
    (k : ℝ) * |a - b| / 8 ≤ |a ^ k - b ^ k| := by
  have ordered (x y : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hxy : x ≤ y)
      (hx' : 1 / 8 ≤ x ^ k) : (k : ℝ) * (y - x) / 8 ≤ y ^ k - x ^ k := by
    calc
      (k : ℝ) * (y - x) / 8 = (k : ℝ) * (y - x) * (1 / 8) := by ring
      _ ≤ (k : ℝ) * (y - x) * x ^ k :=
        mul_le_mul_of_nonneg_left hx' (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hxy))
      _ ≤ y ^ k - x ^ k := mul_sub_pow_le_sub_pow hx hxy hx₁ k
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab k)), neg_sub] using
        (ordered a b ha ha₁ hab ha' :
          (k : ℝ) * (b - a) / 8 ≤ b ^ k - a ^ k)
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba k))] using
        (ordered b a hb hb₁ hba hb' :
          (k : ℝ) * (a - b) / 8 ≤ a ^ k - b ^ k)

/-- Lemma 2.1. An additive error at most one eighth on independent copies
implies a relative error at most sixteen times as large on one copy. -/
theorem root {p s ε : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hε : ε ≤ 1 / 8)
    (h : |(1 - s) ^ replicationCount p - (1 - p) ^ replicationCount p| ≤ ε) :
    |s / p - 1| ≤ 16 * ε := by
  have hε₀ : 0 ≤ ε := (abs_nonneg _).trans h
  have habs : |(1 - s) - (1 - p)| = |s - p| := by
    rw [show (1 - s) - (1 - p) = -(s - p) by ring, abs_neg]
  have hratio : |s / p - 1| = |s - p| / p := by
    have hdiv : (s - p) / p = s / p - 1 := by rw [sub_div, div_self hp.ne']
    rw [← hdiv, abs_div, abs_of_pos hp]
  rw [hratio, div_le_iff₀ hp]
  by_cases hp₂ : p ≤ 1 / 2
  · rw [replicationCount, if_pos hp₂] at h
    let k := ⌊1 / p⌋₊
    change |(1 - s) ^ k - (1 - p) ^ k| ≤ ε at h
    have htwo : (2 : ℝ) ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
    have hk : 2 ≤ k := (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr (by simpa using htwo)
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk₀ : 0 < (k : ℝ) := by linarith
    have hkp_upper : (k : ℝ) * p ≤ 1 :=
      (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg zero_le_one hp.le))
    have hkp_lower : (1 / 2 : ℝ) ≤ (k : ℝ) * p := by
      have hf : (1 / p) / 2 < (k : ℝ) := Nat.div_two_lt_floor ((by norm_num : (1 : ℝ) ≤ 2).trans htwo)
      rw [show (1 / p) / 2 = (1 / 2) / p by ring] at hf
      exact ((div_lt_iff₀ hp).mp hf).le
    have hbaseline : (1 / 4 : ℝ) ≤ (1 - p) ^ k := survival_lower hp₂ hk hkp_upper
    have hsample : (1 / 8 : ℝ) ≤ (1 - s) ^ k := by
      linarith [(abs_le.mp h).1]
    have hpow := abs_pow_sub_lower (a := 1 - s) (b := 1 - p) (k := k)
      (sub_nonneg.mpr hs₁) (by linarith) (sub_nonneg.mpr hp₁) (by linarith)
      hsample (by linarith)
    rw [habs] at hpow
    have herr := hpow.trans h
    apply (mul_le_mul_left hk₀).mp
    calc
      (k : ℝ) * |s - p| ≤ 8 * ε := by linarith
      _ = (16 * ε) * (1 / 2) := by ring
      _ ≤ (16 * ε) * ((k : ℝ) * p) := mul_le_mul_of_nonneg_left hkp_lower (by positivity)
      _ = (k : ℝ) * (16 * ε * p) := by ring
  · simp only [replicationCount, if_neg hp₂, pow_one, habs] at h
    calc
      |s - p| ≤ ε := h
      _ = ε * 1 := by ring
      _ ≤ ε * (16 * p) := mul_le_mul_of_nonneg_left (by linarith [lt_of_not_ge hp₂]) hε₀
      _ = 16 * ε * p := by ring

end
end ModerateDeviations
