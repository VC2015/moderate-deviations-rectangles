import ModerateDeviations.HeterogeneousBetaHessian
import ModerateDeviations.HeterogeneousReplacementStep

/-! Dimension-independent group-displacement bounds for the weighted Taylor step. -/

namespace ModerateDeviations

open scoped BigOperators

noncomputable section

private theorem sum_rpow_le_of_nonneg {C : Type*} [Fintype C] (b : C → ℝ)
    (hb : ∀ c, 0 ≤ b c) {p : ℝ} (hp : 1 ≤ p) :
    ∑ c, b c ^ p ≤ (∑ c, b c) ^ p := by
  let B := ∑ c, b c
  have hB : 0 ≤ B := Finset.sum_nonneg fun c _ => hb c
  have hPow (x : ℝ) (hx : 0 ≤ x) : x ^ p = x * x ^ (p - 1) := by
    rw [← Real.rpow_one_add' hx (by linarith only [hp])]
    congr 1
    ring
  calc
    _ ≤ ∑ c, b c * B ^ (p - 1) := by
      apply Finset.sum_le_sum
      intro c hc
      have hbB : b c ≤ B := Finset.single_le_sum (fun j _ => hb j) hc
      rw [hPow (b c) (hb c)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb c) hbB (by linarith only [hp])) (hb c)
    _ = B ^ p := by rw [← Finset.sum_mul, ← hPow B hB]

private theorem manyGroupL3_le_of_local_moment {C : Type*} [Fintype C] (v b : C → ℝ)
    (hb : ∀ c, 0 ≤ b c) {U p : ℝ} (hU : 0 ≤ U) (hp : 1 ≤ 3 * p)
    (hLocal : ∀ c, |v c| ≤ U * b c ^ p) :
    manyGroupL3 v ≤ U * (∑ c, b c) ^ p := by
  have h₀ : 0 ≤ ∑ c, |v c| ^ (3 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ ∑ c, b c := Finset.sum_nonneg fun c _ => hb c
  have hUpper : ∑ c, |v c| ^ (3 : ℝ) ≤ (U * (∑ c, b c) ^ p) ^ (3 : ℝ) := by
    calc
      _ ≤ ∑ c, (U * b c ^ p) ^ (3 : ℝ) :=
        Finset.sum_le_sum fun c _ => Real.rpow_le_rpow (abs_nonneg _) (hLocal c) (by norm_num)
      _ = U ^ (3 : ℝ) * ∑ c, b c ^ (3 * p) := by
        simp only [Real.mul_rpow hU (Real.rpow_nonneg (hb _) _), ← Real.rpow_mul (hb _),
          mul_comm p (3 : ℝ), Finset.mul_sum]
      _ ≤ U ^ (3 : ℝ) * (∑ c, b c) ^ (3 * p) :=
        mul_le_mul_of_nonneg_left (sum_rpow_le_of_nonneg b hb hp) (Real.rpow_nonneg hU _)
      _ = _ := by
        rw [Real.mul_rpow hU (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
          mul_comm p (3 : ℝ)]
  unfold manyGroupL3
  refine (Real.rpow_le_rpow h₀ hUpper (by norm_num : 0 ≤ (1 / 3 : ℝ))).trans_eq ?_
  rw [← Real.rpow_mul (mul_nonneg hU (Real.rpow_nonneg hB _))]
  norm_num

/-- The mixed derivative norms of all three score displacement vectors are
controlled by the total weighted incoming moment with no group-count factor. -/
theorem ReplacementScoreFamily.displacement_manyGroupL3_le
    {C ι : Type*} [Fintype C] [Fintype ι]
    (F : ReplacementScoreFamily C ι) (hF : F.Valid)
    {temperature q : ℝ} (hT : 0 ≤ temperature) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) :
    let U := replacementScalarEnvelope temperature
    let B := F.moment q
    manyGroupL3 (F.linear temperature) ≤ U * B ^ (1 / q) ∧
      manyGroupL3 (F.quadratic temperature) ≤ U * B ^ (2 / q) ∧
      manyGroupL3 (F.remainder temperature) ≤ 4 * U * B := by
  intro U B
  let b c := ∑ j, F.weight c j * |F.scaledRow c j| ^ q
  have hb (c : C) : 0 ≤ b c := by
    unfold b
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hF.weight_nonneg c j) (Real.rpow_nonneg (abs_nonneg _) _)
  have hq : 0 < q := by linarith only [hq₂]
  have hU : 0 ≤ U := by
    unfold U replacementScalarEnvelope
    positivity
  have hOne : 1 ≤ 3 * (1 / q) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hq, one_mul]
    exact hq₃
  have hTwo : 1 ≤ 3 * (2 / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq, one_mul]
    linarith only [hq₃]
  refine ⟨manyGroupL3_le_of_local_moment _ b hb hU hOne (fun c => (F.displacement_abs_le hF hT hq₂ hq₃ c).1),
    manyGroupL3_le_of_local_moment _ b hb hU hTwo (fun c => (F.displacement_abs_le hF hT hq₂ hq₃ c).2.1),
    ?_⟩
  simpa only [Real.rpow_one] using manyGroupL3_le_of_local_moment (p := 1)
    (F.remainder temperature) b hb (mul_nonneg (by norm_num) hU) (by norm_num)
    (fun c => by simpa only [Real.rpow_one] using (F.displacement_abs_le hF hT hq₂ hq₃ c).2.2)

end

end ModerateDeviations
