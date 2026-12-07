import ModerateDeviations.TransitionTripleGram
import ModerateDeviations.MaximumScales

/-! The determinant cutoff in the local Gaussian face estimate. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped Matrix BigOperators

private theorem transitionTriple_exp_mul_count_le_tail
    {a c x p : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 < x)
    {d : ℕ} (hd : 0 < d) (hScale : a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2)
    (hp : (gaussianReal 0 1).real (Set.Ioi ((1 + c / 12) * x)) ≤ p) :
    (2 * (d : ℝ)) ^ 3 * Real.exp (-(8 + 3 / a) * x ^ 2) ≤
      (8 * Real.exp 2 / gaussianTailLowerConstant) * p := by
  let t := (1 + c / 12) * x
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hLog : Real.log (d : ℝ) ≤ x ^ 2 / a := by
    rw [Real.log_mul (Real.exp_ne_zero _) hd₀.ne', Real.log_exp] at hScale
    exact (le_div_iff₀ ha).mpr (by nlinarith only [hScale, ha])
  have hDim : (d : ℝ) ^ 3 ≤ Real.exp (3 / a * x ^ 2) := by
    rw [← Real.exp_log hd₀, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    calc
      _ ≤ 3 * (x ^ 2 / a) := mul_le_mul_of_nonneg_left hLog (by norm_num)
      _ = _ := by ring
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht₂ : t ≤ 2 * x := by
    dsimp only [t]
    apply mul_le_mul_of_nonneg_right _ hx.le
    linarith only [hc₁]
  have htExp : (t + 1) ^ 2 ≤ 8 * x ^ 2 + 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ t + 1 by positivity) (add_le_add_right ht₂ 1) 2
    nlinarith only [h, sq_nonneg (2 * x - 1)]
  have hLower : gaussianTailLowerConstant * Real.exp (-(t + 1) ^ 2) ≤ p := by
    refine (GenericChaining.standardGaussian_upper_tail_exp_lower_bound
      (show 0 ≤ t + 1 by positivity)).trans ((measureReal_mono ?_).trans hp)
    intro z hz
    exact lt_of_lt_of_le (lt_add_one t) hz
  have hTail : gaussianTailLowerConstant * Real.exp (-(8 * x ^ 2 + 2)) ≤ p :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htExp))
      gaussianTailLowerConstant_pos.le).trans hLower
  calc
    _ = 8 * (d : ℝ) ^ 3 * Real.exp (-(8 + 3 / a) * x ^ 2) := by ring
    _ ≤ 8 * Real.exp (3 / a * x ^ 2) * Real.exp (-(8 + 3 / a) * x ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDim (by norm_num)) (Real.exp_nonneg _)
    _ = 8 * Real.exp (-(8 * x ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = (8 * Real.exp 2 / gaussianTailLowerConstant) *
        (gaussianTailLowerConstant * Real.exp (-(8 * x ^ 2 + 2))) := by
      rw [show -(8 * x ^ 2 + 2) = -(8 * x ^ 2) - 2 by ring, Real.exp_sub]
      field_simp [gaussianTailLowerConstant_pos.ne', Real.exp_ne_zero 2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTail (div_nonneg (by positivity) gaussianTailLowerConstant_pos.le)

/-- A determinant cutoff depending only on the threshold-scale constant and gap. -/
def transitionTripleSmallDetCutoff (a c : ℝ) : ℝ :=
  min (c / 2) (c ^ 3 / (4 * (8 + 3 / a)))

theorem transitionTripleSmallDetCutoff_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < transitionTripleSmallDetCutoff a c := by
  unfold transitionTripleSmallDetCutoff
  exact lt_min (by positivity) (by positivity)

private theorem transitionTriple_small_det_exp_le
    {a c x u : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hx : a ≤ x ^ 2)
    (hu : 0 < u) (hCutoff : u ≤ transitionTripleSmallDetCutoff a c) :
    (Real.sqrt u)⁻¹ * Real.exp (-(c ^ 3 * x ^ 2 / u) / 2) ≤
      (c ^ 3 * a / 4)⁻¹ * Real.exp (-(8 + 3 / a) * x ^ 2) := by
  let A := c ^ 3 * a / 4
  let y := (c ^ 3 * x ^ 2) / (4 * u)
  have hA : 0 < A := by dsimp [A]; positivity
  have hu₁ : u ≤ 1 := (hCutoff.trans (min_le_left _ _)).trans (by linarith only [hc₁])
  have hs : u ≤ Real.sqrt u := by
    have hS₁ := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hu₁⟩
    calc
      u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu.le).symm
      _ ≤ Real.sqrt u * 1 := mul_le_mul_of_nonneg_left hS₁ (Real.sqrt_nonneg _)
      _ = Real.sqrt u := mul_one _
  have hRatio : A / u ≤ y := by
    dsimp only [A, y]
    rw [div_div]
    have hDiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ c ^ 3 by positivity)) (show 0 ≤ 4 * u by positivity)
    exact hDiv
  have hPrefactor : (Real.sqrt u)⁻¹ ≤ A⁻¹ * Real.exp y := by
    have hExp : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
    calc
      _ ≤ u⁻¹ := inv_anti₀ hu hs
      _ = A⁻¹ * (A / u) := by field_simp [hA.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRatio.trans hExp) (inv_nonneg.mpr hA.le)
  have hRate : (8 + 3 / a) * x ^ 2 ≤ y := by
    let K := 8 + 3 / a
    have hK : 0 < K := by dsimp [K]; positivity
    have huUpper : u ≤ c ^ 3 / (4 * K) := hCutoff.trans (min_le_right _ _)
    have h := (le_div_iff₀ (mul_pos (by norm_num) hK)).mp huUpper
    dsimp only [y]
    apply (le_div_iff₀ (show 0 < 4 * u by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg x)
    change K * x ^ 2 * (4 * u) ≤ _
    nlinarith only [hh]
  have hExponent : -(c ^ 3 * x ^ 2 / u) / 2 = -2 * y := by dsimp only [y]; ring
  rw [hExponent]
  calc
    _ ≤ (A⁻¹ * Real.exp y) * Real.exp (-2 * y) :=
      mul_le_mul_of_nonneg_right hPrefactor (Real.exp_nonneg _)
    _ = A⁻¹ * Real.exp (-y) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hRate)) (inv_nonneg.mpr hA.le)
    _ = _ := by dsimp only [A]; rw [neg_mul]

/-- The total density of the near-singular compatible triples is bounded in
units of the exit probability. The weights can be the true face densities or
any quantities bounded by the three-dimensional marginal Gaussian densities. -/
theorem transitionTriple_smallDet_sum_le_exit {ι : Type*}
    (s : Finset ι) {d : ℕ} (hd : 0 < d) (hCount : s.card ≤ (2 * d) ^ 3)
    {a c x p C : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hx : 0 < x)
    (hScale : a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2)
    (hp : (gaussianReal 0 1).real (Set.Ioi ((1 + c / 12) * x)) ≤ p) (hC : 0 ≤ C)
    (H : ι → Matrix (Fin 3) (Fin 3) ℝ) (t : ι → Fin 3 → ℝ) (weight : ι → ℝ)
    (hH : ∀ i ∈ s, (H i).PosDef) (hDiag : ∀ i ∈ s, ∀ j, H i j j = 1)
    (hGap : ∀ i ∈ s, ∀ j k, j ≠ k → H i j k ≤ 1 - c)
    (hBand : ∀ i ∈ s, ∀ j, |t i j - x| ≤ c / 12 * x)
    (hCutoff : ∀ i ∈ s, (H i).det ≤ transitionTripleSmallDetCutoff a c)
    (hWeight : ∀ i ∈ s, weight i ≤ C * (Real.sqrt (H i).det)⁻¹ *
      Real.exp (-(dotProduct (t i) ((H i)⁻¹ *ᵥ t i)) / 2)) :
    ∑ i ∈ s, weight i ≤
      (C * (c ^ 3 * a / 4)⁻¹ * (8 * Real.exp 2 / gaussianTailLowerConstant)) * p := by
  let A := c ^ 3 * a / 4
  let W := Real.exp (-(8 + 3 / a) * x ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hx₂ : a ≤ x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (log_exp_mul_nat_ge_one hd) ha.le
    simpa only [mul_one] using h.trans hScale
  have hTerm (i : ι) (hi : i ∈ s) : weight i ≤ C * A⁻¹ * W := by
    have hD := (hH i hi).det_pos
    have hQuad := transitionTriple_quadratic_inv_lower_bound (hH i hi) (hDiag i hi)
      hc hx (hGap i hi) (t i) (hBand i hi)
    have hExp := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hQuad)
      (show (0 : ℝ) ≤ 2 by norm_num))
    calc
      _ ≤ C * (Real.sqrt (H i).det)⁻¹ *
          Real.exp (-(dotProduct (t i) ((H i)⁻¹ *ᵥ t i)) / 2) := hWeight i hi
      _ ≤ C * (Real.sqrt (H i).det)⁻¹ * Real.exp (-(c ^ 3 * x ^ 2 / (H i).det) / 2) :=
        mul_le_mul_of_nonneg_left hExp (mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      _ = C * ((Real.sqrt (H i).det)⁻¹ * Real.exp (-(c ^ 3 * x ^ 2 / (H i).det) / 2)) := mul_assoc _ _ _
      _ ≤ C * (A⁻¹ * W) := mul_le_mul_of_nonneg_left
        (transitionTriple_small_det_exp_le ha hc hc₁ hx₂ hD (hCutoff i hi)) hC
      _ = _ := (mul_assoc _ _ _).symm
  have hCard : (s.card : ℝ) ≤ (2 * (d : ℝ)) ^ 3 := by exact_mod_cast hCount
  calc
    _ ≤ ∑ _i ∈ s, C * A⁻¹ * W := Finset.sum_le_sum hTerm
    _ = (s.card : ℝ) * (C * A⁻¹ * W) := by simp [nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ)) ^ 3 * (C * A⁻¹ * W) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hA)) (Real.exp_nonneg _))
    _ = (C * A⁻¹) * ((2 * (d : ℝ)) ^ 3 * W) := by ring
    _ ≤ (C * A⁻¹) * ((8 * Real.exp 2 / gaussianTailLowerConstant) * p) := mul_le_mul_of_nonneg_left
      (transitionTriple_exp_mul_count_le_tail ha hc hc₁ hx hd hScale hp) (mul_nonneg hC (inv_nonneg.mpr hA))
    _ = _ := by dsimp only [A]; ring

end ModerateDeviations
