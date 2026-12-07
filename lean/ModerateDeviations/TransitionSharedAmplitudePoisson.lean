import ModerateDeviations.TransitionSharedAmplitudeMixture
import RectangleCLTCompanion.LowerMaxCDFLimits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Poisson mixing of the conditional shared-amplitude maximum tails. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Topology

noncomputable section

/-- Poisson mass at a given mark count. -/
def transitionPoissonWeight (s : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-s) * (s ^ k / (k.factorial : ℝ))

private theorem transitionPoissonWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ transitionPoissonWeight s k := by
  unfold transitionPoissonWeight
  positivity

theorem transitionPoissonWeight_hasSum (s : ℝ) : HasSum (transitionPoissonWeight s) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ s).mul_left (Real.exp (-s))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

private theorem transitionBinomialWeight_le {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    transitionBinomialWeight n p k ≤ ((n : ℝ) * p) ^ k / (k.factorial : ℝ) := by
  have hPow : (1 - p) ^ (n - k) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self 1 hp)
  unfold transitionBinomialWeight
  calc
    _ ≤ (n.choose k : ℝ) * p ^ k := mul_le_of_le_one_right (by positivity) hPow
    _ ≤ (n : ℝ) ^ k / (k.factorial : ℝ) * p ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (pow_nonneg hp _)
    _ = _ := by rw [mul_pow, div_mul_eq_mul_div]

set_option maxHeartbeats 500000 in
/-- Each binomial mass converges to its Poisson counterpart at a fixed count. -/
theorem transitionBinomialWeight_tendsto_poisson {p : ℕ → ℝ} {s : ℝ}
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 s)) (k : ℕ) :
    Tendsto (fun n => transitionBinomialWeight n (p n) k) atTop (𝓝 (transitionPoissonWeight s k)) := by
  let a := fun n : ℕ => (n : ℝ) * p n
  let D := fun n : ℕ => ∏ i ∈ Finset.range k, ((((n - i : ℕ) : ℝ)) / (n : ℝ))
  have hP : Tendsto p atTop (𝓝 0) := by
    have hInverse := tendsto_const_div_atTop_nhds_zero_nat 1
    have h := hMean.mul hInverse
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hN]
  have hRate : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) * p n) atTop (𝓝 s) := by
    have h := hMean.sub (hP.const_mul (k : ℝ))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Nat.cast_sub hn, sub_mul]
  have hRemaining := tendsto_one_sub_pow_of_tail hP hRate
  have hFactor (i : ℕ) :
      Tendsto (fun n : ℕ => (((n - i : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat i)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i, eventually_gt_atTop (0 : ℕ)] with n hi hn
    rw [Nat.cast_sub hi, sub_div, div_self (Nat.cast_pos.mpr hn).ne']
  have hD : Tendsto D atTop (𝓝 1) := by
    dsimp only [D]
    have hProd (r : ℕ) :
        Tendsto (fun n : ℕ => ∏ i ∈ Finset.range r, (((n - i : ℕ) : ℝ)) / (n : ℝ))
          atTop (𝓝 1) := by
      induction r with
      | zero => simp
      | succ r ih =>
          simpa only [Finset.prod_range_succ, mul_one] using ih.mul (hFactor r)
    exact hProd k
  have hProduct := ((hD.mul (hMean.pow k)).div_const (k.factorial : ℝ)).mul hRemaining
  have hValue : 1 * s ^ k / (k.factorial : ℝ) * Real.exp (-s) = transitionPoissonWeight s k := by
    unfold transitionPoissonWeight
    ring
  rw [hValue] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hF : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hD' : D n = ((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k := by
    dsimp only [D]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  change D n * ((n : ℝ) * p n) ^ k / (k.factorial : ℝ) * (1 - p n) ^ (n - k) = _
  rw [hD', Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_pow, transitionBinomialWeight]
  field_simp [hN, hF]
  ring

set_option maxHeartbeats 500000 in
/-- Exponentially growing conditional terms can still be passed through
the Poisson limit, since binomial masses admit a factorial bound. -/
theorem transitionBinomialMixture_tendsto_poisson {p : ℕ → ℝ} {s C A : ℝ}
    {g : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (hP : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 s))
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hBound : ∀ᶠ n in atTop, ∀ k, k ≤ n → |g n k| ≤ C * A ^ k)
    (hLimit : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (u k))) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n (p n) k * g n k)
      atTop (𝓝 (∑' k : ℕ, transitionPoissonWeight s k * u k)) := by
  let S := max 1 (s + 1)
  let b := fun k : ℕ => C * ((S * A) ^ k / (k.factorial : ℝ))
  have hS : 0 ≤ S := zero_le_one.trans (le_max_left _ _)
  have hsum : Summable b := (Real.summable_pow_div_factorial _).mul_left _
  have h := tendsto_tsum_of_dominated_convergence hsum
    (fun k => (transitionBinomialWeight_tendsto_poisson hMean k).mul (hLimit k)) ?_
  · apply h.congr
    intro n
    exact tsum_eq_sum (fun k hk => by
      have hk' : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [transitionBinomialWeight, Nat.choose_eq_zero_of_lt hk'])
  · filter_upwards [hP, hBound, hMean.eventually_le_const (lt_add_one s)] with n hp hG hn
    intro k
    have hn' : (n : ℝ) * p n ≤ S := hn.trans (le_max_right _ _)
    have hpN : 0 ≤ (n : ℝ) * p n := mul_nonneg (Nat.cast_nonneg _) hp.1
    have hW₀ := transitionBinomialWeight_nonneg (n := n) (k := k) hp.1 hp.2
    have hW : transitionBinomialWeight n (p n) k ≤ S ^ k / (k.factorial : ℝ) :=
      transitionBinomialWeight_le hp.1 hp.2 |>.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hpN hn' _) (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW₀]
    by_cases hk : k ≤ n
    · calc
        _ ≤ (S ^ k / (k.factorial : ℝ)) * (C * A ^ k) :=
          mul_le_mul hW (hG k hk) (abs_nonneg _) (by positivity)
        _ = b k := by dsimp only [b]; rw [mul_pow]; ring
    · rw [show transitionBinomialWeight n (p n) k = 0 by
        simp [transitionBinomialWeight, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)], zero_mul]
      dsimp only [b]
      positivity


set_option maxHeartbeats 650000 in
/-- Exponential control in the mark count suffices for a first-order
binomial expansion at zero mean. -/
theorem transitionBinomialMixture_firstOrder_exponential_tendsto
    {p : ℕ → ℝ} {C A r : ℝ} {g : ℕ → ℕ → ℝ}
    (hP : ∀ᶠ n in atTop, 0 < n ∧ 0 < p n ∧ p n ≤ 1)
    (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 0))
    (hBase : Tendsto (fun n => (g n 0 - 1) / ((n : ℝ) * p n)) atTop (𝓝 0))
    (hOne : Tendsto (fun n => g n 1) atTop (𝓝 r))
    (hBound : ∀ᶠ n in atTop, ∀ k, k ≤ n → |g n k| ≤ C * A ^ k) :
    Tendsto (fun n =>
      ((∑ k ∈ Finset.range (n + 1), transitionBinomialWeight n (p n) k * g n k) - 1) /
        ((n : ℝ) * p n)) atTop (𝓝 (r - 1)) := by
  let s := fun n : ℕ => (n : ℝ) * p n
  let w := fun n k => transitionBinomialWeight n (p n) k
  let g₀ := fun n k => if k ≤ 1 then g n k else 1
  let b := fun k : ℕ => (C + 1) * (A ^ k / (k.factorial : ℝ))
  let B := ∑' k : ℕ, b k
  let T := fun n => ((∑ k ∈ Finset.range (n + 1), w n k * g n k) - 1) / s n
  let T₀ := fun n => ((∑ k ∈ Finset.range (n + 1), w n k * g₀ n k) - 1) / s n
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hb (k : ℕ) : 0 ≤ b k := by
    dsimp only [b]
    positivity
  have hSum : Summable b := (Real.summable_pow_div_factorial A).mul_left _
  have hZero : Tendsto (fun n : ℕ => s n * (0 : ℝ)) atTop (𝓝 0) := by
    simp only [mul_zero, tendsto_const_nhds]
  have hT₀ : Tendsto T₀ atTop (𝓝 (r - 1)) := by
    apply transitionBinomialMixture_firstOrder_tendsto (p := p) (C := fun _ => 0) (g := g₀)
      (hP.mono (fun _ h => ⟨h.1, h.2.1, h.2.2, le_rfl⟩)) hs _ _ _ hZero
    · simpa only [g₀, Nat.zero_le, if_true] using hBase
    · simpa only [g₀, le_refl, if_true] using hOne
    · refine Eventually.of_forall (fun n k hk _ => ?_)
      have hk' : ¬ k ≤ 1 := by omega
      simp [g₀, hk']
  have hD : Tendsto (fun n => T n - T₀ n) atTop (𝓝 0) := by
    have hLim := hs.mul_const B
    rw [zero_mul] at hLim
    apply squeeze_zero_norm' _ hLim
    filter_upwards [hP, hBound, hs.eventually_le_const zero_lt_one] with n ⟨hn, hp, hp₁⟩ hG hsn
    have hPos : 0 < s n := mul_pos (Nat.cast_pos.mpr hn) hp
    have hEq : T n - T₀ n =
        (∑ k ∈ Finset.range (n + 1), w n k * (g n k - g₀ n k)) / s n := by
      dsimp only [T, T₀]
      rw [← sub_div]
      congr 1
      rw [show ∀ a b : ℝ, a - 1 - (b - 1) = a - b by intros; ring, ← Finset.sum_sub_distrib]
      have hz : (∑ k ∈ Finset.range (n + 1), (w n k * g n k - w n k * g₀ n k)) =
          ∑ k ∈ Finset.range (n + 1), w n k * (g n k - g₀ n k) := by
        exact Finset.sum_congr rfl (fun k _ => (mul_sub _ _ _).symm)
      exact hz
    rw [Real.norm_eq_abs, hEq, abs_div, abs_of_pos hPos]
    apply (div_le_iff₀ hPos).2
    have hPoint (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        |w n k * (g n k - g₀ n k)| ≤ s n ^ 2 * b k := by
      by_cases hSmall : k ≤ 1
      · simp only [g₀, hSmall, if_true, sub_self, mul_zero, abs_zero]
        positivity
      · have hk₂ : 2 ≤ k := by omega
        have hkN : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have hW₀ := transitionBinomialWeight_nonneg (n := n) (k := k) hp.le hp₁
        have hW := transitionBinomialWeight_le (n := n) (k := k) hp.le hp₁
        have hPow : s n ^ k ≤ s n ^ 2 := pow_le_pow_of_le_one hPos.le hsn hk₂
        have hG₁ : |g n k - 1| ≤ (C + 1) * A ^ k := by
          calc
            _ ≤ |g n k| + 1 := by simpa only [abs_one] using abs_sub (g n k) (1 : ℝ)
            _ ≤ C * A ^ k + 1 := add_le_add_right (hG k hkN) _
            _ ≤ _ := by nlinarith only [one_le_pow₀ (n := k) hA]
        change |transitionBinomialWeight n (p n) k * (g n k - g₀ n k)| ≤ _
        rw [abs_mul, abs_of_nonneg hW₀, show g₀ n k = 1 by simp [g₀, hSmall]]
        calc
          _ ≤ (s n ^ 2 / (k.factorial : ℝ)) * ((C + 1) * A ^ k) :=
            mul_le_mul (hW.trans (div_le_div_of_nonneg_right hPow (Nat.cast_nonneg _)))
              hG₁ (abs_nonneg _) (by positivity)
          _ = _ := by dsimp only [b]; ring
    calc
      _ ≤ ∑ k ∈ Finset.range (n + 1), |w n k * (g n k - g₀ n k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), s n ^ 2 * b k := Finset.sum_le_sum hPoint
      _ = s n ^ 2 * ∑ k ∈ Finset.range (n + 1), b k := (Finset.mul_sum _ _ _).symm
      _ ≤ s n ^ 2 * B := mul_le_mul_of_nonneg_left (hSum.sum_le_tsum _ (fun k _ => hb k)) (sq_nonneg _)
      _ = s n * B * s n := by ring
  have h := hD.add hT₀
  rw [zero_add] at h
  exact h.congr (fun n => sub_add_cancel _ _)

end

end ModerateDeviations
