import ModerateDeviations.CoveringGenericChaining

/-! Anchored high-probability chaining for finite mixed-tail processes. -/

namespace ModerateDeviations

open MeasureTheory GenericChaining Set
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- The mixed-tail oscillation uses the Gaussian and exponential chaining costs,
with the corresponding confidence-dependent radius terms. -/
theorem mixed_anchoredOscillation_tail_of_gamma {T Ω : Type*}
    [Fintype T] [Nonempty T] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : T → Ω → ℝ) (d₁ d₂ : T → T → ℝ≥0) (t₀ : T) {R₁ R₂ ε s : ℝ}
    (hε : 0 < ε) (hs : 1 ≤ s)
    (diag₁ : ∀ t, d₁ t t = 0) (diag₂ : ∀ t, d₂ t t = 0)
    (symm₁ : ∀ t u, d₁ t u = d₁ u t) (symm₂ : ∀ t u, d₂ t u = d₂ u t)
    (tri₁ : ∀ t u v, d₁ t u ≤ d₁ t v + d₁ u v)
    (tri₂ : ∀ t u v, d₂ t u ≤ d₂ t v + d₂ u v)
    (hRadius₁ : ∀ t, (d₁ t t₀ : ℝ) ≤ R₁) (hRadius₂ : ∀ t, (d₂ t t₀ : ℝ) ≤ R₂)
    (htail : HasMixedTail μ X d₁ d₂) :
    μ.real {e | 54 * ((gamma1 (fun t u => (d₁ t u : ℝ≥0∞))).toReal +
      (gamma2 (fun t u => (d₂ t u : ℝ≥0∞))).toReal + 2 * ε) +
      14 * s * R₁ + 4 * Real.sqrt s * R₂ < incrementMaximum X t₀ e} ≤ Real.exp (-s) := by
  classical
  obtain ⟨l, hLower, hUpper⟩ := exists_dyadic_scale hs
  let K := finiteCutoff T
  let m : ℝ := (2 : ℝ)^l
  let dist₁ (t u : T) : ℝ≥0∞ := (d₁ t u : ℝ≥0∞)
  let dist₂ (t u : T) : ℝ≥0∞ := (d₂ t u : ℝ≥0∞)
  obtain ⟨N₁, hN₁, hc₁, hcost₁⟩ := exists_nets_cost_lt (T := T)
    (fun k => (2 : ℝ≥0∞)^k) (fun k => ENNReal.pow_ne_top (by norm_num))
    dist₁ (fun _ _ => ENNReal.coe_ne_top) (fun t => by simp [dist₁, diag₁]) hε
  obtain ⟨N₂, hN₂, hc₂, hcost₂⟩ := exists_nets_cost_lt (T := T)
    (fun k => ENNReal.ofReal (Real.sqrt 2)^k) (fun k => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    dist₂ (fun _ _ => ENNReal.coe_ne_top) (fun t => by simp [dist₂, diag₂]) hε
  obtain ⟨r, -, hend, hcard, herr⟩ := exists_common_chain d₁ d₂
    diag₁ diag₂ tri₁ tri₂ N₁ N₂ K (finiteCutoff_pos (T := T)) hN₁ hN₂
  have hLength (J : ℕ) (t : T) : (∑ k ∈ Finset.range J,
      ((2 : ℝ) ^ (k+1) * (d₁ (r k t) (r (k+1) t) : ℝ) +
        Real.sqrt 2 ^ (k+1) * (d₂ (r k t) (r (k+1) t) : ℝ))) ≤
      6 * ((gamma1 dist₁).toReal + (gamma2 dist₂).toReal + 2 * ε) := by
    have h := chain_length_le_cost d₁ d₂ tri₁ tri₂ symm₁ symm₂ N₁ N₂ r herr J t hc₁ hc₂
    have h₁ : (cost (fun k => (2 : ℝ≥0∞)^k) dist₁ N₁).toReal <
        (gamma1 dist₁).toReal + ε := hcost₁
    have h₂ : (cost (fun k => ENNReal.ofReal (Real.sqrt 2)^k) dist₂ N₂).toReal <
        (gamma2 dist₂).toReal + ε := hcost₂
    exact h.trans (by linarith only [h₁, h₂])
  let E (j : ℕ) := chainEdges r (l + j)
  let bad (u : ℝ) (p : T × T) := badIncrement X d₁ d₂ u p
  let B := ⋃ j ∈ Finset.range (K + 1), ⋃ p ∈ E j, bad ((4 * m + 5 * m) * 2 ^ j) p
  let A := Finset.univ.image (fun t : T => (r l t, t₀))
  let C := ⋃ p ∈ A, bad (7 * m) p
  have hm : 0 < m := by dsimp [m]; positivity
  have hCardE (j : ℕ) : ((E j).card : ℝ) ≤ Real.exp ((4 * m) * 2 ^ j) := by
    simpa [E, pow_add, m, mul_assoc] using chainEdges_card_exp r hcard (l + j)
  have hB : μ.real B ≤ 2 * Real.exp (-(5 * m)) / (1 - Real.exp (-(5 * m))) :=
    htail.dyadic_edge_bound E (K + 1) (by positivity) (by positivity) (fun j _ => hCardE j)
  have hCardA : (A.card : ℝ) ≤ Real.exp (2 * m) := by
    have hle : A.card ≤ (Finset.univ.image (r l)).card := by
      rw [show A = (Finset.univ.image (r l)).image (fun v => (v, t₀)) by
        simp [A, Finset.image_image, Function.comp_def]]
      exact Finset.card_image_le
    calc
      _ ≤ (capacity l : ℝ)^2 := by exact_mod_cast hle.trans (hcard l)
      _ ≤ (Real.exp m)^2 := pow_le_pow_left₀ (by positivity) (capacity_real_le_exp l) 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hC : μ.real C ≤ 2 * Real.exp (-(5 * m)) := by
    calc
      _ ≤ (A.card : ℝ) * (2 * Real.exp (-(7 * m))) := htail.level_bound A (by positivity)
      _ ≤ Real.exp (2 * m) * (2 * Real.exp (-(7 * m))) :=
        mul_le_mul_of_nonneg_right hCardA (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hBaseThreshold : Real.sqrt (7 * m) ≤ 4 * Real.sqrt s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by linarith : 0 ≤ s)]
    linarith
  have hGood (e : Ω) (he : e ∉ B ∪ C) (t : T) :
      |X t e - X t₀ e| ≤ 54 * ((gamma1 dist₁).toReal + (gamma2 dist₂).toReal + 2 * ε) +
        14 * s * R₁ + 4 * Real.sqrt s * R₂ := by
    have hInC : (r l t, t₀) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hnotC : e ∉ bad (7 * m) (r l t, t₀) := fun hn =>
      he (Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hInC, hn⟩⟩))
    have hBase : |X (r l t) e - X t₀ e| ≤ 14 * s * R₁ + 4 * Real.sqrt s * R₂ := by
      have hAbs : |X (r l t) e - X t₀ e| ≤
          Real.sqrt (7 * m) * (d₂ (r l t) t₀ : ℝ) + 7 * m * (d₁ (r l t) t₀ : ℝ) :=
        le_of_not_gt hnotC
      calc
        _ ≤ 4 * Real.sqrt s * R₂ + 14 * s * R₁ := hAbs.trans (add_le_add
          (mul_le_mul hBaseThreshold (hRadius₂ _) (NNReal.coe_nonneg _) (by positivity))
          (mul_le_mul (by linarith) (hRadius₁ _) (NNReal.coe_nonneg _) (by linarith)))
        _ = _ := by ring
    let q (j : ℕ) := 2 ^ (j + 1) * (d₁ (r j t) (r (j + 1) t) : ℝ) +
      Real.sqrt 2 ^ (j + 1) * (d₂ (r j t) (r (j + 1) t) : ℝ)
    have hBand (j : ℕ) (hj : j < K) :
        |X (r (l + j + 1) t) e - X (r (l + j) t) e| ≤ 9 * q (l + j) := by
      have hInE : (r (l + j) t, r (l + j + 1) t) ∈ E (j + 1) := by
        simpa [E, Nat.add_assoc] using (show (r (l + j) t, r (l + j + 1) t) ∈
          chainEdges r (l + j + 1) by
          rw [chainEdges_succ]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hnotB : e ∉ bad ((4 * m + 5 * m) * 2 ^ (j + 1))
          (r (l + j) t, r (l + j + 1) t) := fun hn =>
        he (Or.inl (Set.mem_iUnion.mpr ⟨j + 1, Set.mem_iUnion.mpr
          ⟨Finset.mem_range.mpr (by omega), Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hInE, hn⟩⟩⟩⟩))
      have hAbs : |X (r (l+j) t) e - X (r (l+j+1) t) e| ≤
          Real.sqrt ((4*m+5*m)*2^(j+1)) * (d₂ (r (l+j) t) (r (l+j+1) t) : ℝ) +
            ((4*m+5*m)*2^(j+1)) * (d₁ (r (l+j) t) (r (l+j+1) t) : ℝ) :=
        le_of_not_gt hnotB
      rw [abs_sub_comm] at hAbs
      have hU : (4*m+5*m)*2^(j+1) = 9*2^(l+j+1) := by
        dsimp [m]
        rw [Nat.add_assoc, pow_add]
        ring
      have hPow (k : ℕ) : Real.sqrt ((2 : ℝ)^k) = Real.sqrt 2 ^ k := by
        apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm k 2, pow_mul,
          Real.sq_sqrt (by norm_num)]
      rw [hU, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hPow] at hAbs
      norm_num at hAbs
      refine hAbs.trans ?_
      dsimp [q]
      nlinarith only [show 0 ≤ Real.sqrt 2 ^ (l + j + 1) *
        (d₂ (r (l+j) t) (r (l+j+1) t) : ℝ) by positivity]
    have hTerminal : r (l + K) t = t := hend _ (by omega) _
    have hChain : |X t e - X (r l t) e| ≤
        54 * ((gamma1 dist₁).toReal + (gamma2 dist₂).toReal + 2 * ε) := by
      calc
        _ ≤ ∑ j ∈ Finset.range K, |X (r (l+j+1) t) e - X (r (l+j) t) e| := by
          simpa [hTerminal, Nat.add_assoc] using abs_chain_le (fun j => X (r (l+j) t) e) K
        _ ≤ ∑ j ∈ Finset.range K, 9 * q (l + j) :=
          Finset.sum_le_sum fun j hj => hBand j (Finset.mem_range.mp hj)
        _ = 9 * (∑ j ∈ Finset.range K, q (l + j)) := (Finset.mul_sum ..).symm
        _ ≤ 9 * (∑ j ∈ Finset.range (l + K), q j) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.sum_range_add]
          have hnn : 0 ≤ ∑ j ∈ Finset.range l, q j := Finset.sum_nonneg (fun j _ => by dsimp [q]; positivity)
          exact le_add_of_nonneg_left hnn
        _ ≤ _ := by
          have h := hLength (l + K) t
          change ∑ j ∈ Finset.range (l + K), q j ≤ _ at h
          convert mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 9 by norm_num) using 1
          ring
    refine (abs_sub_le _ _ _).trans ((add_le_add hChain hBase).trans ?_)
    ring_nf
    apply le_refl
  calc
    _ ≤ μ.real (B ∪ C) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro e he
      exact Classical.byContradiction fun hn => (not_lt_of_ge (ciSup_le (hGood e hn))) he
    _ ≤ μ.real B + μ.real C := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hB hC).trans (chaining_exp_budget hs hLower)

end

end ModerateDeviations
