import GenericChaining.GaussianChaining
import ModerateDeviations.CoveringDyadicChain

/-! Local generic chaining for coordinate covers. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 GenericChaining Set
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- A confidence level at least one lies within a factor of two of a dyadic level. -/
theorem exists_dyadic_scale {s : ℝ} (hs : 1 ≤ s) :
    ∃ l : ℕ, s ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ 2 * s := by
  let h : ∃ l : ℕ, s ≤ (2 : ℝ) ^ l :=
    (pow_unbounded_of_one_lt s (by norm_num : (1 : ℝ) < 2)).imp (fun _ h => h.le)
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases hl : Nat.find h with
  | zero => simp; linarith
  | succ l =>
    have hn : ¬ s ≤ (2 : ℝ) ^ l := Nat.find_min h (by omega)
    rw [pow_succ]
    linarith [lt_of_not_ge hn]

/-- A union of the base-net and dyadic-edge tail estimates fits the confidence budget. -/
theorem chaining_exp_budget {s m : ℝ} (hs : 1 ≤ s) (hm : s ≤ m) :
    (2 * Real.exp (-(5 * m)) / (1 - Real.exp (-(5 * m)))) +
      2 * Real.exp (-(5 * m)) ≤ Real.exp (-s) := by
  let q := Real.exp (-(5 * m))
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    exact (show (2 : ℝ) = 1 + 1 by norm_num).trans_le (Real.add_one_le_exp 1)
  have h₃ : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) he 3)
  have hq : q ≤ Real.exp (-s) / 8 := by
    calc
      q ≤ Real.exp (-s + -3) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-s) * Real.exp (-3) := Real.exp_add _ _
      _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
  have hs' : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq' : 0 < 1 - q := by linarith
  have hmain : (2 * q) / (1-q) ≤ 4 * q := by
    apply (div_le_iff₀ hq').mpr
    nlinarith only [mul_nonneg (Real.exp_pos (-(5*m))).le (show 0 ≤ 1 / 2 - q by linarith)]
  change 2 * q / (1 - q) + 2*q ≤ _
  calc
    _ ≤ 4*q + 2*q := add_le_add_right hmain _
    _ ≤ q*8 := by nlinarith only [show 0 ≤ q from (Real.exp_pos _).le]
    _ ≤ _ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hq

/-- A finite sub-Gaussian process has an anchored oscillation bound in terms
of the admissible chaining cost and the radius from its base point. -/
theorem subGaussian_anchoredOscillation_tail_of_gamma2 {T Ω : Type*}
    [Fintype T] [Nonempty T] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : T → Ω → ℝ) (d : T → T → ℝ≥0) (t₀ : T) (M : ℝ≥0) {ε s : ℝ}
    (hε : 0 < ε) (hs : 1 ≤ s)
    (hdiag : ∀ t, d t t = 0) (hsymm : ∀ t u, d t u = d u t)
    (htri : ∀ t u v, d t u ≤ d t v + d u v)
    (hRadius : ∀ t, (d t t₀ : ℝ) ≤ ε)
    (htail : HasMixedTail μ X (fun _ _ => 0)
      (fun t u => (Real.sqrt 2).toNNReal * M * d t u)) :
    μ.real {e | (M : ℝ) * (36 * (gamma2 (fun t u => (d t u : ℝ≥0∞))).toReal +
        42 * ε * Real.sqrt s) < incrementMaximum X t₀ e} ≤ Real.exp (-s) := by
  classical
  obtain ⟨l, hLower, hUpper⟩ := exists_dyadic_scale hs
  let K := finiteCutoff T
  let m : ℝ := (2 : ℝ)^l
  let D (t u : T) : ℝ≥0 := (Real.sqrt 2).toNNReal * M * d t u
  let w (k : ℕ) := ENNReal.ofReal (Real.sqrt 2) ^ k
  let dist (t u : T) : ℝ≥0∞ := (d t u : ℝ≥0∞)
  obtain ⟨N, hN, hc, hcost⟩ := exists_nets_cost_lt w (fun k => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    dist (fun _ _ => ENNReal.coe_ne_top) (fun t => by simp [dist, hdiag]) hε
  obtain ⟨r, -, hend, hcard, herr⟩ := exists_common_chain (fun _ _ => 0) d
    (fun _ => rfl) hdiag (fun _ _ _ => by simp) htri
    N N K (finiteCutoff_pos (T := T)) hN hN
  have hcZero : cost (fun k => (2 : ℝ≥0∞)^k) (fun _ _ => 0) N = 0 := by
    have hi (i : ℕ) : (⨅ _ : Fin (capacity i), (0 : ℝ≥0∞)) = 0 := by
      letI : Nonempty (Fin (capacity i)) := ⟨⟨0, capacity_pos i⟩⟩
      simp
    simp [cost, netDist, hi]
  have hLength (J : ℕ) (t : T) : (∑ k ∈ Finset.range J,
      Real.sqrt 2 ^ (k + 1) * (d (r k t) (r (k + 1) t) : ℝ)) ≤
      6 * ((gamma2 dist).toReal + ε) := by
    have h := chain_length_le_cost (fun _ _ => 0) d
      (fun _ _ _ => by simp) htri
      (fun _ _ => rfl) hsymm N N r herr J t
      (by simpa only [ENNReal.coe_zero, hcZero] using (ENNReal.zero_ne_top : (0 : ℝ≥0∞) ≠ ⊤)) hc
    simp only [ENNReal.coe_zero, hcZero, ENNReal.toReal_zero, zero_add, NNReal.coe_zero, mul_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcost.le (by norm_num))
  let E (j : ℕ) := chainEdges r (l + j)
  let bad (u : ℝ) (p : T × T) := badIncrement X (fun _ _ => 0) D u p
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
  have hSqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hOne : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hBaseThreshold : Real.sqrt (7 * m) * Real.sqrt 2 ≤ 6 * Real.sqrt s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), mul_pow,
      Real.sq_sqrt (by linarith : 0 ≤ s)]
    linarith
  have hGood (e : Ω) (he : e ∉ B ∪ C) (t : T) :
      |X t e - X t₀ e| ≤ (M : ℝ) * (36 * (gamma2 dist).toReal + 42 * ε * Real.sqrt s) := by
    have hInC : (r l t, t₀) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hnotC : e ∉ bad (7 * m) (r l t, t₀) := fun hn =>
      he (Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hInC, hn⟩⟩))
    have hBase : |X (r l t) e - X t₀ e| ≤ 6 * (M : ℝ) * ε * Real.sqrt s := by
      simp only [bad, badIncrement, Set.mem_setOf_eq, NNReal.coe_zero, mul_zero, add_zero,
        NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), D] at hnotC
      have hAbs := le_of_not_gt hnotC
      calc
        _ ≤ (Real.sqrt (7*m) * Real.sqrt 2) * ((M : ℝ) * (d (r l t) t₀ : ℝ)) :=
          hAbs.trans_eq (by ring)
        _ ≤ (6 * Real.sqrt s) * ((M : ℝ) * ε) := by
          gcongr
          exact hRadius _
        _ = _ := by ring
    have hBand (j : ℕ) (hj : j < K) :
        |X (r (l + j + 1) t) e - X (r (l + j) t) e| ≤
          (6 * (M : ℝ)) * (Real.sqrt 2 ^ (l + j + 1) * (d (r (l + j) t) (r (l + j + 1) t) : ℝ)) := by
      have hInE : (r (l + j) t, r (l + j + 1) t) ∈ E (j + 1) := by
        simpa [E, Nat.add_assoc] using (show (r (l + j) t, r (l + j + 1) t) ∈
          chainEdges r (l + j + 1) by
          rw [chainEdges_succ]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hnotB : e ∉ bad ((4 * m + 5 * m) * 2 ^ (j + 1))
          (r (l + j) t, r (l + j + 1) t) := fun hn =>
        he (Or.inl (Set.mem_iUnion.mpr ⟨j + 1, Set.mem_iUnion.mpr
          ⟨Finset.mem_range.mpr (by omega), Set.mem_iUnion.mpr
            ⟨_, Set.mem_iUnion.mpr ⟨hInE, hn⟩⟩⟩⟩))
      rw [abs_sub_comm]
      simp only [bad, badIncrement, Set.mem_setOf_eq, NNReal.coe_zero, mul_zero, add_zero,
        NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), D] at hnotB
      have hAbs := le_of_not_gt hnotB
      have hPow (k : ℕ) : Real.sqrt ((2 : ℝ)^k) = Real.sqrt 2 ^ k := by
        apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm k 2, pow_mul,
          Real.sq_sqrt (by norm_num)]
      have hSqrt : Real.sqrt ((4 * m + 5 * m) * 2 ^ (j + 1)) =
          3 * Real.sqrt 2 ^ (l + j + 1) := by
        rw [show (4*m+5*m)*2^(j+1) = 9*2^(l+j+1) by dsimp [m]; rw [Nat.add_assoc, pow_add]; ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hPow]
        norm_num
      rw [hSqrt] at hAbs
      let q := Real.sqrt 2 ^ (l+j+1) * (d (r (l+j) t) (r (l+j+1) t) : ℝ)
      calc
        _ ≤ (3 * Real.sqrt 2) * ((M : ℝ) * q) := hAbs.trans_eq (by dsimp [q]; ring)
        _ ≤ 6 * ((M : ℝ) * q) := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [q]; positivity)
        _ = _ := by ring
    have hTerminal : r (l + K) t = t := hend _ (by omega) _
    have hChain : |X t e - X (r l t) e| ≤ (36 * (M : ℝ)) * ((gamma2 dist).toReal + ε) := by
      let q (j : ℕ) := Real.sqrt 2 ^ (j + 1) * (d (r j t) (r (j + 1) t) : ℝ)
      calc
        _ ≤ ∑ j ∈ Finset.range K, |X (r (l+j+1) t) e - X (r (l+j) t) e| := by
          simpa [hTerminal, Nat.add_assoc] using abs_chain_le (fun j => X (r (l+j) t) e) K
        _ ≤ ∑ j ∈ Finset.range K, (6 * (M : ℝ)) * q (l + j) :=
          Finset.sum_le_sum fun j hj => hBand j (Finset.mem_range.mp hj)
        _ = (6 * (M : ℝ)) * (∑ j ∈ Finset.range K, q (l + j)) := (Finset.mul_sum ..).symm
        _ ≤ (6 * (M : ℝ)) * (∑ j ∈ Finset.range (l + K), q j) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.sum_range_add]
          have hnn : 0 ≤ ∑ j ∈ Finset.range l, q j := Finset.sum_nonneg (fun j _ => by dsimp [q]; positivity)
          exact le_add_of_nonneg_left hnn
        _ ≤ _ := by
          have h := hLength (l + K) t
          change ∑ j ∈ Finset.range (l + K), q j ≤ _ at h
          convert mul_le_mul_of_nonneg_left h (show 0 ≤ 6 * (M : ℝ) by positivity) using 1
          ring
    refine (abs_sub_le _ _ _).trans ((add_le_add hChain hBase).trans ?_)
    nlinarith only [mul_nonneg (mul_nonneg (NNReal.coe_nonneg M) hε.le)
      (sub_nonneg.mpr hOne)]
  calc
    _ ≤ μ.real (B ∪ C) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro e he
      exact Classical.byContradiction fun hn => (not_lt_of_ge (ciSup_le (hGood e hn))) he
    _ ≤ μ.real B + μ.real C := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hB hC).trans (chaining_exp_budget hs hLower)

private theorem hasMixedTail_of_subGaussianMGF {T Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : T → Ω → ℝ) (d : T → T → ℝ≥0) (M : ℝ≥0)
    (hsymm : ∀ t u, d t u = d u t)
    (hMGF : ∀ t u, HasSubgaussianMGF (fun ω => X t ω - X u ω) ((M * d t u) ^ 2) μ) :
    HasMixedTail μ X (fun _ _ => 0) (fun t u => (Real.sqrt 2).toNNReal * M * d t u) := by
  intro t u s hs
  let a := M * d t u
  let r := Real.sqrt s * (Real.sqrt 2 * (a : ℝ))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hE : badIncrement X (fun _ _ => 0) (fun t u => (Real.sqrt 2).toNNReal * M * d t u) s (t,u) =
      {ω | r < |X t ω - X u ω|} := by
    ext ω
    simp only [badIncrement, Set.mem_setOf_eq, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      NNReal.coe_zero, mul_zero, add_zero, a, r, mul_assoc]
  rw [hE]
  have hPos : HasSubgaussianMGF (fun ω => X t ω - X u ω) (a ^ 2) μ := hMGF t u
  by_cases ha : a = 0
  · have h0 := subgaussianMGF_zero_ae (show HasSubgaussianMGF (fun ω => X t ω - X u ω) 0 μ from by
      simpa only [ha, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hPos)
    have hSmall : μ.real {ω | r < |X t ω - X u ω|} = 0 := by
      unfold Measure.real
      have hm : μ {ω | r < |X t ω - X u ω|} = μ ∅ := by
        apply measure_congr
        filter_upwards [h0] with ω h
        change X t ω - X u ω = 0 at h
        change (r < |X t ω - X u ω|) = False
        simp [h, not_lt_of_ge hr]
      rw [hm, measure_empty, ENNReal.toReal_zero]
    rw [hSmall]
    positivity
  · have hNeg : HasSubgaussianMGF (fun ω => -(X t ω - X u ω)) (a ^ 2) μ := by
      have h := hMGF u t
      rw [hsymm u t] at h
      exact h.congr (ae_of_all _ (fun _ => (neg_sub _ _).symm))
    have hExp : -r ^ 2 / (2 * ((a ^ 2 : ℝ≥0) : ℝ)) = -s := by
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      simp only [r, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), NNReal.coe_pow]
      field_simp
    simpa only [hExp] using measureReal_abs_gt_le_two_subgaussian hPos hNeg hr

/-- The local chaining functional of the closed coordinate ball. -/
def coordinateBallGamma2 {d : ℕ} (ρ : Fin d → Fin d → ℝ≥0) (s : Fin d) (ε : ℝ) : ℝ :=
  (gamma2 (fun j l : {j // (ρ j s : ℝ) ≤ ε} => (ρ j.val l.val : ℝ≥0∞))).toReal

/-- A union bound over the net centers gives a local chaining estimate for
the oscillation between each coordinate and its chosen representative. -/
theorem coordinate_oscillation_le_of_local_gamma2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (Z : Ω → Vector d) (ρ : Fin d → Fin d → ℝ≥0) (M : ℝ≥0)
    (centers : Finset (Fin d)) (representative : Fin d → Fin d) {ε u Γ : ℝ}
    (hε : 0 < ε) (hu : 1 ≤ u)
    (hDiag : ∀ j, ρ j j = 0) (hSymm : ∀ j l, ρ j l = ρ l j)
    (hTriangle : ∀ j l t, ρ j l ≤ ρ j t + ρ l t)
    (hClose : ∀ j, representative j ∈ centers ∧ (ρ j (representative j) : ℝ) ≤ ε)
    (hCost : ∀ s ∈ centers, coordinateBallGamma2 ρ s ε ≤ Γ)
    (hMGF : ∀ j l, HasSubgaussianMGF (fun ω => Z ω j - Z ω l) ((M * ρ j l) ^ 2) μ) :
    μ.real {ω | ∃ j, (M : ℝ) * (36 * Γ + 42 * ε * Real.sqrt u) <
      |Z ω j - Z ω (representative j)|} ≤ (centers.card : ℝ) * Real.exp (-u) := by
  classical
  let R := (M : ℝ) * (36 * Γ + 42 * ε * Real.sqrt u)
  let B (s : Fin d) : Set Ω := {ω | ∃ j : {j // (ρ j s : ℝ) ≤ ε}, R < |Z ω j.val - Z ω s|}
  have hBall (s : Fin d) (hs : s ∈ centers) : μ.real (B s) ≤ Real.exp (-u) := by
    let T := {j : Fin d // (ρ j s : ℝ) ≤ ε}
    let t₀ : T := ⟨s, by simp [hDiag, hε.le]⟩
    letI : Nonempty T := ⟨t₀⟩
    let X (j : T) (ω : Ω) := Z ω j.val
    let dist (j l : T) := ρ j.val l.val
    have h := subGaussian_anchoredOscillation_tail_of_gamma2 X dist t₀ M hε hu
      (fun j => hDiag _) (fun j l => hSymm _ _) (fun j l t => hTriangle _ _ _)
      (fun j => j.property) (hasMixedTail_of_subGaussianMGF X dist M (fun j l => hSymm _ _)
        (fun j l => hMGF j.val l.val))
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
    rintro ω ⟨j, hj⟩
    exact (mul_le_mul_of_nonneg_left (by gcongr; exact hCost s hs) (NNReal.coe_nonneg M)).trans_lt
      (hj.trans_le (increment_le_maximum X t₀ j ω))
  have hUnion : {ω | ∃ j, R < |Z ω j - Z ω (representative j)|} ⊆ ⋃ s ∈ centers, B s := by
    rintro ω ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨representative j, mem_iUnion.mpr ⟨(hClose j).1, ⟨⟨j, (hClose j).2⟩, hj⟩⟩⟩
  calc
    _ ≤ μ.real (⋃ s ∈ centers, B s) := measureReal_mono hUnion (measure_ne_top _ _)
    _ ≤ ∑ s ∈ centers, μ.real (B s) := measureReal_biUnion_finset_le centers B
    _ ≤ ∑ _s ∈ centers, Real.exp (-u) := Finset.sum_le_sum hBall
    _ = _ := by simp

/-- Replication pays for each net ball in each Gaussian or sample copy. -/
theorem copied_coordinate_oscillation_le_of_local_gamma2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (k : ℕ) (Z : Ω → Vector d) (hZ : Measurable Z) (ρ : Fin d → Fin d → ℝ≥0) (M : ℝ≥0)
    (centers : Finset (Fin d)) (representative : Fin d → Fin d) {ε u Γ : ℝ}
    (hε : 0 < ε) (hu : 1 ≤ u)
    (hDiag : ∀ j, ρ j j = 0) (hSymm : ∀ j l, ρ j l = ρ l j)
    (hTriangle : ∀ j l t, ρ j l ≤ ρ j t + ρ l t)
    (hClose : ∀ j, representative j ∈ centers ∧ (ρ j (representative j) : ℝ) ≤ ε)
    (hCost : ∀ s ∈ centers, coordinateBallGamma2 ρ s ε ≤ Γ)
    (hMGF : ∀ j l, HasSubgaussianMGF (fun ω => Z ω j - Z ω l) ((M * ρ j l) ^ 2) μ) :
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j,
      (M : ℝ) * (36 * Γ + 42 * ε * Real.sqrt u) < |Z (x b) j - Z (x b) (representative j)|} ≤
      (k : ℝ) * (centers.card : ℝ) * Real.exp (-u) := by
  refine (copied_coordinate_oscillation_le k Z hZ representative _).trans ?_
  rw [mul_assoc (k : ℝ) (centers.card : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (coordinate_oscillation_le_of_local_gamma2 Z ρ M centers representative
      hε hu hDiag hSymm hTriangle hClose hCost hMGF) (Nat.cast_nonneg k)

/-- The expected oscillation of the actual Gaussian coordinates in a ball
of their canonical pseudometric. -/
def gaussianCoordinateBallOscillation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (s : Fin d) (ε : ℝ) : ℝ :=
  ∫ z, (⨆ j : {j // (canonicalDist (factorRows A) j s : ℝ) ≤ ε}, |z j.val - z s|) ∂gaussianLaw A

/-- On a Gaussian coordinate ball, the chaining cost and the expected
absolute Gaussian oscillation bound one another with universal constants. -/
theorem coordinateBallGamma2_gaussianOscillation_bounds {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (s : Fin d) {ε : ℝ} (hε : 0 ≤ ε) :
    coordinateBallGamma2 (canonicalDist (factorRows A)) s ε ≤
      gaussianMajorizingConstant * gaussianCoordinateBallOscillation A s ε ∧
    gaussianCoordinateBallOscillation A s ε ≤
      2 * gaussianExpectationConstant * coordinateBallGamma2 (canonicalDist (factorRows A)) s ε := by
  classical
  let T := {j : Fin d // (canonicalDist (factorRows A) j s : ℝ) ≤ ε}
  let t₀ : T := ⟨s, by simpa only [canonicalDist_self, NNReal.coe_zero] using hε⟩
  letI : Nonempty T := ⟨t₀⟩
  let a (j : T) := factorRows A j.val - factorRows A s
  let a' (j : T) := -a j
  have h0 : a t₀ = 0 := sub_self _
  have hdist (j l : T) : canonicalDist a j l = canonicalDist (factorRows A) j.val l.val := by
    unfold canonicalDist a
    rw [show factorRows A j.val - factorRows A s - (factorRows A l.val - factorRows A s) =
      factorRows A j.val - factorRows A l.val by abel]
  have hCost : coordinateBallGamma2 (canonicalDist (factorRows A)) s ε =
      (gamma2 (fun j l => (canonicalDist a j l : ℝ≥0∞))).toReal := by
    unfold coordinateBallGamma2
    simp only [hdist]
    rfl
  let H (g : Vector d) := ⨆ j : T, |gaussianLinear (a j) g|
  have hOsc : gaussianCoordinateBallOscillation A s ε = ∫ g, H g ∂GenericChaining.standardGaussian d := by
    have hm : Measurable (fun z : Vector d => ⨆ j : T, |z j.val - z s|) :=
      Measurable.iSup fun j => ((measurable_pi_apply j.val).sub (measurable_pi_apply s)).abs
    unfold gaussianCoordinateBallOscillation gaussianLaw
    rw [integral_map (measurable_mulVec A).aemeasurable hm.aestronglyMeasurable]
    simp only [H, a, gaussianLinear_sub, gaussianLinear_factorRows]
    rfl
  have hInt : Integrable H (GenericChaining.standardGaussian d) :=
    integrable_iSup_finite (fun j => (gaussianLinear_integrable (a j)).abs)
  have hBelow (g : Vector d) : gaussianMaximum a g ≤ H g := by
    apply ciSup_le
    intro j
    exact (le_abs_self _).trans (le_ciSup (Finite.bddAbove_range (fun l : T => |gaussianLinear (a l) g|)) j)
  have hUpper (g : Vector d) : H g ≤ gaussianMaximum a g + gaussianMaximum a' g := by
    have hM₁ : 0 ≤ gaussianMaximum a g := by
      have h := le_ciSup (Finite.bddAbove_range (fun j : T => gaussianLinear (a j) g)) t₀
      simpa only [gaussianMaximum, h0, gaussianLinear_zero] using h
    have hM₂ : 0 ≤ gaussianMaximum a' g := by
      have h := le_ciSup (Finite.bddAbove_range (fun j : T => gaussianLinear (a' j) g)) t₀
      simpa only [gaussianMaximum, a', h0, neg_zero, gaussianLinear_zero] using h
    apply ciSup_le
    intro j
    apply abs_le.mpr
    have h₁ := le_ciSup (Finite.bddAbove_range (fun l : T => gaussianLinear (a l) g)) j
    have h₂ := le_ciSup (Finite.bddAbove_range (fun l : T => gaussianLinear (a' l) g)) j
    change gaussianLinear (a j) g ≤ gaussianMaximum a g at h₁
    change gaussianLinear (a' j) g ≤ gaussianMaximum a' g at h₂
    rw [show gaussianLinear (a' j) g = -gaussianLinear (a j) g by
      simp [a', gaussianLinear, Finset.sum_neg_distrib]] at h₂
    exact ⟨by linarith only [h₂, hM₁], by linarith only [h₁, hM₂]⟩
  have hSame : gaussianWidth a' = gaussianWidth a := by
    apply gaussianWidth_eq_of_increment_eq
    intro j l
    rw [show a' j - a' l = -(a j - a l) by dsimp [a']; abel, norm_neg]
  have hBelowI := integral_mono (gaussianMaximum_integrable a) hInt hBelow
  have hUpperI := integral_mono hInt ((gaussianMaximum_integrable a).add (gaussianMaximum_integrable a')) hUpper
  rw [Pi.add_def, integral_add (gaussianMaximum_integrable a) (gaussianMaximum_integrable a')] at hUpperI
  change (∫ g, H g ∂GenericChaining.standardGaussian d) ≤ gaussianWidth a + gaussianWidth a' at hUpperI
  rw [hSame] at hUpperI
  rw [hCost, hOsc]
  constructor
  · exact (gamma2_le_gaussianWidth a).trans
      (mul_le_mul_of_nonneg_left hBelowI gaussianMajorizingConstant_pos.le)
  · linarith only [hUpperI, gaussianWidth_le_gamma2 a]

end

end ModerateDeviations
