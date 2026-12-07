import ModerateDeviations.CoveringPolynomial
import ModerateDeviations.CoveringSecondMomentIncrements

/-! Dyadic covers and the entropy and probability budgets in Appendix D. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Set
open scoped BigOperators NNReal Interval

noncomputable section

def dyadicCoverRadius (ε : ℝ) (l : ℕ) : ℝ := ε / (2 : ℝ) ^ l

@[simp] theorem dyadicCoverRadius_zero (ε : ℝ) : dyadicCoverRadius ε 0 = ε := by
  simp [dyadicCoverRadius]

theorem dyadicCoverRadius_pos {ε : ℝ} (hε : 0 < ε) (l : ℕ) : 0 < dyadicCoverRadius ε l := by
  unfold dyadicCoverRadius
  positivity

theorem dyadicCoverRadius_antitone {ε : ℝ} (hε : 0 ≤ ε) : Antitone (dyadicCoverRadius ε) := by
  intro l k hl
  exact div_le_div_of_nonneg_left hε (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl)

theorem dyadicCoverRadius_succ (ε : ℝ) (l : ℕ) :
    dyadicCoverRadius ε (l + 1) = dyadicCoverRadius ε l / 2 := by
  simp only [dyadicCoverRadius, pow_succ, div_div]

theorem dyadicCoverRadius_mem_Ioc {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    dyadicCoverRadius ε l ∈ Ioc 0 ε :=
  ⟨dyadicCoverRadius_pos hε l,
    (dyadicCoverRadius_antitone hε.le (Nat.zero_le l)).trans_eq (dyadicCoverRadius_zero ε)⟩

private theorem exists_dyadicCoverRadius_lt (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ l : ℕ, dyadicCoverRadius ε l < x := by
  obtain ⟨l, hl⟩ := exists_nat_gt (ε / x)
  have hle : (l : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  unfold dyadicCoverRadius
  exact ⟨l, (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ l)).mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hx).mp (hl.trans_le hle))⟩

/-- On a finite pseudometric index set, one radius lies below all positive distances. -/
theorem exists_dyadicCoverRadius_separates {d : ℕ} (ρ : Fin d → Fin d → ℝ)
    (hρ : ∀ j k, 0 ≤ ρ j k) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ L : ℕ, ∀ j k, ρ j k ≤ dyadicCoverRadius ε L → ρ j k = 0 := by
  classical
  have hPair (p : Fin d × Fin d) : ∃ l : ℕ, ρ p.1 p.2 = 0 ∨ dyadicCoverRadius ε l < ρ p.1 p.2 := by
    by_cases hz : ρ p.1 p.2 = 0
    · exact ⟨0, Or.inl hz⟩
    · obtain ⟨l, hl⟩ := exists_dyadicCoverRadius_lt ε (lt_of_le_of_ne (hρ p.1 p.2) (Ne.symm hz))
      exact ⟨l, Or.inr hl⟩
  choose levels hLevel using hPair
  let L := Finset.univ.sup levels
  refine ⟨L, fun j k hjk => ?_⟩
  rcases hLevel (j, k) with hz | hz
  · exact hz
  · have hle : levels (j, k) ≤ L := Finset.le_sup (Finset.mem_univ (j, k))
    exact False.elim (not_lt_of_ge (hjk.trans (dyadicCoverRadius_antitone hε hle)) hz)

/-- A finite dyadic chain ends at a representative of the same zero-distance class. -/
structure DyadicCoordinateChain {d : ℕ} (ρ : Fin d → Fin d → ℝ) (N : ℝ → ℕ) (ε : ℝ) where
  length : ℕ
  centers : ℕ → Finset (Fin d)
  project : ℕ → Fin d → Fin d
  project_mem : ∀ l j, project l j ∈ centers l
  project_dist : ∀ l j, ρ j (project l j) ≤ dyadicCoverRadius ε l
  centers_card_le : ∀ l, (centers l).card ≤ N (dyadicCoverRadius ε l)
  terminal_zero : ∀ j, ρ j (project length j) = 0

theorem exists_dyadicCoordinateChain {d : ℕ} (ρ : Fin d → Fin d → ℝ)
    (N : ℝ → ℕ) {ε : ℝ} (hε : 0 < ε) (hρ : ∀ j k, 0 ≤ ρ j k)
    (hNet : ∀ t ∈ Ioc 0 ε, ∃ S : Finset (Fin d), S.card ≤ N t ∧
      ∀ j, ∃ k ∈ S, ρ j k ≤ t) : Nonempty (DyadicCoordinateChain ρ N ε) := by
  classical
  obtain ⟨L, hL⟩ := exists_dyadicCoverRadius_separates ρ hρ hε.le
  have hCover (l : ℕ) : ∃ S : Finset (Fin d), S.card ≤ N (dyadicCoverRadius ε l) ∧
      ∀ j, ∃ k ∈ S, ρ j k ≤ dyadicCoverRadius ε l :=
    hNet _ (dyadicCoverRadius_mem_Ioc hε l)
  choose S hS using hCover
  choose p hp using (fun l => (hS l).2)
  exact ⟨⟨L, S, p, fun l j => (hp l j).1, fun l j => (hp l j).2,
    fun l => (hS l).1, fun j => hL j (p L j) (hp L j).2⟩⟩

namespace DyadicCoordinateChain

variable {d : ℕ} {ρ : Fin d → Fin d → ℝ} {N : ℝ → ℕ} {ε : ℝ}
    (D : DyadicCoordinateChain ρ N ε)

/-- The distinct ordered links between two successive projections. -/
def links (l : ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.image (fun j => (D.project (l + 1) j, D.project l j))

theorem mem_links (l : ℕ) (j : Fin d) : (D.project (l + 1) j, D.project l j) ∈ D.links l :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem links_card_le (l : ℕ) : (D.links l).card ≤ (D.centers (l + 1)).card * (D.centers l).card := by
  have h : D.links l ⊆ (D.centers (l + 1)).product (D.centers l) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨D.project_mem (l + 1) j, D.project_mem l j⟩
  exact (Finset.card_le_card h).trans_eq (Finset.card_product _ _)

theorem links_card_le_cover_sq (hε : 0 < ε) (hN : AntitoneOn N (Ioc 0 ε)) (l : ℕ) :
    (D.links l).card ≤ N (dyadicCoverRadius ε (l + 1)) ^ 2 := by
  have h := hN (dyadicCoverRadius_mem_Ioc hε (l + 1)) (dyadicCoverRadius_mem_Ioc hε l)
    (dyadicCoverRadius_antitone hε.le (Nat.le_succ l))
  rw [pow_two]
  exact (D.links_card_le l).trans (Nat.mul_le_mul (D.centers_card_le (l + 1))
    ((D.centers_card_le l).trans h))

theorem link_distance_le (hSymm : ∀ j k, ρ j k = ρ k j)
    (hTriangle : ∀ j k l, ρ j l ≤ ρ j k + ρ k l) (l : ℕ) {p : Fin d × Fin d}
    (hp : p ∈ D.links l) : ρ p.1 p.2 ≤ 3 * dyadicCoverRadius ε (l + 1) := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  calc
    _ ≤ ρ (D.project (l + 1) j) j + ρ j (D.project l j) := hTriangle _ j _
    _ ≤ dyadicCoverRadius ε (l + 1) + dyadicCoverRadius ε l := by
      rw [hSymm (D.project (l + 1) j) j]
      exact add_le_add (D.project_dist (l + 1) j) (D.project_dist l j)
    _ = _ := by rw [dyadicCoverRadius_succ]; ring

end DyadicCoordinateChain

/-- The log budget at a level includes its link count and a summable failure allowance. -/
def dyadicLinkBudget (N : ℝ → ℕ) (ε u : ℝ) (l : ℕ) : ℝ :=
  2 * Real.log (2 * (N (dyadicCoverRadius ε (l + 1)) : ℝ)) + u + (l : ℝ) + 1

private theorem twice_cover_sq_mul_exp_dyadicLinkBudget {N : ℝ → ℕ} {ε u : ℝ} {l : ℕ}
    (hN : 1 ≤ N (dyadicCoverRadius ε (l + 1))) :
    (N (dyadicCoverRadius ε (l + 1)) : ℝ) ^ 2 * (2 * Real.exp (-dyadicLinkBudget N ε u l)) =
      (1 / 2) * Real.exp (-u - (l : ℝ) - 1) := by
  let n : ℝ := N (dyadicCoverRadius ε (l + 1))
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have h2n : 0 < 2 * n := by positivity
  change n ^ 2 * (2 * Real.exp (-(2 * Real.log (2 * n) + u + (l : ℝ) + 1))) = _
  rw [show -(2 * Real.log (2 * n) + u + (l : ℝ) + 1) =
    -(Real.log (2 * n) + Real.log (2 * n)) + (-u - (l : ℝ) - 1) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_log h2n]
  field_simp [hn.ne']
  ring

private theorem sum_half_pow_succ_le_one (L : ℕ) :
    (∑ l ∈ Finset.range L, (1 / 2 : ℝ) ^ (l + 1)) ≤ 1 := by
  simp only [pow_succ', ← Finset.mul_sum]
  have h := summable_geometric_two.sum_le_tsum (Finset.range L) (fun (i : ℕ) _ => by positivity)
  rw [tsum_geometric_two] at h
  linarith only [h]

theorem sum_dyadicLinkBudget_failure_le {N : ℝ → ℕ} {ε u : ℝ} {L : ℕ} (links : ℕ → ℕ)
    (hN : ∀ l ∈ Finset.range L, 1 ≤ N (dyadicCoverRadius ε (l + 1)))
    (hLinks : ∀ l ∈ Finset.range L, links l ≤ N (dyadicCoverRadius ε (l + 1)) ^ 2) :
    (∑ l ∈ Finset.range L, (links l : ℝ) * (2 * Real.exp (-dyadicLinkBudget N ε u l))) ≤
      Real.exp (-u) / 2 := by
  have hExp : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hLevel (l : ℕ) (hl : l ∈ Finset.range L) :
      (links l : ℝ) * (2 * Real.exp (-dyadicLinkBudget N ε u l)) ≤
        (Real.exp (-u) / 2) * (1 / 2 : ℝ) ^ (l + 1) := by
    calc
      _ ≤ (N (dyadicCoverRadius ε (l + 1)) : ℝ) ^ 2 *
          (2 * Real.exp (-dyadicLinkBudget N ε u l)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLinks l hl) (by positivity)
      _ = (1 / 2) * Real.exp (-u - (l : ℝ) - 1) := twice_cover_sq_mul_exp_dyadicLinkBudget (hN l hl)
      _ = (Real.exp (-u) / 2) * (Real.exp (-1)) ^ (l + 1) := by
        rw [show -u - (l : ℝ) - 1 = -u + ((l + 1 : ℕ) : ℝ) * (-1) by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) hExp _) (by positivity)
  calc
    _ ≤ ∑ l ∈ Finset.range L, (Real.exp (-u) / 2) * (1 / 2 : ℝ) ^ (l + 1) :=
      Finset.sum_le_sum hLevel
    _ = (Real.exp (-u) / 2) * (∑ l ∈ Finset.range L, (1 / 2 : ℝ) ^ (l + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_half_pow_succ_le_one L) (by positivity)).trans_eq (mul_one _)

/-- The integrand appearing in the covering entropy bound. -/
def dyadicCoverEntropy (N : ℝ → ℕ) (t : ℝ) : ℝ := Real.sqrt (Real.log (2 * (N t : ℝ)))

private theorem dyadicCoverEntropy_antitoneOn {N : ℝ → ℕ} {ε : ℝ}
    (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t) :
    AntitoneOn (dyadicCoverEntropy N) (Ioc 0 ε) := by
  intro a ha b hb hab
  have hNum : (N b : ℝ) ≤ N a := by exact_mod_cast hN ha hb hab
  have hNb : 0 < (N b : ℝ) := Nat.cast_pos.mpr (hPos b hb)
  exact Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left hNum (by norm_num)))

/-- The dyadic entropy terms are bounded by twice the continuous entropy integral. -/
theorem sum_dyadicCoverEntropy_le {N : ℝ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε) (L : ℕ) :
    (∑ l ∈ Finset.range L, dyadicCoverRadius ε (l + 1) *
      dyadicCoverEntropy N (dyadicCoverRadius ε (l + 1))) ≤ 2 * coveringEntropyIntegral N ε := by
  let t := dyadicCoverRadius ε
  let E := dyadicCoverEntropy N
  have hT : Antitone t := dyadicCoverRadius_antitone hε.le
  have hMem (l : ℕ) : t l ∈ Ioc (0 : ℝ) ε := dyadicCoverRadius_mem_Ioc hε l
  have hEI (l : ℕ) : IntervalIntegrable E volume (t (l + 2)) (t (l + 1)) := by
    apply hInt.mono_set
    rw [uIcc_of_le (hT (Nat.le_succ (l + 1))), uIcc_of_le hε.le]
    exact Icc_subset_Icc_left (hMem (l + 2)).1.le |>.trans
      (Icc_subset_Icc_right (hMem (l + 1)).2)
  have hCell (l : ℕ) : t (l + 1) * E (t (l + 1)) ≤
      2 * (∫ x in (t (l + 2))..(t (l + 1)), E x) := by
    have hh := intervalIntegral.integral_mono_on (hT (Nat.le_succ (l + 1)))
      (intervalIntegrable_const (c := E (t (l + 1)))) (hEI l) (fun x hx =>
        dyadicCoverEntropy_antitoneOn hN hPos
          ⟨(hMem (l + 2)).1.trans_le hx.1, hx.2.trans (hMem (l + 1)).2⟩
          (hMem (l + 1)) hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    calc
      _ = 2 * ((t (l + 1) - t (l + 2)) * E (t (l + 1))) := by
        rw [show t (l + 2) = t (l + 1) / 2 from dyadicCoverRadius_succ ε (l + 1)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hAdjacent : (∑ l ∈ Finset.range L, ∫ x in (t (l + 2))..(t (l + 1)), E x) =
      ∫ x in (t (L + 1))..(t 1), E x := by
    have hSum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun l => t (l + 1)) (n := L) (fun l _ => (hEI l).symm)
    calc
      _ = -(∑ l ∈ Finset.range L, ∫ x in (t (l + 1))..(t (l + 2)), E x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun l _ => intervalIntegral.integral_symm _ _)
      _ = _ := by
        rw [hSum]
        exact (intervalIntegral.integral_symm _ _).symm
  calc
    _ ≤ ∑ l ∈ Finset.range L, 2 * (∫ x in (t (l + 2))..(t (l + 1)), E x) :=
      Finset.sum_le_sum (fun l _ => hCell l)
    _ = 2 * (∫ x in (t (L + 1))..(t 1), E x) := by rw [← Finset.mul_sum, hAdjacent]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval (hMem (L + 1)).1.le
        (hT (Nat.succ_le_succ (Nat.zero_le L))) (hMem 1).2
        (ae_of_all _ (fun _ => Real.sqrt_nonneg _)) hInt) (by norm_num)

/-- The geometric tail part of the chaining radius is at most `4 ε sqrt u`. -/
theorem sum_dyadicCoverRadius_sqrt_budget_le {ε u : ℝ} (hε : 0 ≤ ε) (hu : 1 ≤ u) (L : ℕ) :
    (∑ l ∈ Finset.range L, dyadicCoverRadius ε (l + 1) * Real.sqrt (u + (l : ℝ) + 1)) ≤
      4 * ε * Real.sqrt u := by
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hQ (l : ℕ) : Real.sqrt (u + (l : ℝ) + 1) ≤ Real.sqrt u * (3 / 2 : ℝ) ^ (l + 1) := by
    have hNat : (l : ℝ) + 2 ≤ (2 : ℝ) ^ (l + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := l + 1))
    have hArg : u + (l : ℝ) + 1 ≤ u * (2 : ℝ) ^ (l + 1) := by
      calc
        _ ≤ u * ((l : ℝ) + 2) := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (l : ℝ) + 1 by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNat hu₀
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hu₀,
      ← pow_mul, Nat.mul_comm (l + 1) 2, pow_mul]
    exact hArg.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hu₀)
  have hSum : (∑ l ∈ Finset.range L, (3 / 4 : ℝ) ^ (l + 1)) ≤ 4 := by
    have hh := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).sum_le_tsum (Finset.range L) (fun l _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)] at hh
    refine (Finset.sum_le_sum (fun l _ => pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num) (Nat.le_succ l))).trans ?_
    convert hh using 1
    norm_num
  calc
    _ ≤ ∑ l ∈ Finset.range L, (ε * Real.sqrt u) * (3 / 4 : ℝ) ^ (l + 1) := by
      apply Finset.sum_le_sum
      intro l _
      calc
        _ ≤ dyadicCoverRadius ε (l + 1) * (Real.sqrt u * (3 / 2 : ℝ) ^ (l + 1)) :=
          mul_le_mul_of_nonneg_left (hQ l) (by unfold dyadicCoverRadius; positivity)
        _ = (ε * Real.sqrt u) * (((3 / 2 : ℝ) ^ (l + 1)) / (2 : ℝ) ^ (l + 1)) := by
          unfold dyadicCoverRadius
          ring
        _ = _ := by rw [← div_pow]; norm_num
    _ = (ε * Real.sqrt u) * (∑ l ∈ Finset.range L, (3 / 4 : ℝ) ^ (l + 1)) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by ring)

def dyadicChainingRadius (N : ℝ → ℕ) (ε M u : ℝ) (l : ℕ) : ℝ :=
  3 * M * dyadicCoverRadius ε (l + 1) * Real.sqrt (2 * dyadicLinkBudget N ε u l)

private theorem dyadicLinkBudget_nonneg {N : ℝ → ℕ} {ε u : ℝ} {l : ℕ}
    (hN : 1 ≤ N (dyadicCoverRadius ε (l + 1))) (hu : 0 ≤ u) :
    0 ≤ dyadicLinkBudget N ε u l := by
  have hNum : (1 : ℝ) ≤ N (dyadicCoverRadius ε (l + 1)) := by exact_mod_cast hN
  have hLog := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N (dyadicCoverRadius ε (l + 1)) by linarith)
  unfold dyadicLinkBudget
  positivity

/-- The full finite dyadic chaining radius is controlled by the entropy integral and tail scale. -/
theorem sum_dyadicChainingRadius_le {N : ℝ → ℕ} {ε M u : ℝ} (hε : 0 < ε)
    (hM : 0 ≤ M) (hu : 1 ≤ u) (hN : AntitoneOn N (Ioc 0 ε))
    (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε) (L : ℕ) :
    (∑ l ∈ Finset.range L, dyadicChainingRadius N ε M u l) ≤
      24 * M * (coveringEntropyIntegral N ε + ε * Real.sqrt u) := by
  let t := dyadicCoverRadius ε
  let E := dyadicCoverEntropy N
  have hLevel (l : ℕ) : dyadicChainingRadius N ε M u l ≤
      6 * M * (t (l + 1) * E (t (l + 1)) + t (l + 1) * Real.sqrt (u + (l : ℝ) + 1)) := by
    let A := Real.log (2 * (N (t (l + 1)) : ℝ))
    let B := u + (l : ℝ) + 1
    have hNum : (1 : ℝ) ≤ N (t (l + 1)) := by
      exact_mod_cast hPos _ (dyadicCoverRadius_mem_Ioc hε (l + 1))
    have hA : 0 ≤ A := Real.log_nonneg (by linarith)
    have hB : 0 ≤ B := by unfold B; positivity
    have hRoot : Real.sqrt (2 * (2 * A + B)) ≤ 2 * Real.sqrt A + 2 * Real.sqrt B := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hCross := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
      nlinarith only [Real.sq_sqrt hA, Real.sq_sqrt hB, hB, hCross]
    have hBudget : dyadicLinkBudget N ε u l = 2 * A + B := by
      unfold dyadicLinkBudget A B t
      ring
    rw [dyadicChainingRadius, hBudget]
    have hTo := mul_le_mul_of_nonneg_left hRoot
      (show 0 ≤ 3 * M * t (l + 1) from mul_nonneg (by positivity)
        (dyadicCoverRadius_pos hε _).le)
    refine hTo.trans_eq ?_
    change 3 * M * t (l + 1) * (2 * E (t (l + 1)) + 2 * Real.sqrt (u + (l : ℝ) + 1)) = _
    ring
  have hEntropy : 0 ≤ coveringEntropyIntegral N ε :=
    intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ l ∈ Finset.range L, 6 * M *
        (t (l + 1) * E (t (l + 1)) + t (l + 1) * Real.sqrt (u + (l : ℝ) + 1)) :=
      Finset.sum_le_sum (fun l _ => hLevel l)
    _ ≤ 6 * M * (2 * coveringEntropyIntegral N ε + 4 * ε * Real.sqrt u) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (sum_dyadicCoverEntropy_le hε hN hPos hInt L)
        (sum_dyadicCoverRadius_sqrt_budget_le hε.le hu L)) (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg hM hEntropy]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A zero MGF proxy forces the variable to vanish almost surely. -/
theorem subgaussianMGF_zero_ae {X : Ω → ℝ} (h : HasSubgaussianMGF X 0 μ) :
    X =ᵐ[μ] fun _ => 0 := by
  let f (ω : Ω) := Real.exp (X ω) + Real.exp (-X ω) - 2
  have hIPos : Integrable (fun ω => Real.exp (X ω)) μ := by simpa using h.integrable_exp_mul 1
  have hINeg : Integrable (fun ω => Real.exp (-X ω)) μ := by simpa using h.integrable_exp_mul (-1)
  have hI : Integrable f μ := (hIPos.add hINeg).sub (integrable_const _)
  have hP (ω : Ω) : f ω = (Real.exp (X ω) - 1) ^ 2 * Real.exp (-X ω) := by
    have hProd : Real.exp (X ω) * Real.exp (-X ω) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    symm
    calc
      _ = (Real.exp (X ω) * Real.exp (-X ω)) * Real.exp (X ω) -
          2 * (Real.exp (X ω) * Real.exp (-X ω)) + Real.exp (-X ω) := by ring
      _ = _ := by rw [hProd, one_mul]; unfold f; ring
  have hf (ω : Ω) : 0 ≤ f ω := by rw [hP]; positivity
  have h₁ : (∫ ω, Real.exp (X ω) ∂μ) ≤ 1 := by simpa [mgf] using h.mgf_le 1
  have h₂ : (∫ ω, Real.exp (-X ω) ∂μ) ≤ 1 := by simpa [mgf] using h.mgf_le (-1)
  have hIntZero : (∫ ω, f ω ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hf)
    unfold f
    have hAdd : Integrable (fun ω => Real.exp (X ω) + Real.exp (-X ω)) μ := hIPos.add hINeg
    rw [integral_sub hAdd (integrable_const _), integral_add hIPos hINeg]
    simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]
    linarith only [h₁, h₂]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf hI).mp hIntZero] with ω hω
  change f ω = 0 at hω
  rw [hP] at hω
  apply Real.exp_injective
  rw [Real.exp_zero]
  exact sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hω).resolve_right (Real.exp_ne_zero _)))

private theorem chain_probability_of_ae_terminal {d L : ℕ} (Z : Ω → Vector d)
    (chain : ℕ → Fin d → Fin d) (links : ℕ → Finset (Fin d × Fin d))
    (radius budget : ℕ → ℝ)
    (hEnd : ∀ᵐ ω ∂μ, ∀ j, Z ω (chain L j) = Z ω j)
    (hLinks : ∀ l ∈ Finset.range L, ∀ j, (chain (l + 1) j, chain l j) ∈ links l)
    (hLinkTail : ∀ l ∈ Finset.range L, ∀ e ∈ links l,
      μ.real {ω | radius l < |Z ω e.1 - Z ω e.2|} ≤ budget l) :
    μ.real {ω | ∃ j, (∑ l ∈ Finset.range L, radius l) < |Z ω j - Z ω (chain 0 j)|} ≤
      ∑ l ∈ Finset.range L, (links l).card * budget l := by
  let bad (l : ℕ) (e : Fin d × Fin d) : Set Ω := {ω | radius l < |Z ω e.1 - Z ω e.2|}
  let badLevel (l : ℕ) : Set Ω := ⋃ e ∈ links l, bad l e
  let allBad : Set Ω := ⋃ l ∈ Finset.range L, badLevel l
  let event : Set Ω := {ω | ∃ j, (∑ l ∈ Finset.range L, radius l) < |Z ω j - Z ω (chain 0 j)|}
  have hSubset : event ≤ᵐ[μ] allBad := by
    filter_upwards [hEnd] with ω hω
    change ω ∈ event → ω ∈ allBad
    rintro ⟨j, hj⟩
    by_contra hOut
    have hStep (l : ℕ) (hl : l ∈ Finset.range L) :
        |Z ω (chain (l + 1) j) - Z ω (chain l j)| ≤ radius l := by
      apply le_of_not_gt
      intro hBad
      apply hOut
      simp only [allBad, badLevel, mem_iUnion]
      exact ⟨l, hl, _, hLinks l hl j, hBad⟩
    have hTel : (∑ l ∈ Finset.range L, (Z ω (chain (l + 1) j) - Z ω (chain l j))) =
        Z ω j - Z ω (chain 0 j) := by rw [Finset.sum_range_sub (fun l => Z ω (chain l j)), hω j]
    rw [← hTel] at hj
    exact (not_lt_of_ge ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hStep))) hj
  have hProb : μ.real event ≤ μ.real allBad :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
  refine hProb.trans ((measureReal_biUnion_finset_le (μ := μ) (Finset.range L) badLevel).trans ?_)
  apply Finset.sum_le_sum
  intro l hl
  refine (measureReal_biUnion_finset_le (μ := μ) (links l) (bad l)).trans ?_
  calc
    _ ≤ ∑ _e ∈ links l, budget l := Finset.sum_le_sum (fun e he => hLinkTail l hl e he)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem measureReal_abs_gt_le_two_subgaussian {U : Ω → ℝ} {c : ℝ≥0} {r : ℝ}
    (hPos : HasSubgaussianMGF U c μ) (hNeg : HasSubgaussianMGF (fun ω => -U ω) c μ) (hr : 0 ≤ r) :
    μ.real {ω | r < |U ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * (c : ℝ))) := by
  have hSub : {ω | r < |U ω|} ⊆ {ω | r ≤ U ω} ∪ {ω | r ≤ -U ω} := by
    intro ω hω
    change r < |U ω| at hω
    by_cases hu : 0 ≤ U ω
    · rw [abs_of_nonneg hu] at hω
      exact Or.inl hω.le
    · rw [abs_of_neg (lt_of_not_ge hu)] at hω
      exact Or.inr hω.le
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    (by linarith only [hPos.measure_ge_le hr, hNeg.measure_ge_le hr]))

namespace DyadicCoordinateChain

variable {d : ℕ} {ρ : Fin d → Fin d → ℝ} {N : ℝ → ℕ} {ε : ℝ}
    (D : DyadicCoordinateChain ρ N ε)

/-- The oscillation from the coarsest projection follows from the MGF bound and zero-distance
termination. The variance proxy of each coordinate difference is `(M * ρ)^2`. -/
theorem oscillation_le (Z : Ω → Vector d) {M u : ℝ} (hε : 0 < ε) (hM : 0 < M) (hu : 1 ≤ u)
    (hρ : ∀ j k, 0 ≤ ρ j k) (hSymm : ∀ j k, ρ j k = ρ k j)
    (hTriangle : ∀ j k l, ρ j l ≤ ρ j k + ρ k l)
    (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε)
    (hMGF : ∀ j k, HasSubgaussianMGF (fun ω => Z ω j - Z ω k) ((M * ρ j k) ^ 2).toNNReal μ) :
    μ.real {ω | ∃ j, 24 * M * (coveringEntropyIntegral N ε + ε * Real.sqrt u) <
      |Z ω j - Z ω (D.project 0 j)|} ≤ Real.exp (-u) / 2 := by
  let rad := dyadicChainingRadius N ε M u
  let q (l : ℕ) := 2 * Real.exp (-dyadicLinkBudget N ε u l)
  have hEnd : ∀ᵐ ω ∂μ, ∀ j, Z ω (D.project D.length j) = Z ω j := by
    refine ae_all_iff.mpr fun j => ?_
    have h := hMGF j (D.project D.length j)
    rw [D.terminal_zero j] at h
    have hZero : HasSubgaussianMGF (fun ω => Z ω j - Z ω (D.project D.length j)) 0 μ := by simpa using h
    exact (subgaussianMGF_zero_ae hZero).mono fun _ hEq => (sub_eq_zero.mp hEq).symm
  have hTail (l : ℕ) (_hl : l ∈ Finset.range D.length) (e : Fin d × Fin d) (he : e ∈ D.links l) :
      μ.real {ω | rad l < |Z ω e.1 - Z ω e.2|} ≤ q l := by
    let s := 3 * M * dyadicCoverRadius ε (l + 1)
    let c := (s ^ 2).toNNReal
    have hs : 0 < s := mul_pos (by positivity) (dyadicCoverRadius_pos hε _)
    have hc : (c : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    have hVar : ((M * ρ e.1 e.2) ^ 2).toNNReal ≤ c := by
      apply Real.toNNReal_mono
      apply pow_le_pow_left₀ (mul_nonneg hM.le (hρ _ _)) _ 2
      have hh := mul_le_mul_of_nonneg_left (D.link_distance_le hSymm hTriangle l he) hM.le
      exact hh.trans_eq (by unfold s; ring)
    have hPositive := subgaussianMGF_mono (hMGF e.1 e.2) hVar
    have hRev := hMGF e.2 e.1
    rw [hSymm e.2 e.1] at hRev
    have hNegative : HasSubgaussianMGF (fun ω => -(Z ω e.1 - Z ω e.2)) c μ :=
      (subgaussianMGF_mono hRev hVar).congr (ae_of_all _ (fun _ => (neg_sub _ _).symm))
    have hrad : rad l = s * Real.sqrt (2 * dyadicLinkBudget N ε u l) := rfl
    have hQ := dyadicLinkBudget_nonneg (hPos _ (dyadicCoverRadius_mem_Ioc hε (l + 1)))
      (zero_le_one.trans hu)
    have hBound := measureReal_abs_gt_le_two_subgaussian hPositive hNegative
      (show 0 ≤ rad l by rw [hrad]; positivity)
    have hExp : -(rad l) ^ 2 / (2 * (c : ℝ)) = -dyadicLinkBudget N ε u l := by
      rw [hrad, hc, mul_pow, Real.sq_sqrt (by positivity)]
      rw [show -(s ^ 2 * (2 * dyadicLinkBudget N ε u l)) = -dyadicLinkBudget N ε u l * (2 * s ^ 2) by ring,
        mul_div_cancel_right₀ _ (by positivity)]
    exact hBound.trans_eq (by rw [hExp])
  have hRadius := sum_dyadicChainingRadius_le hε hM.le hu hN hPos hInt D.length
  have hSubset : {ω | ∃ j, 24 * M * (coveringEntropyIntegral N ε + ε * Real.sqrt u) <
      |Z ω j - Z ω (D.project 0 j)|} ⊆
      {ω | ∃ j, (∑ l ∈ Finset.range D.length, rad l) < |Z ω j - Z ω (D.project 0 j)|} := by
    rintro ω ⟨j, hj⟩
    exact ⟨j, hRadius.trans_lt hj⟩
  exact (measureReal_mono hSubset).trans
    ((chain_probability_of_ae_terminal Z D.project D.links rad q hEnd
      (fun l _ j => D.mem_links l j) hTail).trans
      (sum_dyadicLinkBudget_failure_le (fun l => (D.links l).card)
        (fun l _ => hPos _ (dyadicCoverRadius_mem_Ioc hε (l + 1)))
        (fun l _ => D.links_card_le_cover_sq hε hN l)))

end DyadicCoordinateChain

/-- Replication charges one copy of the oscillation failure probability per block. -/
theorem copied_coordinate_oscillation_le {d : ℕ} (k : ℕ) (Z : Ω → Vector d) (hZ : Measurable Z)
    (representative : Fin d → Fin d) (r : ℝ) :
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j, r < |Z (x b) j - Z (x b) (representative j)|} ≤
      (k : ℝ) * μ.real {ω | ∃ j, r < |Z ω j - Z ω (representative j)|} := by
  let bad : Set Ω := {ω | ∃ j, r < |Z ω j - Z ω (representative j)|}
  have hBad : MeasurableSet bad := by
    unfold bad
    rw [setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    exact measurableSet_lt measurable_const
      ((((measurable_pi_apply j).comp hZ).sub ((measurable_pi_apply (representative j)).comp hZ)).abs)
  let event (b : Fin k) : Set (Fin k → Ω) := (fun x => x b) ⁻¹' bad
  have hEvent (b : Fin k) : (copyMeasure k μ).real (event b) = μ.real bad := by
    change (copyMeasure k μ).real ((fun x => x b) ⁻¹' bad) = _
    rw [← map_measureReal_apply (measurable_pi_apply b) hBad, map_copy_eval]
  have hEq : {x | ∃ b : Fin k, ∃ j, r < |Z (x b) j - Z (x b) (representative j)|} =
      ⋃ b, event b := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, event, mem_preimage, bad]
  rw [hEq]
  exact (measureReal_iUnion_fintype_le event).trans_eq (by
    simp only [hEvent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bad])

theorem coveringTailBudget_ge_one {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 < α) (hα₁ : α ≤ 1) :
    1 ≤ coveringTailBudget n α := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold coveringTailBudget rectangleLogScale
  have hScale : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) * (n : ℝ) / α := by
    apply (le_div_iff₀ hα).mpr
    calc
      _ ≤ Real.exp 1 := by simpa using mul_le_mul_of_nonneg_left hα₁ (Real.exp_nonneg 1)
      _ ≤ Real.exp 1 * (n : ℝ) := le_mul_of_one_le_right (Real.exp_nonneg 1) hnR
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hnR
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hScale

/-- At the manuscript's tail budget, the copied oscillation failure is of order `n⁻²`. -/
theorem DyadicCoordinateChain.copied_oscillation_le {d n k : ℕ} {ρ : Fin d → Fin d → ℝ}
    {N : ℝ → ℕ} {ε M α : ℝ} (D : DyadicCoordinateChain ρ N ε) (Z : Ω → Vector d)
    (hZ : Measurable Z) (hn : 1 ≤ n) (hα : 0 < α) (hα₁ : α ≤ 1) (hk : (k : ℝ) ≤ 1 / α)
    (hε : 0 < ε) (hM : 0 < M) (hρ : ∀ j k, 0 ≤ ρ j k) (hSymm : ∀ j k, ρ j k = ρ k j)
    (hTriangle : ∀ j k l, ρ j l ≤ ρ j k + ρ k l)
    (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε)
    (hMGF : ∀ j k, HasSubgaussianMGF (fun ω => Z ω j - Z ω k) ((M * ρ j k) ^ 2).toNNReal μ) :
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j, 24 * M * coveringOscillationScale N n α ε <
      |Z (x b) j - Z (x b) (D.project 0 j)|} ≤ Real.exp (-1) / (2 * (n : ℝ) ^ 2) := by
  refine (copied_coordinate_oscillation_le k Z hZ (D.project 0) _).trans ?_
  have hSingle := D.oscillation_le Z hε hM (coveringTailBudget_ge_one hn hα hα₁)
    hρ hSymm hTriangle hN hPos hInt hMGF
  calc
    _ ≤ (k : ℝ) * (Real.exp (-coveringTailBudget n α) / 2) :=
      mul_le_mul_of_nonneg_left hSingle (Nat.cast_nonneg _)
    _ = ((k : ℝ) * Real.exp (-coveringTailBudget n α)) / 2 := by ring
    _ ≤ (Real.exp (-1) / (n : ℝ) ^ 2) / 2 :=
      div_le_div_of_nonneg_right (copied_coveringTailBudget_exp_le hn hα hk) (by norm_num)
    _ = _ := by ring

variable {d n : ℕ} {X : Fin n → Ω → Vector d}

/-- The ordinary-sum increment input to the dyadic oscillation theorem, with variance
proxy read from the quadratic average of the observation-specific ψ₂ scales. -/
theorem Observations.ordinarySum_dyadicMGF (h : Observations μ X) {j l : Fin d} (K : Fin n → ℝ≥0)
    {δ : ℝ} (hK : ∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (K i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0))
    (hBudget : ((∑ i, (K i) ^ 2) / (n : ℝ≥0) : ℝ≥0) ≤ (δ ^ 2).toNNReal) :
    HasSubgaussianMGF (fun ω => ordinarySum X ω j - ordinarySum X ω l)
      ((Real.sqrt 8 * δ) ^ 2).toNNReal μ := by
  refine subgaussianMGF_mono (h.ordinarySum_increment_hasSubgaussianMGF j l K hK) ?_
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_mul, NNReal.coe_ofNat,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hδ := NNReal.coe_le_coe.mpr hBudget
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hδ
  exact mul_le_mul_of_nonneg_left hδ (by norm_num)

/-- The empirical second-moment increment input has the extra factor `B / sqrt n`. -/
theorem Observations.empiricalSecondMoment_dyadicMGF (h : Observations μ X) {B : ℝ≥0}
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {j l : Fin d} (K : Fin n → ℝ≥0) {δ : ℝ}
    (hK : ∀ i, OrliczMomentBound μ (fun ω => X i ω j - X i ω l) (K i) 2 ∨
      (fun ω => X i ω j - X i ω l) =ᵐ[μ] (fun _ => 0))
    (hBudget : ((∑ i, (K i) ^ 2) / (n : ℝ≥0) : ℝ≥0) ≤ (δ ^ 2).toNNReal) :
    HasSubgaussianMGF (fun ω => empiricalSecondMoment X ω j - empiricalSecondMoment X ω l)
      ((Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * δ) ^ 2).toNNReal μ := by
  refine subgaussianMGF_mono (h.empiricalSecondMoment_increment_hasSubgaussianMGF hBound j l K hK) ?_
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast]
  have hδ := NNReal.coe_le_coe.mpr hBudget
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hδ
  calc
    _ ≤ 128 * (B : ℝ) ^ 2 * δ ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [show Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * δ =
        (Real.sqrt 128 * (B : ℝ) * δ) / Real.sqrt (n : ℝ) by ring,
        div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 128),
        Real.sq_sqrt (Nat.cast_nonneg n)]

end Probability

end

end ModerateDeviations
