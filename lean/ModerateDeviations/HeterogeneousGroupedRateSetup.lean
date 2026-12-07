import ModerateDeviations.HeterogeneousGroupedRelative
import ModerateDeviations.HeterogeneousSingleGapSetup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The grouped logarithmic rate supplies the global smallness conditions
for the matched Gaussian endpoint and the retained moment estimates. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Topology

noncomputable section

private theorem groupedRateSetup_group_count_pos {d G : ℕ} (hd : 0 < d)
    (group : Fin d → Fin G) : 0 < G :=
  (Nat.zero_le (group ⟨0, hd⟩).val).trans_lt (group ⟨0, hd⟩).isLt

private theorem groupedRateSetup_log_mem {d G : ℕ} {group : Fin d → Fin G}
    (hGroup : Function.Surjective group) (g : Fin G) :
    1 ≤ Real.log (Real.exp 1 * ((coordinateGroup group g).card : ℝ)) :=
  log_exp_mul_nat_ge_one (Finset.card_pos.mpr (coordinateGroup_nonempty hGroup g))

/-- The grouped logarithmic sum is at least the number of nonempty groups. -/
theorem groupedMomentLogSum_ge_groupCount {d G : ℕ} {group : Fin d → Fin G} {q : ℝ}
    (hGroup : Function.Surjective group) (hq : 0 ≤ q) :
    (G : ℝ) ≤ groupedMomentLogSum q 1 group := by
  unfold groupedMomentLogSum
  simp only [div_one]
  calc
    _ = ∑ _ : Fin G, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun g _ =>
      Real.one_le_rpow (groupedRateSetup_log_mem hGroup g) (by positivity)

private theorem groupedRateSetup_log_dimension_le {d G : ℕ} {group : Fin d → Fin G} {q : ℝ}
    (hd : 0 < d) (hGroup : Function.Surjective group) (hq : 0 < q) :
    Real.log (d : ℝ) ≤ (1 + q / 2) * groupedMomentLogSum q 1 group ^ (1 / (q / 2)) := by
  let p := q / 2
  let S := groupedMomentLogSum q 1 group
  let P := S ^ (1 / p)
  have hp : 0 < p := half_pos hq
  have hG : 0 < G := groupedRateSetup_group_count_pos hd group
  have hG₀ : 0 < (G : ℝ) := Nat.cast_pos.mpr hG
  have hD₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hSG : (G : ℝ) ≤ S := groupedMomentLogSum_ge_groupCount hGroup hq.le
  have hS : 0 < S := hG₀.trans_le hSG
  have hP : 0 < P := Real.rpow_pos_of_pos hS _
  have hPow : P ^ p = S := by
    dsimp only [P]
    rw [← Real.rpow_mul hS.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hEach (g : Fin G) : ((coordinateGroup group g).card : ℝ) ≤ Real.exp P := by
    let c := ((coordinateGroup group g).card : ℝ)
    let ell := Real.log (Real.exp 1 * c)
    have hc : 0 < c := Nat.cast_pos.mpr (Finset.card_pos.mpr (coordinateGroup_nonempty hGroup g))
    have hEll₁ : 1 ≤ ell := groupedRateSetup_log_mem hGroup g
    have hEll : 0 ≤ ell := zero_le_one.trans hEll₁
    have hTerm : ell ^ p ≤ S := by
      unfold S groupedMomentLogSum
      simp only [div_one]
      exact Finset.single_le_sum (fun a _ => Real.rpow_nonneg
        (zero_le_one.trans (groupedRateSetup_log_mem hGroup a)) _) (Finset.mem_univ g)
    have hEllP : ell ≤ P := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hEll _) hTerm (one_div_nonneg.mpr hp.le)
      rwa [← Real.rpow_mul hEll, mul_one_div_cancel hp.ne', Real.rpow_one] at h
    have hLog : Real.log c ≤ ell := by
      dsimp only [ell]
      rw [Real.log_mul (Real.exp_ne_zero 1) hc.ne', Real.log_exp]
      linarith
    calc
      c = Real.exp (Real.log c) := (Real.exp_log hc).symm
      _ ≤ Real.exp P := Real.exp_le_exp.mpr (hLog.trans hEllP)
  have hCard : d = ∑ g : Fin G, (coordinateGroup group g).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, coordinateGroup] using
      (Finset.card_eq_sum_card_fiberwise (f := group) (s := Finset.univ) (t := Finset.univ)
        (by simp : (Finset.univ : Finset (Fin d)).toSet.MapsTo group (Finset.univ : Finset (Fin G))))
  have hdBound : (d : ℝ) ≤ (G : ℝ) * Real.exp P := by
    rw [hCard, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin G, Real.exp P := Finset.sum_le_sum fun g _ => hEach g
      _ = _ := by simp [nsmul_eq_mul]
  have hLogG : Real.log (G : ℝ) ≤ p * P := by
    calc
      _ ≤ Real.log S := Real.log_le_log hG₀ hSG
      _ = p * Real.log P := by rw [← Real.log_rpow hP, hPow]
      _ ≤ p * P := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hP).trans (by linarith)) hp.le
  calc
    _ ≤ Real.log ((G : ℝ) * Real.exp P) := Real.log_le_log hD₀ hdBound
    _ = Real.log (G : ℝ) + P := by rw [Real.log_mul hG₀.ne' (Real.exp_ne_zero _), Real.log_exp]
    _ ≤ (1 + p) * P := by linarith only [hLogG]

/-- The additive log rate is bounded by a sample-size term and the original
grouped rate, uniformly in dimension, partition and number of groups. -/
theorem heterogeneousMomentRate_le_baseline_add_grouped {n d G : ℕ} {group : Fin d → Fin G}
    {q : ℝ} (hn : 0 < n) (hd : 0 < d) (hGroup : Function.Surjective group) (hq : 0 < q) :
    heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n d) ≤
      (2 : ℝ) ^ (q / 2) * (heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n 1) +
        (1 + q / 2) ^ (q / 2) * groupedMomentRate n q 1 group) := by
  let p := q / 2
  let S := groupedMomentLogSum q 1 group
  let A := heterogeneousAdditiveLogScale n 1
  let P := S ^ (1 / p)
  let B := (1 + p) * P
  have hp : 0 < p := half_pos hq
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hG₀ : 0 < (G : ℝ) := Nat.cast_pos.mpr (groupedRateSetup_group_count_pos hd group)
  have hS : 0 < S := hG₀.trans_le (groupedMomentLogSum_ge_groupCount hGroup hq.le)
  have hA : 0 ≤ A := by
    unfold A heterogeneousAdditiveLogScale
    simp only [Nat.cast_one, mul_one]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr zero_le_one)) hn₁)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg hS.le _)
  have hL : 0 ≤ heterogeneousAdditiveLogScale n d := by
    unfold heterogeneousAdditiveLogScale
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr zero_le_one)) hn₁) hd₁)
  have hLog : heterogeneousAdditiveLogScale n d ≤ A + B := by
    unfold heterogeneousAdditiveLogScale
    rw [Real.log_mul (by positivity) hd₀.ne']
    have hAeq : Real.log (2 * Real.exp 1 * (n : ℝ)) = A := by simp [A, heterogeneousAdditiveLogScale]
    rw [hAeq]
    exact add_le_add_left (groupedRateSetup_log_dimension_le hd hGroup hq) _
  have hMax : (max A B) ^ p ≤ A ^ p + B ^ p := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hA _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hB _)
  have hSum : (A + B) ^ p ≤ (2 : ℝ) ^ p * (A ^ p + B ^ p) := by
    have hAB : A + B ≤ 2 * max A B := by
      have h := add_le_add (le_max_left A B) (le_max_right A B)
      linarith only [h]
    calc
      _ ≤ (2 * max A B) ^ p := Real.rpow_le_rpow (add_nonneg hA hB) hAB hp.le
      _ = (2 : ℝ) ^ p * (max A B) ^ p := Real.mul_rpow (by norm_num) (hA.trans (le_max_left _ _))
      _ ≤ _ := mul_le_mul_of_nonneg_left hMax (by positivity)
  have hBpow : B ^ p = (1 + p) ^ p * S := by
    dsimp only [B, P]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hS.le _), ← Real.rpow_mul hS.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  calc
    _ ≤ (n : ℝ) ^ (1 - q / 2) * (A + B) ^ p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hL hLog hp.le) (Real.rpow_nonneg hn₀.le _)
    _ ≤ (n : ℝ) ^ (1 - q / 2) * ((2 : ℝ) ^ p * (A ^ p + B ^ p)) :=
      mul_le_mul_of_nonneg_left hSum (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [hBpow]; unfold heterogeneousMomentRate groupedMomentRate; dsimp only [A, S, p]; ring

/-- The grouped rate always controls the negative power of sample size. -/
theorem sampleSize_power_le_groupedMomentRate {n d G : ℕ} {group : Fin d → Fin G} {q : ℝ}
    (hd : 0 < d) (hGroup : Function.Surjective group) (hq : 0 ≤ q) :
    (n : ℝ) ^ (1 - q / 2) ≤ groupedMomentRate n q 1 group := by
  have hG : (1 : ℝ) ≤ G := by exact_mod_cast (groupedRateSetup_group_count_pos hd group)
  exact le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (hG.trans (groupedMomentLogSum_ge_groupCount hGroup hq))

private theorem groupedRateSetup_baseline_rpow_div_tendsto_zero {p s : ℝ}
    (hp : 0 ≤ p) (hs : 0 < s) :
    Tendsto (fun n : ℕ => heterogeneousAdditiveLogScale n 1 ^ p / (n : ℝ) ^ s) atTop (𝓝 0) := by
  let c := Real.log (2 * Real.exp 1)
  have hc : 0 ≤ c := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp_iff.mpr zero_le_one))
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1
  have hRaw : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ p / (n : ℝ) ^ s) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop p hs).comp_tendsto hNat).tendsto_div_nhds_zero
  have hUpper := hRaw.const_mul ((c + 1) ^ p)
  rw [mul_zero] at hUpper
  apply squeeze_zero' _ _ hUpper
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hLog] with n hn hLogn
    have hA : heterogeneousAdditiveLogScale n 1 = c + Real.log (n : ℝ) := by
      unfold heterogeneousAdditiveLogScale c
      rw [Nat.cast_one, mul_one, Real.log_mul (by positivity) (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
    rw [hA]
    exact div_nonneg (Real.rpow_nonneg (add_nonneg hc (zero_le_one.trans hLogn)) _) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hLog] with n hn hLogn
    have hA : heterogeneousAdditiveLogScale n 1 = c + Real.log (n : ℝ) := by
      unfold heterogeneousAdditiveLogScale c
      rw [Nat.cast_one, mul_one, Real.log_mul (by positivity) (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
    have hLog₀ : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hLogn
    have hLe : c + Real.log (n : ℝ) ≤ (c + 1) * Real.log (n : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hLogn hc]
    rw [hA, ← mul_div_assoc, ← Real.mul_rpow (by positivity) hLog₀]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (add_nonneg hc hLog₀) hLe hp) (by positivity)

/-- The additional sample-size logarithm from the global setup disappears
uniformly as the sample size increases. -/
theorem heterogeneousMomentRate_baseline_tendsto_zero {q : ℝ} (hq : 2 < q) :
    Tendsto (fun n : ℕ => heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n 1))
      atTop (𝓝 0) := by
  have hp : 0 ≤ q / 2 := by linarith only [hq]
  have hs : 0 < q / 2 - 1 := by linarith only [hq]
  refine (groupedRateSetup_baseline_rpow_div_tendsto_zero hp hs).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold heterogeneousMomentRate
  rw [show 1 - q / 2 = -(q / 2 - 1) by ring, Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv, mul_comm]

/-- Small grouped rate forces any prescribed minimum sample size and makes
the global marginal-moment rate arbitrarily small. -/
theorem exists_groupedMomentRate_smallness {q ε : ℝ} (hq : 2 < q) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ η > 0, ∀ {n d G : ℕ} {group : Fin d → Fin G},
      0 < n → 0 < d → Function.Surjective group → groupedMomentRate n q 1 group ≤ η →
      N₀ ≤ n ∧ heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n d) ≤ ε := by
  let C := (2 : ℝ) ^ (q / 2)
  let D := (1 + q / 2) ^ (q / 2)
  have hq₀ : 0 < q := lt_trans (by norm_num) hq
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hBase := (heterogeneousMomentRate_baseline_tendsto_zero hq).eventually_le_const
    (show 0 < ε / (2 * C) by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hBase
  let M := max 1 (max N₀ N)
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  let η := min ((M : ℝ) ^ (1 - q / 2) / 2) (ε / (2 * C * D))
  have hη : 0 < η := lt_min (div_pos (Real.rpow_pos_of_pos hM _) (by norm_num)) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro n d G group hn hd hGroup hr
  have hMle : M ≤ n := by
    by_contra! hLt
    have hPow := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
      (Nat.cast_le.mpr hLt.le : (n : ℝ) ≤ M) (show 1 - q / 2 ≤ 0 by linarith only [hq])
    have hLower := hPow.trans ((sampleSize_power_le_groupedMomentRate hd hGroup hq₀.le).trans hr)
    have hUpper : η ≤ (M : ℝ) ^ (1 - q / 2) / 2 := min_le_left _ _
    linarith only [hLower, hUpper, Real.rpow_pos_of_pos hM (1 - q / 2)]
  have hNle : N ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hMle
  have hN₀le : N₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hMle
  refine ⟨hN₀le, (heterogeneousMomentRate_le_baseline_add_grouped hn hd hGroup hq₀).trans ?_⟩
  change C * (heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n 1) +
    D * groupedMomentRate n q 1 group) ≤ ε
  have hBase := hN n hNle
  have hGroupSmall : groupedMomentRate n q 1 group ≤ ε / (2 * C * D) := hr.trans (min_le_right _ _)
  calc
    _ ≤ C * (ε / (2 * C) + D * (ε / (2 * C * D))) :=
      mul_le_mul_of_nonneg_left (add_le_add hBase (mul_le_mul_of_nonneg_left hGroupSmall hD.le)) hC.le
    _ = _ := by field_simp [hC.ne', hD.ne']; ring

/-- In the small grouped-rate regime the global rate is at most a constant
times the square root of the grouped rate. -/
theorem exists_heterogeneousMomentRate_le_sqrt_grouped {q : ℝ} (hq : 2 < q) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {n d G : ℕ} {group : Fin d → Fin G},
      0 < n → 0 < d → Function.Surjective group → groupedMomentRate n q 1 group ≤ η →
      heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n d) ≤
        C * Real.sqrt (groupedMomentRate n q 1 group) := by
  let p := q / 2
  let s := (p - 1) / 2
  let C := (2 : ℝ) ^ p
  let D := (1 + p) ^ p
  have hq₀ : 0 < q := lt_trans (by norm_num) hq
  have hp : 0 < p := half_pos hq₀
  have hs : 0 < s := by dsimp only [s, p]; linarith only [hq]
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hEventually : ∀ᶠ n : ℕ in atTop,
      heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n 1) ≤ (n : ℝ) ^ ((1 - p) / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      (groupedRateSetup_baseline_rpow_div_tendsto_zero hp.le hs).eventually_le_const zero_lt_one]
      with n hn h
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hNumerator := (div_le_one₀ (Real.rpow_pos_of_pos hn₀ s)).mp h
    calc
      _ ≤ (n : ℝ) ^ (1 - p) * (n : ℝ) ^ s := mul_le_mul_of_nonneg_left hNumerator (Real.rpow_nonneg hn₀.le _)
      _ = _ := by rw [← Real.rpow_add hn₀, show 1 - p + s = (1 - p) / 2 by dsimp only [s]; ring]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  obtain ⟨θ, hθ, hSize⟩ := exists_groupedMomentRate_smallness hq (ε := 1) zero_lt_one N
  refine ⟨min θ 1, C * (1 + D), lt_min hθ zero_lt_one, by positivity, ?_⟩
  intro n d G group hn hd hGroup hr
  let r := groupedMomentRate n q 1 group
  have hr₀ : 0 ≤ r := (Real.rpow_nonneg (Nat.cast_nonneg n) (1 - q / 2)).trans
    (sampleSize_power_le_groupedMomentRate hd hGroup hq₀.le)
  have hr₁ : r ≤ 1 := hr.trans (min_le_right _ _)
  have hnSize := (hSize hn hd hGroup (hr.trans (min_le_left _ _))).1
  have hPow : ((n : ℝ) ^ (1 - p)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ ((1 - p) / 2) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), ← div_eq_mul_one_div]
  have hBaseline : heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n 1) ≤ Real.sqrt r := by
    apply (hN n hnSize).trans
    rw [← hPow, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (sampleSize_power_le_groupedMomentRate hd hGroup hq₀.le) (by norm_num)
  have hrSqrt : r ≤ Real.sqrt r := by
    simpa only [← pow_two, Real.sq_sqrt hr₀, mul_one] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hr₁) (Real.sqrt_nonneg r)
  refine (heterogeneousMomentRate_le_baseline_add_grouped hn hd hGroup hq₀).trans ?_
  change C * (heterogeneousMomentRate n q (heterogeneousAdditiveLogScale n 1) + D * r) ≤ _
  exact (mul_le_mul_of_nonneg_left (add_le_add hBaseline (mul_le_mul_of_nonneg_left hrSqrt hD.le))
    hC.le).trans_eq (by ring)

/-- The matched Gaussian setup can be chosen uniformly from smallness of the
original grouped rate. The Gaussian score radius costs at most the square root
of that rate. -/
theorem exists_heterogeneousGrouped_setup {q K : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3)
    (hK : 0 < K) (N₀ : ℕ) :
    ∃ B η Cg : ℝ, 0 < B ∧ 0 < η ∧ 0 ≤ Cg ∧
      B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n d G : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Fin n → Ω → Vector d} (_h : Observations μ X) {group : Fin d → Fin G},
        Function.Surjective group →
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
        let r := groupedMomentRate n q 1 group
        r ≤ η → N₀ ≤ n ∧
        (∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ (n : ℝ) / 8) ∧
        gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n u ≤ 1 / 2 ∧
        gaussianEndpointScoreRadius (K ^ (2 / q)) n u ≤ Cg * Real.sqrt r := by
  obtain ⟨B, δ, Cg, hB, hδ, hCg, hLoss, _, hSetup⟩ := exists_heterogeneousSingleGap_setup hq hq₃ hK
  obtain ⟨η₁, hη₁, hSmall⟩ := exists_groupedMomentRate_smallness hq hδ N₀
  obtain ⟨η₂, C, hη₂, hC, hRate⟩ := exists_heterogeneousMomentRate_le_sqrt_grouped hq
  refine ⟨B, min η₁ η₂, Cg * C, hB, lt_min hη₁ hη₂, mul_nonneg hCg hC.le, hLoss, ?_⟩
  intro Ω _ n d G μ _ X h group hGroup hInt hMom u r hr
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  obtain ⟨hN, hGlobal⟩ := hSmall hn h.dimension hGroup (hr.trans (min_le_left _ _))
  obtain ⟨hRows, hRadius, hScore⟩ := hSetup h hInt hMom hGlobal
  refine ⟨hN, hRows, hRadius, hScore.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hRate hn h.dimension hGroup (hr.trans (min_le_right _ _)))
    hCg).trans_eq (by ring)

end

end ModerateDeviations
