import ModerateDeviations.MaximumReduction
import ModerateDeviations.BoundedRelative

/-! The finite logarithmic and probability estimates at the cutoff of Corollary 2.4. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

noncomputable section

def maximaLogScale (n : ℕ) (b : ℝ) : ℝ := dimensionLog n + b ^ 2

def gaussianTailLowerConstant : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)

theorem gaussianTailLowerConstant_pos : 0 < gaussianTailLowerConstant := by
  unfold gaussianTailLowerConstant
  positivity

def maximumCutoffConstant (c : ℝ) : ℝ :=
  max (64 / c) (4 / gaussianTailLowerConstant)

def maximumDimensionCutoff (n : ℕ) (b c : ℝ) : ℕ :=
  ⌈Real.exp (maximumCutoffConstant c * maximaLogScale n b)⌉₊

theorem maximumDimensionCutoff_pos (n : ℕ) (b c : ℝ) :
    0 < maximumDimensionCutoff n b c :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

private theorem dimensionLog_eq_one_add_log {n : ℕ} (hn : 0 < n) :
    dimensionLog n = 1 + Real.log (n : ℝ) := by
  unfold dimensionLog
  rw [Real.log_mul (Real.exp_pos _).ne' (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ)).ne',
    Real.log_exp]

theorem maximumDimensionCutoff_log_bounds {n : ℕ} (hn : 1 ≤ n) (b : ℝ)
    {c : ℝ} (hc : 0 < c) :
    maximumCutoffConstant c * maximaLogScale n b ≤ Real.log (maximumDimensionCutoff n b c : ℝ) ∧
      Real.log (maximumDimensionCutoff n b c : ℝ) ≤
        (maximumCutoffConstant c + 1) * maximaLogScale n b := by
  let J := maximaLogScale n b
  let C := maximumCutoffConstant c
  have hJ : 1 ≤ J := (log_exp_mul_nat_ge_one hn).trans (le_add_of_nonneg_right (sq_nonneg b))
  have hC : 0 < C := (div_pos (by norm_num : (0 : ℝ) < 64) hc).trans_le (le_max_left _ _)
  have hm : 0 < (maximumDimensionCutoff n b c : ℝ) := Nat.cast_pos.mpr (maximumDimensionCutoff_pos n b c)
  have hexp : 1 ≤ Real.exp (C * J) := Real.one_le_exp_iff.mpr (by positivity)
  have htwo : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
    (by linarith [Real.add_one_le_exp (1 : ℝ)])
  constructor
  · exact (Real.le_log_iff_exp_le hm).mpr (Nat.le_ceil _)
  · have hmUpper : (maximumDimensionCutoff n b c : ℝ) ≤ 2 * Real.exp (C * J) :=
      (Nat.ceil_lt_add_one (Real.exp_pos (C * J)).le).le.trans (by linarith)
    have h := Real.log_le_log hm hmUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at h
    change _ ≤ (C + 1) * J
    linarith

/-- A common bound on the logarithmic cost of the scalar Gaussian tail and of
the level one half used on a saturated block. -/
theorem maximaLogScale_tail_cost {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    Real.log (1 / (gaussianReal 0 1).real (Set.Ioi b)) ≤
        (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b ∧
      Real.log (1 / (1 / 2 : ℝ)) ≤
        (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b := by
  let J := maximaLogScale n b
  let C := gaussianTailLowerConstant
  have hJ : 1 + b ^ 2 ≤ J := add_le_add_right (log_exp_mul_nat_ge_one hn) _
  have hJ₁ : 1 ≤ J := by linarith [sq_nonneg b]
  have hAbs : |Real.log C| ≤ |Real.log C| * J := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ₁ (abs_nonneg (Real.log C))
  have htwo : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
    (by linarith [Real.add_one_le_exp (1 : ℝ)])
  constructor
  · have h := log_inv_standardUpperTail_le hb
    change _ ≤ -Real.log C + (b + 1) ^ 2 at h
    change _ ≤ (|Real.log C| + 2) * J
    nlinarith [h, hJ, hAbs, sq_nonneg (b - 1), neg_le_abs (Real.log C)]
  · norm_num
    change Real.log 2 ≤ (|Real.log C| + 2) * J
    nlinarith [htwo, hJ₁, hAbs, abs_nonneg (Real.log C)]

/-- The rectangle logarithm is of order J for either of the two probability
levels and for every dimension bounded by the cutoff. -/
theorem rectangleLogScale_le_at_maximumCutoff {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    {b c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hm : q ≤ maximumDimensionCutoff n b c)
    (hTailCost : Real.log (1 / α) ≤
      (|Real.log gaussianTailLowerConstant| + 2) * maximaLogScale n b) :
    rectangleLogScale n q α ≤
      (maximumCutoffConstant c + |Real.log gaussianTailLowerConstant| + 4) * maximaLogScale n b := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqReal : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqLog := Real.log_le_log hqReal (show (q : ℝ) ≤ (maximumDimensionCutoff n b c : ℝ) by exact_mod_cast hm)
  have hnLog : dimensionLog n ≤ maximaLogScale n b := le_add_of_nonneg_right (sq_nonneg b)
  have hM := (maximumDimensionCutoff_log_bounds hn b hc).2
  have hEq : rectangleLogScale n q α = dimensionLog n + Real.log (q : ℝ) + Real.log (1 / α) := by
    unfold rectangleLogScale dimensionLog
    rw [show Real.exp 1 * (n : ℝ) * (q : ℝ) / α =
      ((Real.exp 1 * (n : ℝ)) * (q : ℝ)) * (1 / α) by ring]
    rw [Real.log_mul (by positivity : (Real.exp 1 * (n : ℝ)) * (q : ℝ) ≠ 0)
      (by positivity : (1 / α : ℝ) ≠ 0),
      Real.log_mul (by positivity : Real.exp 1 * (n : ℝ) ≠ 0) hqReal.ne']
  rw [hEq]
  nlinarith only [hqLog, hnLog, hM, hTailCost]

/-- The printed cutoffs force exceedance on the two good Gaussian events,
and the total miss probability is at most n⁻². -/
theorem maximumDimensionCutoff_threshold_and_miss {n : ℕ} (hn : 2 ≤ n) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) :
    let m := maximumDimensionCutoff n b c
    let a := Real.sqrt (6 * Real.log (n : ℝ))
    let v := Real.sqrt (Real.log (m : ℝ)) / 2
    b < Real.sqrt (1 - c) * (-a) + Real.sqrt c * v ∧
      equicorrelatedMissBound m a v ≤ 1 / (n : ℝ) ^ 2 := by
  let m := maximumDimensionCutoff n b c
  let J := maximaLogScale n b
  let C := gaussianTailLowerConstant
  let L := Real.log (m : ℝ)
  let ℓ := Real.log (n : ℝ)
  let a := Real.sqrt (6 * ℓ)
  let v := Real.sqrt L / 2
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnReal : (0 : ℝ) < n := by linarith
  have hmReal : (0 : ℝ) < m := Nat.cast_pos.mpr (maximumDimensionCutoff_pos n b c)
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 2).trans hn
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hJ : J = 1 + ℓ + b ^ 2 := by
    unfold J maximaLogScale
    rw [dimensionLog_eq_one_add_log (by omega : 0 < n)]
  have hJ₀ : 0 ≤ J := by linarith [sq_nonneg b]
  have hC : 0 < C := gaussianTailLowerConstant_pos
  have hL : maximumCutoffConstant c * J ≤ L := (maximumDimensionCutoff_log_bounds hn₁ b hc).1
  have hCutoff₀ : 0 ≤ maximumCutoffConstant c :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hc.le).trans (le_max_left _ _)
  have hL₀ : 0 ≤ L := (mul_nonneg hCutoff₀ hJ₀).trans hL
  have hLc : 64 * J ≤ L * c := by
    apply (div_le_iff₀ hc).mp
    calc
      _ = (64 / c) * J := by ring
      _ ≤ maximumCutoffConstant c * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ₀
      _ ≤ L := hL
  have hLC : 4 * J ≤ L * C := by
    apply (div_le_iff₀ hC).mp
    calc
      _ = (4 / C) * J := by ring
      _ ≤ maximumCutoffConstant c * J := mul_le_mul_of_nonneg_right (le_max_right _ _) hJ₀
      _ ≤ L := hL
  have hA₂ : a ^ 2 = 6 * ℓ := Real.sq_sqrt (by positivity)
  have hV₂ : v ^ 2 = L / 4 := by
    dsimp [v]
    rw [div_pow, Real.sq_sqrt hL₀]
    norm_num
  have hNoise : 4 * Real.sqrt J ≤ Real.sqrt c * v := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hJ₀, Real.sq_sqrt hc.le, hV₂]
    nlinarith only [hLc]
  have hA : a ≤ 3 * Real.sqrt J := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hA₂, mul_pow, Real.sq_sqrt hJ₀]
    nlinarith only [hJ, hℓ, sq_nonneg b]
  have hCommon : Real.sqrt (1 - c) * a ≤ 3 * Real.sqrt J := by
    have hs : Real.sqrt (1 - c) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
    calc
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hA
  have hbS : b < Real.sqrt J := Real.lt_sqrt hb |>.mpr (by linarith)
  have hExpA : Real.exp (-a ^ 2 / 2) = 1 / (n : ℝ) ^ 3 := by
    calc
      _ = Real.exp (-(3 * ℓ)) := by rw [hA₂]; congr 1 <;> ring
      _ = _ := by
        have he : Real.exp (3 * ℓ) = (n : ℝ) ^ 3 := by
          dsimp only [ℓ]
          simpa only [Nat.cast_ofNat, Real.exp_log hnReal] using
            Real.exp_nat_mul (Real.log (n : ℝ)) 3
        rw [Real.exp_neg, he, one_div]
  have hBudget : 3 * ℓ ≤ (m : ℝ) * C * Real.exp (-v ^ 2) := by
    have heq : (m : ℝ) * C * Real.exp (-v ^ 2) = C * Real.exp (3 * L / 4) := by
      calc
        _ = C * (Real.exp L * Real.exp (-v ^ 2)) := by
          rw [Real.exp_log hmReal]
          ring
        _ = _ := by
          rw [← Real.exp_add, hV₂]
          congr 2
          ring
    rw [heq]
    calc
      3 * ℓ ≤ C * (3 * L / 4) := by nlinarith only [hLC, hJ, sq_nonneg b]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (3 * L / 4)]) hC.le
  have hExpV : Real.exp (-(m : ℝ) * (C * Real.exp (-v ^ 2))) ≤ 1 / (n : ℝ) ^ 3 := by
    rw [← hExpA, hA₂]
    exact Real.exp_le_exp.mpr (by linarith [hBudget])
  have hInv : 2 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
    have h : (2 : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_iff₀ hnReal).mpr (by simpa only [one_mul] using hn₂)
    calc
      _ = (2 / (n : ℝ)) * (1 / (n : ℝ) ^ 2) := by field_simp [hnReal.ne'] <;> ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity)
  change b < Real.sqrt (1 - c) * (-a) + Real.sqrt c * v ∧
    equicorrelatedMissBound m a v ≤ 1 / (n : ℝ) ^ 2
  constructor
  · rw [mul_neg]
    linarith
  · unfold equicorrelatedMissBound
    change Real.exp (-a ^ 2 / 2) + Real.exp (-(m : ℝ) * (C * Real.exp (-v ^ 2))) ≤ _
    rw [hExpA]
    calc
      _ ≤ 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 := add_le_add_left hExpV _
      _ = 2 / (n : ℝ) ^ 3 := by rw [← add_div]; norm_num
      _ ≤ _ := hInv

/-- At the printed cutoff the projected Gaussian has exceedance probability
at least 1 − n⁻², conditional on stochastic Slepian for the given gap. -/
theorem Observations.maximumExit_saturation_at_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (hSlepian : SlepianEquicorrelatedInput)
    {b c x : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hc₁ : c ≤ 1) (hxb : x ≤ b)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hmd : maximumDimensionCutoff n b c ≤ d) :
    1 - 1 / (n : ℝ) ^ 2 ≤ maximumExit .oneSided
      (h.firstObservations (maximumDimensionCutoff_pos n b c) hmd).gaussianTarget id x := by
  obtain ⟨hsep, hmiss⟩ := maximumDimensionCutoff_threshold_and_miss h.sampleSize hb hc
  exact h.maximumExit_firstObservations_saturation (maximumDimensionCutoff_pos n b c) hmd
    hSlepian hc hc₁ hGap (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (hxb.trans_lt hsep) hmiss

end

end ModerateDeviations
