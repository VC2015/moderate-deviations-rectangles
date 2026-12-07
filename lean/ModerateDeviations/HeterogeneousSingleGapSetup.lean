import ModerateDeviations.HeterogeneousGaussianEndpoint
import ModerateDeviations.HeterogeneousRelative
import ModerateDeviations.HeterogeneousSmoothingRate

/-! The cutoff and small-rate conditions in the single-gap additive estimate. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT

noncomputable section

private theorem singleGapCutoff_exists {q K : ℝ} (hq : 2 < q) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧
      B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8 := by
  let T := (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K
  have hG : 0 ≤ ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1 :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hT : 0 < T := by dsimp [T]; positivity
  let B := (8 * T) ^ (1 / (q - 2))
  refine ⟨B, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  change B ^ (2 - q) * T ≤ 1 / 8
  have hq' : q - 2 ≠ 0 := (sub_pos.mpr hq).ne'
  have hPow : B ^ (2 - q) = (8 * T)⁻¹ := by
    dsimp [B]
    rw [← Real.rpow_mul (by positivity), show 1 / (q - 2) * (2 - q) = -1 by field_simp,
      Real.rpow_neg_one]
  rw [hPow]
  apply le_of_eq
  field_simp
  ring

private theorem singleGap_additive_log_bounds {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    let L := heterogeneousAdditiveLogScale n d
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    1 ≤ L ∧ 0 ≤ u ∧ u ≤ 2 * L := by
  intro L u
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hd₀ : (0 : ℝ) < d := zero_lt_one.trans_le hd₁
  have hL : L = Real.log 2 + 1 + Real.log (n : ℝ) + Real.log (d : ℝ) := by
    dsimp [L, heterogeneousAdditiveLogScale]
    rw [Real.log_mul (by positivity) hd₀.ne', Real.log_mul (by positivity) hn₀.ne',
      Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
  have h₁ := Real.log_nonneg hn₁
  have h₂ := Real.log_nonneg hd₁
  have h₃ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  change 1 ≤ L ∧ 0 ≤ (2 * Real.log (n : ℝ) + Real.log (d : ℝ)) ∧
    2 * Real.log (n : ℝ) + Real.log (d : ℝ) ≤ 2 * L
  exact ⟨by linarith only [hL, h₁, h₂, h₃], by positivity, by linarith only [hL, h₂, h₃]⟩

private theorem gaussianEmpiricalSecondMomentRadius_mono_confidence {b u U : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (h : u ≤ U) :
    gaussianEmpiricalSecondMomentRadius b n u ≤ gaussianEmpiricalSecondMomentRadius b n U := by
  unfold gaussianEmpiricalSecondMomentRadius
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity))
      (mul_le_mul_of_nonneg_left h (by positivity))) (Nat.cast_nonneg _)

private theorem gaussianEndpointScoreRadius_mono_confidence {b u U : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u ≤ U) :
    gaussianEndpointScoreRadius b n u ≤ gaussianEndpointScoreRadius b n U := by
  have hU := hu.trans h
  have hRadius : 0 ≤ gaussianEmpiricalSecondMomentRadius b n u := by
    unfold gaussianEmpiricalSecondMomentRadius
    positivity
  have hRoot : Real.sqrt (2 * u) ≤ Real.sqrt (2 * U) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left h (by norm_num))
  have hRadiusU : 0 ≤ gaussianEmpiricalSecondMomentRadius b n U :=
    hRadius.trans (gaussianEmpiricalSecondMomentRadius_mono_confidence hb h)
  unfold gaussianEndpointScoreRadius
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hRoot (by norm_num))
    (gaussianEmpiricalSecondMomentRadius_mono_confidence hb h) hRadius (by positivity))
    (add_le_add_left (mul_le_mul_of_nonneg_left hRoot (by norm_num)) _) (by positivity) (by positivity)

/-- For fixed marginal exponent and moment bound, the same cutoff and
rate threshold work for all samples and all dimensions. -/
theorem exists_heterogeneousSingleGap_setup {q K : ℝ} (hq : 2 < q) (hq₃ : q ≤ 3) (hK : 0 < K) :
    ∃ B δ Cg : ℝ, 0 < B ∧ 0 < δ ∧ 0 ≤ Cg ∧
      B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8 ∧
      δ ≤ min 1 (Real.sqrt ((1 / (40 * B ^ 2)) / 2)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Fin n → Ω → Vector d} (_h : Observations μ X),
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        let L := heterogeneousAdditiveLogScale n d
        let r := heterogeneousMomentRate n q L
        let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
        r ≤ δ →
        (∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ (n : ℝ) / 8) ∧
        gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) n u ≤ 1 / 2 ∧
        gaussianEndpointScoreRadius (K ^ (2 / q)) n u ≤ Cg * r := by
  obtain ⟨B, hB, hLoss⟩ := singleGapCutoff_exists hq hK
  let b := K ^ (2 / q)
  let Cg := 4 * (80 * Real.sqrt b + 160 * b)
  let β : ℝ := 1 / (40 * B ^ 2)
  let δ := min (min (1 / 2) (Real.sqrt (β / 2))) (min (1 / (8 * b)) (1 / (2 * Cg)))
  have hb : 0 < b := Real.rpow_pos_of_pos hK _
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδhalf : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδrate : δ ≤ min 1 (Real.sqrt (β / 2)) := le_min (hδhalf.trans (by norm_num))
    ((min_le_left _ _).trans (min_le_right _ _))
  have hδb : δ ≤ 1 / (8 * b) := (min_le_right _ _).trans (min_le_left _ _)
  have hδg : δ ≤ 1 / (2 * Cg) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨B, δ, Cg, hB, hδ, hCg.le, hLoss, hδrate, ?_⟩
  intro Ω _ n d μ _ X h hInt hMom L r u hr
  let N : ℝ := n
  let U : ℝ := 2 * L
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN₁ : 1 ≤ N := by change (1 : ℝ) ≤ n; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hd : 1 ≤ d := h.dimension
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hL₁, hu₀, huU⟩ := singleGap_additive_log_bounds hn hd
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hU₁ : 1 ≤ U := by dsimp only [U]; linarith only [hL₁]
  have hU₀ : 0 ≤ U := zero_le_one.trans hU₁
  have hTerms := heterogeneous_error_terms_le_rate hN₁ hD hq.le hq₃ hβ
    (show N ^ (1 - q / 2) * (Real.log (2 * Real.exp 1 * N * (d : ℝ))) ^ (q / 2) ≤
      min 1 (Real.sqrt (β / 2)) from hr.trans hδrate)
  have hE : L ^ (3 / 2 : ℝ) / Real.sqrt N ≤ r := hTerms.2.1
  have hLPow : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hRoot : Real.sqrt (L / N) ≤ r := calc
    _ = Real.sqrt L / Real.sqrt N := Real.sqrt_div hL.le _
    _ ≤ L ^ (3 / 2 : ℝ) / Real.sqrt N := by
      rw [hLPow]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL₁) (Real.sqrt_nonneg _)
    _ ≤ _ := hE
  have hUN : U ≤ N := by
    have hR : Real.sqrt (L / N) ≤ Real.sqrt (1 / 2) :=
      hRoot.trans ((hr.trans hδhalf).trans (by
        exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mpr (by norm_num)))
    have hf : L / N ≤ 1 / 2 := (Real.sqrt_le_sqrt_iff (by positivity)).mp hR
    have h := (div_le_iff₀ hN).mp hf
    dsimp only [U]
    linarith only [h]
  have hInv : N⁻¹ ≤ r := calc
    _ = 1 / N := (one_div _).symm
    _ ≤ 1 / Real.sqrt N := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN)
      apply (Real.sqrt_le_left hN.le).mpr
      nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN₁)]
    _ ≤ L ^ (3 / 2 : ℝ) / Real.sqrt N := by
      exact div_le_div_of_nonneg_right (Real.one_le_rpow hL₁ (by norm_num)) (Real.sqrt_nonneg _)
    _ ≤ _ := hE
  have hRemove (i : Fin n) (j : Fin d) : (∫ ω, X i ω j ^ 2 ∂μ) ≤ (n : ℝ) / 8 := by
    refine (h.matchedGaussianCoordinateVariance_le_of_moment hq.le hK.le i j (hInt i j) (hMom i j)).trans ?_
    have hInv' := hInv.trans (hr.trans hδb)
    have hB₀ : 0 < 8 * b := by positivity
    have hbN : 8 * b ≤ N := by
      rw [← one_div] at hInv'
      exact (one_div_le_one_div hN hB₀).mp hInv'
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith only [hbN])
  have hRootUL : Real.sqrt U ≤ 2 * Real.sqrt L := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hL.le]
    dsimp only [U]
    linarith only [hL]
  have hPower : U * Real.sqrt U / Real.sqrt N ≤ 4 * r := calc
    _ ≤ (2 * L) * (2 * Real.sqrt L) / Real.sqrt N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRootUL hU₀) (Real.sqrt_nonneg _)
    _ = 4 * (L ^ (3 / 2 : ℝ) / Real.sqrt N) := by rw [hLPow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by norm_num)
  have hScoreU : gaussianEndpointScoreRadius b n U ≤ Cg * r := calc
    _ ≤ (80 * Real.sqrt b + 160 * b) * (U * Real.sqrt U / Real.sqrt N) :=
      gaussianEndpointScoreRadius_le hb.le hU₁ hUN
    _ ≤ (80 * Real.sqrt b + 160 * b) * (4 * r) := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = _ := by dsimp [Cg]; ring
  have hScore := (gaussianEndpointScoreRadius_mono_confidence (n := n) hb.le hu₀ huU).trans hScoreU
  have hRad : gaussianEmpiricalSecondMomentRadius b n u ≤ gaussianEndpointScoreRadius b n U := by
    refine (gaussianEmpiricalSecondMomentRadius_mono_confidence (n := n) hb.le huU).trans ?_
    have hρ : 0 ≤ gaussianEmpiricalSecondMomentRadius b n U := by
      unfold gaussianEmpiricalSecondMomentRadius
      positivity
    have hSqrt : 1 ≤ Real.sqrt (2 * U) := (Real.one_le_sqrt).mpr (by linarith only [hU₁])
    have hmul : 1 ≤ 2 * Real.sqrt (2 * U) := by linarith only [hSqrt]
    have hAdd : 1 ≤ 1 + 4 * Real.sqrt (2 * U) := by linarith only [Real.sqrt_nonneg (2 * U)]
    unfold gaussianEndpointScoreRadius
    exact (le_mul_of_one_le_left hρ hmul).trans (le_mul_of_one_le_right (by positivity) hAdd)
  have hHalf : Cg * r ≤ 1 / 2 := by
    have he := (le_div_iff₀ (show 0 < 2 * Cg by positivity)).mp (hr.trans hδg)
    linarith only [he]
  exact ⟨hRemove, hRad.trans (hScoreU.trans hHalf), hScore⟩

end

end ModerateDeviations
