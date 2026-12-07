import ModerateDeviations.HeterogeneousAdditiveSandwich
import ModerateDeviations.HeterogeneousRectangleScores
import ModerateDeviations.HeterogeneousRelative
import ModerateDeviations.HeterogeneousSmoothingRate
import ModerateDeviations.HeterogeneousSingleGapSetup

/-!
# The single-gap additive estimate from the Gaussian near-face count

The score comparison applies to the finite faces of the actual rectangle.
At either degenerate rectangle the exit comparison is exact.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators
universe u

noncomputable section

/-- The single outstanding Gaussian input to the quantitative additive
estimate. The count constant is uniform over the dimension, Gaussian
factor, rectangle, and score sublevel. -/
def HeterogeneousSingleGapBandCountInput (c a : ℝ) : Prop :=
  ∀ (d : ℕ) (F : Matrix (Fin d) (Fin d) ℝ) (A : ClosedRectangle d)
    [Nonempty ↥A.finiteScoreGroups],
    (∀ j, (F * F.transpose) j j = 1) →
    (∀ j l, j ≠ l → (F * F.transpose) j l ≤ 1 - c) →
    (∀ j, A.lower j ≠ ⊤) → (∀ j, A.upper j ≠ ⊥) →
    HeterogeneousGaussianBandCount F (fun s : ↥A.finiteScoreGroups => A.finiteScoreGroup s)
      A.finiteScoreGroup_nonempty A.finiteScoreSign A.finiteScoreBound a

private theorem heterogeneousSingleGap_log_ge_one {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 ≤ heterogeneousAdditiveLogScale n d := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos _)
  calc
    Real.exp 1 ≤ 2 * Real.exp 1 := by linarith only [Real.exp_nonneg 1]
    _ ≤ 2 * Real.exp 1 * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn'
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hd'

/-- Summing the retained moment over at most two sign groups costs at most
twice the full-dimension logarithmic moment. -/
private theorem heterogeneousSingleGap_group_cost_le
    {C : Type*} [Fintype C] [Nonempty C] {N d : ℕ}
    (hC : Fintype.card C ≤ 2) (hn : 1 ≤ N) (group : C → Finset (Fin d))
    (hGroup : ∀ c, (group c).Nonempty) {q : ℝ} (hq : 0 ≤ q) :
    (∑ c, 2000 * (Real.log (Real.exp 1 * ((group c).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)) ≤
      (8000 * Real.exp 1) * (heterogeneousAdditiveLogScale N d) ^ (q / 2) := by
  let L := heterogeneousAdditiveLogScale N d
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hLog (c : C) : Real.log (Real.exp 1 * ((group c).card : ℝ)) ≤ L := by
    have hc : 0 < ((group c).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hGroup c))
    have hd : ((group c).card : ℝ) ≤ d := by
      exact_mod_cast (show (group c).card ≤ d by simpa using Finset.card_le_univ (group c))
    apply Real.log_le_log (mul_pos (Real.exp_pos _) hc)
    calc
      _ ≤ Real.exp 1 * (d : ℝ) := mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
      _ ≤ (2 * Real.exp 1 * (N : ℝ)) * (d : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact (by linarith only [Real.exp_nonneg 1] : Real.exp 1 ≤ 2 * Real.exp 1).trans
          (le_mul_of_one_le_right (by positivity) hn')
  have hNonneg (c : C) : 0 ≤ Real.log (Real.exp 1 * ((group c).card : ℝ)) := by
    have hc : (1 : ℝ) ≤ (group c).card := by exact_mod_cast Finset.card_pos.mpr (hGroup c)
    apply Real.log_nonneg
    exact (Real.one_le_exp zero_le_one).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hc)
  have hCard : (Fintype.card C : ℝ) ≤ 2 := by exact_mod_cast hC
  have hL : 0 ≤ L := by
    obtain ⟨c⟩ := ‹Nonempty C›
    exact (hNonneg c).trans (hLog c)
  calc
    _ ≤ ∑ _c : C, 2000 * L ^ (q / 2) * (2 * Real.exp 1) := by
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hNonneg c) (hLog c) (by positivity)) (by norm_num))
        (by positivity)
    _ = (Fintype.card C : ℝ) * (2000 * L ^ (q / 2) * (2 * Real.exp 1)) := by simp [nsmul_eq_mul]
    _ ≤ 2 * (2000 * L ^ (q / 2) * (2 * Real.exp 1)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring

private def singleGapReplacementConstant (q K K₁ K₂ K₃ : ℝ) : ℝ :=
  (20480 * (4927 : ℝ) ^ 3 * replacementCutoffConstant K₁ K₂ K₃) *
    (4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1)) * (16000 * Real.exp 1)

private theorem singleGapReplacementConstant_nonneg {q K K₁ K₂ K₃ : ℝ}
    (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) :
    0 ≤ singleGapReplacementConstant q K K₁ K₂ K₃ := by
  have hG : 0 ≤ ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1 :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold singleGapReplacementConstant replacementCutoffConstant
  positivity

private theorem heterogeneousSingleGap_modulus_comparison {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    (Real.sqrt (Real.log (Real.exp 1 / r)))⁻¹ ≤ 2 * heterogeneousRelativeModulus r := by
  let L := Real.log (Real.exp 1 / r)
  let M := Real.log (Real.exp 1 + 1 / r)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hL : 1 ≤ L := by
    rw [show L = Real.log (Real.exp 1 / r) from rfl, Real.log_div (Real.exp_ne_zero _) hr.ne', Real.log_exp]
    linarith only [Real.log_nonpos hr.le hr₁]
  have hM : 1 ≤ M := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))
  have hLog : M ≤ 2 * L := by
    have hArg : Real.exp 1 + 1 / r ≤ 2 * (Real.exp 1 / r) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hr).mpr
      rw [add_mul, one_div_mul_cancel hr.ne']
      have h1 := mul_le_mul_of_nonneg_left hr₁ (Real.exp_nonneg 1)
      linarith only [h1, he]
    have h := Real.log_le_log (show 0 < Real.exp 1 + 1 / r by positivity) hArg
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith only [Real.add_one_le_exp (1 : ℝ)])
    change M ≤ Real.log 2 + L at h
    linarith only [h, h2, hL]
  have hLS : 0 < Real.sqrt L := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  have hMS : 0 < Real.sqrt M := Real.sqrt_pos.mpr (zero_lt_one.trans_le hM)
  have hRoot : Real.sqrt M ≤ 2 * Real.sqrt L := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hL)]
    linarith only [hLog, hL]
  rw [heterogeneousRelativeModulus, if_pos hr]
  change (Real.sqrt L)⁻¹ ≤ 2 * (Real.sqrt M)⁻¹
  simpa only [div_eq_mul_inv, one_mul] using
    ((div_le_div_iff₀ hLS hMS).mpr (by rwa [one_mul]) : (1 : ℝ) / Real.sqrt L ≤ 2 / Real.sqrt M)

/-- The quantitative smoothing estimate for a true extended rectangle,
conditional on the Gaussian count and the explicit sample-size bounds. -/
theorem Observations.singleGap_exit_smoothed_of_band_count
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X) (A : ClosedRectangle d)
    {q K c a B Cg τ lam K₁ K₂ K₃ : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 < K)
    (ha : 0 < a) (hB : 0 < B) (hCg : 0 ≤ Cg) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hlam : max 1 (2 * a) ≤ lam)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hχ₁ : ∀ t, |deriv heterogeneousCutoff t| ≤ K₁)
    (hχ₂ : ∀ t, |iteratedDeriv 2 heterogeneousCutoff t| ≤ K₂)
    (hχ₃ : ∀ t, |iteratedDeriv 3 heterogeneousCutoff t| ≤ K₃)
    (hBand : HeterogeneousSingleGapBandCountInput c a)
    (hGap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8)
    (hRadius : gaussianEmpiricalSecondMomentRadius (K ^ (2 / q)) (n + 1)
      (2 * Real.log ((n + 1 : ℕ) : ℝ) + Real.log (d : ℝ)) ≤ 1 / 2)
    (hScore : gaussianEndpointScoreRadius (K ^ (2 / q)) (n + 1)
      (2 * Real.log ((n + 1 : ℕ) : ℝ) + Real.log (d : ℝ)) ≤
      Cg * heterogeneousMomentRate (n + 1) q (heterogeneousAdditiveLogScale (n + 1) d))
    (hRate : heterogeneousMomentRate (n + 1) q (heterogeneousAdditiveLogScale (n + 1) d) ≤
      min 1 (Real.sqrt ((1 / (40 * B ^ 2)) / 2))) :
    let r := heterogeneousMomentRate (n + 1) q (heterogeneousAdditiveLogScale (n + 1) d)
    let C := singleGapReplacementConstant q K K₁ K₂ K₃ + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 +
      5 * replacementScoreHazardConstant + 6 * (1 + 4 * a)
    |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      C * (τ + 1 / (lam * τ) + τ⁻¹ ^ (3 : ℕ) * Real.exp (18 * lam) * r) := by
  classical
  dsimp only
  let N : ℝ := (n : ℝ) + 1
  let L := heterogeneousAdditiveLogScale (n + 1) d
  let r := heterogeneousMomentRate (n + 1) q L
  let cB : ℝ := 1 / (40 * B ^ 2)
  let CR := singleGapReplacementConstant q K K₁ K₂ K₃
  let C := CR + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 +
    5 * replacementScoreHazardConstant + 6 * (1 + 4 * a)
  let E := τ⁻¹ ^ (3 : ℕ) * Real.exp (18 * lam) * r
  change |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
    C * (τ + 1 / (lam * τ) + E)
  have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hN : 1 ≤ N := by dsimp [N]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hd : 1 ≤ d := h.dimension
  have hL : 0 < L := zero_lt_one.trans_le (heterogeneousSingleGap_log_ge_one hn hd)
  have hr : 0 < r := heterogeneousMomentRate_pos (Nat.zero_lt_one.trans_le hn) hL
  have hlam₁ : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hTemp : 2 * a ≤ lam := (le_max_right _ _).trans hlam
  have hplus : 0 ≤ 1 / (lam * τ) := by positivity
  have hτinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ₁
  have hExp : 1 ≤ Real.exp (18 * lam) := Real.one_le_exp (by positivity)
  have hInvE : τ⁻¹ * r ≤ E := by
    have ht := le_self_pow₀ hτinv (by decide : (3 : ℕ) ≠ 0)
    exact mul_le_mul_of_nonneg_right (ht.trans (le_mul_of_one_le_right (by positivity) hExp)) hr.le
  have hrE : r ≤ E := (le_mul_of_one_le_left hr.le hτinv).trans hInvE
  have hE : 0 ≤ E := hr.le.trans hrE
  have hHaz : 0 ≤ replacementScoreHazardConstant := by unfold replacementScoreHazardConstant; positivity
  have hCR : 0 ≤ CR := singleGapReplacementConstant_nonneg hK.le hK₁ hK₂ hK₃
  have hAllNonneg : 0 ≤ C * (τ + 1 / (lam * τ) + E) := by dsimp [C]; positivity
  by_cases hImpossible : (∃ j, A.lower j = ⊤) ∨ (∃ j, A.upper j = ⊥)
  · have hEmpty := A.carrier_empty_of_impossibleFace hImpossible
    simpa [gaussianExitProbability, exitProbability, hEmpty] using hAllNonneg
  by_cases hGroups : A.finiteScoreGroups.Nonempty
  · letI : Nonempty ↥A.finiteScoreGroups := hGroups.to_subtype
    have hLower (j : Fin d) : A.lower j ≠ ⊤ := fun hj => hImpossible (Or.inl ⟨j, hj⟩)
    have hUpper (j : Fin d) : A.upper j ≠ ⊥ := fun hj => hImpossible (Or.inr ⟨j, hj⟩)
    let group (s : ↥A.finiteScoreGroups) := A.finiteScoreGroup s
    have hCount := hBand d h.gaussianFactor A
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal])
      (fun j l hjl => by rw [h.gaussianFactor_covariance]; exact hGap j l hjl) hLower hUpper
    have hCompare := h.groupedExit_comparison_of_band_count A.card_finiteScoreGroups_le group
      A.finiteScoreGroup_nonempty A.finiteScoreSign A.finiteScoreBound A.abs_finiteScoreSign
      A (A.carrier_eq_finiteScoreEvent hLower hUpper) hq₂ hq₃ hK hB hτ hτ₁ hlam₁ ha hTemp hK₁
      hχ₁ hχ₂ hχ₃ hCount hInt hMom hRemoved hLoss hRadius
    let S := ∑ c, 2000 * (Real.log (Real.exp 1 * ((group c).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)
    let GMass := ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1
    let D := (20480 * (4927 : ℝ) ^ 3 * (replacementCutoffConstant K₁ K₂ K₃ / τ ^ 3) *
      Real.exp (18 * lam)) * (4 * K * (1 + GMass) * N ^ (-(q / 2)))
    let R := N * (D * (S + S) + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2))))
    let u := 2 * Real.log ((n + 1 : ℕ) : ℝ) + Real.log (d : ℝ)
    let g := K₁ / τ * gaussianEndpointScoreRadius (K ^ (2 / q)) (n + 1) u
    let e := 4 / ((n + 1 : ℕ) : ℝ) ^ 2
    change |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
      max (R + (g + e) + (3 * replacementScoreHazardConstant * τ + (1 + 4 * a) / (lam * τ)))
        (R + (3 * g + e) + (5 * replacementScoreHazardConstant * τ + 6 * (1 + 4 * a) / (lam * τ))) at hCompare
    have hTerms := heterogeneous_error_terms_le_rate hN (show (1 : ℝ) ≤ d by exact_mod_cast hd)
      hq₂ hq₃ (c := cB) (by positivity) (by simpa [N, L, heterogeneousAdditiveLogScale,
        heterogeneousMomentRate, cB, Nat.cast_add] using hRate)
    have hBad : N * (d : ℝ) * Real.exp (-N / (40 * B ^ 2)) ≤ (2 / cB) * r := by
      rw [show -N / (40 * B ^ 2) = -(cB * N) by dsimp [cB]; ring]
      simpa [N, L, r, heterogeneousAdditiveLogScale, heterogeneousMomentRate, Nat.cast_add] using hTerms.2.2.1
    have hPoly : e ≤ 4 * r := by
      have hp := mul_le_mul_of_nonneg_left hTerms.2.2.2 (show (0 : ℝ) ≤ 4 by norm_num)
      simpa [e, r, L, N, heterogeneousAdditiveLogScale, heterogeneousMomentRate, Nat.cast_add,
        inv_pow, div_eq_mul_inv] using hp
    have hG : 0 ≤ GMass := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hD : 0 ≤ D := by dsimp [D]; unfold replacementCutoffConstant; positivity
    have hS : S + S ≤ (16000 * Real.exp 1) * L ^ (q / 2) := by
      have h₀ := heterogeneousSingleGap_group_cost_le A.card_finiteScoreGroups_le hn group
        A.finiteScoreGroup_nonempty (show 0 ≤ q by linarith)
      calc
        _ ≤ (8000 * Real.exp 1) * L ^ (q / 2) + (8000 * Real.exp 1) * L ^ (q / 2) := add_le_add h₀ h₀
        _ = _ := by ring
    have hNpow : N * N ^ (-(q / 2)) = N ^ (1 - q / 2) := by
      calc
        _ = N ^ (1 : ℝ) * N ^ (-(q / 2)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN₀, sub_eq_add_neg]
    have hTaylor : N * (D * (S + S)) ≤ CR * E := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hD) hN₀.le).trans_eq ?_
      have hrN : r = N ^ (1 - q / 2) * L ^ (q / 2) := by simp [r, heterogeneousMomentRate, N, Nat.cast_add]
      dsimp [CR, singleGapReplacementConstant, D, E]
      rw [hrN, div_eq_mul_inv, ← inv_pow, ← hNpow]
      ring
    have hR : R ≤ (CR + 4 * (40 * B ^ 2)) * E := by
      have hB' : N * (2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) ≤ 4 * (40 * B ^ 2) * r := by
        have hh := mul_le_mul_of_nonneg_left hBad (show (0 : ℝ) ≤ 2 by norm_num)
        rw [show 2 * (2 / cB * r) = 4 * (40 * B ^ 2) * r by dsimp [cB]; field_simp; ring] at hh
        exact (show _ = 2 * (N * (d : ℝ) * Real.exp (-N / (40 * B ^ 2))) by ring).trans_le hh
      calc
        R = N * (D * (S + S)) + N * (2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) := by
          dsimp only [R]; ring
        _ ≤ CR * E + 4 * (40 * B ^ 2) * E :=
          add_le_add hTaylor (hB'.trans (mul_le_mul_of_nonneg_left hrE (by positivity)))
        _ = _ := by ring
    have hg : g ≤ (K₁ * Cg) * E := by
      refine (mul_le_mul_of_nonneg_left hScore (show 0 ≤ K₁ / τ by positivity)).trans ?_
      rw [div_eq_mul_inv]
      exact (show K₁ * τ⁻¹ * (Cg * r) = (K₁ * Cg) * (τ⁻¹ * r) by ring).trans_le
        (mul_le_mul_of_nonneg_left hInvE (by positivity))
    have he : e ≤ 4 * E := hPoly.trans (mul_le_mul_of_nonneg_left hrE (by norm_num))
    have hover : (1 + 4 * a) / (lam * τ) ≤ 6 * (1 + 4 * a) * (1 / (lam * τ)) := by
      calc
        _ = (1 + 4 * a) * (1 / (lam * τ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ha]) hplus
    have hover' : 6 * (1 + 4 * a) / (lam * τ) = 6 * (1 + 4 * a) * (1 / (lam * τ)) := by ring
    have hmain : (CR + 4 * (40 * B ^ 2)) * E + (3 * (K₁ * Cg) * E + 4 * E) +
        (5 * replacementScoreHazardConstant * τ + 6 * (1 + 4 * a) * (1 / (lam * τ))) ≤
          C * (τ + 1 / (lam * τ) + E) := by
      dsimp only [C]
      have hBad₀ : 0 ≤ 4 * (40 * B ^ 2) := by positivity
      have hCg₀ : 0 ≤ 3 * K₁ * Cg := by positivity
      have hOpen₀ : 0 ≤ 6 * (1 + 4 * a) := by positivity
      have hC₁ : 5 * replacementScoreHazardConstant ≤ CR + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 +
          5 * replacementScoreHazardConstant + 6 * (1 + 4 * a) := by linarith only [hCR, hBad₀, hCg₀, hOpen₀]
      have hC₂ : 6 * (1 + 4 * a) ≤ CR + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 +
          5 * replacementScoreHazardConstant + 6 * (1 + 4 * a) := by linarith only [hCR, hBad₀, hCg₀, hHaz]
      have hC₃ : CR + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 ≤
        CR + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 + 5 * replacementScoreHazardConstant + 6 * (1 + 4 * a) := by
        linarith only [hHaz, hOpen₀]
      linarith only [mul_le_mul_of_nonneg_right hC₁ hτ.le, mul_le_mul_of_nonneg_right hC₂ hplus,
        mul_le_mul_of_nonneg_right hC₃ hE]
    refine hCompare.trans (max_le ?_ ?_)
    · apply le_trans _ hmain
      have hg' : g ≤ 3 * (K₁ * Cg) * E := hg.trans (by
        nlinarith only [show 0 ≤ (K₁ * Cg) * E by positivity])
      have hh : 3 * replacementScoreHazardConstant * τ ≤ 5 * replacementScoreHazardConstant * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hHaz) hτ.le
      exact add_le_add (add_le_add hR (add_le_add hg' he)) (add_le_add hh hover)
    · apply le_trans _ hmain
      rw [hover', mul_assoc 3 (K₁ * Cg) E]
      exact add_le_add (add_le_add hR (add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num)) he)) le_rfl
  · have hUniv := A.carrier_univ_of_noScoreGroups hGroups
    simpa [gaussianExitProbability, exitProbability, hUniv] using hAllNonneg

private theorem heterogeneousSingleGapAdditiveInput_of_positive_moment_bound {q K c : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hK : 0 < K)
    (hBand : ∃ a > 0, HeterogeneousSingleGapBandCountInput c a) :
    ∃ C > 0, HeterogeneousSingleGapAdditiveInput.{u} q K c C := by
  obtain ⟨a, ha, haBand⟩ := hBand
  obtain ⟨B, δ, Cg, hB, hδ, hCg, hLoss, hδrate, hSetup⟩ := exists_heterogeneousSingleGap_setup.{u} hq hq₃ hK
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hχ₁, hχ₂, hχ₃⟩ := heterogeneousCutoff_deriv_bounds
  let Csm := singleGapReplacementConstant q K K₁ K₂ K₃ + 4 * (40 * B ^ 2) + 3 * K₁ * Cg + 4 +
    5 * replacementScoreHazardConstant + 6 * (1 + 4 * a)
  have hCR := singleGapReplacementConstant_nonneg hK.le hK₁ hK₂ hK₃ (q := q)
  have hHaz : 0 ≤ replacementScoreHazardConstant := by unfold replacementScoreHazardConstant; positivity
  have hCsm : 0 ≤ Csm := by dsimp only [Csm]; positivity
  obtain ⟨D, hD, hOptimize⟩ := heterogeneous_smoothing_rate
    (a := 1) (C := Csm) (c := 18) (tempMin := max 1 (2 * a)) (by norm_num) hCsm (by norm_num)
  let C := max (2 * D) (heterogeneousRelativeModulus δ)⁻¹
  have hC : 0 < C := (show 0 < 2 * D by positivity).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro N d Ω _ μ _ X h hGap hInt hMom r hr₁ A
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN : 0 < N := Nat.zero_lt_one.trans_le hN₁
  have hL : 0 < heterogeneousAdditiveLogScale N d :=
    zero_lt_one.trans_le (heterogeneousSingleGap_log_ge_one hN₁ h.dimension)
  have hr : 0 < r := heterogeneousMomentRate_pos hN hL
  have hE : |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤ 1 := by
    have h1 : exitProbability μ (selfNormalizedSum X) A ≤ 1 := measureReal_le_one
    have h2 : gaussianExitProbability h.gaussianTarget A ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ exitProbability μ (selfNormalizedSum X) A := measureReal_nonneg
    have h4 : 0 ≤ gaussianExitProbability h.gaussianTarget A := measureReal_nonneg
    exact abs_sub_le_iff.mpr ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
  by_cases hSmall : r ≤ δ
  · have hSmooth : ∀ lam τ : ℝ, max 1 (2 * a) ≤ lam → 0 < τ → τ ≤ 1 →
        |exitProbability μ (selfNormalizedSum X) A - gaussianExitProbability h.gaussianTarget A| ≤
          Csm * (τ + 1 / (1 * lam * τ) + τ⁻¹ ^ (3 : ℕ) * Real.exp (18 * lam) * r) := by
      intro lam τ hlam hτ hτ₁
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      obtain ⟨hRemoved, hRadius, hScore⟩ := hSetup h hInt hMom hSmall
      have hCompare := h.singleGap_exit_smoothed_of_band_count A hq.le hq₃ hK ha hB hCg hτ hτ₁ hlam
        hK₁ hK₂ hK₃ hχ₁ hχ₂ hχ₃ haBand hGap hInt hMom
        (by simpa only [Nat.cast_succ] using hRemoved) hLoss hRadius hScore (hSmall.trans hδrate)
      simpa only [Csm, one_mul] using hCompare
    have hOpt := hOptimize hr hr₁ hE hSmooth
    calc
      _ ≤ D / Real.sqrt (Real.log (Real.exp 1 / r)) := hOpt
      _ = D * (Real.sqrt (Real.log (Real.exp 1 / r)))⁻¹ := div_eq_mul_inv _ _
      _ ≤ D * (2 * heterogeneousRelativeModulus r) :=
        mul_le_mul_of_nonneg_left (heterogeneousSingleGap_modulus_comparison hr hr₁) hD.le
      _ = (2 * D) * heterogeneousRelativeModulus r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (heterogeneousRelativeModulus_pos hr).le
  · have hωδ := heterogeneousRelativeModulus_pos hδ
    have hω := heterogeneousRelativeModulus_mono_pos hδ (le_of_not_ge hSmall)
    calc
      _ ≤ 1 := hE
      _ = (heterogeneousRelativeModulus δ)⁻¹ * heterogeneousRelativeModulus δ :=
        (inv_mul_cancel₀ hωδ.ne').symm
      _ ≤ (heterogeneousRelativeModulus δ)⁻¹ * heterogeneousRelativeModulus r :=
        mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hωδ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (heterogeneousRelativeModulus_pos hr).le

/-- The single-gap additive comparison of Appendix C.3 with the printed
logarithmic modulus. The Gaussian near-face count is its sole comparison
input. All constants are chosen before the observations and rectangle. -/
theorem heterogeneousSingleGapAdditiveInput_of_band_count {q K c : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hBand : ∃ a > 0, HeterogeneousSingleGapBandCountInput c a) :
    ∃ C > 0, HeterogeneousSingleGapAdditiveInput.{u} q K c C := by
  obtain ⟨C, hC, hComp⟩ := heterogeneousSingleGapAdditiveInput_of_positive_moment_bound.{u}
    (K := max K 1) hq hq₃ (zero_lt_one.trans_le (le_max_right _ _)) hBand
  refine ⟨C, hC, ?_⟩
  intro N d Ω _ μ _ X h hGap hInt hMom r hr A
  exact hComp N d Ω μ X h hGap hInt (fun i j => (hMom i j).trans (le_max_left _ _)) hr A

end

end ModerateDeviations
