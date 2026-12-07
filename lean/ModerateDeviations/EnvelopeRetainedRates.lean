import ModerateDeviations.EnvelopeRetainedRelative
import ModerateDeviations.Radius

/-! Finite rates for the conditional retained comparison in Appendix C.1. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

/-- A constant for the conditional retained comparison, before the logarithmic
cost of changing the lower probability level. -/
def retainedEnvelopeComparisonConstant (B q L : ℝ) : ℝ :=
  8 * intrinsicUniversalConstant + 12 * Real.exp (3 / 2 : ℝ) *
    (16 * B ^ q + 128 + 2 * Real.sqrt (2 * (5 * B ^ q + 2 * L)))

/-- A constant for the conditional retained comparison, before the logarithmic
cost of changing the lower probability level. -/
def retainedEnvelopeScalarComparisonConstant (B q L J : ℝ) : ℝ :=
  8 * J + 12 * Real.exp (3 / 2 : ℝ) *
    (16 * B ^ q + 128 + 2 * Real.sqrt (2 * (5 * B ^ q + 2 * L)))

/-- All of the explicit copied-array rates are bounded at the balanced cutoff.
The copied log scales may exceed the cutoff's log scale by a fixed factor `M`. -/
theorem retainedEnvelopeScalarError_le_balanced
    {n d k : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ k * d) {B q L H M ell J : ℝ}
    (hB : 0 ≤ B) (hq : 0 < q) (hL : 0 ≤ L) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hE : 1 ≤ ell) (hJ : 0 ≤ J)
    (hLog : dimensionLog (k * d) ≤ M * H)
    (hu : 0 < 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ))
    (huH : 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ) ≤ 2 * (M * H)) :
    let T := envelopeTruncationCutoff (n : ℝ) H ell q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    2 * M * A ≤ 1 / 32 →
      empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
      retainedEnvelopeReplicatedErrorWith n d k B T q L
        (J * ((4 * T * (2 * Real.sqrt (dimensionLog (k * d))) * dimensionLog (k * d) /
          Real.sqrt (n : ℝ)) * Real.sqrt ell)) ≤
        retainedEnvelopeScalarComparisonConstant B q L J * M ^ 2 * A + 6 / (n : ℝ) ^ 2 := by
  let T := envelopeTruncationCutoff (n : ℝ) H ell q
  let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
  let Λ := dimensionLog (k * d)
  let u := 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)
  let C := 2 * (5 * B ^ q + 2 * L)
  let rC := 16 * B ^ q * Real.sqrt (n : ℝ) * T ^ (1 - q)
  let rD := 2 * ordinarySumRadius (4 * T) n u * empiricalSecondMomentRadius (4 * T) n u
  let rG := Real.sqrt (2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q))) * Real.sqrt (2 * u)
  change 2 * M * A ≤ 1 / 32 → _
  intro hSmall
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hT : 0 < T := envelopeTruncationCutoff_pos hN hH₀ (zero_lt_one.trans_le hE)
  have hC : 0 ≤ C := by unfold C; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hΛ : 0 ≤ Λ := zero_le_one.trans (log_exp_mul_nat_ge_one hD)
  have hE₁ : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hE
  have hH₁ : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr hH
  have hM₂ : M ≤ M ^ 2 := by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hMsqrt : Real.sqrt M ≤ M := (Real.sqrt_le_left hM₀).2 hM₂
  have hMH : 1 ≤ M * H := by
    simpa only [one_mul] using mul_le_mul hM hH zero_le_one hM₀
  have hS (x : ℝ) (hx : x ≤ M * H) : Real.sqrt x ≤ M * Real.sqrt H := by
    calc
      _ ≤ Real.sqrt (M * H) := Real.sqrt_le_sqrt hx
      _ = _ * Real.sqrt H := Real.sqrt_mul hM₀ H
      _ ≤ _ := mul_le_mul_of_nonneg_right hMsqrt (Real.sqrt_nonneg H)
  have hSΛ : Real.sqrt Λ ≤ M * Real.sqrt H := hS Λ hLog
  have hSu : Real.sqrt (2 * u) ≤ 2 * (M * Real.sqrt H) := by
    calc
      _ ≤ 2 * Real.sqrt (M * H) := by
        apply (Real.sqrt_le_left (by positivity)).2
        rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hMH)]
        change u ≤ 2 * (M * H) at huH
        linarith only [huH, hMH]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS _ le_rfl) (by norm_num)
  have hEq : A = T * H * Real.sqrt H * Real.sqrt ell / Real.sqrt (n : ℝ) :=
    envelopeTruncation_balance hN hH₀ (zero_lt_one.trans_le hE) hq
  have hBase : T * H * Real.sqrt H / Real.sqrt (n : ℝ) ≤ A := by
    rw [hEq]
    calc
      _ ≤ T * H * Real.sqrt H / Real.sqrt (n : ℝ) * Real.sqrt ell :=
        le_mul_of_one_le_right (by positivity) hE₁
      _ = _ := by ring
  have hBase' : T * H / Real.sqrt (n : ℝ) ≤ A := by
    calc
      _ ≤ (T * H / Real.sqrt (n : ℝ)) * Real.sqrt H :=
        le_mul_of_one_le_right (by positivity) hH₁
      _ = _ := by ring
      _ ≤ _ := hBase
  have hBR : (4 * T) * (1 / 2) * (M * H) / Real.sqrt (n : ℝ) ≤ 1 / 32 := by
    calc
      _ = (2 * M) * (T * H / Real.sqrt (n : ℝ)) := by ring
      _ ≤ 2 * M * A := mul_le_mul_of_nonneg_left hBase' (by positivity)
      _ ≤ _ := hSmall
  have hRad := selfNormalized_radii_bound hN (show 0 < 4 * T by positivity) hu hMH huH
    (show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl) hBR
  refine ⟨hRad.1, ?_⟩
  have hOrdinary :
      J * ((4 * T * (2 * Real.sqrt Λ) * Λ / Real.sqrt (n : ℝ)) * Real.sqrt ell) ≤
        (8 * J) * M ^ 2 * A := by
    calc
      _ ≤ J *
          ((4 * T * (2 * (M * Real.sqrt H)) * (M * H) / Real.sqrt (n : ℝ)) * Real.sqrt ell) := by
        gcongr
      _ = _ := by rw [hEq]; ring
  have hCenter : rC * Real.sqrt Λ ≤ (16 * B ^ q) * M ^ 2 * A := by
    calc
      _ ≤ rC * (M * Real.sqrt H) := mul_le_mul_of_nonneg_left hSΛ (by unfold rC; positivity)
      _ = (16 * B ^ q) * M * A := by unfold rC A; rw [Real.sqrt_mul hN.le]; ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₂ hA) (show 0 ≤ 16 * B ^ q by positivity)
  have hDen : rD * Real.sqrt Λ ≤ 128 * M ^ 2 * A := by
    calc
      _ ≤ (32 * (4 * T) * (M * H) / Real.sqrt (n : ℝ)) * (M * Real.sqrt H) :=
        mul_le_mul hRad.2.2 hSΛ (Real.sqrt_nonneg _) (by positivity)
      _ = 128 * M ^ 2 * (T * H * Real.sqrt H / Real.sqrt (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBase (by positivity)
  have hGauss : rG * Real.sqrt Λ ≤ (2 * Real.sqrt C) * M ^ 2 * A := by
    have hPow : Real.sqrt (T ^ (2 - q)) = T ^ (1 - q / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
      congr 1
      ring
    have hEqG : rG = Real.sqrt C * T ^ (1 - q / 2) * Real.sqrt (2 * u) := by
      unfold rG
      rw [show 2 * ((5 * B ^ q + 2 * L) * T ^ (2 - q)) = C * T ^ (2 - q) by unfold C; ring,
        Real.sqrt_mul hC, hPow]
    rw [hEqG]
    calc
      _ ≤ Real.sqrt C * T ^ (1 - q / 2) * (2 * (M * Real.sqrt H)) * (M * Real.sqrt H) := by
        gcongr
      _ = (2 * Real.sqrt C) * M ^ 2 * ((Real.sqrt H) ^ 2 * T ^ (1 - q / 2)) := by ring
      _ = (2 * Real.sqrt C) * M ^ 2 * (H * T ^ (1 - q / 2)) := by rw [Real.sq_sqrt hH₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (envelopeTruncation_gaussianScale_le_rate hN hH₀ hE hq) (by positivity)
  let F := 12 * Real.exp (3 / 2 : ℝ)
  change _ + F * (rC + rD + rG) * Real.sqrt Λ + 6 / (n : ℝ) ^ 2 ≤ _
  calc
    _ = J *
        ((4 * T * (2 * Real.sqrt Λ) * Λ / Real.sqrt (n : ℝ)) * Real.sqrt ell) +
          F * (rC * Real.sqrt Λ + rD * Real.sqrt Λ + rG * Real.sqrt Λ) + 6 / (n : ℝ) ^ 2 := by ring
    _ ≤ (8 * J) * M ^ 2 * A +
        F * ((16 * B ^ q) * M ^ 2 * A + 128 * M ^ 2 * A +
          (2 * Real.sqrt C) * M ^ 2 * A) + 6 / (n : ℝ) ^ 2 :=
      add_le_add_right (add_le_add hOrdinary (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hCenter hDen) hGauss) (by unfold F; positivity))) _
    _ = _ := by unfold retainedEnvelopeScalarComparisonConstant F C; ring

/-- The one-sided-gap cutoff is the balanced cutoff with `ell = 1`. -/
theorem retainedEnvelopeGapScalarError_le_balanced
    {n d k : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ k * d) {B q L H M J : ℝ}
    (hB : 0 ≤ B) (hq : 0 < q) (hL : 0 ≤ L) (hH : 1 ≤ H) (hM : 1 ≤ M) (hJ : 0 ≤ J)
    (hLog : dimensionLog (k * d) ≤ M * H)
    (hu : 0 < 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ))
    (huH : 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ) ≤ 2 * (M * H)) :
    let T := envelopeTruncationCutoff (n : ℝ) H 1 q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    2 * M * A ≤ 1 / 32 →
      empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
      retainedEnvelopeReplicatedErrorWith n d k B T q L
        (J * (4 * T * (2 * Real.sqrt (dimensionLog (k * d))) * dimensionLog (k * d) /
          Real.sqrt (n : ℝ))) ≤
        retainedEnvelopeScalarComparisonConstant B q L J * M ^ 2 * A + 6 / (n : ℝ) ^ 2 := by
  simpa only [Real.sqrt_one, mul_one] using
    retainedEnvelopeScalarError_le_balanced hn hD hB hq hL hH hM le_rfl hJ hLog hu huH


/-- All of the explicit copied-array rates are bounded at the balanced cutoff.
The copied log scales may exceed the cutoff's log scale by a fixed factor `M`. -/
theorem retainedEnvelopeReplicatedError_le_balanced
    {n d k : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ k * d) {B q L H M : ℝ}
    (hB : 0 ≤ B) (hq : 0 < q) (hL : 0 ≤ L) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hLog : dimensionLog (k * d) ≤ M * H)
    (hu : 0 < 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ))
    (huH : 2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ) ≤ 2 * (M * H)) :
    let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    2 * M * A ≤ 1 / 32 →
      empiricalSecondMomentRadius (4 * T) n (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
      retainedEnvelopeReplicatedError n d k B T q L ≤
        retainedEnvelopeComparisonConstant B q L * M ^ 2 * A + 6 / (n : ℝ) ^ 2 := by
  exact retainedEnvelopeScalarError_le_balanced hn hD hB hq hL hH hM
    (log_exp_mul_nat_ge_one hn) intrinsicUniversalConstant_pos.le hLog hu huH

/-- The logarithmic cost of replacing the probability floor by the smaller
of itself and `c₀` times itself. -/
def retainedEnvelopeLevelFactor (c₀ : ℝ) : ℝ := 1 + Real.log (1 / min 1 c₀)

private theorem retainedEnvelopeLevelFactor_ge_one {c₀ : ℝ} (hc₀ : 0 < c₀) :
    1 ≤ retainedEnvelopeLevelFactor c₀ := by
  have hp : 0 < min 1 c₀ := lt_min zero_lt_one hc₀
  have hInv : 1 ≤ 1 / min 1 c₀ := (le_div_iff₀ hp).2 (by simp)
  exact le_add_of_nonneg_right (Real.log_nonneg hInv)

/-- A single sufficient smallness constant for the retained comparison. -/
def retainedEnvelopeSmallConstant (B q L c₀ : ℝ) : ℝ :=
  let M := retainedEnvelopeLevelFactor c₀
  let C := retainedEnvelopeComparisonConstant B q L
  min (1 / (64 * M)) (min ((2 * B) ^ (1 - q / 2))
    (min (1 / (2 * (4 * B ^ q + 2 * L))) (1 / (8 * (C * M ^ 2 + 3)))))

theorem retainedEnvelopeSmallConstant_pos {B q L c₀ : ℝ}
    (hB : 0 < B) (hL : 0 ≤ L) (hc₀ : 0 < c₀) :
    0 < retainedEnvelopeSmallConstant B q L c₀ := by
  unfold retainedEnvelopeSmallConstant
  have hM : 0 < retainedEnvelopeLevelFactor c₀ := zero_lt_one.trans_le (retainedEnvelopeLevelFactor_ge_one hc₀)
  have hI : 0 < intrinsicUniversalConstant := intrinsicUniversalConstant_pos
  have hC : 0 < retainedEnvelopeComparisonConstant B q L := by
    unfold retainedEnvelopeComparisonConstant
    positivity
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Sufficient scale bounds for the chosen cutoff and ordinary comparison. -/
def retainedEnvelopeScalarSmallConstant (B q L c₀ J δ : ℝ) : ℝ :=
  let M := retainedEnvelopeLevelFactor c₀
  let C := retainedEnvelopeScalarComparisonConstant B q L J * M ^ 2
  min (1 / (64 * M)) (min ((2 * B) ^ (1 - q / 2))
    (min (δ / (4 * B ^ q + 2 * L)) (1 / (8 * (C + 3)))))

theorem retainedEnvelopeScalarSmallConstant_pos {B q L c₀ J δ : ℝ}
    (hB : 0 < B) (hL : 0 ≤ L) (hc₀ : 0 < c₀) (hJ : 0 ≤ J) (hδ : 0 < δ) :
    0 < retainedEnvelopeScalarSmallConstant B q L c₀ J δ := by
  unfold retainedEnvelopeScalarSmallConstant
  have hM : 0 < retainedEnvelopeLevelFactor c₀ := zero_lt_one.trans_le (retainedEnvelopeLevelFactor_ge_one hc₀)
  have hC : 0 < retainedEnvelopeScalarComparisonConstant B q L J := by
    unfold retainedEnvelopeScalarComparisonConstant
    positivity
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- The balanced cutoff yields the moment scale, covariance tolerance, and
copied denominator and additive budgets at the reduced probability floor. -/
theorem retainedEnvelopeCutoff_bounds
    {n d : ℕ} (hn₂ : 2 ≤ n) (hd : 0 < d) {B q L α c₀ ell J δ : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hL : 0 ≤ L) (hα : 0 < α) (hα₁ : α ≤ 1) (hc₀ : 0 < c₀)
    (hell : 1 ≤ ell) (hJ : 0 ≤ J)
    (hScale : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H ell q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ retainedEnvelopeScalarSmallConstant B q L c₀ J δ) :
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H ell q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let M := retainedEnvelopeLevelFactor c₀
    let β := min 1 c₀ * α
    let η := retainedEnvelopeScalarComparisonConstant B q L J * M ^ 2 * A + 6 / (n : ℝ) ^ 2
    2 * B ≤ T ∧ (4 * B ^ q + 2 * L) * T ^ (2 - q) ≤ δ ∧ 0 < β ∧ β ≤ α ∧ η ≤ 1 / 8 ∧
      ∀ k : ℕ, 0 < k → (k : ℝ) ≤ 1 / β →
        let Λ := dimensionLog (k * d)
        let E := J * ((4 * T * (2 * Real.sqrt Λ) * Λ / Real.sqrt (n : ℝ)) * Real.sqrt ell)
        empiricalSecondMomentRadius (4 * T) n
          (2 * Real.log (n : ℝ) + Real.log ((k * d : ℕ) : ℝ)) ≤ 1 / 2 ∧
          retainedEnvelopeReplicatedErrorWith n d k B T q L E ≤ η := by
  let H := rectangleLogScale n d α
  let T := envelopeTruncationCutoff (n : ℝ) H ell q
  let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
  let χ := min 1 c₀
  let β := χ * α
  let M := retainedEnvelopeLevelFactor c₀
  let C := retainedEnvelopeScalarComparisonConstant B q L J * M ^ 2
  let D := 4 * B ^ q + 2 * L
  have hχ : 0 < χ := lt_min zero_lt_one hc₀
  have hχ₁ : χ ≤ 1 := min_le_left _ _
  have hβ : 0 < β := mul_pos hχ hα
  have hβα : β ≤ α := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ₁ hα.le
  have hβ₁ := hβα.trans hα₁
  have hM : 1 ≤ M := retainedEnvelopeLevelFactor_ge_one hc₀
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 ≤ C := by unfold C retainedEnvelopeScalarComparisonConstant; positivity
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans hn₂
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ := zero_lt_one.trans_le hN
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hαInv : (1 : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by simpa only [one_mul] using hα₁)
  have hH : 1 ≤ H := (replicated_log_confidence_bounds (k := 1) hn₂ hd
    Nat.one_pos hα hα₁ (by simpa only [Nat.cast_one] using hαInv)).1
  have hH₀ := zero_lt_one.trans_le hH
  have hT : 0 < T := envelopeTruncationCutoff_pos hN₀ hH₀ (zero_lt_one.trans_le hell)
  have hA : 0 ≤ A := by unfold A; positivity
  change A ≤ min (1 / (64 * M)) (min ((2 * B) ^ (1 - q / 2))
    (min (δ / D) (1 / (8 * (C + 3))))) at hScale
  have hSmall₁ := hScale.trans (min_le_left _ _)
  have hSmallRest := hScale.trans (min_le_right _ _)
  have hSmall₂ := hSmallRest.trans (min_le_left _ _)
  have hSmall₃ := (hSmallRest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hSmall₄ := (hSmallRest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hSmallDen : 2 * M * A ≤ 1 / 32 := by
    have hh := (le_div_iff₀ (show 0 < 64 * M by positivity)).mp hSmall₁
    nlinarith only [hh]
  have hA₁ : A ≤ 1 := by
    nlinarith only [hSmallDen, mul_nonneg (sub_nonneg.mpr hM) hA]
  have hDecay : T ^ (1 - q / 2) ≤ A := by
    exact (le_mul_of_one_le_left (Real.rpow_nonneg hT.le _) hH).trans
      (envelopeTruncation_gaussianScale_le_rate hN₀ hH₀ hell (by linarith))
  have hThreshold : 2 * B ≤ T := by
    apply le_of_not_gt
    intro hNeg
    have hStrict := Real.rpow_lt_rpow_of_neg hT hNeg (show 1 - q / 2 < 0 by linarith)
    exact (not_lt_of_ge (hDecay.trans hSmall₂)) hStrict
  have hCovSmall : D * T ^ (2 - q) ≤ δ := by
    have hh : T ^ (2 - q) = (T ^ (1 - q / 2)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hT.le]
      congr 1
      ring
    have hSq := pow_le_pow_left₀ (Real.rpow_nonneg hT.le (1 - q / 2)) hDecay 2
    have hD₁ := (le_div_iff₀ hD).mp hSmall₃
    rw [hh]
    calc
      _ ≤ D * A ^ 2 := mul_le_mul_of_nonneg_left hSq hD.le
      _ ≤ D * A := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hA (sub_nonneg.mpr hA₁)]) hD.le
      _ = A * D := mul_comm D A
      _ ≤ _ := hD₁
  have hEq : A = T * H * Real.sqrt H * Real.sqrt ell / Real.sqrt (n : ℝ) :=
    envelopeTruncation_balance hN₀ hH₀ (zero_lt_one.trans_le hell) (by linarith)
  have hALower : 2 / Real.sqrt (n : ℝ) ≤ A := by
    rw [hEq]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hT₂ : 2 ≤ T := (by linarith only [hB] : (2 : ℝ) ≤ 2 * B).trans hThreshold
    calc
      _ ≤ T := hT₂
      _ ≤ T * H := le_mul_of_one_le_right hT.le hH
      _ ≤ T * H * Real.sqrt H := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hH)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hell)
  have hN₂ : 1 / (n : ℝ) ^ 2 ≤ 1 / Real.sqrt (n : ℝ) := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN₀)
    have hh : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [mul_nonneg hN₀.le (sub_nonneg.mpr hN)]
    exact ((Real.sqrt_le_left hN₀.le).2 hh).trans hh
  have hε : C * A + 6 / (n : ℝ) ^ 2 ≤ 1 / 8 := by
    have hBound := (le_div_iff₀ (show 0 < 8 * (C + 3) by positivity)).mp hSmall₄
    have hSix : 6 / (n : ℝ) ^ 2 ≤ 3 * A := by
      calc
        _ ≤ 6 * (1 / Real.sqrt (n : ℝ)) := by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hN₂ (show (0 : ℝ) ≤ 6 by norm_num)
        _ = 3 * (2 / Real.sqrt (n : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hALower (by norm_num)
    calc
      _ ≤ (C + 3) * A := by linarith only [hSix]
      _ ≤ _ := by nlinarith only [hBound]
  have hLog : rectangleLogScale n d β ≤ M * H := by
    have hEqβ : rectangleLogScale n d β = H + Real.log (1 / χ) := by
      unfold β H rectangleLogScale
      rw [show Real.exp 1 * (n : ℝ) * (d : ℝ) / (χ * α) =
        (Real.exp 1 * (n : ℝ) * (d : ℝ) / α) * (1 / χ) by
        rw [mul_comm χ α, ← div_div, mul_one_div]]
      apply Real.log_mul (by positivity) (by positivity)
    rw [hEqβ]
    have hLχ : 0 ≤ Real.log (1 / χ) := Real.log_nonneg ((le_div_iff₀ hχ).2 (by simpa using hχ₁))
    change H + Real.log (1 / χ) ≤ (1 + Real.log (1 / χ)) * H
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) hLχ]
  refine ⟨hThreshold, hCovSmall, hβ, hβα, hε, ?_⟩
  intro k hk hK
  have hLogs := replicated_log_confidence_bounds hn₂ hd hk hβ hβ₁ hK
  have hDim := (copied_dimensionLog_le hn hd hk hβ hK).trans hLog
  have hU := hLogs.2.2.trans (mul_le_mul_of_nonneg_left hLog (by norm_num))
  exact retainedEnvelopeScalarError_le_balanced hn (Nat.mul_pos hk hd) hB₀.le
    (by linarith) hL hH hM hell hJ hDim hLogs.2.1 hU hSmallDen

/-- Appendix C.1's conditional retained comparison at the manuscript cutoff.
The same mask may be used at every rectangle with Gaussian exit at least
`c₀ * α`. The only mask requirement is the stated discarded-count bound. -/
theorem retainedEnvelope_relative_paper_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B q L α c₀ : ℝ}
    (hB : 1 ≤ B) (hq : 2 < q) (hL : 0 ≤ L) (hα : 0 < α) (hα₁ : α ≤ 1) (hc₀ : 0 < c₀)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    (hBudget : ∀ i, (∫ ω, ‖X i ω‖ ^ q ∂μ) ≤ B ^ q)
    (mask : Fin n → Bool)
    (hCount : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
      exceptionalCount mask ≤ L * (n : ℝ) * T ^ (-q))
    (hScale : let H := rectangleLogScale n d α
      let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
      Real.sqrt ((n : ℝ) * H) * T ^ (1 - q) ≤ retainedEnvelopeSmallConstant B q L c₀)
    (Q : ClosedRectangle d) (hTail : c₀ * α ≤ gaussianExitProbability h.gaussianTarget Q) :
    let laws := fun i => μ.map (X i)
    letI (i : Fin n) : IsProbabilityMeasure (laws i) := isProbabilityMeasure_map (h.measurable i).aemeasurable
    let H := rectangleLogScale n d α
    let T := envelopeTruncationCutoff (n : ℝ) H (dimensionLog n) q
    let A := Real.sqrt ((n : ℝ) * H) * T ^ (1 - q)
    let C := retainedEnvelopeComparisonConstant B q L * retainedEnvelopeLevelFactor c₀ ^ 2
    |exitProbability (conditionalGoodProductLaw laws T) (selfNormalizedSum (rawRetainedEnvelope mask)) Q /
      gaussianExitProbability h.gaussianTarget Q - 1| ≤ 16 * (C * A + 6 / (n : ℝ) ^ 2) := by
  have hEq : retainedEnvelopeScalarSmallConstant B q L c₀ intrinsicUniversalConstant (1 / 2) =
      retainedEnvelopeSmallConstant B q L c₀ := by
    unfold retainedEnvelopeScalarSmallConstant retainedEnvelopeSmallConstant
      retainedEnvelopeScalarComparisonConstant retainedEnvelopeComparisonConstant
    rw [div_div, mul_comm 2]
  have hScale' := hScale
  rw [← hEq] at hScale'
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  obtain ⟨hThreshold, hCovSmall, hβ, _, hε, hRates⟩ :=
    retainedEnvelopeCutoff_bounds h.sampleSize h.dimension hB hq hL hα hα₁ hc₀
      (log_exp_mul_nat_ge_one hn) intrinsicUniversalConstant_pos.le hScale'
  have hTailβ := (mul_le_mul_of_nonneg_right (min_le_right 1 c₀) hα.le).trans hTail
  exact retainedEnvelope_relative_from_replicatedError h hB hThreshold hq hL hMom hBudget
    mask hCount hCovSmall Q hβ hTailβ hε hRates

end

end ModerateDeviations
