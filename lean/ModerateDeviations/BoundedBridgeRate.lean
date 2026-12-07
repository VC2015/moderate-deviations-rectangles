import ModerateDeviations.BoundedBridgeIntegral
import ModerateDeviations.Radius
import ModerateDeviations.BoundedRelative

/-! The raw bounded branch of the prescribed-rectangle multiplier theorem. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The bounded-envelope scale in Theorem 3.2. -/
def boundedBridgeRate (n d : ℕ) (α : ℝ) : ℝ :=
  let H := rectangleLogScale n d α
  H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ) + 1 / (n : ℝ) ^ 2

/-- For the raw, unstandardized bounded multiplier, both comparisons in
Theorem 3.2 hold at the printed rate, without a covariance gap. -/
theorem bounded_rawMultiplier_bridge_paper_rate
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {B α ε : ℝ} (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    {A : ClosedRectangle d} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hSmall : boundedBridgeRate n d α ≤ 1 / (128 * (B + 1))) :
    μ.real {ω | ε < |multiplierConditionalExit false false X A.carrier ω /
      gaussianExitProbability h.gaussianTarget A - 1|} ≤
      (768 * (12 * intrinsicUniversalConstant * B + 4)) *
        boundedBridgeRate n d α / ε ^ 2 := by
  let p := gaussianExitProbability h.gaussianTarget A
  let H := rectangleLogScale n d α
  let L := H * Real.sqrt H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)
  let R := boundedBridgeRate n d α
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  let k := replicationCount p
  have hp : 0 < p := hα.trans_le hTail
  have hk : 0 < k := replicationCount_pos hp measureReal_le_one
  have hCopies : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail measureReal_le_one
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hBound)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast h.sampleSize
  have hn : (0 : ℝ) < n := by linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have hDpos : (0 : ℝ) < d := zero_lt_one.trans_le hd
  have huv : 0 ≤ u := by
    dsimp [u]
    have hLn := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
    have hLd := Real.log_nonneg hd
    positivity
  have hLog (m : ℕ) (hm : 0 < m) (hM : (m : ℝ) ≤ 2 / α) :
      dimensionLog (m * d) ≤ H := by
    unfold dimensionLog H rectangleLogScale
    rw [Nat.cast_mul]
    apply Real.log_le_log (by positivity : 0 < Real.exp 1 * ((m : ℝ) * d))
    calc
      _ ≤ Real.exp 1 * (((n : ℝ) / α) * d) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right
          (hM.trans (div_le_div_of_nonneg_right hn₂ hα.le)) hDpos.le
      _ = _ := by ring
  have hdH : dimensionLog d ≤ H := by
    have hOne : (1 : ℝ) ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
    simpa only [Nat.cast_one, Nat.one_mul] using hLog 1 (by decide) (by simpa only [Nat.cast_one] using hOne)
  have hH : 1 ≤ H := (log_exp_mul_nat_ge_one h.dimension).trans hdH
  have hℓ : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one
    ((by decide : 0 < (2 : ℕ)).trans_le h.sampleSize)
  have huH : u ≤ 2 * H := by
    dsimp only [u, H, rectangleLogScale]
    rw [Real.log_div (by positivity) hα.ne', Real.log_mul (by positivity) hDpos.ne',
      Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp]
    linarith only [Real.log_nonneg hd, Real.log_nonpos hα.le hα₁]
  have hL₀ : 0 ≤ L := by
    unfold L
    have hH₀ := zero_le_one.trans hH
    have hℓ₀ := zero_le_one.trans hℓ
    positivity
  have hLR : L ≤ R := le_add_of_nonneg_right (by positivity)
  have hRinv : 1 / (n : ℝ) ^ 2 ≤ R := le_add_of_nonneg_left hL₀
  have hSmallRadius : empiricalSecondMomentRadius B n u ≤ 1 / 2 := by
    have hs : Real.sqrt u ≤ 2 * Real.sqrt H := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hH)]
      linarith
    have hS : Real.sqrt H / Real.sqrt (n : ℝ) ≤ L := by
      have hF : 1 ≤ H * Real.sqrt (dimensionLog n) :=
        one_le_mul_of_one_le_of_one_le hH (Real.one_le_sqrt.mpr hℓ)
      unfold L
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      calc
        Real.sqrt H ≤ Real.sqrt H * (H * Real.sqrt (dimensionLog n)) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hF
        _ = _ := by ring
    let s := B * Real.sqrt u / Real.sqrt (n : ℝ)
    have hs0 : 0 ≤ s := by dsimp [s]; positivity
    have hs1 : s ≤ 1 / 64 := by
      calc
        s ≤ 2 * B * (Real.sqrt H / Real.sqrt (n : ℝ)) := by
          change B * Real.sqrt u / Real.sqrt (n : ℝ) ≤ _
          rw [← mul_div_assoc, show 2 * B * Real.sqrt H = B * (2 * Real.sqrt H) by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hB) (Real.sqrt_nonneg _)
        _ ≤ 2 * B * (1 / (128 * (B + 1))) :=
          mul_le_mul_of_nonneg_left (hS.trans (hLR.trans hSmall)) (by positivity)
        _ ≤ _ := by
          rw [← mul_div_assoc, mul_one]
          exact (div_le_iff₀ (show 0 < 128 * (B + 1) by positivity)).mpr (by linarith)
    rw [empiricalSecondMomentRadius_eq hn B huv]
    change 2 * s * (1 + s) ≤ _
    nlinarith only [hs1, sq_nonneg (1 / 64 - s), pow_le_pow_left₀ hs0 hs1 2]
  have hWidth : h.gaussianWidth ≤ 2 * Real.sqrt (dimensionLog d) := by
    simpa only [Observations.gaussianWidth, one_mul] using gaussianMaximumMean_le_of_diagonal_le
      h.dimension h.gaussianFactor zero_le_one
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal])
  have hBounds (m : ℕ) (hm : 0 < m) (hM : (m : ℝ) ≤ 2 / α) :
      boundedBridgeConditionalRate n d m B ≤ 8 * intrinsicUniversalConstant * B * L ∧
        boundedBridgePopulationRate n d m B h.gaussianWidth ≤
          4 * intrinsicUniversalConstant * B * L := by
    have hmd : dimensionLog (m * d) ≤ H := hLog m hm hM
    have hmd0 : 0 ≤ dimensionLog (m * d) :=
      zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hm h.dimension))
    have hLogM : Real.log (m : ℝ) ≤ H := by
      apply le_trans _ hmd
      unfold dimensionLog
      apply Real.log_le_log (by positivity)
      have hProd : (m : ℝ) ≤ ((m : ℝ) * (d : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have he : (1 : ℝ) ≤ Real.exp 1 := by
        calc
          1 = Real.exp 0 := Real.exp_zero.symm
          _ ≤ _ := Real.exp_le_exp.mpr zero_le_one
      rw [Nat.cast_mul]
      exact hProd.trans (le_mul_of_one_le_left (by positivity) he)
    have hWM : 2 * Real.sqrt (dimensionLog d) + Real.sqrt (2 * Real.log (m : ℝ)) ≤
        4 * Real.sqrt H := by
      have hM' : Real.sqrt (2 * Real.log (m : ℝ)) ≤ 2 * Real.sqrt H := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hH)]
        linarith
      linarith only [hM', Real.sqrt_le_sqrt hdH]
    have hBoth {w : ℝ} (hw : w ≤ 4 * Real.sqrt H) {B' : ℝ} (hB' : 0 ≤ B') :
        intrinsicUniversalConstant * ((B' * w * dimensionLog (m * d) /
          Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n)) ≤
            4 * intrinsicUniversalConstant * B' * L := by
      calc
        _ ≤ intrinsicUniversalConstant * ((B' * (4 * Real.sqrt H) * H /
            Real.sqrt (n : ℝ)) * Real.sqrt (dimensionLog n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hw hB')
              hmd hmd0 (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            intrinsicUniversalConstant_pos.le
        _ = _ := by unfold L; ring
    constructor
    · exact (hBoth hWM (div_nonneg hB (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq (by ring)
    · exact hBoth ((add_le_add_right hWidth _).trans hWM) hB
  have hk₂ : 0 < 2 * k := Nat.mul_pos (by decide) hk
  have h1 : (k : ℝ) ≤ 2 / α := hCopies.trans (div_le_div_of_nonneg_right (by norm_num) hα.le)
  have h2 : ((2 * k : ℕ) : ℝ) ≤ 2 / α := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hCopies (by norm_num)
  have hb1 := hBounds k hk h1
  have hb2 := hBounds (2 * k) hk₂ h2
  have hCond := max_le hb1.1 hb2.1
  have hPop := max_le hb1.2 hb2.2
  refine (bounded_rawMultiplier_bridge h hBound hSmallRadius A hp hε hε₁).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
  rw [mul_assoc (768 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hCLU := mul_le_mul_of_nonneg_left hLR
    (mul_nonneg (mul_nonneg (by norm_num) intrinsicUniversalConstant_pos.le) hB :
      0 ≤ 12 * intrinsicUniversalConstant * B)
  change max (boundedBridgeConditionalRate n d k B) (boundedBridgeConditionalRate n d (2 * k) B) +
      4 / (n : ℝ) ^ 2 +
      max (boundedBridgePopulationRate n d k B h.gaussianWidth)
        (boundedBridgePopulationRate n d (2 * k) B h.gaussianWidth) ≤
      (12 * intrinsicUniversalConstant * B + 4) * R
  calc
    _ ≤ 8 * intrinsicUniversalConstant * B * L + 4 / (n : ℝ) ^ 2 +
        4 * intrinsicUniversalConstant * B * L :=
      add_le_add (add_le_add_right hCond _) hPop
    _ = 12 * intrinsicUniversalConstant * B * L + 4 * (1 / (n : ℝ) ^ 2) := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add hCLU (mul_le_mul_of_nonneg_left hRinv (by norm_num))

end

end ModerateDeviations
