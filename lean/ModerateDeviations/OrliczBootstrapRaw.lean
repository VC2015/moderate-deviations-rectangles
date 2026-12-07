import ModerateDeviations.OrliczBootstrapConcentration
import ModerateDeviations.OrliczBootstrapRestoration

/-! The original raw multiplier on bounded signed faces, with explicit rates. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {K γ u : ℝ} {X : Fin n → Ω → Vector d}

private theorem orliczBootstrap_entry_tail
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) (hu : 0 ≤ u) :
    μ.real {ω | ∃ i j, orliczClipThreshold K γ u < |X i ω j|} ≤
      2 * (n : ℝ) * (d : ℝ) * Real.exp (-u) := by
  let E (i : Fin n) (j : Fin d) := {ω | orliczClipThreshold K γ u < |X i ω j|}
  have hE : {ω | ∃ i j, orliczClipThreshold K γ u < |X i ω j|} = ⋃ i, ⋃ j, E i j := by
    ext ω
    simp [E]
  rw [hE]
  calc
    _ ≤ ∑ i, μ.real (⋃ j, E i j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, ∑ j, μ.real (E i j) := Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin d, 2 * Real.exp (-u) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hX i j).tail_le hγ hu
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem rawMultiplierEmpiricalScale_sq {n d : ℕ} (sample : Fin n → Vector d) (j : Fin d) :
    (rawMultiplierEmpiricalScale sample j) ^ 2 = (1 / (n : ℝ)) * ∑ i, sample i j ^ 2 := by
  unfold rawMultiplierEmpiricalScale multiplierDenominator multiplierResidual
  simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Bool.false_eq_true, if_false, if_true]
  ring

private theorem rawMultiplierEmpiricalScale_half_le {n d : ℕ}
    (sample : Fin n → Vector d) (j : Fin d)
    (hVar : (1 / 2 : ℝ) ≤ (1 / (n : ℝ)) * ∑ i, sample i j ^ 2) :
    1 / 2 ≤ rawMultiplierEmpiricalScale sample j := by
  have hNonneg : 0 ≤ rawMultiplierEmpiricalScale sample j := by
    unfold rawMultiplierEmpiricalScale multiplierDenominator
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs := rawMultiplierEmpiricalScale_sq sample j
  apply le_of_not_gt
  intro h
  have hsq := pow_lt_pow_left₀ h hNonneg (by decide : (2 : ℕ) ≠ 0)
  linarith only [hVar, hs, hsq]

private theorem multiplierCoefficients_standardized_le_of_raw_bound {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) {L : ℝ} (hL : 0 ≤ L)
    (hVar : ∀ j, (1 / 2 : ℝ) ≤ rawMultiplierEmpiricalScale sample j)
    (hBound : ∀ i j, |sample i j| ≤ L) (j : Fin d) (i : Fin n) :
    |multiplierCoefficients false true sample j i| ≤ 2 * L / Real.sqrt (n : ℝ) := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hDenomLower : Real.sqrt (n : ℝ) / 2 ≤ multiplierDenominator false true sample j := by
    have hh := (le_div_iff₀ hs).mp (hVar j)
    convert hh using 1
    ring
  have hDenom : 0 < multiplierDenominator false true sample j :=
    (half_pos hs).trans_le hDenomLower
  simp only [multiplierCoefficients, multiplierResidual, Bool.false_eq_true, if_false,
    abs_div, abs_of_pos hDenom]
  calc
    _ ≤ L / (Real.sqrt (n : ℝ) / 2) :=
      div_le_div₀ hL (hBound i j) (half_pos hs) hDenomLower
    _ = _ := by ring

private theorem relative_error_of_multiplicative_comparison {p q r e ρ : ℝ}
    (hp : 0 < p) (hρ : 0 ≤ ρ)
    (hLow : (1 - ρ) * q ≤ r) (hHigh : r ≤ (1 + ρ) * q)
    (hClose : |q / p - 1| ≤ e) :
    |r / p - 1| ≤ e * (1 + ρ) + ρ := by
  have hDiff : |r - q| ≤ ρ * q := abs_le.mpr
    ⟨by linarith only [hLow], by linarith only [hHigh]⟩
  have hRatio : q / p ≤ 1 + e := by linarith only [(abs_le.mp hClose).2]
  calc
    _ = |(q / p - 1) + (r - q) / p| := by congr 1; ring
    _ ≤ |q / p - 1| + |(r - q) / p| := abs_add_le _ _
    _ ≤ e + ρ * (q / p) := by
      rw [abs_div, abs_of_pos hp, ← mul_div_assoc]
      exact add_le_add hClose (div_le_div_of_nonneg_right hDiff hp.le)
    _ ≤ e + ρ * (1 + e) := add_le_add_left (mul_le_mul_of_nonneg_left hRatio hρ) _
    _ = _ := by ring

/-- Raw multiplier comparison after restoring the actual discarded observations.
The hypotheses quantify the Bernstein radii and the deterministic tail and
hazard errors. All exceptional events over the data are bounded explicitly. -/
theorem orliczRawMultiplier_relative_of_boundedThresholds
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hK : 0 < K) (hγ : 1 ≤ γ) (hu : 0 < u) (A : ClosedRectangle d) (lo hi : Vector d)
    (hLo : ∀ j, A.lower j = (lo j : EReal)) (hHi : ∀ j, A.upper j = (hi j : EReal))
    {α B v ε δ ρ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B) (hv : 0 < v)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ : δ ≤ 1 / 2) (hρ : 0 ≤ ρ) :
    let N := n + 1
    let a := 16 * dimensionLog N
    let τ := orliczClipThreshold K γ a
    let vPop := 16 * Real.exp (1 / 2) * K ^ 2 * ((N : ℝ) ^ 8)⁻¹
    let rPop := Real.sqrt vPop * Real.sqrt (2 * rectangleLogScale N d α)
    let zPop := Real.exp (3 / 2) * (1 + B) * rPop
    let cPop := 2 / (Real.exp 1 * (N : ℝ))
    let L := orliczClipThreshold K γ u
    let M := 2 * L / Real.sqrt (N : ℝ)
    let η := v * ((u + (N : ℝ) * (2 * Real.exp (-(a / 2)))) / multiplierTruncationTilt K γ τ) /
      Real.sqrt (N : ℝ)
    let z := Real.exp (3 / 2) * (1 + B) * (η / (1 / 2))
    let c := multiplierTiltFailure N v B M
    (orliczEmpiricalSecondMomentRadius N K γ a u ≤ 1 / 2) →
    (orliczClippedSquareRadius N K τ u + vPop ≤ 1 / 2) →
    (∀ j, hi j + max rPop η ≤ B / 2 ∧ -lo j + max rPop η ≤ B / 2) →
    (1 - δ ≤ (Real.exp zPop)⁻¹ - cPop) →
    (Real.exp zPop + cPop ≤ 1 + δ) →
    c < 1 →
    (1 - ρ ≤ (1 - c) / Real.exp z) →
    (Real.exp z / (1 - c) ≤ 1 + ρ) →
    let H := rectangleLogScale N d (α / 2)
    let e := ε * (1 + δ) + δ
    μ.real {ω | e * (1 + ρ) + ρ <
      |multiplierConditionalExit false false X A.carrier ω /
        gaussianExitProbability h.gaussianTarget A - 1|} ≤
      768 * (16 * intrinsicUniversalConstant * τ *
        (H * Real.sqrt H * Real.sqrt (dimensionLog N) / Real.sqrt (N : ℝ)) +
        2 * (d : ℝ) * Real.exp (-u)) / ε ^ 2 + (d : ℝ) * (6 + 4 * (N : ℝ)) * Real.exp (-u) := by
  classical
  dsimp only
  intro hRawVar hClipVar hEndpoints hPopLower hPopUpper hTilt hLower hUpper
  let N := n + 1
  let a := 16 * dimensionLog N
  let τ := orliczClipThreshold K γ a
  let vPop := 16 * Real.exp (1 / 2) * K ^ 2 * ((N : ℝ) ^ 8)⁻¹
  let rPop := Real.sqrt vPop * Real.sqrt (2 * rectangleLogScale N d α)
  let L := orliczClipThreshold K γ u
  let M := 2 * L / Real.sqrt (N : ℝ)
  let R := (u + (N : ℝ) * (2 * Real.exp (-(a / 2)))) / multiplierTruncationTilt K γ τ
  let η := v * R / Real.sqrt (N : ℝ)
  let z := Real.exp (3 / 2) * (1 + B) * (η / (1 / 2))
  let c := multiplierTiltFailure N v B M
  let Y : Fin N → Ω → Vector d := fun i ω => hardTruncatedMultiplierSample τ (fun l => X l ω) i
  let p := gaussianExitProbability h.gaussianTarget A
  let e := ε * (1 + δ) + δ
  let T : Set Ω := {ω | e < |multiplierConditionalExit false false Y A.carrier ω / p - 1|}
  let V₁ : Set Ω := {ω | ∃ j, orliczEmpiricalSecondMomentRadius N K γ a u <
    |empiricalSecondMoment X ω j - 1|}
  let V₂ : Set Ω := {ω | ∃ j, empiricalSecondMoment Y ω j < 1 / 2}
  let W : Set Ω := {ω | ∃ i j, L < |X i ω j|}
  let D : Set Ω := {ω | R < ‖multiplierDiscardedColumnMass τ (fun i => X i ω)‖}
  let bad := ((V₁ ∪ V₂) ∪ W) ∪ D
  have hN : 0 < N := Nat.zero_lt_succ _
  have ha : 0 < a := mul_pos (by norm_num) (zero_lt_one.trans_le (log_exp_mul_nat_ge_one hN))
  have hnS : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hL : 0 ≤ L := orliczClipThreshold_nonneg hK.le hu.le
  have hM : 0 ≤ M := div_nonneg (by positivity) hnS.le
  have hVar₁ : μ.real V₁ ≤ (d : ℝ) * ((3 + 2 * (N : ℝ)) * Real.exp (-u)) :=
    orliczEmpiricalSecondMoment_tail h hK hX hγ ha.le hu
  have hVar₂ : μ.real V₂ ≤ 2 * (d : ℝ) * Real.exp (-u) :=
    hardClipped_empiricalSecondMoment_floor_tail h hX hK.le hγ hu hClipVar
  have hW : μ.real W ≤ 2 * (N : ℝ) * (d : ℝ) * Real.exp (-u) :=
    orliczBootstrap_entry_tail hX hγ hu.le
  have hD : μ.real D ≤ (d : ℝ) * Real.exp (-u) :=
    multiplierDiscardedColumnMass_tail X hK hγ ha hu.le hX h.independent
  have hBad : μ.real bad ≤ (d : ℝ) * (6 + 4 * (N : ℝ)) * Real.exp (-u) := by
    calc
      _ ≤ μ.real V₁ + μ.real V₂ + μ.real W + μ.real D :=
        (measureReal_union_le _ _).trans (add_le_add_right
          ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)) _)
      _ ≤ _ := by
        have hSum := add_le_add (add_le_add (add_le_add hVar₁ hVar₂) hW) hD
        linarith only [hSum]
  have hPopThreshold (j : Fin d) : hi j + rPop ≤ B ∧ -lo j + rPop ≤ B := by
    exact ⟨((add_le_add_left (le_max_left rPop η) _).trans (hEndpoints j).1).trans (by linarith only [hB]),
      ((add_le_add_left (le_max_left rPop η) _).trans (hEndpoints j).2).trans (by linarith only [hB])⟩
  have hPopSmall : vPop ≤ 1 / 2 := by
    change orliczClippedSquareRadius N K τ u + vPop ≤ 1 / 2 at hClipVar
    have hR : 0 ≤ orliczClippedSquareRadius N K τ u := by unfold orliczClippedSquareRadius; positivity
    linarith only [hClipVar, hR]
  have hBridge := orliczHardClipped_rawMultiplier_relative_to_full h hX hK.le hγ A lo hi hLo hHi
    hα hα₁ hB hTail hε hε₁ hδ hPopSmall hPopThreshold hPopLower hPopUpper hVar₂
  have hRestore (ω : Ω) (hω : ω ∉ bad) :
      (1 - ρ) * multiplierConditionalExit false false Y A.carrier ω ≤
        multiplierConditionalExit false false X A.carrier ω ∧
      multiplierConditionalExit false false X A.carrier ω ≤
        (1 + ρ) * multiplierConditionalExit false false Y A.carrier ω := by
    let sample : Fin N → Vector d := fun i => X i ω
    let clip := hardTruncatedMultiplierSample τ sample
    have hFullFloor (j : Fin d) : 1 / 2 ≤ rawMultiplierEmpiricalScale sample j := by
      apply rawMultiplierEmpiricalScale_half_le
      have hj := le_of_not_gt (fun hj => hω (Or.inl (Or.inl (Or.inl ⟨j, hj⟩))))
      have hj' := (abs_le.mp hj).1
      change 1 / 2 ≤ empiricalSecondMoment X ω j
      change orliczEmpiricalSecondMomentRadius N K γ a u ≤ 1 / 2 at hRawVar
      linarith only [hRawVar, hj']
    have hClipFloor (j : Fin d) : 1 / 2 ≤ rawMultiplierEmpiricalScale clip j :=
      rawMultiplierEmpiricalScale_half_le clip j
        (le_of_not_gt (fun hj => hω (Or.inl (Or.inl (Or.inr ⟨j, hj⟩)))))
    have hBound (i : Fin N) (j : Fin d) : |sample i j| ≤ L :=
      le_of_not_gt (fun hij => hω (Or.inl (Or.inr ⟨i, j, hij⟩)))
    have hClipBound (i : Fin N) (j : Fin d) : |clip i j| ≤ L := by
      change |multiplierHardTruncate τ (sample i j)| ≤ L
      unfold multiplierHardTruncate
      split_ifs
      · exact hBound i j
      · simpa only [abs_zero] using hL
    have hDenom (j : Fin d) : 0 < multiplierDenominator false true sample j := by
      have hj := (le_div_iff₀ hnS).mp (hFullFloor j)
      exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hnS).trans_le hj
    let ηω := hardMultiplierShift τ v sample
    have hηω : ηω ≤ η := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_gt (fun hh => hω (Or.inr hh))) hv.le) hnS.le
    have hηpos : 0 ≤ ηω := by unfold ηω hardMultiplierShift; positivity
    have hFace {x s : ℝ} (hs : 1 / 2 ≤ s) (hx : x + max rPop η ≤ B / 2) :
        (x + ηω) / s ≤ B := by
      apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hs)).mpr
      calc
        _ ≤ _ := (add_le_add_left (hηω.trans (le_max_right rPop η)) x).trans hx
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by norm_num at hs ⊢; exact hs) hB
    have hFullFace (j : Fin d) : hi j / rawMultiplierEmpiricalScale sample j ≤ B ∧
        -lo j / rawMultiplierEmpiricalScale sample j ≤ B :=
      ⟨(div_le_div_of_nonneg_right (le_add_of_nonneg_right hηpos)
          ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hFullFloor j))).trans
          (hFace (hFullFloor j) (hEndpoints j).1),
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hηpos)
          ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hFullFloor j))).trans
          (hFace (hFullFloor j) (hEndpoints j).2)⟩
    have hClipFace (j : Fin d) : (hi j + ηω) / rawMultiplierEmpiricalScale clip j ≤ B ∧
        (-lo j + ηω) / rawMultiplierEmpiricalScale clip j ≤ B :=
      ⟨hFace (hClipFloor j) (hEndpoints j).1, hFace (hClipFloor j) (hEndpoints j).2⟩
    have hLocal := rawMultiplier_hardTruncate_relative_of_boundedThresholds A lo hi hLo hHi
      τ sample hv hB hM (by norm_num : (0 : ℝ) < 1 / 2) hDenom hClipFloor
      (multiplierCoefficients_standardized_le_of_raw_bound hN sample hL hFullFloor hBound)
      (multiplierCoefficients_standardized_le_of_raw_bound hN clip hL hClipFloor hClipBound)
      hFullFace hClipFace hTilt
    let zω := Real.exp (3 / 2) * (1 + B) * (ηω / (1 / 2))
    have hZ : Real.exp zω ≤ Real.exp z := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hηω (by norm_num)) (by positivity))
    have hTiltPos : 0 < 1 - c := sub_pos.mpr hTilt
    have hLoRate : 1 - ρ ≤ (1 - c) / Real.exp zω := hLower.trans
      (div_le_div_of_nonneg_left hTiltPos.le (Real.exp_pos _) hZ)
    have hHiRate : Real.exp zω / (1 - c) ≤ 1 + ρ := (div_le_div_of_nonneg_right hZ hTiltPos.le).trans hUpper
    exact ⟨(mul_le_mul_of_nonneg_right hLoRate measureReal_nonneg).trans hLocal.1,
      hLocal.2.trans (mul_le_mul_of_nonneg_right hHiRate measureReal_nonneg)⟩
  have hSet : {ω | e * (1 + ρ) + ρ <
      |multiplierConditionalExit false false X A.carrier ω / p - 1|} ⊆ T ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · left
      change e < |multiplierConditionalExit false false Y A.carrier ω / p - 1|
      apply not_le.mp
      intro hGood
      exact (not_lt_of_ge (relative_error_of_multiplicative_comparison (hα.trans_le hTail)
        hρ (hRestore ω hb).1 (hRestore ω hb).2 hGood)) hω
  exact ((measureReal_mono hSet).trans (measureReal_union_le _ _)).trans (add_le_add hBridge hBad)

end

end ModerateDeviations
