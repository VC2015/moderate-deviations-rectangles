import ModerateDeviations.OrliczBootstrapRate

/-! Composing the raw and variant bounds at the prescribed logarithmic level. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLTArxivV1

noncomputable section

/-- The bootstrap bound for the actual sample, all four variants and finite
bounded signed faces. The scalar budget is independent of the chosen rectangle. -/
theorem orliczMultiplier_relative_of_boundedThresholds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {X : Fin (n + 1) → Ω → Vector d}
    (h : Observations μ X) {K γ : ℝ} (hK : 0 < K)
    (hX : ∀ i j, OrliczMomentBound μ (fun ω => X i ω j) K γ)
    (hγ : 1 ≤ γ) {α B w T ε δ ρ ε' : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B) (hw : 0 < w)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ : δ ≤ 1 / 2) (hρ : 0 ≤ ρ) :
    let N := n + 1
    let H := rectangleLogScale N d α
    let u := 2 * H
    let a := 16 * dimensionLog N
    let τ := orliczClipThreshold K γ a
    let vPop := 16 * Real.exp (1 / 2) * K ^ 2 * ((N : ℝ) ^ 8)⁻¹
    let rPop := Real.sqrt vPop * Real.sqrt (2 * H)
    let zPop := Real.exp (3 / 2) * (1 + B) * rPop
    let cPop := 2 / (Real.exp 1 * (N : ℝ))
    let L := orliczClipThreshold K γ u
    let η := w * ((u + (N : ℝ) * (2 * Real.exp (-(a / 2)))) / multiplierTruncationTilt K γ τ) /
      Real.sqrt (N : ℝ)
    let z := Real.exp (3 / 2) * (1 + B) * (η / (1 / 2))
    let c := multiplierTiltFailure N w B (2 * L / Real.sqrt (N : ℝ))
    let m := orliczBootstrapMeanRadius N K γ a u
    let v := orliczEmpiricalSecondMomentRadius N K γ a u
    let rVar := (2 * m + v) * Real.sqrt (2 * u)
    let zVar := Real.exp (3 / 2) * (1 + B) * (rVar / (1 / 2))
    let e := (ε * (1 + δ) + δ) * (1 + ρ) + ρ
    let E := 2 * (d : ℝ) * Real.exp (-u)
    (m + v ≤ 1 / 2) →
    (orliczClippedSquareRadius N K τ u + vPop ≤ 1 / 2) →
    (T + max (max rPop η) rVar ≤ B / 2) →
    (1 - δ ≤ (Real.exp zPop)⁻¹ - cPop) →
    (Real.exp zPop + cPop ≤ 1 + δ) →
    c < 1 →
    (1 - ρ ≤ (1 - c) / Real.exp z) →
    (Real.exp z / (1 - c) ≤ 1 + ρ) →
    (1 - ε' ≤ (1 - e) / Real.exp zVar - E / α) →
    (Real.exp zVar * (1 + e) + E / α ≤ 1 + ε') →
    ∀ (c s : Bool) (A : ClosedRectangle d) (lo hi : Vector d),
      (∀ j, A.lower j = (lo j : EReal)) → (∀ j, A.upper j = (hi j : EReal)) →
      (∀ j, |lo j| ≤ T ∧ |hi j| ≤ T) → α ≤ gaussianExitProbability h.gaussianTarget A →
      let H' := rectangleLogScale N d (α / 2)
      μ.real {ω | ε' < |multiplierConditionalExit c s X A.carrier ω /
        gaussianExitProbability h.gaussianTarget A - 1|} ≤
        768 * (16 * intrinsicUniversalConstant * τ *
          (H' * Real.sqrt H' * Real.sqrt (dimensionLog N) / Real.sqrt (N : ℝ)) +
          10 / (N : ℝ)) / ε ^ 2 + 20 / (N : ℝ) := by
  dsimp only
  intro hSmall hClipVar hSlack hPopLower hPopUpper hTilt hLower hUpper hVarLow hVarHigh
    c s A lo hi hLo hHi hEndpoints hTail
  let N := n + 1
  let H := rectangleLogScale N d α
  let u := 2 * H
  let a := 16 * dimensionLog N
  let τ := orliczClipThreshold K γ a
  let vPop := 16 * Real.exp (1 / 2) * K ^ 2 * ((N : ℝ) ^ 8)⁻¹
  let rPop := Real.sqrt vPop * Real.sqrt (2 * H)
  let η := w * ((u + (N : ℝ) * (2 * Real.exp (-(a / 2)))) / multiplierTruncationTilt K γ τ) /
      Real.sqrt (N : ℝ)
  let m := orliczBootstrapMeanRadius N K γ a u
  let v := orliczEmpiricalSecondMomentRadius N K γ a u
  let rVar := (2 * m + v) * Real.sqrt (2 * u)
  have hH : 0 < H := by
    unfold H rectangleLogScale
    apply Real.log_pos
    apply (lt_div_iff₀ hα).mpr
    rw [one_mul]
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
    have he : 1 < Real.exp 1 := by
      simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num))
    exact hα₁.trans_lt (he.trans_le
      ((le_mul_of_one_le_right (Real.exp_nonneg _) hn).trans
        (le_mul_of_one_le_right (by positivity) hd)))
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 ≤ a := mul_nonneg (by norm_num)
    (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.zero_lt_succ n)))
  have hm : 0 ≤ m := by
    have hτ : 0 ≤ τ := orliczClipThreshold_nonneg hK.le ha
    unfold m orliczBootstrapMeanRadius
    positivity
  have hv : v ≤ 1 / 2 := (le_add_of_nonneg_left hm).trans hSmall
  have hSigned (j : Fin d) : hi j ≤ T ∧ -lo j ≤ T :=
    ⟨(le_abs_self _).trans (hEndpoints j).2, (neg_le_abs _).trans (hEndpoints j).1⟩
  have hSlack' {x r : ℝ} (hx : x ≤ T) (hr : r ≤ max (max rPop η) rVar) : x + r ≤ B / 2 :=
    (add_le_add hx hr).trans hSlack
  have hRawEndpoints (j : Fin d) : hi j + max rPop η ≤ B / 2 ∧ -lo j + max rPop η ≤ B / 2 :=
    ⟨hSlack' (hSigned j).1 (le_max_left _ _), hSlack' (hSigned j).2 (le_max_left _ _)⟩
  have hVarEndpoints (j : Fin d) : hi j + rVar ≤ B / 2 ∧ -lo j + rVar ≤ B / 2 :=
    ⟨hSlack' (hSigned j).1 (le_max_right _ _), hSlack' (hSigned j).2 (le_max_right _ _)⟩
  have hRaw := orliczRawMultiplier_relative_of_boundedThresholds h hX hK hγ hu A lo hi hLo hHi
    hα hα₁ hB hw hTail hε hε₁ hδ hρ hv hClipVar hRawEndpoints hPopLower hPopUpper hTilt hLower hUpper
  have hVariant := orliczMultiplierVariant_relative_of_raw_bound h hK hX hγ ha hu c s A lo hi hLo hHi
    hα hB hu.le hTail hRaw hSmall hVarEndpoints hVarLow hVarHigh
  have hException : (d : ℝ) * (6 + 4 * (N : ℝ)) * Real.exp (-u) ≤ 10 / (N : ℝ) :=
    orliczBootstrap_rawException_bound (Nat.succ_le_succ (Nat.zero_le n)) h.dimension hα hα₁
  have hBridgeException : 2 * (d : ℝ) * Real.exp (-u) ≤ 10 / (N : ℝ) := by
    apply le_trans _ hException
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α := ℝ) N]) (Nat.cast_nonneg _)
  have hExtra : (d : ℝ) * (6 + 2 * (N : ℝ)) * Real.exp (-u) ≤ 10 / (N : ℝ) := by
    apply le_trans _ hException
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α := ℝ) N]) (Nat.cast_nonneg _)
  let H' := rectangleLogScale N d (α / 2)
  let C := 16 * intrinsicUniversalConstant * τ *
    (H' * Real.sqrt H' * Real.sqrt (dimensionLog N) / Real.sqrt (N : ℝ))
  have hBridgeBound : 768 * (C + 2 * (d : ℝ) * Real.exp (-u)) / ε ^ 2 ≤
      768 * (C + 10 / (N : ℝ)) / ε ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left hBridgeException _) (by norm_num)) (sq_nonneg _)
  have hResult := (add_le_add (add_le_add hBridgeBound hException) hExtra).trans_eq
    (by ring : 768 * (C + 10 / (N : ℝ)) / ε ^ 2 + 10 / (N : ℝ) + 10 / (N : ℝ) =
      768 * (C + 10 / (N : ℝ)) / ε ^ 2 + 20 / (N : ℝ))
  exact hVariant.trans hResult

end

end ModerateDeviations
