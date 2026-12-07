import ModerateDeviations.CoveringComparison

/-! Self-normalized rectangle comparison on the canonical coordinate cover. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set RectangleCLT RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

/-- The net Bernstein confidence level `log (e n² N / α)`. -/
def coveringNetConfidence (n N : ℕ) (α : ℝ) : ℝ := rectangleLogScale (n * n) N α

/-- The radius comparing `T_j` to the ordinary sum on its net representative. -/
def coveringSelfNormalizedRadius (n : ℕ) (N : ℝ → ℕ) (B K α ε : ℝ) : ℝ :=
  let u := coveringNetConfidence n (N ε) α
  let m := coveringOscillationScale N n α ε
  let w := 24 * (Real.sqrt 8 * K) * m
  let v := 24 * (Real.sqrt 128 * B / Real.sqrt (n : ℝ) * K) * m
  2 * w + 2 * ordinarySumRadius B n u * (empiricalSecondMomentRadius B n u + v)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d : ℕ} {X : Fin n → Ω → Vector d}

private theorem coveringNetConfidence_pos {n N : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hα : 0 < α) (hα₁ : α ≤ 1) :
    0 < coveringNetConfidence n N α := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold coveringNetConfidence rectangleLogScale
  push_cast
  apply Real.log_pos
  apply (lt_div_iff₀ hα).mpr
  calc
    1 * α ≤ 1 := by simpa only [one_mul] using hα₁
    _ < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    _ ≤ Real.exp 1 * ((n : ℝ) * n) := le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_mul_of_one_le_of_one_le hnR hnR)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hNR

private theorem copied_net_bernstein_le (h : Observations μ X) {B : ℝ}
    (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (S : Finset (Fin d)) {N k : ℕ} (hN : 1 ≤ N) (hS : S.card ≤ N) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hk : (k : ℝ) ≤ 1 / α) :
    let u := coveringNetConfidence n N α
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j ∈ S,
      ordinarySumRadius B n u < |ordinarySum X (x b) j| ∨
      empiricalSecondMomentRadius B n u < |empiricalSecondMoment X (x b) j - 1|} ≤
      4 * Real.exp (-1) / (n : ℝ) ^ 2 := by
  let u := coveringNetConfidence n N α
  let E (j : Fin d) : Set Ω := {ω | ordinarySumRadius B n u < |ordinarySum X ω j| ∨
    empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|}
  let F : Set Ω := ⋃ j ∈ S, E j
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hu : 0 < u := coveringNetConfidence_pos hn hN hα hα₁
  have hE (j : Fin d) : E j =
      {ω | ordinarySumRadius B n u < |ordinarySum X ω j|} ∪
      {ω | empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|} := rfl
  have hF : MeasurableSet F := by
    unfold F
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro _
    rw [hE]
    have hW := (measurable_pi_apply j).comp h.measurable_ordinarySum
    have hV := (measurable_pi_apply j).comp h.measurable_empiricalSecondMoment
    exact (measurableSet_lt measurable_const hW.abs).union
      (measurableSet_lt measurable_const (hV.sub_const 1).abs)
  have hSingle : μ.real F ≤ 4 * (S.card : ℝ) * Real.exp (-u) := by
    refine (measureReal_biUnion_finset_le S E).trans ?_
    calc
      _ ≤ ∑ _j ∈ S, 4 * Real.exp (-u) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hE]
        exact (measureReal_union_le _ _).trans (by
          linarith only [h.ordinarySum_coordinate_tail hB hBound hu j,
            h.empiricalSecondMoment_coordinate_tail hB hBound hu j])
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  let event (b : Fin k) : Set (Fin k → Ω) := (fun x => x b) ⁻¹' F
  have hEval (b : Fin k) : (copyMeasure k μ).real (event b) = μ.real F := by
    change (copyMeasure k μ).real ((fun x => x b) ⁻¹' F) = _
    rw [← map_measureReal_apply (measurable_pi_apply b) hF, map_copy_eval]
  have hSet : {x | ∃ b : Fin k, ∃ j ∈ S,
      ordinarySumRadius B n u < |ordinarySum X (x b) j| ∨
      empiricalSecondMomentRadius B n u < |empiricalSecondMoment X (x b) j - 1|} = ⋃ b, event b := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, event, mem_preimage, F, E, exists_prop]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hExp : Real.exp (-u) = α * (Real.exp (-1) / ((n : ℝ) ^ 2 * (N : ℝ))) := by
    unfold u coveringNetConfidence rectangleLogScale
    push_cast
    rw [Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg]
    field_simp [hα.ne', hnR.ne', hNR.ne', Real.exp_ne_zero _]
    ring
  have hCount : (k : ℝ) * (S.card : ℝ) * α ≤ N := by
    have hka := mul_le_mul_of_nonneg_right hk hα.le
    rw [one_div_mul_cancel hα.ne'] at hka
    calc
      _ = ((k : ℝ) * α) * (S.card : ℝ) := by ring
      _ ≤ 1 * (S.card : ℝ) := mul_le_mul_of_nonneg_right hka (Nat.cast_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using (show (S.card : ℝ) ≤ N by exact_mod_cast hS)
  change (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j ∈ S,
    ordinarySumRadius B n u < |ordinarySum X (x b) j| ∨
    empiricalSecondMomentRadius B n u < |empiricalSecondMoment X (x b) j - 1|} ≤ _
  rw [hSet]
  calc
    _ ≤ ∑ b : Fin k, (copyMeasure k μ).real (event b) := measureReal_iUnion_fintype_le event
    _ = (k : ℝ) * μ.real F := by
      simp only [hEval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (4 * (S.card : ℝ) * Real.exp (-u)) :=
      mul_le_mul_of_nonneg_left hSingle (Nat.cast_nonneg _)
    _ = ((k : ℝ) * (S.card : ℝ) * α) * (4 * Real.exp (-1) / ((n : ℝ) ^ 2 * (N : ℝ))) := by
      rw [hExp]
      ring
    _ ≤ (N : ℝ) * (4 * Real.exp (-1) / ((n : ℝ) ^ 2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = _ := by rw [← div_div, ← mul_div_assoc, mul_comm (N : ℝ), mul_div_cancel_right₀ _ hNR.ne']

/-- The copied self-normalized process stays close to the ordinary sum on its net
representative whenever the sum of the net and oscillation variance radii is at most one half. -/
theorem DyadicCoordinateChain.copied_selfNormalized_oscillation_le (h : Observations μ X)
    {N : ℝ → ℕ} {ε α K : ℝ} {k : ℕ}
    (D : DyadicCoordinateChain (gaussianCoordinateDistance h.gaussianFactor) N ε)
    (hε : 0 < ε) (hN : AntitoneOn N (Ioc 0 ε)) (hPos : ∀ t ∈ Ioc 0 ε, 1 ≤ N t)
    (hInt : IntervalIntegrable (dyadicCoverEntropy N) volume 0 ε)
    {B : ℝ≥0} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hα : 0 < α) (hα₁ : α ≤ 1) (hk : (k : ℝ) ≤ 1 / α)
    (hFloor : empiricalSecondMomentRadius (B : ℝ) n (coveringNetConfidence n (N ε) α) +
      24 * (Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K) *
        coveringOscillationScale N n α ε ≤ 1 / 2) :
    (copyMeasure k μ).real {x | ∃ b : Fin k, ∃ j,
      coveringSelfNormalizedRadius n N (B : ℝ) K α ε <
        |selfNormalizedSum X (x b) j - ordinarySum X (x b) (D.project 0 j)|} ≤
      5 * Real.exp (-1) / (n : ℝ) ^ 2 := by
  let u := coveringNetConfidence n (N ε) α
  let m := coveringOscillationScale N n α ε
  let w := 24 * (Real.sqrt 8 * K) * m
  let v := 24 * (Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K) * m
  let q := ordinarySumRadius (B : ℝ) n u
  let r := empiricalSecondMomentRadius (B : ℝ) n u
  let β := Real.exp (-1) / (2 * (n : ℝ) ^ 2)
  let badW : Set (Fin k → Ω) := {x | ∃ b : Fin k, ∃ j,
    w < |ordinarySum X (x b) j - ordinarySum X (x b) (D.project 0 j)|}
  let badV : Set (Fin k → Ω) := {x | ∃ b : Fin k, ∃ j,
    v < |empiricalSecondMoment X (x b) j - empiricalSecondMoment X (x b) (D.project 0 j)|}
  let badNet : Set (Fin k → Ω) := {x | ∃ b : Fin k, ∃ j ∈ D.centers 0,
    q < |ordinarySum X (x b) j| ∨ r < |empiricalSecondMoment X (x b) j - 1|}
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB : (0 : ℝ) < B := zero_lt_one.trans_le (boundedEnvelope_one_le h hEnvelope)
  have hTriangle (i j l : Fin d) : gaussianCoordinateDistance h.gaussianFactor i l ≤
      gaussianCoordinateDistance h.gaussianFactor i j + gaussianCoordinateDistance h.gaussianFactor j l := by
    simpa only [gaussianCoordinateDistance, dist_eq_norm] using
      dist_triangle (factorRows h.gaussianFactor i) (factorRows h.gaussianFactor j) (factorRows h.gaussianFactor l)
  have hW : (copyMeasure k μ).real badW ≤ β := by
    apply D.copied_oscillation_le (ordinarySum X) h.measurable_ordinarySum hn hα hα₁ hk hε
      (show 0 < Real.sqrt 8 * K by positivity) (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_sub_rev _ _) hTriangle hN hPos hInt
    intro j l
    obtain ⟨s, hs, hBudget⟩ := hPsi j l
    simpa only [mul_assoc] using h.ordinarySum_dyadicMGF s hs hBudget
  have hV : (copyMeasure k μ).real badV ≤ β := by
    apply D.copied_oscillation_le (empiricalSecondMoment X) h.measurable_empiricalSecondMoment hn hα hα₁ hk hε
      (show 0 < Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K by positivity)
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_sub_rev _ _) hTriangle hN hPos hInt
    intro j l
    obtain ⟨s, hs, hBudget⟩ := hPsi j l
    simpa only [mul_assoc] using h.empiricalSecondMoment_dyadicMGF hEnvelope s hs hBudget
  have hNet : (copyMeasure k μ).real badNet ≤ 4 * Real.exp (-1) / (n : ℝ) ^ 2 :=
    copied_net_bernstein_le h hB.le hEnvelope (D.centers 0) (hPos ε ⟨hε, le_rfl⟩)
      (by simpa only [dyadicCoverRadius_zero] using D.centers_card_le 0) hα hα₁ hk
  have hSubset : {x | ∃ b : Fin k, ∃ j, coveringSelfNormalizedRadius n N (B : ℝ) K α ε <
      |selfNormalizedSum X (x b) j - ordinarySum X (x b) (D.project 0 j)|} ⊆
      (badW ∪ badV) ∪ badNet := by
    rintro x ⟨b, j, hBad⟩
    by_contra hOut
    have hw : |ordinarySum X (x b) j - ordinarySum X (x b) (D.project 0 j)| ≤ w :=
      le_of_not_gt (fun hh => hOut (Or.inl (Or.inl ⟨b, j, hh⟩)))
    have hv : |empiricalSecondMoment X (x b) j - empiricalSecondMoment X (x b) (D.project 0 j)| ≤ v :=
      le_of_not_gt (fun hh => hOut (Or.inl (Or.inr ⟨b, j, hh⟩)))
    have hGoodNet : ¬ (q < |ordinarySum X (x b) (D.project 0 j)| ∨
        r < |empiricalSecondMoment X (x b) (D.project 0 j) - 1|) :=
      fun hh => hOut (Or.inr ⟨b, D.project 0 j, D.project_mem 0 j, hh⟩)
    apply (not_lt_of_ge ?_) hBad
    exact selfNormalized_net_displacement X (x b) j (D.project 0 j)
      (le_of_not_gt (not_or.mp hGoodNet).1) (le_of_not_gt (not_or.mp hGoodNet).2) hw hv hFloor
  calc
    _ ≤ (copyMeasure k μ).real ((badW ∪ badV) ∪ badNet) := measureReal_mono hSubset
    _ ≤ ((copyMeasure k μ).real badW + (copyMeasure k μ).real badV) + (copyMeasure k μ).real badNet :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ (β + β) + 4 * Real.exp (-1) / (n : ℝ) ^ 2 := add_le_add (add_le_add hW hV) hNet
    _ = _ := by
      unfold β
      rw [mul_comm (2 : ℝ), ← div_div, add_halves, ← add_div]
      ring

/-- Self-normalized relative comparison with the explicit Bernstein and chaining radii. -/
theorem Observations.selfNormalized_covering_relative_of_radius (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε δ : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hε : 0 < ε) (A : ClosedRectangle d) (hα : 0 < α)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hFloor : let N := gaussianCoordinateCoveringNumber h.gaussianFactor
      empiricalSecondMomentRadius (B : ℝ) n (coveringNetConfidence n (N ε) α) +
        24 * (Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K) *
          coveringOscillationScale N n α ε ≤ 1 / 2)
    (hSmall : δ ≤ 1 / 8)
    (hRate : let N := gaussianCoordinateCoveringNumber h.gaussianFactor
      intrinsicUniversalConstant *
        (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
      5 * Real.exp (-1) / (n : ℝ) ^ 2 + Real.exp (-1) / (2 * (n : ℝ) ^ 2) +
      2 * (coveringSelfNormalizedRadius n N (B : ℝ) K α ε +
        24 * coveringOscillationScale N n α ε) * tailAdjustedWidth h.gaussianWidth α ≤ δ) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * δ := by
  let N := gaussianCoordinateCoveringNumber h.gaussianFactor
  let u := coveringNetConfidence n (N ε) α
  let m := coveringOscillationScale N n α ε
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hN₁ : 1 ≤ N ε := gaussianCoordinateCoveringNumber_pos h.gaussianFactor h.dimension ε
  have hα₁ : α ≤ 1 := hTail.trans (show gaussianExitProbability h.gaussianTarget A ≤ 1 from measureReal_le_one)
  have hu : 0 < u := coveringNetConfidence_pos hn hN₁ hα hα₁
  have hm : 0 ≤ m := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _))
    (mul_nonneg hε.le (Real.sqrt_nonneg _))
  have hη : 0 ≤ coveringSelfNormalizedRadius n N (B : ℝ) K α ε := by
    change 0 ≤ 2 * (24 * (Real.sqrt 8 * K) * m) +
      2 * ordinarySumRadius (B : ℝ) n u * (empiricalSecondMomentRadius (B : ℝ) n u +
        24 * (Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K) * m)
    unfold ordinarySumRadius empiricalSecondMomentRadius
    positivity
  have hExists : Nonempty (DyadicCoordinateChain (gaussianCoordinateDistance h.gaussianFactor) N ε) := by
    apply exists_dyadicCoordinateChain _ _ hε (fun _ _ => norm_nonneg _)
    intro t ht
    obtain ⟨S, hS, hCov⟩ := gaussianCoordinateCoveringNumber_cover h.gaussianFactor ht.1.le
    exact ⟨S, hS.le, hCov⟩
  obtain ⟨D⟩ := hExists
  have hAnti := (gaussianCoordinateCoveringNumber_antitone h.gaussianFactor).antitoneOn (Ioc 0 ε)
  have hInt := gaussianCoordinateCoveringNumber_entropy_integrable h.gaussianFactor h.dimension hε.le
  have hPos (t : ℝ) (_ : t ∈ Ioc 0 ε) : 1 ≤ N t :=
    gaussianCoordinateCoveringNumber_pos h.gaussianFactor h.dimension t
  apply dyadic_covering_relative h D hε hAnti hPos hInt (selfNormalizedSum X)
    h.measurable_selfNormalizedSum A hEnvelope hα hTail hη hSmall hRate
  intro k hk
  exact D.copied_selfNormalized_oscillation_le h hε hAnti hPos hInt hEnvelope hK hPsi hα hα₁ hk hFloor

private theorem coveringNetConfidence_le_two_rectangleLogScale {n N : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hα : 0 < α) (hα₁ : α ≤ 1) :
    coveringNetConfidence n N α ≤ 2 * rectangleLogScale n N α := by
  let x := Real.exp 1 * (n : ℝ) * (N : ℝ) / α
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < x := by unfold x; positivity
  have hnx : (n : ℝ) ≤ x := by
    unfold x
    apply (le_div_iff₀ hα).mpr
    calc
      _ ≤ (n : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hα₁ hnR.le
      _ ≤ Real.exp 1 * (n : ℝ) := le_mul_of_one_le_left hnR.le (Real.one_le_exp_iff.mpr zero_le_one)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hNR
  have hEq : coveringNetConfidence n N α = rectangleLogScale n N α + Real.log (n : ℝ) := by
    unfold coveringNetConfidence rectangleLogScale
    push_cast
    change Real.log (Real.exp 1 * ((n : ℝ) * n) * (N : ℝ) / α) = Real.log x + Real.log (n : ℝ)
    rw [← Real.log_mul hx.ne' hnR.ne']
    congr 1
    unfold x
    ring
  rw [hEq]
  have hh : Real.log (n : ℝ) ≤ rectangleLogScale n N α := Real.log_le_log hnR hnx
  linarith only [hh]

private def coveringVarianceRadiusConstant (B K : ℝ) : ℝ :=
  4 * B * (1 + B) + 24 * Real.sqrt 128 * B * K

private def coveringSelfNormalizedOscillationConstant (B K : ℝ) : ℝ :=
  48 * (Real.sqrt 8 * K) + 2 * (4 * (1 + B)) * coveringVarianceRadiusConstant B K

private theorem coveringSelfNormalized_radii_le {N : ℝ → ℕ} {n : ℕ} {B K α ε : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N ε) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε)
    (hSmall : rectangleLogScale n (N ε) α / Real.sqrt (n : ℝ) ≤ 1) :
    let H := rectangleLogScale n (N ε) α
    let m := coveringOscillationScale N n α ε
    let s := H / Real.sqrt (n : ℝ)
    empiricalSecondMomentRadius B n (coveringNetConfidence n (N ε) α) +
        24 * (Real.sqrt 128 * B / Real.sqrt (n : ℝ) * K) * m ≤
        coveringVarianceRadiusConstant B K * (s + m) ∧
      coveringSelfNormalizedRadius n N B K α ε ≤
        coveringSelfNormalizedOscillationConstant B K * (s + m) := by
  let H := rectangleLogScale n (N ε) α
  let m := coveringOscillationScale N n α ε
  let D := Real.sqrt (n : ℝ)
  let s := H / D
  let u := coveringNetConfidence n (N ε) α
  let cW := 4 * (1 + B)
  let cV := 4 * B * (1 + B)
  let cD := 24 * Real.sqrt 128 * B * K
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD₁ : 1 ≤ D := Real.one_le_sqrt.mpr hnR
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hDsq : D ^ 2 = (n : ℝ) := Real.sq_sqrt (zero_le_one.trans hnR)
  have hH : 1 ≤ H := by
    have hh := copied_dimensionLog_le (k := 1) hn hN (by decide) hα
      (by simpa only [Nat.cast_one] using (one_le_div hα).mpr hα₁)
    exact (log_exp_mul_nat_ge_one hN).trans (by simpa only [one_mul] using hh)
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hHroot : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr hH
  have hHroot_le : Real.sqrt H ≤ H :=
    (Real.sqrt_le_left hH₀).mpr (by rw [pow_two]; exact le_mul_of_one_le_right hH₀ hH)
  have hu : 0 < u := coveringNetConfidence_pos hn hN hα hα₁
  have huH : u ≤ 2 * H := coveringNetConfidence_le_two_rectangleLogScale hn hN hα hα₁
  have huD : u / D ≤ 2 := by
    have h := div_le_div_of_nonneg_right huH hD.le
    rw [mul_div_assoc] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hSmall (by norm_num : (0 : ℝ) ≤ 2))
  have huSqrt : Real.sqrt u ≤ 2 * Real.sqrt H := by
    have h := Real.sqrt_le_sqrt huH
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (Real.sqrt_nonneg _))
  have hm : 0 ≤ m := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _))
    (mul_nonneg hε.le (Real.sqrt_nonneg _))
  have hs : 0 ≤ s := div_nonneg hH₀ hD.le
  have hcW : 0 ≤ cW := by unfold cW; positivity
  have hcV : 0 ≤ cV := by unfold cV; positivity
  have hcD : 0 ≤ cD := by unfold cD; positivity
  have hQ : ordinarySumRadius B n u ≤ cW * Real.sqrt H := by
    have hEq : ordinarySumRadius B n u = 2 * Real.sqrt u + 2 * B * (u / D) := by
      unfold ordinarySumRadius
      change (Real.sqrt u * (2 * D) + u * (2 * B)) / D = _
      field_simp [hD.ne']
      ring
    rw [hEq]
    unfold cW
    nlinarith only [huSqrt, mul_le_mul_of_nonneg_left huD hB,
      le_mul_of_one_le_right hB hHroot]
  have hR : empiricalSecondMomentRadius B n u ≤ cV * Real.sqrt H / D := by
    have hEq : empiricalSecondMomentRadius B n u =
        (2 * B * Real.sqrt u + 2 * B ^ 2 * (u / D)) / D := by
      change (Real.sqrt u * (2 * (B * D)) + u * (2 * B ^ 2)) / (n : ℝ) = _
      rw [← hDsq]
      field_simp [hD.ne']
      ring
    rw [hEq]
    apply div_le_div_of_nonneg_right _ hD.le
    unfold cV
    nlinarith only [mul_le_mul_of_nonneg_left huSqrt hB,
      mul_le_mul_of_nonneg_left huD (sq_nonneg B), le_mul_of_one_le_right (sq_nonneg B) hHroot]
  have hV : 24 * (Real.sqrt 128 * B / D * K) * m = cD * m / D := by unfold cD; ring
  have hR_s : empiricalSecondMomentRadius B n u ≤ cV * s := by
    refine hR.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHroot_le hcV) hD.le).trans_eq ?_)
    unfold s
    ring
  have hFloor : empiricalSecondMomentRadius B n u + 24 * (Real.sqrt 128 * B / D * K) * m ≤
      coveringVarianceRadiusConstant B K * (s + m) := by
    rw [hV]
    have hD' : cD * m / D ≤ cD * m := (div_le_iff₀ hD).mpr
      (le_mul_of_one_le_right (mul_nonneg hcD hm) hD₁)
    change _ ≤ (cV + cD) * (s + m)
    nlinarith only [hR_s, hD', mul_nonneg hcV hm, mul_nonneg hcD hs]
  refine ⟨hFloor, ?_⟩
  change 2 * (24 * (Real.sqrt 8 * K) * m) +
      2 * ordinarySumRadius B n u * (empiricalSecondMomentRadius B n u + 24 * (Real.sqrt 128 * B / D * K) * m) ≤
    _
  rw [hV]
  have hR₀ : 0 ≤ empiricalSecondMomentRadius B n u := by unfold empiricalSecondMomentRadius; positivity
  have hWV : ordinarySumRadius B n u * empiricalSecondMomentRadius B n u ≤ cW * cV * s := by
    refine (mul_le_mul hQ hR hR₀ (by positivity)).trans_eq ?_
    unfold s
    calc
      _ = cW * cV * (Real.sqrt H) ^ 2 / D := by ring
      _ = _ := by rw [Real.sq_sqrt hH₀]; ring
  have hWVosc : ordinarySumRadius B n u * (cD * m / D) ≤ cW * cD * m := by
    refine (mul_le_mul_of_nonneg_right hQ (by positivity)).trans ?_
    have hh : Real.sqrt H / D ≤ 1 := (div_le_div_of_nonneg_right hHroot_le hD.le).trans hSmall
    calc
      _ = (cW * cD * m) * (Real.sqrt H / D) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity)
  change _ ≤ (48 * (Real.sqrt 8 * K) + 2 * cW * (cV + cD)) * (s + m)
  nlinarith only [hWV, hWVosc, mul_nonneg (show 0 ≤ Real.sqrt 8 * K by positivity) hs,
    mul_nonneg (mul_nonneg hcW hcV) hm, mul_nonneg (mul_nonneg hcW hcD) hs]

def selfNormalizedCoveringConstant (B K : ℝ) : ℝ :=
  intrinsicUniversalConstant * B + 2 * (coveringSelfNormalizedOscillationConstant B K + 24) +
    6 * (Real.sqrt (2 / Real.pi))⁻¹ +
    (coveringVarianceRadiusConstant B K + 1) * (Real.sqrt (2 / Real.pi))⁻¹

private theorem selfNormalizedCoveringConstant_nonneg {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ selfNormalizedCoveringConstant B K := by
  have hUni := intrinsicUniversalConstant_pos.le
  unfold selfNormalizedCoveringConstant coveringSelfNormalizedOscillationConstant coveringVarianceRadiusConstant
  positivity

/-- The self-normalized part of Theorem 2.12 with the canonical covering number and printed rate. -/
theorem Observations.selfNormalized_covering_relative (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K α ε : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hε : 0 < ε) (A : ClosedRectangle d) (hα : 0 < α)
    (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : selfNormalizedCoveringConstant (B : ℝ) K * coordinateCoveringRelativeRate n
      (gaussianCoordinateCoveringNumber h.gaussianFactor) h.gaussianWidth α ε ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (selfNormalizedCoveringConstant (B : ℝ) K * coordinateCoveringRelativeRate n
        (gaussianCoordinateCoveringNumber h.gaussianFactor) h.gaussianWidth α ε) := by
  let N := gaussianCoordinateCoveringNumber h.gaussianFactor
  let H := rectangleLogScale n (N ε) α
  let m := coveringOscillationScale N n α ε
  let s := H / Real.sqrt (n : ℝ)
  let S := H * Real.sqrt (dimensionLog n) / Real.sqrt (n : ℝ)
  let w := tailAdjustedWidth h.gaussianWidth α
  let R := w * (S + m)
  let c₀ := Real.sqrt (2 / Real.pi)
  let c₁ := intrinsicUniversalConstant * (B : ℝ)
  let c₂ := coveringSelfNormalizedOscillationConstant (B : ℝ) K + 24
  let cV := coveringVarianceRadiusConstant (B : ℝ) K
  let cD := (cV + 1) * c₀⁻¹
  let C := selfNormalizedCoveringConstant (B : ℝ) K
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα₁ : α ≤ 1 := hTail.trans (show gaussianExitProbability h.gaussianTarget A ≤ 1 from measureReal_le_one)
  have hN₁ : 1 ≤ N ε := gaussianCoordinateCoveringNumber_pos _ h.dimension _
  have hH : 1 ≤ H := by
    refine (log_exp_mul_nat_ge_one hN₁).trans ?_
    simpa only [one_mul] using copied_dimensionLog_le (k := 1) hn hN₁ (by decide) hα
      (by simpa only [Nat.cast_one] using (one_le_div hα).mpr hα₁)
  have hS : s ≤ S := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hH) (Real.one_le_sqrt.mpr (log_exp_mul_nat_ge_one hn)))
    (Real.sqrt_nonneg _)
  have hs : 0 ≤ s := div_nonneg (zero_le_one.trans hH) (Real.sqrt_nonneg _)
  have hS₀ : 0 ≤ S := hs.trans hS
  have hm : 0 ≤ m := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.sqrt_nonneg _))
    (mul_nonneg hε.le (Real.sqrt_nonneg _))
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hWidth : c₀ ≤ w := by
    apply le_add_of_le_of_nonneg _ (Real.sqrt_nonneg _)
    exact sqrt_two_div_pi_le_gaussianMaximumMean h.dimension h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j])
  have hw : 0 ≤ w := hc₀.le.trans hWidth
  have hR : 0 ≤ R := mul_nonneg hw (add_nonneg hS₀ hm)
  have hc₁ : 0 ≤ c₁ := mul_nonneg intrinsicUniversalConstant_pos.le B.coe_nonneg
  have hc₂ : 0 ≤ c₂ := by
    unfold c₂ coveringSelfNormalizedOscillationConstant coveringVarianceRadiusConstant
    positivity
  have hcV : 0 ≤ cV := by unfold cV coveringVarianceRadiusConstant; positivity
  have hcD : 0 ≤ cD := mul_nonneg (by positivity) (inv_nonneg.mpr hc₀.le)
  have hC₁ : cD ≤ C := by
    change cD ≤ c₁ + 2 * c₂ + 6 * c₀⁻¹ + cD
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg hc₁ (mul_nonneg (by norm_num) hc₂))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr hc₀.le)))
  have hC₂ : c₁ + 2 * c₂ + 6 * c₀⁻¹ ≤ C := by
    change _ ≤ c₁ + 2 * c₂ + 6 * c₀⁻¹ + cD
    exact le_add_of_nonneg_right hcD
  have hControl {x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ S + m) : x ≤ c₀⁻¹ * R := by
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul hWidth hxs hx hw) (inv_nonneg.mpr hc₀.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul] at hh
    exact hh
  have hSmallFloor : (cV + 1) * (s + m) ≤ 1 / 8 := by
    calc
      _ ≤ (cV + 1) * (c₀⁻¹ * R) := mul_le_mul_of_nonneg_left
        (hControl (add_nonneg hs hm) (add_le_add_right hS m)) (by positivity)
      _ = cD * R := by unfold cD; ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right hC₁ hR
      _ ≤ _ := hSmall
  have hSmallS : s ≤ 1 := by
    calc
      s ≤ s + m := le_add_of_nonneg_right hm
      _ ≤ (cV + 1) * (s + m) := le_mul_of_one_le_left (add_nonneg hs hm) (by linarith only [hcV])
      _ ≤ 1 / 8 := hSmallFloor
      _ ≤ _ := by norm_num
  have hRadius := coveringSelfNormalized_radii_le hn hN₁ B.coe_nonneg hK.le hα hα₁ hε hSmallS
  have hFloor : empiricalSecondMomentRadius (B : ℝ) n (coveringNetConfidence n (N ε) α) +
      24 * (Real.sqrt 128 * (B : ℝ) / Real.sqrt (n : ℝ) * K) * m ≤ 1 / 2 := by
    refine hRadius.1.trans (((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (add_nonneg hs hm)).trans hSmallFloor).trans (by norm_num))
  have hEta : coveringSelfNormalizedRadius n N (B : ℝ) K α ε + 24 * m ≤ c₂ * (S + m) := by
    have hCO : 0 ≤ coveringSelfNormalizedOscillationConstant (B : ℝ) K := by
      unfold coveringSelfNormalizedOscillationConstant coveringVarianceRadiusConstant; positivity
    have lhs := hRadius.2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hS m) hCO)
    have rhs : 24 * m ≤ 24 * (S + m) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS₀) (by norm_num : (0 : ℝ) ≤ 24)
    change _ ≤ (coveringSelfNormalizedOscillationConstant (B : ℝ) K + 24) * (S + m)
    rw [add_mul]
    exact add_le_add lhs rhs
  have hInv : 1 / (n : ℝ) ^ 2 ≤ S := by
    have hSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hnR) hnR
    have hInv₁ := one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (n : ℝ))
      (((Real.sqrt_le_left (zero_le_one.trans hnR)).mpr hSq).trans hSq)
    have hInv₂ : 1 / Real.sqrt (n : ℝ) ≤ s :=
      div_le_div_of_nonneg_right hH (Real.sqrt_nonneg _)
    exact hInv₁.trans (hInv₂.trans hS)
  have hFailure : 5 * Real.exp (-1) / (n : ℝ) ^ 2 + Real.exp (-1) / (2 * (n : ℝ) ^ 2) ≤
      6 * (c₀⁻¹ * R) := by
    have hE : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hE₅ : 5 * Real.exp (-1) / (n : ℝ) ^ 2 ≤ 5 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 5))
        (sq_nonneg _)
    have hE₂ : Real.exp (-1) / (2 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
      rw [mul_comm (2 : ℝ), ← div_div]
      exact (div_le_self (by positivity) (by norm_num)).trans (div_le_div_of_nonneg_right hE (sq_nonneg _))
    calc
      _ ≤ 5 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := add_le_add hE₅ hE₂
      _ = 6 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hControl (by positivity) (hInv.trans (le_add_of_nonneg_right hm)))
        (by norm_num)
  have hCLT : intrinsicUniversalConstant *
      (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n)) ≤ c₁ * R := by
    calc
      _ = c₁ * (w * S) := by unfold c₁ w S H boundedRelativeRate; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) hw) hc₁
  have hShell : 2 * (coveringSelfNormalizedRadius n N (B : ℝ) K α ε + 24 * m) * w ≤
      2 * c₂ * R := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEta (by norm_num : (0 : ℝ) ≤ 2)) hw
    exact hh.trans_eq (by unfold R; ring)
  apply h.selfNormalized_covering_relative_of_radius hEnvelope hK hPsi hε A hα hTail hFloor hSmall
  let a := intrinsicUniversalConstant *
    (boundedRelativeRate n (N ε) (B : ℝ) h.gaussianWidth α * Real.sqrt (dimensionLog n))
  let b := 5 * Real.exp (-1) / (n : ℝ) ^ 2
  let b' := Real.exp (-1) / (2 * (n : ℝ) ^ 2)
  let c := 2 * (coveringSelfNormalizedRadius n N (B : ℝ) K α ε + 24 * m) * w
  change a + b + b' + c ≤ C * R
  calc
    _ = a + (b + b') + c := by rw [add_assoc a]
    _ ≤ c₁ * R + 6 * (c₀⁻¹ * R) + 2 * c₂ * R :=
      add_le_add (add_le_add hCLT hFailure) hShell
    _ = (c₁ + 2 * c₂ + 6 * c₀⁻¹) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hR

def polynomialSelfNormalizedCoveringConstant (B K A₀ v : ℝ) : ℝ :=
  selfNormalizedCoveringConstant B K *
    ((polynomialGaussianWidthConstant A₀ v + Real.sqrt 2) *
      (polynomialCoveringLogConstant A₀ v + polynomialCoveringOscillationConstant A₀ v))

/-- The self-normalized polynomial covering corollary with the dimension-free rectangle rate. -/
theorem Observations.selfNormalized_polynomialCovering_relative (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K A₀ v α : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hA₀ : 1 ≤ A₀) (hv : 0 ≤ v)
    (hPoly : ∀ t ∈ Ioc 0 1, (gaussianCoordinateCoveringNumber h.gaussianFactor t : ℝ) ≤ (A₀ / t) ^ v)
    (A : ClosedRectangle d) (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hSmall : polynomialSelfNormalizedCoveringConstant (B : ℝ) K A₀ v * polynomialCoveringRate n α ≤ 1 / 8) :
    |exitProbability μ (selfNormalizedSum X) A / gaussianExitProbability h.gaussianTarget A - 1| ≤
      16 * (polynomialSelfNormalizedCoveringConstant (B : ℝ) K A₀ v * polynomialCoveringRate n α) := by
  let N := gaussianCoordinateCoveringNumber h.gaussianFactor
  let ε := polynomialNetRadius n
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hε := polynomialNetRadius_mem_Ioc hn
  have hα₁ : α ≤ 1 := hTail.trans (show gaussianExitProbability h.gaussianTarget A ≤ 1 from measureReal_le_one)
  have hWidth := h.gaussianWidth_le_polynomialCover hA₀ (v := v) (fun t ht => by
    obtain ⟨S, hS, hCov⟩ := gaussianCoordinateCoveringNumber_cover h.gaussianFactor ht.1.le
    exact ⟨S, by rw [hS]; exact hPoly t ht, hCov⟩)
  have hRate := polynomialCovering_rate_le (gaussianCoordinateCoveringNumber_antitone h.gaussianFactor).measurable
    hn hA₀ hv hα hα₁ (fun t _ => gaussianCoordinateCoveringNumber_pos _ h.dimension t) hPoly
    (gaussianMaximumMean_nonneg _) hWidth
  have hScaled : selfNormalizedCoveringConstant (B : ℝ) K *
      coordinateCoveringRelativeRate n N h.gaussianWidth α ε ≤
      polynomialSelfNormalizedCoveringConstant (B : ℝ) K A₀ v * polynomialCoveringRate n α := by
    unfold polynomialSelfNormalizedCoveringConstant
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hRate (selfNormalizedCoveringConstant_nonneg B.coe_nonneg hK.le)
  exact (h.selfNormalized_covering_relative hEnvelope hK hPsi hε.1 A hα hTail
    (hScaled.trans hSmall)).trans (mul_le_mul_of_nonneg_left hScaled (by norm_num))

def polynomialSelfNormalizedCoveringMaximumConstant (B K A₀ v : ℝ) : ℝ :=
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  let D := |Real.log C| + 2
  polynomialSelfNormalizedCoveringConstant B K A₀ v * ((1 + Real.sqrt D) * (1 + D))

/-- The self-normalized polynomial covering bound for either maximum below `b`. -/
theorem Observations.selfNormalized_polynomialCovering_maximum_relative (h : Observations μ X) {B : ℝ≥0}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ (B : ℝ)) {K A₀ v b x : ℝ} (hK : 0 < K)
    (hPsi : CoveringPsiTwo h K) (hA₀ : 1 ≤ A₀) (hv : 0 ≤ v)
    (hPoly : ∀ t ∈ Ioc 0 1, (gaussianCoordinateCoveringNumber h.gaussianFactor t : ℝ) ≤ (A₀ / t) ^ v)
    (kind : MaximumKind) (hb : 0 ≤ b) (hxb : x ≤ b)
    (hSmall : polynomialSelfNormalizedCoveringMaximumConstant (B : ℝ) K A₀ v *
      polynomialCoveringMaximumRate n b ≤ 1 / 8) :
    |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      16 * (polynomialSelfNormalizedCoveringMaximumConstant (B : ℝ) K A₀ v *
        polynomialCoveringMaximumRate n b) := by
  let α := (gaussianReal 0 1).real (Ioi b)
  let C := polynomialSelfNormalizedCoveringConstant (B : ℝ) K A₀ v
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans h.sampleSize
  have hα : 0 < α := standardUpperTail_pos hb
  have hTail : α ≤ maximumExit kind h.gaussianTarget id x :=
    gaussianMaximumExit_ge_standardUpperTail h.dimension kind h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j]) hxb
  have hC : 0 ≤ C := by
    have hG := (polynomialGaussianWidthConstant_pos A₀ v).le
    have hLog := mul_nonneg hv (Real.log_nonneg hA₀)
    have hUni := selfNormalizedCoveringConstant_nonneg B.coe_nonneg hK.le
    unfold C polynomialSelfNormalizedCoveringConstant polynomialCoveringLogConstant polynomialCoveringOscillationConstant
    positivity
  have hScaled : C * polynomialCoveringRate n α ≤
      polynomialSelfNormalizedCoveringMaximumConstant (B : ℝ) K A₀ v * polynomialCoveringMaximumRate n b := by
    unfold polynomialSelfNormalizedCoveringMaximumConstant polynomialCoveringMaximumRate
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (polynomialCoveringRate_standardGaussianTail_le hn hb) hC
  exact (h.selfNormalized_polynomialCovering_relative hEnvelope hK hPsi hA₀ hv hPoly
    (kind.rectangle d x) hα hTail (hScaled.trans hSmall)).trans
    (mul_le_mul_of_nonneg_left hScaled (by norm_num))

end

end ModerateDeviations
