import ModerateDeviations.TransitionTripleRidgeDensity
import ModerateDeviations.TransitionLocalFaceRidgeRegularity
import ModerateDeviations.TransitionLocalFace

/-! Applying the actual triple face bound to signed coordinate thresholds. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set Matrix RectangleCLT RectangleCLTArxivV1
open RectangleCLT.Companion.SignedSurface RectangleCLT.Companion.SplitV4
open scoped BigOperators InnerProductSpace Matrix

private theorem transitionTriple_signed_face_count {m d : ℕ}
    (i : Fin m → Fin d) (s : Fin m → ℝ)
    (hs : ∀ j, |s j| = 1) (hi : Function.Injective (fun j => (i j, s j))) :
    m ≤ 2 * d := by
  classical
  let f (j : Fin m) : Fin d × Bool := (i j, decide (s j = 1))
  have hS (j : Fin m) : s j = 1 ∨ s j = -1 :=
    abs_eq_abs.mp ((hs j).trans (abs_one (α := ℝ)).symm)
  have hf : Function.Injective f := by
    intro j l he
    have hI : i j = i l := congrArg Prod.fst he
    have hBool : decide (s j = 1) = decide (s l = 1) := congrArg Prod.snd he
    have hSign : s j = s l := by
      rcases hS j with hj | hj <;> rcases hS l with hl | hl
      · exact hj.trans hl.symm
      · norm_num [hj, hl] at hBool
      · norm_num [hj, hl] at hBool
      · exact hj.trans hl.symm
    exact hi (Prod.ext hI hSign)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, mul_comm] using h

private theorem transitionTriple_gap_of_pairGap {m r : ℕ}
    (u : Fin m → Vector r) {c : ℝ} (hGap : LocalFacePairGap u c)
    (F : IndependentNormalTriple u) {i j : Fin 3} (hij : i ≠ j) :
    faceDot (u (F.val i)) (u (F.val j)) ≤ 1 - c := by
  rcases hGap (F.val i) (F.val j) (F.injective.ne hij) with hOpp | hGap'
  · have h := (thresholdPair_sum_sub_ne_zero_of_independent (fun a => u (F.val a))
      F.property i j hij).1
    exfalso
    apply h
    rw [hOpp]
    ext l
    exact add_neg_cancel _
  · exact (le_abs_self _).trans hGap'

/-- The ordered third face-density sum in the actual signed-coordinate
rectangle is controlled by its exit probability and the printed scale.
Positive definiteness enters through surjectivity of the unsigned factor. -/
theorem transitionTriple_signedDensity_sum_le_exit
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Fin m → ℝ)
      (b : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j - x| ≤ c / 12 * x) →
      let u := fun j => s j • U (i j)
      (∑ j, ∑ l, ∑ k, localFaceTripleDensity u b j l k) ≤ C * gaussianFaceExit u b * (1 + x) ^ 3 := by
  let C := (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * (c ^ 3 * a / 4)⁻¹ *
      (8 * Real.exp 2 / gaussianTailLowerConstant) +
    196608 * Real.exp 1 / transitionTripleSmallDetCutoff a c
  have hδ := transitionTripleSmallDetCutoff_pos ha hc
  have hTail := gaussianTailLowerConstant_pos
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b x hOnto hU hs hi hGap hx hScale hBand u
  by_cases hm : m = 0
  · subst m
    simp [gaussianFaceExit]
  have hm₀ : 0 < m := Nat.pos_of_ne_zero hm
  obtain ⟨hu, hPairGap⟩ := localFace_signed_unit_gap U i s hU hs hi hGap
  have hb (j : Fin m) : 0 < b j := by
    have hLB := (abs_le.mp (hBand j)).1
    have hMul := mul_le_mul_of_nonneg_right hc₁ hx.le
    nlinarith only [hLB, hMul, hx]
  have hReg := localFace_signed_pairResidualRegularity U i s b hOnto hU hs hi hb
  have hGap' (F : IndependentNormalTriple u) (j l : Fin 3) (hjl : j ≠ l) :=
    transitionTriple_gap_of_pairGap u hPairGap F hjl
  have hResult := transitionTriple_localFaceTripleDensity_sum_le_exit hm₀
    (transitionTriple_signed_face_count i s hs hi) u b hu hReg ha hc hc₁ hx hScale hBand hGap'
  refine hResult.trans_eq ?_
  have hSet : (thresholdPolyhedron u b)ᶜ = {g | ∃ j, b j < faceDot (u j) g} := by
    ext g
    simp [thresholdPolyhedron, not_le]
  rw [hSet]
  change C * (gaussianFaceExit u b * (1 + x) ^ 3) = _
  ring

end ModerateDeviations
