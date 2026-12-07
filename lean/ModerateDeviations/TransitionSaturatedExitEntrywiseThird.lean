import ModerateDeviations.TransitionSaturatedExitThirdTensor
import ModerateDeviations.TransitionSaturatedExitD3

/-! The absolute third-partial sum for the saturated Gaussian exit. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1 Set
open scoped BigOperators

noncomputable section

private theorem transition_sum_over_fin_two {α : Type*} [Fintype α] (f : α → α → ℝ) :
    (∑ p : Fin 2 → α, f (p 0) (p 1)) = ∑ a, ∑ b, f a b := by
  classical
  calc
    _ = ∑ z : α × α, f z.1 z.2 :=
      Fintype.sum_equiv (finTwoArrowEquiv α) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

private theorem transition_saturated_pi_single {m : ℕ} (i j : Fin m) :
    (Pi.single i 1 : Vector m) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j; simp
  · simp [h, Pi.single_eq_of_ne h]

open private transitionFaceExit_gradient transitionFaceExit_iteratedFDeriv_two_eval
  transitionFaceExit_iteratedFDeriv_three_eval from ModerateDeviations.TransitionSaturatedExitOuterNorm in
private theorem transition_faceExit_basis_sums {d m n : ℕ}
    (U : Fin d → Vector (n+1)) (i : Fin m → Fin d) (s : Vector m)
    (b : Vector m)
    (honto : Function.Surjective (fun g : Vector (n+1) => fun j => faceDot (U j) g))
    (hU : ∀ j, vectorNormSq (U j) = 1) (hs : ∀ j, |s j| = 1)
    (hi : Function.Injective (fun j => (i j, s j))) (hb : ∀ j, 0 < b j) :
    let u := fun j => s j • U (i j)
    let g := gaussianFaceExit u
    (∑ q : Fin 1 → Fin m, |iteratedFDeriv ℝ 1 g b (fun l => Pi.single (q l) 1)|) =
      (∑ j, |gaussianThresholdFirst u b j|) ∧
    (∑ q : Fin 2 → Fin m, |iteratedFDeriv ℝ 2 g b (fun l => Pi.single (q l) 1)|) =
      (∑ j, ∑ l, |gaussianThresholdMixed u b j l|) ∧
    (∑ q : Fin 3 → Fin m, |iteratedFDeriv ℝ 3 g b (fun l => Pi.single (q l) 1)|) =
      (∑ j, ∑ l, ∑ k, |localFaceThirdDerivative u b j l k|) := by
  classical
  intro u g
  let P : Set (Vector m) := {b | ∀ j, 0 < b j}
  have hP : IsOpen P := by
    simp only [P, setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))
  have hu (j) : vectorNormSq (u j) = 1 := by
    change vectorNormSq (s j • U (i j)) = 1
    simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change s j ^ 2 * vectorNormSq (U (i j)) = 1
    rw [hU, ← sq_abs, hs, one_pow, mul_one]
  have hReg (w : Vector m) (hw : w ∈ P) : ∀ j, ResidualThresholdRegularity u w j := by
    obtain ⟨hI, hW⟩ := localFace_coordinate_witnesses U i s w honto hs hi hw
    exact actualFacet_residualThresholdRegularity u w hI hW
  have hPair (w : Vector m) (hw : w ∈ P) : LocalFacePairResidualRegularity u w :=
    localFace_signed_pairResidualRegularity U i s w honto hU hs hi hw
  have hSmooth : ContDiffOn ℝ 3 g P := transitionGaussianFaceExit_contDiffOn_positive U i s honto hU hs hi
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∑ q : Fin 1 → Fin m, |gaussianThresholdFirst u b (q 0)| := by
        apply Finset.sum_congr rfl
        intro q _
        rw [iteratedFDeriv_one_apply, (transitionFaceExit_gradient u b hu (hReg b hb)).fderiv]
        simp [abs_neg, transition_saturated_pi_single, mul_ite]
      _ = _ := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ (fun _ => rfl)
  · calc
      _ = ∑ q : Fin 2 → Fin m, |gaussianThresholdMixed u b (q 1) (q 0)| := by
        apply Finset.sum_congr rfl
        intro q _
        rw [transitionFaceExit_iteratedFDeriv_two_eval u P hP hu hReg b hb]
        simp [transition_saturated_pi_single, mul_ite, ite_mul]
      _ = _ := by rw [transition_sum_over_fin_two (fun l j => |gaussianThresholdMixed u b j l|), Finset.sum_comm]
  · calc
      _ = ∑ q : Fin 3 → Fin m, |localFaceThirdDerivative u b (q 2) (q 1) (q 0)| := by
        apply Finset.sum_congr rfl
        intro q _
        rw [transitionFaceExit_iteratedFDeriv_three_eval u P hP hu hReg hPair hSmooth b hb]
        simp [transition_saturated_pi_single, mul_ite, ite_mul]
      _ = _ := by
        simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          show Equiv.swap (0 : Fin 3) 2 1 = 1 from rfl] using
          transition_sum_finThree (Equiv.swap (0 : Fin 3) 2)
            (fun j l k => |localFaceThirdDerivative u b j l k|)

/-- The absolute sum of the third partial derivatives of the saturated exit
obeys the same relative bound as the outer threshold exit. -/
theorem transitionSaturatedExit_relative_coordinateThird_of_band {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n+1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Function.Surjective (fun g : Vector (n+1) => fun j => faceDot (U j) g) →
      (∀ j, vectorNormSq (U j) = 1) → (∀ j, |s j| = 1) →
      Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ j, |b j| ≤ 2 * x) → (∀ j, 1/2 ≤ σ j) →
      (∀ v j, |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x) →
      let F := transitionSaturatedExit U i s r x b σ
      ∀ v, (∑ p : Fin 3 → Fin d ⊕ Fin d,
          |iteratedFDeriv ℝ 3 F v (transitionSaturatedInputBasis ∘ p)|) ≤
        C * (1+x)^3 * F v := by
  classical
  obtain ⟨A, hA, hLocal⟩ := localFace_relative_first_second_third ha hc hc₁
  obtain ⟨K₁, hK₁, hJets₁⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 0
  obtain ⟨K₂, hK₂, hJets₂⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 1
  obtain ⟨K₃, hK₃, hJets₃⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 2
  let K := 1 + 2*K₁ + 2*K₂ + 2*K₃
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hK₁,hK₂,hK₃]
  refine ⟨(K^3 + 3*K^2 + K)*A, mul_pos (by positivity) hA, ?_⟩
  intro d m n U i s b σ x honto hU hs hi hGap hx hScale hb hσ hBand F v
  let T := transitionSaturatedThreshold r x b σ i s
  let u := fun j => s j • U (i j)
  let g := gaussianFaceExit u
  let z := 1+x
  let P : Set (Vector m) := {b | ∀ j, 0 < b j}
  have hx₀ := zero_lt_one.trans_le hx
  have hz : 1 ≤ z := by dsimp only [z]; linarith only [hx]
  have hP : IsOpen P := by
    simp only [P, setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))
  have hMap (w) : T w ∈ P := by
    intro j
    have h := (abs_le.mp (hBand w j)).1
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    change 0 < transitionSaturatedThreshold r x b σ i s w j
    linarith only [h, hcx, hx₀]
  have hG : ContDiffOn ℝ 3 g P := transitionGaussianFaceExit_contDiffOn_positive U i s honto hU hs hi
  have hT : ContDiff ℝ 3 T := transitionSaturatedThreshold_contDiff hr.le hr' x b σ i s
  obtain ⟨hOuter₁, hOuter₂, hOuter₃⟩ := hLocal U i s (T v) x honto hU hs hi hGap hx₀ hScale (hBand v)
  obtain ⟨hBasis₁, hBasis₂, hBasis₃⟩ := transition_faceExit_basis_sums U i s (T v) honto hU hs hi (hMap v)
  let α := Fin d ⊕ Fin d
  let e : α → Vector d × Vector d := transitionSaturatedInputBasis
  let D₁ (p : α) := fderiv ℝ T v (e p)
  let D₂ (p q : α) := iteratedFDeriv ℝ 2 T v (![e p,e q])
  let D₃ (p : Fin 3 → α) := iteratedFDeriv ℝ 3 T v (e ∘ p)
  let L (k : ℕ) := iteratedFDeriv ℝ k g (T v)
  have hD₁ (j) : ∑ p : α, |D₁ p j| ≤ K := by
    have he : (∑ p : Fin 1 → α, |D₁ (p 0) j|) = ∑ p : α, |D₁ p j| :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun _ => rfl)
    rw [← he]
    have h := transitionSaturatedThreshold_coordinateJet_sum_le (k := 1) hr hr' x b σ i s v j
    have hK' : 2 * ‖iteratedFDeriv ℝ 1 T v‖ ≤ 2*K₁ :=
      mul_le_mul_of_nonneg_left (hJets₁ x b σ i s hx hb hσ hs v) (by norm_num)
    refine (show _ ≤ 2 * ‖iteratedFDeriv ℝ 1 T v‖ by simpa only
      [D₁, e, iteratedFDeriv_one_apply, Function.comp_apply] using h).trans (hK'.trans ?_)
    dsimp only [K]
    linarith only [hK₂, hK₃]
  have hD₂ (j) : (∑ p : Fin 2 → α, |D₂ (p 0) (p 1) j|) ≤ K := by
    have h := transitionSaturatedThreshold_coordinateJet_sum_le (k := 2) hr hr' x b σ i s v j
    have he (p : Fin 2 → α) : (![e (p 0),e (p 1)] : Fin 2 → Vector d × Vector d) = e ∘ p := by
      funext l
      fin_cases l <;> rfl
    simp only [D₂, he]
    exact h.trans ((mul_le_mul_of_nonneg_left (hJets₂ x b σ i s hx hb hσ hs v) (by norm_num)).trans
      (by dsimp only [K]; linarith only [hK₁, hK₃]))
  have hD₃ (j) : (∑ p : Fin 3 → α, |D₃ p j|) ≤ K :=
    (transitionSaturatedThreshold_coordinateJet_sum_le (k := 3) hr hr' x b σ i s v j).trans
      ((mul_le_mul_of_nonneg_left (hJets₃ x b σ i s hx hb hσ hs v) (by norm_num)).trans
        (by dsimp only [K]; linarith only [hK₁,hK₂]))
  have hF : 0 ≤ F v := measureReal_nonneg
  have hZ₂ : z^2 ≤ z^3 := pow_le_pow_right₀ hz (by decide)
  have hZ₁ : z ≤ z^3 := by simpa only [pow_one] using pow_le_pow_right₀ hz (show 1 ≤ 3 by decide)
  have hMain : (∑ p : Fin 3 → α, |L 3 (fun i => D₁ (p i))|) ≤ (A * F v * z^3) * K^3 := by
    refine (transition_multilinear_sum_abs_apply_le (L 3) (fun _ => D₁)
      (fun _ => K) (fun _ j => hD₁ j)).trans ?_
    rw [hBasis₃, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hOuter₃ (by positivity)
  have hLast : (∑ p : Fin 3 → α, |fderiv ℝ g (T v) (D₃ p)|) ≤ (A * F v * z^3) * K := by
    let L₁ (p : Fin 3 → α) := |fderiv ℝ g (T v) (D₃ p)|
    have he : (∑ p : Fin 1 → (Fin 3 → α), L₁ (p 0)) = ∑ p, L₁ p :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3 → α)) _ _ (fun _ => rfl)
    change (∑ p, L₁ p) ≤ _
    rw [← he]
    have h := transition_multilinear_sum_abs_apply_le (L 1) (fun _ => D₃)
      (fun _ => K) (fun _ j => hD₃ j)
    have hLe : (∑ p : Fin 1 → (Fin 3 → α), L₁ (p 0)) ≤
        (∑ j, |gaussianThresholdFirst u (T v) j|) * K := by
      change _ ≤ _ at h
      rw [hBasis₁, Fin.prod_univ_one] at h
      simpa only [L₁, L, iteratedFDeriv_one_apply] using h
    exact hLe.trans (mul_le_mul_of_nonneg_right (hOuter₁.trans
      (mul_le_mul_of_nonneg_left hZ₁ (by positivity))) (by positivity))
  have hMixed :
      (∑ p : Fin 3 → α, |L 2 (![D₂ (p 0) (p 1), D₁ (p 2)])|) ≤ (A * F v * z^3)*K^2 ∧
      (∑ p : Fin 3 → α, |L 2 (![D₁ (p 1), D₂ (p 0) (p 2)])|) ≤ (A * F v * z^3)*K^2 ∧
      (∑ p : Fin 3 → α, |L 2 (![D₁ (p 0), D₂ (p 1) (p 2)])|) ≤ (A * F v * z^3)*K^2 := by
    let H (q : Fin 2 → α) := D₂ (q 0) (q 1)
    have hCoeff : (∑ q : Fin 2 → Fin m, |L 2 (fun i => Pi.single (q i) 1)|) * (K*K) ≤
        A * F v * z^3 * K^2 := by
      rw [hBasis₂, pow_two]
      exact mul_le_mul_of_nonneg_right (hOuter₂.trans
        (mul_le_mul_of_nonneg_left hZ₂ (by positivity))) (by positivity)
    have hL := (transition_multilinear_pair_sum_abs_apply_le (L 2) H D₁ K K hD₂ hD₁).trans hCoeff
    have hR := (transition_multilinear_pair_sum_abs_apply_le (L 2) D₁ H K K hD₁ hD₂).trans hCoeff
    refine ⟨?_, ?_, ?_⟩
    · let π : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
      have he := transition_sum_finThree_pair π (fun a q => |L 2 (![H q, D₁ a])|)
      have hReindex :
          (∑ p : Fin 3 → α, |L 2 (![D₂ (p 0) (p 1), D₁ (p 2)])|) =
            ∑ a : α, ∑ q : Fin 2 → α, |L 2 (![H q, D₁ a])| := by
        simpa only [H, show π 0 = 2 from rfl, show π 1 = 0 from rfl,
          show π 2 = 1 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one] using he
      rw [hReindex, Finset.sum_comm]
      exact hL
    · have he := transition_sum_finThree_pair (Equiv.swap (0 : Fin 3) 1)
        (fun a q => |L 2 (![D₁ a, H q])|)
      have hReindex :
          (∑ p : Fin 3 → α, |L 2 (![D₁ (p 1), D₂ (p 0) (p 2)])|) =
            ∑ a : α, ∑ q : Fin 2 → α, |L 2 (![D₁ a, H q])| := by
        simpa only [H, Equiv.swap_apply_left, Equiv.swap_apply_right,
          show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl,
          Matrix.cons_val_zero, Matrix.cons_val_one] using he
      rw [hReindex]
      exact hR
    · have he := transition_sum_finThree_pair (Equiv.refl (Fin 3))
        (fun a q => |L 2 (![D₁ a, H q])|)
      have hReindex :
          (∑ p : Fin 3 → α, |L 2 (![D₁ (p 0), D₂ (p 1) (p 2)])|) =
            ∑ a : α, ∑ q : Fin 2 → α, |L 2 (![D₁ a, H q])| := by
        simpa only [H, Equiv.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he
      rw [hReindex]
      exact hR
  obtain ⟨hMixed₁, hMixed₂, hMixed₃⟩ := hMixed
  have hPoint (p : Fin 3 → α) :
      |iteratedFDeriv ℝ 3 F v (e ∘ p)| ≤
        |L 3 (fun i => D₁ (p i))| + |L 2 (![D₂ (p 0) (p 1), D₁ (p 2)])| +
        |L 2 (![D₁ (p 1), D₂ (p 0) (p 2)])| + |L 2 (![D₁ (p 0), D₂ (p 1) (p 2)])| +
        |fderiv ℝ g (T v) (D₃ p)| := by
    rw [show F = g ∘ T from rfl, transition_iteratedFDeriv_three_comp hP hG hT hMap]
    exact (abs_add_le _ _).trans (add_le_add_right
      ((abs_add_le _ _).trans (add_le_add_right
        ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)) _)
  refine (Finset.sum_le_sum (fun p _ => hPoint p)).trans ?_
  simp only [Finset.sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add (add_le_add hMain hMixed₁)
    hMixed₂) hMixed₃) hLast).trans_eq (by dsimp only [z]; ring)

end

end ModerateDeviations
