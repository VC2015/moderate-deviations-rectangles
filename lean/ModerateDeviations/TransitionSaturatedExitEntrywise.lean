import ModerateDeviations.TransitionSaturatedExitRelative

/-! Coordinatewise derivative estimates for the saturated Gaussian exit. -/

namespace ModerateDeviations

open Filter MeasureTheory Set RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

/-- The coordinate direction of a mean or a second moment. -/
def transitionSaturatedInputBasis {d : ℕ} : Fin d ⊕ Fin d → Vector d × Vector d
  | Sum.inl j => (Pi.single j 1, 0)
  | Sum.inr j => (0, Pi.single j 1)

private theorem transitionSaturatedInputBasis_norm_le {d : ℕ} (p : Fin d ⊕ Fin d) :
    ‖transitionSaturatedInputBasis p‖ ≤ 1 := by
  rcases p with j | j
  all_goals
    simp only [transitionSaturatedInputBasis, Prod.norm_def, norm_zero, max_le_iff]
    have h : ‖(Pi.single j (1 : ℝ) : Vector d)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro k
      by_cases hk : k = j
      · subst k; simp
      · simp [Pi.single_eq_of_ne hk]
    simp only [h, zero_le_one, and_self]

private theorem transitionSaturatedThreshold_coord_jet_zero {d m k : ℕ}
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (x : ℝ) (b σ : Vector m)
    (i : Fin m → Fin d) (s : Vector m) (v : Vector d × Vector d) (j : Fin m)
    (p : Fin k → Fin d ⊕ Fin d)
    (h₁ : ∃ l, p l ≠ Sum.inl (i j)) (h₂ : ∃ l, p l ≠ Sum.inr (i j)) :
    (iteratedFDeriv ℝ k (transitionSaturatedThreshold r x b σ i s) v
      (transitionSaturatedInputBasis ∘ p)) j = 0 := by
  let E := Vector d × Vector d
  let T := transitionSaturatedThreshold r x b σ i s
  let L₁ : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i j)).comp (ContinuousLinearMap.fst ℝ (Vector d) (Vector d))
  let L₂ : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i j)).comp (ContinuousLinearMap.snd ℝ (Vector d) (Vector d))
  let A (t : ℝ) := b j / σ j * transitionVarianceSaturation r (t / (1 + x))
  let B (t : ℝ) := -(s j / σ j) * transitionSaturation (r * x) t
  have hA : ContDiff ℝ k A := contDiff_const.mul
    ((transitionVarianceSaturation_contDiff hr.le hr').comp (contDiff_id.div_const _))
  have hB : ContDiff ℝ k B := contDiff_const.mul (transitionSaturation_contDiff _)
  have hT : (ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ) ∘ T = (A ∘ L₂) + (B ∘ L₁) := by
    funext w
    change (b j * transitionVarianceSaturation r (w.2 (i j) / (1 + x)) -
      s j * transitionSaturation (r * x) (w.1 (i j))) / σ j =
      b j / σ j * transitionVarianceSaturation r (w.2 (i j) / (1 + x)) +
        -(s j / σ j) * transitionSaturation (r * x) (w.1 (i j))
    ring
  have hTD : ContDiff ℝ k T := transitionSaturatedThreshold_contDiff hr.le hr' x b σ i s
  let w := transitionSaturatedInputBasis ∘ p
  change ((ContinuousLinearMap.proj j : Vector m →L[ℝ] ℝ).compContinuousMultilinearMap
    (iteratedFDeriv ℝ k T v)) w = 0
  rw [← (ContinuousLinearMap.proj j).iteratedFDeriv_comp_left hTD.contDiffAt
    (show (↑k : WithTop ℕ∞) ≤ (↑k : WithTop ℕ∞) from le_rfl), hT,
    iteratedFDeriv_add_apply (hA.comp L₂.contDiff).contDiffAt (hB.comp L₁.contDiff).contDiffAt,
    L₂.iteratedFDeriv_comp_right hA v le_rfl, L₁.iteratedFDeriv_comp_right hB v le_rfl]
  obtain ⟨l₁, hl₁⟩ := h₁
  obtain ⟨l₂, hl₂⟩ := h₂
  have hz₁ : L₁ (w l₁) = 0 := by
    cases hp : p l₁ with
    | inl z =>
      have hn : i j ≠ z := by
        intro h
        apply hl₁
        simp [hp, h]
      simpa [w, hp, L₁, transitionSaturatedInputBasis] using (Pi.single_eq_of_ne (f := fun _ : Fin d => ℝ) hn (1 : ℝ))
    | inr z =>
      change ((transitionSaturatedInputBasis (p l₁)).1) (i j) = 0
      rw [hp]
      rfl
  have hz₂ : L₂ (w l₂) = 0 := by
    cases hp : p l₂ with
    | inl z =>
      change ((transitionSaturatedInputBasis (p l₂)).2) (i j) = 0
      rw [hp]
      rfl
    | inr z =>
      have hn : i j ≠ z := by
        intro h
        apply hl₂
        simp [hp, h]
      simpa [w, hp, L₂, transitionSaturatedInputBasis] using (Pi.single_eq_of_ne (f := fun _ : Fin d => ℝ) hn (1 : ℝ))
  change (iteratedFDeriv ℝ k A (L₂ v)) (fun l => L₂ (w l)) +
    (iteratedFDeriv ℝ k B (L₁ v)) (fun l => L₁ (w l)) = 0
  rw [(iteratedFDeriv ℝ k A (L₂ v)).map_coord_zero l₂ hz₂,
    (iteratedFDeriv ℝ k B (L₁ v)).map_coord_zero l₁ hz₁, add_zero]

/-- Each threshold depends on two scalar coordinates, so its higher-order
partial derivative sum is controlled by twice its derivative operator norm. -/
theorem transitionSaturatedThreshold_coordinateJet_sum_le {d m k : ℕ}
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (x : ℝ) (b σ : Vector m)
    (i : Fin m → Fin d) (s : Vector m) (v : Vector d × Vector d) (j : Fin m) :
    (∑ p : Fin k → Fin d ⊕ Fin d, |(iteratedFDeriv ℝ k
      (transitionSaturatedThreshold r x b σ i s) v (transitionSaturatedInputBasis ∘ p)) j|) ≤
      2 * ‖iteratedFDeriv ℝ k (transitionSaturatedThreshold r x b σ i s) v‖ := by
  classical
  let H := iteratedFDeriv ℝ k (transitionSaturatedThreshold r x b σ i s) v
  let c₁ : Fin k → Fin d ⊕ Fin d := fun _ => Sum.inl (i j)
  let c₂ : Fin k → Fin d ⊕ Fin d := fun _ => Sum.inr (i j)
  calc
    _ ≤ ∑ p : Fin k → Fin d ⊕ Fin d,
        ((if p = c₁ then ‖H‖ else 0) + (if p = c₂ then ‖H‖ else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      have hP : |(H (transitionSaturatedInputBasis ∘ p)) j| ≤ ‖H‖ := by
        refine ((norm_le_pi_norm (H (transitionSaturatedInputBasis ∘ p)) j)).trans
          ((H.le_opNorm _).trans ?_)
        exact mul_le_of_le_one_right (norm_nonneg H)
          (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun l _ =>
            transitionSaturatedInputBasis_norm_le (p l)))
      by_cases h₁ : p = c₁
      · simp only [h₁, if_pos]
        exact (h₁ ▸ hP).trans (le_add_of_nonneg_right (show 0 ≤ (if c₁ = c₂ then ‖H‖ else 0) by split <;> positivity))
      by_cases h₂ : p = c₂
      · simp only [if_neg h₁, if_pos h₂, zero_add]
        exact hP
      have ha : ∃ l, p l ≠ Sum.inl (i j) := by
        exact not_forall.mp (fun hn => h₁ (funext hn))
      have hb : ∃ l, p l ≠ Sum.inr (i j) := by
        exact not_forall.mp (fun hn => h₂ (funext hn))
      rw [transitionSaturatedThreshold_coord_jet_zero hr hr' x b σ i s v j p ha hb]
      simp [h₁, h₂]
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

private theorem transition_iteratedFDeriv_two_comp {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ} {g : E → H} {x : E}
    (hf : ∀ᶠ y in nhds (g x), DifferentiableAt ℝ f y) (hg : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y)
    (hDf : DifferentiableAt ℝ (fderiv ℝ f) (g x))
    (hDg : DifferentiableAt ℝ (fderiv ℝ g) x) (w : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (f ∘ g) x w =
      iteratedFDeriv ℝ 2 f (g x) (fderiv ℝ g x ∘ w) +
        fderiv ℝ f (g x) (iteratedFDeriv ℝ 2 g x w) := by
  have hg₀ := hg.self_of_nhds
  have hgF := hg₀.hasFDerivAt
  have hCompose := ((hDf.hasFDerivAt).comp x hgF).clm_comp (hDg.hasFDerivAt)
  have hEq : fderiv ℝ (f ∘ g) =ᶠ[nhds x] (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg, hg₀.continuousAt.eventually hf] with y hgy hfy
    exact fderiv_comp y hfy hgy
  have hActual := hCompose.congr_of_eventuallyEq hEq
  rw [iteratedFDeriv_two_apply, hActual.fderiv, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, add_comm]

open private transitionFaceExit_gradient transitionFaceExit_iteratedFDeriv_two_eval
  from ModerateDeviations.TransitionSaturatedExitOuterNorm in
private theorem transitionSaturatedExit_coordinateHessian_le {d m n : ℕ}
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (U : Fin d → Vector (n+1)) (i : Fin m → Fin d) (s : Vector m)
    (b σ : Vector m) (x : ℝ)
    (honto : Function.Surjective (fun z : Vector (n+1) => fun j => faceDot (U j) z))
    (hU : ∀ j, vectorNormSq (U j) = 1) (hs : ∀ j, |s j| = 1)
    (hi : Function.Injective (fun j => (i j, s j)))
    (v : Vector d × Vector d)
    (ht : ∀ w j, 0 < transitionSaturatedThreshold r x b σ i s w j) :
    let T := transitionSaturatedThreshold r x b σ i s
    let F := transitionSaturatedExit U i s r x b σ
    let u := fun j => s j • U (i j)
    (∑ p : Fin 2 → Fin d ⊕ Fin d,
      |iteratedFDeriv ℝ 2 F v (transitionSaturatedInputBasis ∘ p)|) ≤
      (2 * ‖iteratedFDeriv ℝ 1 T v‖) ^ 2 * (∑ j, ∑ l, |gaussianThresholdMixed u (T v) j l|) +
        (2 * ‖iteratedFDeriv ℝ 2 T v‖) * (∑ j, |gaussianThresholdFirst u (T v) j|) := by
  classical
  intro T F u
  let P : Set (Vector m) := {b | ∀ j, 0 < b j}
  have hP : IsOpen P := by
    simp only [P, setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))
  have hAt : T v ∈ P := ht v
  have hReg (w : Vector m) (hw : w ∈ P) : ∀ j, ResidualThresholdRegularity u w j := by
    obtain ⟨hI, hW⟩ := localFace_coordinate_witnesses U i s w honto hs hi hw
    exact actualFacet_residualThresholdRegularity u w hI hW
  have hu (j) : vectorNormSq (u j) = 1 := by
    have hsq : s j ^ 2 = 1 := by rw [← sq_abs, hs j]; norm_num
    simp only [u, vectorNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hsq, one_mul]
    exact hU (i j)
  let g := gaussianFaceExit u
  have hG : ContDiffOn ℝ 3 g P := transitionGaussianFaceExit_contDiffOn_positive U i s honto hU hs hi
  have hDg : ContDiffOn ℝ 2 (fderiv ℝ g) P := by
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen hP).mp (show ContDiffOn ℝ (2+1) g P from hG)
    exact h.2.2
  have hcT : ContDiff ℝ 3 T := transitionSaturatedThreshold_contDiff hr.le hr' x b σ i s
  have hDT : DifferentiableAt ℝ (fderiv ℝ T) v :=
    (hcT.fderiv_right (m := 2) (by decide)).differentiable (by decide) v
  let α := Fin d ⊕ Fin d
  let D (a : α) (j : Fin m) := |(fderiv ℝ T v (transitionSaturatedInputBasis a)) j|
  let H (p : Fin 2 → α) (j : Fin m) :=
    |(iteratedFDeriv ℝ 2 T v (transitionSaturatedInputBasis ∘ p)) j|
  let A (j l : Fin m) := |gaussianThresholdMixed u (T v) j l|
  let B (j : Fin m) := |gaussianThresholdFirst u (T v) j|
  have hD (j) : ∑ a, D a j ≤ 2 * ‖iteratedFDeriv ℝ 1 T v‖ := by
    have h := transitionSaturatedThreshold_coordinateJet_sum_le (k := 1) hr hr' x b σ i s v j
    have hEq : (∑ p : Fin 1 → α, D (p 0) j) = ∑ a, D a j :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun _ => rfl)
    rw [← hEq]
    simpa only [D, iteratedFDeriv_one_apply, Function.comp_apply] using h
  have hH (j) : ∑ p, H p j ≤ 2 * ‖iteratedFDeriv ℝ 2 T v‖ :=
    transitionSaturatedThreshold_coordinateJet_sum_le hr hr' x b σ i s v j
  have hPoint (p : Fin 2 → α) :
      |iteratedFDeriv ℝ 2 F v (transitionSaturatedInputBasis ∘ p)| ≤
        (∑ j, ∑ l, A j l * D (p 0) l * D (p 1) j) + ∑ j, B j * H p j := by
    have hDiff : ∀ᶠ y in nhds (T v), DifferentiableAt ℝ g y := by
      filter_upwards [hP.mem_nhds hAt] with y hy
      exact (hG.differentiableOn (by decide) y hy).differentiableAt (hP.mem_nhds hy)
    rw [show F = g ∘ T from rfl, transition_iteratedFDeriv_two_comp hDiff
      (Filter.Eventually.of_forall (hcT.differentiable (by decide)))
      ((hDg.differentiableOn (by decide) (T v) hAt).differentiableAt (hP.mem_nhds hAt)) hDT,
      transitionFaceExit_iteratedFDeriv_two_eval u P hP hu hReg (T v) hAt,
      (transitionFaceExit_gradient u (T v) hu (hReg (T v) hAt)).fderiv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [abs_neg, Function.comp_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
      simp only [abs_mul, A, D, le_refl]
    · simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      simp only [abs_mul, B, H, le_refl]
  have hContract (j l : Fin m) : (∑ p : Fin 2 → α, A j l * D (p 0) l * D (p 1) j) =
      A j l * (∑ a, D a l) * (∑ a, D a j) := by
    calc
      _ = ∑ z : α × α, A j l * D z.1 l * D z.2 j :=
        Fintype.sum_equiv (finTwoArrowEquiv α) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine (Finset.sum_le_sum (fun p _ => hPoint p)).trans ?_
  rw [Finset.sum_add_distrib]
  have hSwap :
      (∑ p : Fin 2 → α, ∑ j, ∑ l, A j l * D (p 0) l * D (p 1) j) =
        ∑ j, ∑ l, ∑ p : Fin 2 → α, A j l * D (p 0) l * D (p 1) j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hSwap]
  apply add_le_add
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [hContract]
    have hNonneg (k) : 0 ≤ ∑ a, D a k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h := mul_le_mul (hD l) (hD j) (hNonneg j) (by positivity)
    calc
      _ = A j l * ((∑ a, D a l) * (∑ a, D a j)) := by ring
      _ ≤ _ := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_comm _ _)
  · rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hH j) (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- The absolute sum of the exact saturated exit Hessian entries obeys a
dimension-independent relative bound. -/
theorem transitionSaturatedExit_relative_coordinateHessian_of_band {c r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → (∀ j, |b j| ≤ 2 * x) → (∀ j, 1 / 2 ≤ σ j) →
      (∀ v j, |transitionSaturatedThreshold r x b σ i s v j - x| ≤ (c / 12) * x) →
      let F := transitionSaturatedExit U i s r x b σ
      ∀ v, (∑ p : Fin 2 → Fin d ⊕ Fin d,
          |iteratedFDeriv ℝ 2 F v (transitionSaturatedInputBasis ∘ p)|) ≤
        C * (1 + x) ^ 2 * F v := by
  obtain ⟨A, hA, hOuter⟩ := localFace_relative_first_second hc hc₁
  obtain ⟨C₁, hC₁, hD₁⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 0
  obtain ⟨C₂, hC₂, hD₂⟩ := transitionSaturatedThreshold_iteratedFDeriv_bound hr hr' 1
  refine ⟨((2 * C₁) ^ 2 + 2 * C₂ + 1) * A, mul_pos (by positivity) hA, ?_⟩
  intro d m n U i s b σ x honto hU hs hi hGap hx hb' hσ' hband F v
  let T := transitionSaturatedThreshold r x b σ i s
  let u := fun j => s j • U (i j)
  have hx₀ := zero_lt_one.trans_le hx
  have hpos (w j) : 0 < T w j := by
    have h := (abs_le.mp (hband w j)).1
    have hcx := mul_le_mul_of_nonneg_right hc₁ hx₀.le
    change 0 < transitionSaturatedThreshold r x b σ i s w j
    linarith only [h, hcx, hx₀]
  have h₁ : ‖iteratedFDeriv ℝ 1 T v‖ ≤ C₁ := hD₁ x b σ i s hx hb' hσ' hs v
  have h₂ : ‖iteratedFDeriv ℝ 2 T v‖ ≤ C₂ := hD₂ x b σ i s hx hb' hσ' hs v
  obtain ⟨hG, hH⟩ := hOuter U i s (T v) x honto hU hs hi hGap hx₀ (hband v)
  have hF : 0 ≤ F v := measureReal_nonneg
  have hz : 1 ≤ 1 + x := by linarith only [hx]
  refine (transitionSaturatedExit_coordinateHessian_le hr hr' U i s b σ x honto hU hs hi v hpos).trans ?_
  have hLeft : (2 * ‖iteratedFDeriv ℝ 1 T v‖) ^ 2 ≤ (2 * C₁) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₁ (by norm_num)) _
  calc
    _ ≤ (2 * C₁) ^ 2 * (A * F v * (1+x)^2) + (2 * C₂) * (A * F v * (1+x)) := by
      exact add_le_add (mul_le_mul hLeft hH (Finset.sum_nonneg (fun j _ =>
        Finset.sum_nonneg (fun l _ => abs_nonneg _))) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hG
          (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (by positivity))
    _ ≤ (2 * C₁) ^ 2 * (A * F v * (1+x)^2) + (2 * C₂) * (A * F v * (1+x)^2) :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by norm_num)) (by positivity))
        (by positivity)) _
    _ ≤ _ := by
      calc
        _ = ((2 * C₁) ^ 2 + 2 * C₂) * A * (1+x)^2 * F v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hA.le) (by positivity)) hF

/-- The entrywise Hessian estimate with a common radius for the base
threshold and standard-deviation perturbations. -/
theorem transitionSaturatedExit_relative_coordinateHessian {c r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hrc : r ≤ c / 192) :
    ∃ C > 0, ∀ {d m n : ℕ}
      (U : Fin d → Vector (n + 1)) (i : Fin m → Fin d) (s : Vector m)
      (b σ : Vector m) (x : ℝ),
      Function.Surjective (fun z : Vector (n + 1) => fun j => faceDot (U j) z) →
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      1 ≤ x → (∀ j, |b j - x| ≤ r * x) → (∀ j, |σ j - 1| ≤ r) →
      let F := transitionSaturatedExit U i s r x b σ
      ∀ v, (∑ p : Fin 2 → Fin d ⊕ Fin d,
          |iteratedFDeriv ℝ 2 F v (transitionSaturatedInputBasis ∘ p)|) ≤
        C * (1 + x) ^ 2 * F v := by
  have hr' : r < 1 / 2 := by linarith only [hrc, hc₁]
  obtain ⟨C, hC, hRel⟩ := transitionSaturatedExit_relative_coordinateHessian_of_band hc hc₁ hr hr'
  refine ⟨C, hC, ?_⟩
  intro d m n U i s b σ x honto hU hs hi hGap hx hb hσ
  have hx₀ := zero_lt_one.trans_le hx
  have hB (j : Fin m) : |b j| ≤ 2 * x := by
    have h := abs_le.mp (hb j)
    have hrx := mul_le_mul_of_nonneg_right hr'.le hx₀.le
    exact abs_le.mpr ⟨by linarith only [h.1, hrx, hx₀], by linarith only [h.2, hrx, hx₀]⟩
  have hS (j : Fin m) : (1 / 2 : ℝ) ≤ σ j := by linarith only [(abs_le.mp (hσ j)).1, hr']
  exact hRel U i s b σ x honto hU hs hi hGap hx hB hS
    (transitionSaturatedThreshold_mem_band hr hx₀ hc₁ hrc b σ i s hb hσ hs)

end

end ModerateDeviations
