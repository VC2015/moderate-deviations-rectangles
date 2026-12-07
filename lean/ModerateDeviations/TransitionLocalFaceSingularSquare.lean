import ModerateDeviations.TransitionLocalFaceSingularEndpoint
import ModerateDeviations.TransitionLocalFaceSingularTransfer

/-! Relative first and second finite differences for singular Gaussian rectangles. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

/-- The second mixed difference of a function on threshold vectors. -/
def localFaceMixedSquareDifference {m : ℕ}
    (P : Vector m → ℝ) (b v w : Vector m) : ℝ :=
  (P (b + v + w) - P (b + v)) - (P (b + w) - P b)

private theorem localFace_square_norm_smul_le {m : ℕ} (v : Vector m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem localFace_square_contraction_le {m : ℕ}
    (H : Fin m → Fin m → ℝ) (v w : Vector m) :
    |∑ j, (∑ k, H j k * w k) * v j| ≤ (∑ j, ∑ k, |H j k|) * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ∑ j, |(∑ k, H j k * w k) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ((∑ k, |H j k|) * ‖w‖) * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _) (by positivity)
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w k) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

private theorem localFace_mixedSquare_le_of_derivative_bounds {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b v w : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1) {band x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hReg : ∀ q : Vector m, (∀ j, |q j - x| ≤ band) → ∀ j, ResidualThresholdRegularity u q j)
    (hGrad : ∀ q : Vector m, (∀ j, |q j - x| ≤ band) →
      (∑ j, |gaussianThresholdFirst u q j|) ≤ A * gaussianFaceExit u q)
    (hHess : ∀ q : Vector m, (∀ j, |q j - x| ≤ band) →
      (∑ j, ∑ k, |gaussianThresholdMixed u q j k|) ≤ B * gaussianFaceExit u q)
    (hBox : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ j, |(b + r • v + t • w) j - x| ≤ band) :
    |localFaceMixedSquareDifference (gaussianFaceExit u) b v w| ≤
      B * gaussianFaceExit u b * Real.exp (A * (‖v‖ + ‖w‖)) * ‖v‖ * ‖w‖ := by
  let P := gaussianFaceExit u
  let X (r t : ℝ) := b + r • v + t • w
  let f (r t : ℝ) := P (X r t)
  let f₁ (r t : ℝ) := -(∑ j, gaussianThresholdFirst u (X r t) j * v j)
  let f₁₂ (r t : ℝ) := -(∑ j, (∑ k, gaussianThresholdMixed u (X r t) j k * w k) * v j)
  have hf (r : ℝ) (hr : r ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun k => f k t) (f₁ r t) r := by
    have hX (k : ℝ) : b + t • w + k • v = X k t := by dsimp only [X]; abel
    have h := localFace_hasDerivAt_ray_translate P (b + t • w) v r
      (by rw [hX]; exact localFace_hasDerivAt_exit_ray u (X r t) v hu (hReg _ (hBox r hr t ht)))
    simpa only [f, f₁, hX] using h
  have hf₁ (r : ℝ) (hr : r ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (f₁ r) (f₁₂ r t) t := by
    have h (j : Fin m) : HasDerivAt (fun k => gaussianThresholdFirst u (X r k) j)
        (∑ l, gaussianThresholdMixed u (X r t) j l * w l) t :=
      localFace_hasDerivAt_ray_translate (fun q => gaussianThresholdFirst u q j) (b + r • v) w t
        (localFace_hasDerivAt_first_ray u (X r t) w j hu (hReg _ (hBox r hr t ht)))
    exact (HasDerivAt.sum (u := Finset.univ) (fun j _ => (h j).mul_const (v j))).neg
  have hBound (r : ℝ) (hr : r ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      |f₁₂ r t| ≤ B * P b * Real.exp (A * (‖v‖ + ‖w‖)) * ‖v‖ * ‖w‖ := by
    let d := r • v + t • w
    have hBand (l : ℝ) (hl : l ∈ Icc 0 1) : ∀ j, |(b + l • d) j - x| ≤ band := by
      have hEq : b + l • d = X (l * r) (l * t) := by
        dsimp only [d, X]
        rw [smul_add, smul_smul, smul_smul, add_assoc]
      have hI (a : ℝ) (ha : a ∈ Icc 0 1) : l * a ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hl.1 ha.1, mul_le_one₀ hl.2 ha.1 ha.2⟩
      rw [hEq]
      exact hBox _ (hI _ hr) _ (hI _ ht)
    have hP := localFace_exit_le_mul_exp_of_segment u b d hu
      (fun l hl => hReg _ (hBand l hl)) (fun l hl => hGrad _ (hBand l hl))
    change P (b + d) ≤ P b * Real.exp (A * ‖d‖) at hP
    have hEq : b + d = X r t := by dsimp only [d, X]; abel
    rw [hEq] at hP
    have hd : ‖d‖ ≤ ‖v‖ + ‖w‖ := (norm_add_le _ _).trans
      (add_le_add (localFace_square_norm_smul_le v hr) (localFace_square_norm_smul_le w ht))
    have hP' := hP.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hA)) measureReal_nonneg)
    dsimp only [f₁₂]
    rw [abs_neg]
    refine (localFace_square_contraction_le (gaussianThresholdMixed u (X r t)) v w).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((hHess _ (hBox r hr t ht)).trans (mul_le_mul_of_nonneg_left hP' hB)).trans_eq (by ring)
  simpa only [localFaceMixedSquareDifference, f, X, one_smul, zero_smul, add_zero] using
    localFace_unitSquare_mixedDifference_le f f₁ f₁₂ hf hf₁ hBound

/-- The first exponential comparison and the mixed second difference
hold in units of the exit probability at the same base point for
singular as well as nonsingular Gaussian factors. -/
theorem localFace_signedExit_firstSecond_le_singular {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m r : ℕ}
      (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ)
      (b v w : Vector m) (x : ℝ),
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x →
      (∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1,
        ∀ j, |(b + α • v + β • w) j - x| ≤ c / 12 * x) →
      let P := gaussianFaceExit (fun j => s j • U (i j))
      (P (b + v) ≤ P b * Real.exp (C * (1 + x) * ‖v‖)) ∧
      (|localFaceMixedSquareDifference P b v w| ≤
        C * P b * (1 + x) ^ 2 * Real.exp (C * (1 + x) * (‖v‖ + ‖w‖)) * ‖v‖ * ‖w‖) := by
  obtain ⟨C, hC, hDeriv⟩ := localFace_relative_first_second hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d m r U i s b v w x hU hs hi hGap hx hBox P
  let A := C * (1 + x)
  let B := C * (1 + x) ^ 2
  have hReg {n : ℕ} (V : Fin d → Vector (n + 1))
      (hOnto : Function.Surjective (fun g : Vector (n + 1) => fun j => faceDot (V j) g))
      (q : Vector m) (hq : ∀ j, |q j - x| ≤ c / 12 * x) :
      ∀ j, ResidualThresholdRegularity (fun l => s l • V (i l)) q j := by
    have hP (j : Fin m) : 0 < q j := by
      have hLower := (abs_le.mp (hq j)).1
      have hMul := mul_le_mul_of_nonneg_right hc₁ hx.le
      nlinarith only [hLower, hMul, hx]
    obtain ⟨hInterior, hWitness⟩ := localFace_coordinate_witnesses V i s q hOnto hs hi hP
    exact actualFacet_residualThresholdRegularity _ q hInterior hWitness
  constructor
  · have hFull {n : ℕ} (V : Fin d → Vector (n + 1))
        (hOnto : Function.Surjective (fun g : Vector (n + 1) => fun j => faceDot (V j) g))
        (hUnit : ∀ j, vectorNormSq (V j) = 1)
        (hGapV : ∀ j l, j ≠ l → |faceDot (V j) (V l)| ≤ 1 - c) :
        let P₀ := gaussianFaceExit (fun l => s l • V (i l))
        |∑ _k ∈ ({()} : Finset Unit), (1 : ℝ) * P₀ (b + v)| ≤ Real.exp (A * ‖v‖) * P₀ b := by
      intro P₀
      let u := fun j => s j • V (i j)
      have hUV := (localFace_signed_unit_gap V i s hUnit hs hi hGapV).1
      have hBand (t : ℝ) (ht : t ∈ Icc 0 1) : ∀ j, |(b + t • v) j - x| ≤ c / 12 * x := by
        simpa only [zero_smul, add_zero] using hBox t ht 0 (left_mem_Icc.mpr zero_le_one)
      have hComp := localFace_exit_le_mul_exp_of_segment u b v hUV
        (fun t ht => hReg V hOnto _ (hBand t ht))
        (fun t ht => by simpa only [A, mul_right_comm] using
          (hDeriv V i s (b + t • v) x hOnto hUnit hs hi hGapV hx (hBand t ht)).1)
      have hP : 0 ≤ P₀ (b + v) := measureReal_nonneg
      simpa only [Finset.sum_singleton, one_mul, abs_of_nonneg hP, mul_comm] using hComp
    have h := localFace_signedExit_finiteCombination_le_of_surjective ({()} : Finset Unit)
      (fun _ => 1) (fun _ => b + v) b (Real.exp (A * ‖v‖)) U i s hU hs hGap hFull
    change |∑ _k ∈ ({()} : Finset Unit), (1 : ℝ) * P (b + v)| ≤ Real.exp (A * ‖v‖) * P b at h
    have hP : 0 ≤ P (b + v) := measureReal_nonneg
    simpa only [Finset.sum_singleton, one_mul, abs_of_nonneg hP, mul_comm (Real.exp (A * ‖v‖))] using h
  · let coeff : Fin 4 → ℝ := ![1,-1,-1,1]
    let y : Fin 4 → Vector m := ![b+v+w,b+v,b+w,b]
    let M := B * Real.exp (A * (‖v‖ + ‖w‖)) * ‖v‖ * ‖w‖
    have hEq (Q : Vector m → ℝ) :
        (∑ k, coeff k * Q (y k)) = localFaceMixedSquareDifference Q b v w := by
      simp [coeff, y, Fin.sum_univ_succ, localFaceMixedSquareDifference]
      ring
    have hFull {n : ℕ} (V : Fin d → Vector (n + 1))
        (hOnto : Function.Surjective (fun g : Vector (n + 1) => fun j => faceDot (V j) g))
        (hUnit : ∀ j, vectorNormSq (V j) = 1)
        (hGapV : ∀ j l, j ≠ l → |faceDot (V j) (V l)| ≤ 1 - c) :
        let u := fun j => s j • V (i j)
        |∑ k, coeff k * gaussianFaceExit u (y k)| ≤ M * gaussianFaceExit u b := by
      intro u
      rw [hEq]
      have hUV := (localFace_signed_unit_gap V i s hUnit hs hi hGapV).1
      refine (localFace_mixedSquare_le_of_derivative_bounds u b v w hUV
        (show 0 ≤ A by dsimp [A]; positivity) (show 0 ≤ B by dsimp [B]; positivity)
        (hReg V hOnto) ?_ ?_ hBox).trans_eq ?_
      · intro q hq
        simpa only [A, mul_right_comm] using (hDeriv V i s q x hOnto hUnit hs hi hGapV hx hq).1
      · intro q hq
        simpa only [B, mul_right_comm] using (hDeriv V i s q x hOnto hUnit hs hi hGapV hx hq).2
      · dsimp only [M]
        ring
    have h := localFace_signedExit_finiteCombination_le_of_surjective Finset.univ coeff y b M U i s hU hs hGap hFull
    change |∑ k, coeff k * P (y k)| ≤ M * P b at h
    rw [hEq P] at h
    exact h.trans_eq (by dsimp only [M, B]; ring)

/-- The absolute first difference in the threshold band is bounded
relative to the base exit probability, including for singular factors. -/
theorem localFace_signedExit_firstDifference_le_singular {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m r : ℕ}
      (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ)
      (b v : Vector m) (x : ℝ),
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x →
      (∀ α ∈ Icc (0 : ℝ) 1, ∀ j, |(b + α • v) j - x| ≤ c / 12 * x) →
      let P := gaussianFaceExit (fun j => s j • U (i j))
      |P (b + v) - P b| ≤ P b * (Real.exp (C * (1 + x) * ‖v‖) - 1) := by
  obtain ⟨C, hC, hBound⟩ := localFace_signedExit_firstSecond_le_singular hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d m r U i s b v x hU hs hi hGap hx hBand P
  let E := Real.exp (C * (1 + x) * ‖v‖)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have h₁ : P (b + v) ≤ P b * E := by
    refine (hBound U i s b v 0 x hU hs hi hGap hx ?_).1
    intro t ht q _ j
    simpa only [smul_zero, add_zero] using hBand t ht j
  have h₂ : P b ≤ P (b + v) * E := by
    have hReverse := (hBound U i s (b + v) (-v) 0 x hU hs hi hGap hx ?_).1
    · simpa only [add_neg_cancel_right, norm_neg] using hReverse
    · intro t ht q _ j
      have he : b + v + t • (-v) + q • (0 : Vector m) = b + (1 - t) • v := by
        rw [smul_zero, add_zero, smul_neg, sub_smul, one_smul]
        abel
      rw [he]
      exact hBand (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ j
  have hP₀ : 0 ≤ P b := measureReal_nonneg
  have hUpper : P (b + v) - P b ≤ P b * (E - 1) := by
    rw [mul_sub, mul_one]
    exact sub_le_sub_right h₁ _
  have hLower : P b - P (b + v) ≤ P b * (E - 1) := by
    rcases le_total (P b) (P (b + v)) with h | h
    · exact (sub_nonpos.mpr h).trans (mul_nonneg hP₀ (sub_nonneg.mpr hE))
    · calc
        _ ≤ P (b + v) * (E - 1) := by
          rw [mul_sub, mul_one]
          exact sub_le_sub_right h₂ _
        _ ≤ P b * (E - 1) := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hE)
  exact abs_le.mpr ⟨by linarith only [hLower], hUpper⟩

end ModerateDeviations
