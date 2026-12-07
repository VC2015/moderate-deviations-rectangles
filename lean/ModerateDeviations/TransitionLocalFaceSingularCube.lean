import ModerateDeviations.TransitionLocalFaceSingularEndpoint
import ModerateDeviations.TransitionLocalFaceSingularTransfer

/-! Endpoint-relative mixed Gaussian threshold increments at arbitrary rank. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

/-- The third mixed difference of a function on threshold vectors. -/
def localFaceMixedCubeDifference {m : ℕ}
    (P : Vector m → ℝ) (b v w z : Vector m) : ℝ :=
  ((P (b + v + w + z) - P (b + v + w)) - (P (b + v + z) - P (b + v))) -
    ((P (b + w + z) - P (b + w)) - (P (b + z) - P b))

private theorem localFace_abs_sum_coordinate_mul_le {m : ℕ} (f : Fin m → ℝ) (w : Vector m) :
    |∑ j, f j * w j| ≤ (∑ j, |f j|) * ‖w‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j)
    (abs_nonneg _)

private theorem localFace_abs_cube_contraction_le {m : ℕ} (D : Fin m → Fin m → Fin m → ℝ)
    (v w z : Vector m) :
    |∑ j, (∑ k, (∑ l, D j k l * z l) * w k) * v j| ≤
      (∑ j, ∑ k, ∑ l, |D j k l|) * ‖v‖ * ‖w‖ * ‖z‖ := by
  have h₂ (j : Fin m) : |∑ k, (∑ l, D j k l * z l) * w k| ≤
      (∑ k, ∑ l, |D j k l|) * ‖z‖ * ‖w‖ := by
    refine (localFace_abs_sum_coordinate_mul_le _ w).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => localFace_abs_sum_coordinate_mul_le _ z)
  refine (localFace_abs_sum_coordinate_mul_le _ v).trans ?_
  calc
    _ ≤ (∑ j, (∑ k, ∑ l, |D j k l|) * ‖z‖ * ‖w‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun j _ => h₂ j)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

private theorem localFace_segment_stays_in_band {m : ℕ} (b q : Vector m) {a x t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hb : ∀ j, |b j - x| ≤ a) (hq : ∀ j, |q j - x| ≤ a) :
    ∀ j, |(b + t • (q - b)) j - x| ≤ a := by
  intro j
  have he : (b + t • (q - b)) j - x = (1 - t) * (b j - x) + t * (q j - x) := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ |(1 - t) * (b j - x)| + |t * (q j - x)| := abs_add_le _ _
    _ = (1 - t) * |b j - x| + t * |q j - x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    _ ≤ (1 - t) * a + t * a := add_le_add
      (mul_le_mul_of_nonneg_left (hb j) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hq j) ht.1)
    _ = _ := by ring

private theorem localFace_mixedCube_le_of_derivative_bounds {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b v w z : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1)
    {a₀ x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hReg : ∀ q : Vector m, (∀ j, |q j - x| ≤ a₀) →
      (∀ j, ResidualThresholdRegularity u q j) ∧ LocalFacePairResidualRegularity u q)
    (hGrad : ∀ q : Vector m, (∀ j, |q j - x| ≤ a₀) →
      (∑ j, |gaussianThresholdFirst u q j|) ≤ A * gaussianFaceExit u q)
    (hThird : ∀ q : Vector m, (∀ j, |q j - x| ≤ a₀) →
      (∑ j, ∑ k, ∑ l, |localFaceThirdDerivative u q j k l|) ≤ B * gaussianFaceExit u q)
    (hBox : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ j, |(b + r • v + s • w + t • z) j - x| ≤ a₀) :
    |localFaceMixedCubeDifference (gaussianFaceExit u) b v w z| ≤
      B * gaussianFaceExit u b * Real.exp (A * (‖v‖ + ‖w‖ + ‖z‖)) * ‖v‖ * ‖w‖ * ‖z‖ := by
  let P := gaussianFaceExit u
  let X (r s t : ℝ) := b + r • v + s • w + t • z
  let f (r s t : ℝ) := P (X r s t)
  let f₁ (r s t : ℝ) := -(∑ j, gaussianThresholdFirst u (X r s t) j * v j)
  let f₁₂ (r s t : ℝ) := -(∑ j, (∑ k, gaussianThresholdMixed u (X r s t) j k * w k) * v j)
  let f₁₂₃ (r s t : ℝ) := -(∑ j,
      (∑ k, (∑ l, localFaceThirdDerivative u (X r s t) j k l * z l) * w k) * v j)
  have hx₁ (s t : ℝ) : (fun r => X r s t) = fun r => X 0 s t + r • v := by
    funext r
    dsimp only [X]
    simp only [zero_smul, add_zero]
    abel
  have hx₂ (r t : ℝ) : (fun s => X r s t) = fun s => X r 0 t + s • w := by
    funext s
    dsimp only [X]
    simp only [zero_smul, add_zero]
    abel
  have hx₃ (r s : ℝ) : (fun t => X r s t) = fun t => X r s 0 + t • z := by
    funext t
    simp [X]
  have hf (r : ℝ) (hr : r ∈ Icc 0 1) (s : ℝ) (hs : s ∈ Icc 0 1)
      (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun k => f k s t) (f₁ r s t) r := by
    have hbEq : X 0 s t + r • v = X r s t := (congr_fun (hx₁ s t) r).symm
    have h := localFace_hasDerivAt_ray_translate P (X 0 s t) v r
      (by
        rw [hbEq]
        exact localFace_hasDerivAt_exit_ray u (X r s t) v hu (hReg _ (hBox r hr s hs t ht)).1)
    change HasDerivAt (fun k => P (X k s t)) _ r
    rw [show (fun k => P (X k s t)) = (fun k => P (X 0 s t + k • v)) from
      congrArg (fun y : ℝ → Vector m => P ∘ y) (hx₁ s t)]
    exact h
  have hf₁ (r : ℝ) (hr : r ∈ Icc 0 1) (s : ℝ) (hs : s ∈ Icc 0 1)
      (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun k => f₁ r k t) (f₁₂ r s t) s := by
    have hbEq : X r 0 t + s • w = X r s t := (congr_fun (hx₂ r t) s).symm
    have hTerm (j : Fin m) : HasDerivAt (fun k => gaussianThresholdFirst u (X r k t) j)
        (∑ l, gaussianThresholdMixed u (X r s t) j l * w l) s := by
      have h := localFace_hasDerivAt_ray_translate (fun q => gaussianThresholdFirst u q j) (X r 0 t) w s
        (by
          rw [hbEq]
          exact localFace_hasDerivAt_first_ray u (X r s t) w j hu (hReg _ (hBox r hr s hs t ht)).1)
      rw [show (fun k => gaussianThresholdFirst u (X r k t) j) =
          (fun k => gaussianThresholdFirst u (X r 0 t + k • w) j) from
        congrArg (fun y : ℝ → Vector m => (fun q => gaussianThresholdFirst u q j) ∘ y) (hx₂ r t)]
      exact h
    exact (HasDerivAt.sum (u := Finset.univ) (fun j _ => (hTerm j).mul_const (v j))).neg
  have hf₁₂ (r : ℝ) (hr : r ∈ Icc 0 1) (s : ℝ) (hs : s ∈ Icc 0 1)
      (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (f₁₂ r s) (f₁₂₃ r s t) t := by
    have hbEq : X r s 0 + t • z = X r s t := (congr_fun (hx₃ r s) t).symm
    have hTerm (j k : Fin m) : HasDerivAt (fun l => gaussianThresholdMixed u (X r s l) j k)
        (∑ l, localFaceThirdDerivative u (X r s t) j k l * z l) t := by
      have h := localFace_hasDerivAt_ray_translate (fun q => gaussianThresholdMixed u q j k) (X r s 0) z t
        (by
          rw [hbEq]
          exact localFace_hasDerivAt_hessian_ray u (X r s t) z j k hu
            (hReg _ (hBox r hr s hs t ht)).1 (hReg _ (hBox r hr s hs t ht)).2)
      rw [show (fun l => gaussianThresholdMixed u (X r s l) j k) =
          (fun l => gaussianThresholdMixed u (X r s 0 + l • z) j k) from
        congrArg (fun y : ℝ → Vector m => (fun q => gaussianThresholdMixed u q j k) ∘ y) (hx₃ r s)]
      exact h
    exact (HasDerivAt.sum (u := Finset.univ) (fun j _ =>
      ((HasDerivAt.sum (u := Finset.univ) (fun k _ => (hTerm j k).mul_const (w k))).mul_const (v j)))).neg
  have hz0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hBase : ∀ j, |b j - x| ≤ a₀ := by simpa [X] using hBox 0 hz0 0 hz0 0 hz0
  have hP (r : ℝ) (hr : r ∈ Icc 0 1) (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      P (X r s t) ≤ P b * Real.exp (A * (‖v‖ + ‖w‖ + ‖z‖)) := by
    let d := X r s t - b
    have hBand (y : ℝ) (hy : y ∈ Icc 0 1) :=
      localFace_segment_stays_in_band b (X r s t) hy hBase (hBox r hr s hs t ht)
    have hSeg := localFace_exit_le_mul_exp_of_segment u b d hu
      (fun y hy => (hReg _ (hBand y hy)).1) (fun y hy => hGrad _ (hBand y hy))
    have hEq : b + d = X r s t := by dsimp only [d]; abel
    rw [hEq] at hSeg
    have hd : d = r • v + s • w + t • z := by dsimp only [d,X]; abel
    have hNorm (a : ℝ) (ha : a ∈ Icc 0 1) (V : Vector m) : ‖a • V‖ ≤ ‖V‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ha.2
    have hN : ‖d‖ ≤ ‖v‖ + ‖w‖ + ‖z‖ := by
      rw [hd]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hNorm r hr v) (hNorm s hs w))) (hNorm t ht z))
    exact hSeg.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN hA)) measureReal_nonneg)
  have hBound (r : ℝ) (hr : r ∈ Icc 0 1) (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      |f₁₂₃ r s t| ≤
        B * P b * Real.exp (A * (‖v‖ + ‖w‖ + ‖z‖)) * ‖v‖ * ‖w‖ * ‖z‖ := by
    dsimp only [f₁₂₃]
    rw [abs_neg]
    refine (localFace_abs_cube_contraction_le (localFaceThirdDerivative u (X r s t)) v w z).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((hThird _ (hBox r hr s hs t ht)).trans
      (mul_le_mul_of_nonneg_left (hP r hr s hs t ht) hB)).trans_eq (by ring)
  simpa only [localFaceMixedCubeDifference, f, X, one_smul, zero_smul, add_zero] using
    localFace_unitCube_mixedDifference_le f f₁ f₁₂ f₁₂₃ hf hf₁ hf₁₂ hBound

/-- The endpoint-relative third mixed-difference bound in the local
threshold band holds for every unit Gaussian factor, including singular
covariance matrices. -/
theorem localFace_signedExit_mixedCube_le_singular {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m r : ℕ}
      (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ)
      (b v w z : Vector m) (x : ℝ),
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, ∀ γ ∈ Icc (0 : ℝ) 1,
        ∀ j, |(b + α • v + β • w + γ • z) j - x| ≤ c / 12 * x) →
      let u := fun j => s j • U (i j)
      |localFaceMixedCubeDifference (gaussianFaceExit u) b v w z| ≤
        C * gaussianFaceExit u b * (1 + x) ^ 3 *
          Real.exp (C * (1 + x) * (‖v‖ + ‖w‖ + ‖z‖)) * ‖v‖ * ‖w‖ * ‖z‖ := by
  obtain ⟨C, hC, hDeriv⟩ := localFace_relative_first_second_third ha hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d m r U i s b v w z x hU hs hi hGap hx hScale hBox u
  let T : Finset (Fin 8) := Finset.univ
  let y : Fin 8 → Vector m := ![b+v+w+z,b+v+w,b+v+z,b+v,b+w+z,b+w,b+z,b]
  let coeff : Fin 8 → ℝ := ![1,-1,-1,1,-1,1,1,-1]
  let M := C * (1 + x) ^ 3 * Real.exp (C * (1 + x) * (‖v‖ + ‖w‖ + ‖z‖)) * ‖v‖ * ‖w‖ * ‖z‖
  have hEq (P : Vector m → ℝ) : ∑ k ∈ T, coeff k * P (y k) =
      localFaceMixedCubeDifference P b v w z := by
    simp [T, coeff, y, Fin.sum_univ_succ, localFaceMixedCubeDifference]
    ring
  have hFull {n : ℕ} (V : Fin d → Vector (n + 1))
      (hOnto : Function.Surjective (fun g : Vector (n + 1) => fun j => faceDot (V j) g))
      (hUnit : ∀ j, vectorNormSq (V j) = 1)
      (hGapV : ∀ j l, j ≠ l → |faceDot (V j) (V l)| ≤ 1 - c) :
      let uV := fun j => s j • V (i j)
      |∑ k ∈ T, coeff k * gaussianFaceExit uV (y k)| ≤ M * gaussianFaceExit uV b := by
    intro uV
    rw [hEq]
    have hUV := (localFace_signed_unit_gap V i s hUnit hs hi hGapV).1
    have hr (q : Vector m) (hq : ∀ j, |q j - x| ≤ c / 12 * x) :
        (∀ j, ResidualThresholdRegularity uV q j) ∧ LocalFacePairResidualRegularity uV q := by
      have hqP (j : Fin m) : 0 < q j := by
        have hLower := (abs_le.mp (hq j)).1
        have hBound := mul_le_mul_of_nonneg_right hc₁ hx.le
        nlinarith only [hLower, hBound, hx]
      obtain ⟨hInterior, hWitness⟩ := localFace_coordinate_witnesses V i s q hOnto hs hi hqP
      exact ⟨actualFacet_residualThresholdRegularity uV q hInterior hWitness,
        localFace_signed_pairResidualRegularity V i s q hOnto hUnit hs hi hqP⟩
    refine (localFace_mixedCube_le_of_derivative_bounds uV b v w z hUV
      (show 0 ≤ C * (1 + x) by positivity) (show 0 ≤ C * (1 + x) ^ 3 by positivity)
      hr ?_ ?_ hBox).trans_eq ?_
    · intro q hq
      simpa only [mul_right_comm] using
        (hDeriv V i s q x hOnto hUnit hs hi hGapV hx hScale hq).1
    · intro q hq
      simpa only [mul_right_comm] using
        (hDeriv V i s q x hOnto hUnit hs hi hGapV hx hScale hq).2.2
    · dsimp only [M]
      ring
  have hSing := localFace_signedExit_finiteCombination_le_of_surjective T coeff y b M U i s hU hs hGap hFull
  change |∑ k ∈ T, coeff k * gaussianFaceExit u (y k)| ≤ M * gaussianFaceExit u b at hSing
  rw [hEq (gaussianFaceExit u)] at hSing
  exact hSing.trans_eq (by dsimp only [M]; ring)

end ModerateDeviations
