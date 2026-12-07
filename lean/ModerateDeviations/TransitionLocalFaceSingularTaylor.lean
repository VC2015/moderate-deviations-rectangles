import ModerateDeviations.TransitionLocalFaceSingularSquare
import Mathlib.Topology.Sequences

/-! A quadratic expansion of the signed exit on an affine segment at any Gaussian rank. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory Set
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLTArxivV1
open scoped BigOperators Topology

private theorem localFace_increment_le_of_derivative {f g : ℝ → ℝ} {t K : ℝ}
    (ht : 0 ≤ t) (h : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (g s) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) t, |g s| ≤ K) :
    |f t - f 0| ≤ K * t := by
  have hRange (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : r * t ∈ Icc 0 t :=
    ⟨mul_nonneg hr.1 ht, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 ht⟩
  have hD (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (s * t)) (g (r * t) * t) r :=
    (h _ (hRange r hr)).comp r (by simpa only [id_eq, one_mul] using (hasDerivAt_id r).mul_const t)
  have hBound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |g (r * t) * t| ≤ K * t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hK _ (hRange r hr)) ht
  simpa only [zero_mul, one_mul] using
    localFace_unitSegment_difference_le (fun s => f (s * t)) (fun s => g (s * t) * t) hD hBound

private theorem localFace_scalar_cubic_remainder_le {f f₁ f₂ f₃ : ℝ → ℝ} {K : ℝ}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (h₃ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |f₃ t| ≤ K) :
    ∀ t ∈ Icc (0 : ℝ) 1, |f t - f 0 - t * f₁ 0 - t ^ 2 * f₂ 0 / 2| ≤ K * t ^ 3 := by
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0 (left_mem_Icc.mpr zero_le_one))
  have hSecond (t : ℝ) (ht : t ∈ Icc 0 1) : |f₂ t - f₂ 0| ≤ K * t :=
    localFace_increment_le_of_derivative ht.1
      (fun s hs => h₃ s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs => hK s ⟨hs.1, hs.2.trans ht.2⟩)
  let g (t : ℝ) := f₁ t - t * f₂ 0
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g (f₂ t - f₂ 0) t := by
    simpa only [one_mul] using (h₂ t ht).sub ((hasDerivAt_id t).mul_const (f₂ 0))
  have hFirst (t : ℝ) (ht : t ∈ Icc 0 1) :
      |f₁ t - f₁ 0 - t * f₂ 0| ≤ K * t ^ 2 := by
    have h := localFace_increment_le_of_derivative ht.1
      (f := g) (g := fun s => f₂ s - f₂ 0) (K := K * t)
      (fun s hs => hg s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs =>
        (hSecond s ⟨hs.1, hs.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left hs.2 hK₀))
    convert h using 1
    · dsimp [g]
      congr 1
      ring
    · ring
  let k (t : ℝ) := f t - t * f₁ 0 - t ^ 2 * f₂ 0 / 2
  have hk (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt k (f₁ t - f₁ 0 - t * f₂ 0) t := by
    have h := ((h₁ t ht).sub ((hasDerivAt_id t).mul_const (f₁ 0))).sub
      (((hasDerivAt_id t).pow 2).mul_const (f₂ 0) |>.div_const 2)
    convert h using 1
    simp
    ring
  intro t ht
  have h := localFace_increment_le_of_derivative ht.1
    (f := k) (g := fun s => f₁ s - f₁ 0 - s * f₂ 0) (K := K * t ^ 2)
    (fun s hs => hk s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => (hFirst s ⟨hs.1, hs.2.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) hK₀))
  convert h using 1
  · dsimp [k]
    congr 1
    ring
  · ring

private theorem localFace_taylor_weighted_abs_sum {m : ℕ} (e : Fin m → ℝ) (v : Vector m) :
    |∑ j, e j * v j| ≤ (∑ j, |e j|) * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
    (abs_nonneg _)

private theorem localFace_taylor_abs_second {m : ℕ} (e : Fin m → Fin m → ℝ) (v : Vector m) :
    |∑ j, (∑ k, e j k * v k) * v j| ≤ (∑ j, ∑ k, |e j k|) * ‖v‖ ^ 2 := by
  refine (localFace_taylor_weighted_abs_sum _ v).trans ?_
  calc
    _ ≤ (∑ j, (∑ k, |e j k|) * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun j _ => localFace_taylor_weighted_abs_sum _ v))
        (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem localFace_taylor_abs_third {m : ℕ} (e : Fin m → Fin m → Fin m → ℝ) (v : Vector m) :
    |∑ j, (∑ k, (∑ l, e j k l * v l) * v k) * v j| ≤ (∑ j, ∑ k, ∑ l, |e j k l|) * ‖v‖ ^ 3 := by
  refine (localFace_taylor_weighted_abs_sum _ v).trans ?_
  calc
    _ ≤ (∑ j, (∑ k, ∑ l, |e j k l|) * ‖v‖ ^ 2) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun j _ => localFace_taylor_abs_second _ v))
        (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem localFace_positive_rank_taylor {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b v : Vector m) (hu : ∀ j, vectorNormSq (u j) = 1)
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hReg : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ j, ResidualThresholdRegularity u (b + t • v) j) ∧ LocalFacePairResidualRegularity u (b + t • v))
    (hFirst : ∀ t ∈ Icc (0 : ℝ) 1, (∑ j, |gaussianThresholdFirst u (b + t • v) j|) ≤
      A * gaussianFaceExit u (b + t • v))
    (hSecond : ∀ t ∈ Icc (0 : ℝ) 1, (∑ j, ∑ k, |gaussianThresholdMixed u (b + t • v) j k|) ≤
      B * gaussianFaceExit u (b + t • v))
    (hThird : ∀ t ∈ Icc (0 : ℝ) 1, (∑ j, ∑ k, ∑ l, |localFaceThirdDerivative u (b + t • v) j k l|) ≤
      C * gaussianFaceExit u (b + t • v)) :
    let p := gaussianFaceExit u b
    let L := -(∑ j, gaussianThresholdFirst u b j * v j)
    let Q := -(∑ j, (∑ k, gaussianThresholdMixed u b j k * v k) * v j)
    |L| ≤ A * p * ‖v‖ ∧ |Q| ≤ B * p * ‖v‖ ^ 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |gaussianFaceExit u (b + t • v) - p - t * L - t ^ 2 * Q / 2| ≤
          C * p * Real.exp (A * ‖v‖) * ‖v‖ ^ 3 * t ^ 3 := by
  intro p L Q
  let P := gaussianFaceExit u
  let x (t : ℝ) := b + t • v
  let f (t : ℝ) := P (x t)
  let f₁ (t : ℝ) := -(∑ j, gaussianThresholdFirst u (x t) j * v j)
  let f₂ (t : ℝ) := -(∑ j, (∑ k, gaussianThresholdMixed u (x t) j k * v k) * v j)
  let f₃ (t : ℝ) := -(∑ j, (∑ k, (∑ l, localFaceThirdDerivative u (x t) j k l * v l) * v k) * v j)
  have ht₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hF₁ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f (f₁ t) t :=
    localFace_hasDerivAt_ray_translate P b v t (localFace_hasDerivAt_exit_ray u (x t) v hu (hReg t ht).1)
  have hF₂ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f₁ (f₂ t) t := by
    have h (j : Fin m) : HasDerivAt (fun s => gaussianThresholdFirst u (x s) j)
        (∑ k, gaussianThresholdMixed u (x t) j k * v k) t :=
      localFace_hasDerivAt_ray_translate (fun y => gaussianThresholdFirst u y j) b v t
        (localFace_hasDerivAt_first_ray u (x t) v j hu (hReg t ht).1)
    exact (HasDerivAt.sum (u := Finset.univ) (fun j _ => (h j).mul_const (v j))).neg
  have hF₃ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f₂ (f₃ t) t := by
    have h (j k : Fin m) : HasDerivAt (fun s => gaussianThresholdMixed u (x s) j k)
        (∑ l, localFaceThirdDerivative u (x t) j k l * v l) t :=
      localFace_hasDerivAt_ray_translate (fun y => gaussianThresholdMixed u y j k) b v t
        (localFace_hasDerivAt_hessian_ray u (x t) v j k hu (hReg t ht).1 (hReg t ht).2)
    exact (HasDerivAt.sum (u := Finset.univ) (fun j _ =>
      ((HasDerivAt.sum (u := Finset.univ) (fun k _ => (h j k).mul_const (v k))).mul_const (v j)))).neg
  have hP (t : ℝ) (ht : t ∈ Icc 0 1) : P (x t) ≤ p * Real.exp (A * ‖v‖) := by
    have hParam (s : ℝ) (hs : s ∈ Icc 0 1) : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
    have hSeg := localFace_exit_le_mul_exp_of_segment u b (t • v) hu
      (fun s hs => by simpa only [smul_smul] using (hReg _ (hParam s hs)).1)
      (fun s hs => by simpa only [smul_smul] using hFirst _ (hParam s hs))
    refine hSeg.trans ?_
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hA
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hK (t : ℝ) (ht : t ∈ Icc 0 1) : |f₃ t| ≤ C * p * Real.exp (A * ‖v‖) * ‖v‖ ^ 3 := by
    dsimp only [f₃]
    rw [abs_neg]
    refine (localFace_taylor_abs_third (localFaceThirdDerivative u (x t)) v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact ((hThird t ht).trans (mul_le_mul_of_nonneg_left (hP t ht) hC)).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [L]
    rw [abs_neg]
    refine (localFace_taylor_weighted_abs_sum _ v).trans ?_
    exact mul_le_mul_of_nonneg_right (by simpa only [zero_smul, add_zero] using hFirst 0 ht₀) (norm_nonneg _)
  · dsimp only [Q]
    rw [abs_neg]
    refine (localFace_taylor_abs_second _ v).trans ?_
    exact mul_le_mul_of_nonneg_right (by simpa only [zero_smul, add_zero] using hSecond 0 ht₀) (sq_nonneg _)
  · simpa only [f, f₁, f₂, x, p, L, Q, zero_smul, add_zero] using
      localFace_scalar_cubic_remainder_le hF₁ hF₂ hF₃ hK

/-- The actual signed Gaussian exit has a one-sided quadratic expansion
with a cubic remainder throughout a threshold segment in the printed
band. Both coefficients and the remainder are bounded in units of the
base exit probability, including for singular Gaussian factors. -/
theorem localFace_signedExit_taylor_le_singular {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C > 0, ∀ {d m r : ℕ}
      (U : Fin d → Vector r) (i : Fin m → Fin d) (s : Fin m → ℝ)
      (b v : Vector m) (x : ℝ),
      (∀ j, vectorNormSq (U j) = 1) →
      (∀ j, |s j| = 1) → Function.Injective (fun j => (i j, s j)) →
      (∀ j l, j ≠ l → |faceDot (U j) (U l)| ≤ 1 - c) →
      0 < x → a * Real.log (Real.exp 1 * (d : ℝ)) ≤ x ^ 2 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j, |(b + t • v) j - x| ≤ c / 12 * x) →
      let P := gaussianFaceExit (fun j => s j • U (i j))
      ∃ L Q : ℝ,
        |L| ≤ C * (1 + x) * ‖v‖ * P b ∧
        |Q| ≤ C * (1 + x) ^ 2 * ‖v‖ ^ 2 * P b ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |P (b + t • v) - P b - t * L - t ^ 2 * Q / 2| ≤
            C * (1 + x) ^ 3 * Real.exp (C * (1 + x) * ‖v‖) * ‖v‖ ^ 3 * P b * t ^ 3 := by
  obtain ⟨C, hC, hDeriv⟩ := localFace_relative_first_second_third ha hc hc₁
  refine ⟨C, hC, ?_⟩
  intro d m r U i s b v x hU hs hi hGap hx hScale hBand P
  cases d with
  | zero =>
    have hm : m = 0 := by
      by_contra hn
      exact (i ⟨0, Nat.pos_of_ne_zero hn⟩).elim0
    subst m
    exact ⟨0, 0, by simp [P, gaussianFaceExit]⟩
  | succ d =>
    let A := C * (1 + x)
    let B := C * (1 + x) ^ 2
    let D := C * (1 + x) ^ 3
    let Lmax := A * ‖v‖
    let Qmax := B * ‖v‖ ^ 2
    let K := D * Real.exp (A * ‖v‖) * ‖v‖ ^ 3
    let p (N : ℕ) := 1 / ((N : ℝ) + 2)
    let V (N : ℕ) := logisticPaddedNormals U (p N)
    let u (N : ℕ) (j : Fin m) := s j • V N (i j)
    let PN (N : ℕ) := gaussianFaceExit (u N)
    let LN (N : ℕ) := -(∑ j, gaussianThresholdFirst (u N) b j * v j)
    let QN (N : ℕ) := -(∑ j, (∑ k, gaussianThresholdMixed (u N) b j k * v k) * v j)
    have hp₀ (N : ℕ) : 0 < p N := by dsimp only [p]; positivity
    have hp₁ (N : ℕ) : p N < 1 := by
      dsimp only [p]
      exact (div_lt_one (by positivity : 0 < (N : ℝ) + 2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hplim : Tendsto p atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [p, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    have hLim (q : Vector m) : Tendsto (fun N => PN N q) atTop (𝓝 (P q)) :=
      tendsto_localFace_signedExit_padded U i s q hU hs p hplim
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hPoly (N : ℕ) : |LN N| ≤ Lmax * PN N b ∧ |QN N| ≤ Qmax * PN N b ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          |PN N (b + t • v) - PN N b - t * LN N - t ^ 2 * QN N / 2| ≤ K * PN N b * t ^ 3 := by
      have hOnto := localFace_paddedNormals_surjective U (hp₀ N).ne'
      have hUnit := logisticPaddedNormals_unit U hU (hp₀ N).le (hp₁ N)
      have hGapN := localFace_paddedNormals_gap U (hp₀ N).le (hp₁ N) hGap
      have hu := (localFace_signed_unit_gap (V N) i s hUnit hs hi hGapN).1
      have hReg (t : ℝ) (ht : t ∈ Icc 0 1) :
          (∀ j, ResidualThresholdRegularity (u N) (b + t • v) j) ∧
             LocalFacePairResidualRegularity (u N) (b + t • v) := by
        have hPos (j : Fin m) : 0 < (b + t • v) j := by
          have hLower := (abs_le.mp (hBand t ht j)).1
          have hMul := mul_le_mul_of_nonneg_right hc₁ hx.le
          nlinarith only [hLower, hMul, hx]
        obtain ⟨hInterior, hWitness⟩ := localFace_coordinate_witnesses (V N) i s _ hOnto hs hi hPos
        exact ⟨actualFacet_residualThresholdRegularity _ _ hInterior hWitness,
          localFace_signed_pairResidualRegularity (V N) i s _ hOnto hUnit hs hi hPos⟩
      have hT (t : ℝ) (ht : t ∈ Icc 0 1) :=
        hDeriv (V N) i s (b + t • v) x hOnto hUnit hs hi hGapN hx hScale (hBand t ht)
      have hh := localFace_positive_rank_taylor (u N) b v hu hA hD hReg
        (fun t ht => by simpa only [A, mul_right_comm] using (hT t ht).1)
        (fun t ht => by simpa only [B, mul_right_comm] using (hT t ht).2.1)
        (fun t ht => by simpa only [D, mul_right_comm] using (hT t ht).2.2)
      refine ⟨hh.1.trans_eq (by dsimp only [Lmax, PN]; ring),
        hh.2.1.trans_eq (by dsimp only [Qmax, PN]; ring), ?_⟩
      intro t ht
      exact (hh.2.2 t ht).trans_eq (by dsimp only [K, PN]; ring)
    let box : Set (ℝ × ℝ) := Icc (-Lmax) Lmax ×ˢ Icc (-Qmax) Qmax
    have hCompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have hMem (N : ℕ) : (LN N, QN N) ∈ box := by
      have hP₁ : PN N b ≤ 1 := measureReal_le_one
      have hL := (hPoly N).1.trans (mul_le_of_le_one_right (by dsimp [Lmax]; positivity) hP₁)
      have hQ := (hPoly N).2.1.trans (mul_le_of_le_one_right (by dsimp [Qmax]; positivity) hP₁)
      exact ⟨abs_le.mp hL, abs_le.mp hQ⟩
    obtain ⟨pair, _, φ, hφ, hPair⟩ := hCompact.tendsto_subseq (x := fun N => (LN N, QN N)) hMem
    change Tendsto (fun N => (LN (φ N), QN (φ N))) atTop (𝓝 pair) at hPair
    have hL : Tendsto (fun N => LN (φ N)) atTop (𝓝 pair.1) :=
      (continuous_fst.continuousAt (x := pair)).tendsto.comp hPair
    have hQ : Tendsto (fun N => QN (φ N)) atTop (𝓝 pair.2) :=
      (continuous_snd.continuousAt (x := pair)).tendsto.comp hPair
    have hLim' (q : Vector m) : Tendsto (fun N => PN (φ N) q) atTop (𝓝 (P q)) :=
      (hLim q).comp hφ.tendsto_atTop
    refine ⟨pair.1, pair.2, ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto' hL.abs ((hLim' b).const_mul Lmax) (fun N => (hPoly (φ N)).1)
    · exact le_of_tendsto_of_tendsto' hQ.abs ((hLim' b).const_mul Qmax) (fun N => (hPoly (φ N)).2.1)
    · intro t ht
      have hErr := ((((hLim' (b + t • v)).sub (hLim' b)).sub (hL.const_mul t)).sub
        ((hQ.const_mul (t ^ 2)).div_const 2)).abs
      exact le_of_tendsto_of_tendsto' hErr (((hLim' b).const_mul K).mul_const (t ^ 3))
        (fun N => (hPoly (φ N)).2.2 t ht)

end ModerateDeviations
