import ModerateDeviations.HeterogeneousOuterCutoff
import ModerateDeviations.HeterogeneousOuterRemainder
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor remainder along the outer-test rays

Appendix C.3 expands the normalized group scores at the vector of ones.
Only the linear scalar score increments occur in the second-order term.
The scalar score remainder is controlled along a separate, shorter ray.
-/

noncomputable section

namespace ModerateDeviations

open Set

private theorem ray_taylor_bound {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f y)
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 f y| ≤ C) :
    |f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2| ≤ C / 2 := by
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have hfOn : ContDiffOn ℝ 3 f s := fun y hy => (hf y hy).contDiffWithinAt
  have hwithin (m : ℕ) (hm : m ≤ 3) {y : ℝ} (hy : y ∈ s) :
      iteratedDerivWithin m f s y = iteratedDeriv m f y := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hs ((hf y hy).of_le (by exact_mod_cast hm)) hy]
  have hwithinBound (y : ℝ) (hy : y ∈ s) : ‖iteratedDerivWithin 3 f s y‖ ≤ C := by
    rw [hwithin 3 (by decide) hy, Real.norm_eq_abs]
    exact hC y hy
  have hTaylor := taylor_mean_remainder_bound (n := 2) (by norm_num : (0 : ℝ) ≤ 1)
    hfOn (right_mem_Icc.mpr zero_le_one) hwithinBound
  have hzero : (0 : ℝ) ∈ s := by simp [s]
  have heval : taylorWithinEval f 2 s 0 1 = f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2 := by
    change taylorWithinEval f (1 + 1) s 0 1 = _
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
      hwithin 2 (by decide) hzero, hwithin 1 (by decide) hzero, iteratedDeriv_one]
    norm_num [Nat.factorial, smul_eq_mul] <;> ring
  change ‖f 1 - taylorWithinEval f 2 s 0 1‖ ≤ _ at hTaylor
  rw [heval, Real.norm_eq_abs,
    show f 1 - (f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2) =
      f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2 by ring] at hTaylor
  norm_num [Nat.factorial] at hTaylor
  exact hTaylor

private theorem ray_difference_le {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f y)
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, |deriv f y| ≤ C) :
    |f 1 - f 0| ≤ C := by
  simpa only [Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun y hy => (hf y hy).hasDerivAt.hasDerivWithinAt)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hC y ⟨hy.1, hy.2.le⟩)

/-- The difference of the two ray polynomials is exactly the mixed
quadratic correction plus the quadratic term in the second-order increment. -/
theorem outerRay_small_remainder_le {f g : ℝ → ℝ} {quadratic A E R D : ℝ}
    (hD : 0 ≤ D) (hclose : g 0 = f 1)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f y)
    (hg : ∀ y ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g y)
    (hThird : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 f y| ≤ 2 * D * (A + E) ^ 3)
    (hFirst : ∀ y ∈ Icc (0 : ℝ) 1, |deriv g y| ≤ D * R)
    (hMixed : |iteratedDeriv 2 f 0 - quadratic| ≤ D * (2 * A * E + E ^ 2)) :
    |g 1 - f 0 - deriv f 0 - quadratic / 2| ≤ D * (R + (A + E) ^ 3 + A * E + E ^ 2) := by
  have h₁ := ray_difference_le hg hFirst
  rw [hclose] at h₁
  have h₂ := ray_taylor_bound hf hThird
  have h₃ : |(iteratedDeriv 2 f 0 - quadratic) / 2| ≤ D * (2 * A * E + E ^ 2) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hMixed (by norm_num)
  calc
    _ = |(g 1 - f 1) + (f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2) +
        (iteratedDeriv 2 f 0 - quadratic) / 2| := by congr 1; ring
    _ ≤ |g 1 - f 1| + |f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2| +
        |(iteratedDeriv 2 f 0 - quadratic) / 2| :=
      (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ D * R + 2 * D * (A + E) ^ 3 / 2 + D * (2 * A * E + E ^ 2) / 2 :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ _ := by nlinarith only [mul_nonneg hD (sq_nonneg E)]

/-- Boundedness of the outer test controls the large-moment regime
without any differentiability along the displacement. -/
theorem outerRay_large_remainder_le {value base linear quadratic A E D : ℝ}
    (hD : 0 ≤ D) (hValue : |value| ≤ 1) (hBase : |base| ≤ 1)
    (hLinear : |linear| ≤ D * (A + E)) (hQuadratic : |quadratic| ≤ D * A ^ 2) :
    |value - base - linear - quadratic / 2| ≤ 2 + D * (A + E + A ^ 2) := by
  have hq : |quadratic / 2| ≤ D * A ^ 2 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hQuadratic (by norm_num)
  calc
    _ ≤ |value - base - linear| + |quadratic / 2| := abs_sub _ _
    _ ≤ |value - base| + |linear| + |quadratic / 2| := add_le_add_right (abs_sub _ _) _
    _ ≤ |value| + |base| + |linear| + |quadratic / 2| := by gcongr; exact abs_sub _ _
    _ ≤ 1 + 1 + D * (A + E) + D * A ^ 2 / 2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hD (sq_nonneg A)]

/-- Restricting a twice differentiable function to a ray evaluates its
second Fréchet derivative twice in the ray direction. -/
theorem iteratedDeriv_two_affine_ray
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {x : V} (hF : ContDiffAt ℝ 2 F x) (u : V) :
    iteratedDeriv 2 (fun t : ℝ => F (x + t • u)) 0 =
      iteratedFDeriv ℝ 2 F x (fun _ => u) := by
  let G : V → ℝ := fun v => F (x + v)
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hL (t : ℝ) : L t = t • u := rfl
  have hG : ContDiffAt ℝ 2 G 0 := by
    have hinner : ContDiffAt ℝ 2 (fun v : V => x + v) 0 :=
      contDiffAt_const.add contDiffAt_id
    have houter : ContDiffAt ℝ 2 F ((fun v : V => x + v) 0) := by simpa using hF
    exact houter.comp 0 hinner
  obtain ⟨s, hsOpen, hsZero, hsG⟩ := hG.contDiffOn' le_rfl (by simp)
  have hGs : ContDiffOn ℝ 2 G s := by simpa using hsG
  have hsL : L 0 ∈ s := by simpa only [map_zero] using hsZero
  have hsLopen : IsOpen (L ⁻¹' s) := hsOpen.preimage L.continuous
  have hG0 : ContDiffAt ℝ 2 G (L 0) := by simpa only [map_zero] using hG
  have hGL : ContDiffAt ℝ 2 (G ∘ L) 0 := hG0.comp 0 L.contDiff.contDiffAt
  have heq := L.iteratedFDerivWithin_comp_right hGs hsOpen.uniqueDiffOn
    hsLopen.uniqueDiffOn hsL (show (2 : ℕ) ≤ (2 : WithTop ℕ∞) by decide)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hsLopen.uniqueDiffOn hGL hsL,
    iteratedFDerivWithin_eq_iteratedFDeriv hsOpen.uniqueDiffOn
      (by simpa only [map_zero] using hG) hsL] at heq
  have hray : (fun t : ℝ => F (x + t • u)) = G ∘ L := by
    funext t
    simp [G, hL]
  rw [hray, iteratedDeriv_eq_iteratedFDeriv, heq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, one_smul, zero_smul]
  change iteratedFDeriv ℝ 2 (fun v => F (x + v)) 0 (fun _ => u) = _
  rw [iteratedFDeriv_comp_add_left, add_zero]

private def bilinearForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (u v : V) : ℝ := M ![u, v]

private theorem bilinearForm_add_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (u v w : V) :
    bilinearForm M (u + v) w = bilinearForm M u w + bilinearForm M v w := by
  have hu (z : V) : Function.update (![u,w] : Fin 2 → V) 0 z = ![z,w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [bilinearForm, hu] using M.map_update_add ![u,w] 0 u v

private theorem bilinearForm_add_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (u v w : V) :
    bilinearForm M u (v + w) = bilinearForm M u v + bilinearForm M u w := by
  have hu (z : V) : Function.update (![u,v] : Fin 2 → V) 1 z = ![u,z] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [bilinearForm, hu] using M.map_update_add ![u,v] 1 v w

private theorem bilinearForm_smul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (c : ℝ) (u v : V) :
    bilinearForm M (c • u) v = c * bilinearForm M u v := by
  have hu (z : V) : Function.update (![u,v] : Fin 2 → V) 0 z = ![z,v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [bilinearForm, hu, smul_eq_mul] using M.map_update_smul ![u,v] 0 c u

private theorem bilinearForm_smul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (c : ℝ) (u v : V) :
    bilinearForm M u (c • v) = c * bilinearForm M u v := by
  have hu (z : V) : Function.update (![u,v] : Fin 2 → V) 1 z = ![u,z] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [bilinearForm, hu, smul_eq_mul] using M.map_update_smul ![u,v] 1 c v

private theorem bilinearForm_diagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ) (u : V) :
    bilinearForm M u u = M (fun _ => u) := by
  unfold bilinearForm
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Polarization controls the difference of diagonal second derivatives.
It uses the derivative bound at the common base and applies even when
one of the directions is zero. -/
theorem outerRay_second_difference_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {x : V} {D : ℝ} (hF : ContDiffAt ℝ 2 F x) (hD : 0 ≤ D)
    (hdiag : ∀ w : V, |iteratedDeriv 2 (fun t : ℝ => F (x + t • w)) 0| ≤ D * ‖w‖ ^ 2)
    (u v : V) :
    |iteratedDeriv 2 (fun t : ℝ => F (x + t • (u + v))) 0 -
      iteratedDeriv 2 (fun t : ℝ => F (x + t • u)) 0| ≤
      D * (4 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2) := by
  let M := iteratedFDeriv ℝ 2 F x
  let P := bilinearForm M
  have haddL (a b c : V) : P (a + b) c = P a c + P b c := bilinearForm_add_left M a b c
  have haddR (a b c : V) : P a (b + c) = P a b + P a c := bilinearForm_add_right M a b c
  have hsmulL (a : ℝ) (b c : V) : P (a • b) c = a * P b c := bilinearForm_smul_left M a b c
  have hsmulR (a : ℝ) (b c : V) : P b (a • c) = a * P b c := bilinearForm_smul_right M a b c
  have hzeroL (w : V) : P 0 w = 0 := by simpa using hsmulL 0 0 w
  have hzeroR (w : V) : P w 0 = 0 := by simpa using hsmulR 0 w 0
  have hQ (w : V) : |P w w| ≤ D * ‖w‖ ^ 2 := by
    rw [show P w w = M (fun _ => w) from bilinearForm_diagonal M w,
      ← iteratedDeriv_two_affine_ray hF w]
    exact hdiag w
  have hcross : |P u v + P v u| ≤ 4 * D * ‖u‖ * ‖v‖ := by
    by_cases hu : u = 0
    · simp [hu, hzeroL, hzeroR]
    by_cases hv : v = 0
    · simp [hv, hzeroL, hzeroR]
    let a : V := ‖u‖⁻¹ • u
    let b : V := ‖v‖⁻¹ • v
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have ha : ‖a‖ = 1 := by simp [a, norm_smul, hnu, abs_of_nonneg (norm_nonneg u)]
    have hb : ‖b‖ = 1 := by simp [b, norm_smul, hnv, abs_of_nonneg (norm_nonneg v)]
    have hau : ‖u‖ • a = u := by simp [a, smul_smul, hnu]
    have hbv : ‖v‖ • b = v := by simp [b, smul_smul, hnv]
    have hQ₂ (w : V) (hw : ‖w‖ ≤ 2) : |P w w| ≤ 4 * D := by
      calc
        _ ≤ D * ‖w‖ ^ 2 := hQ w
        _ ≤ D * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg w) hw 2) hD
        _ = _ := by ring
    have hsum : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans_eq (by rw [ha, hb]; norm_num)
    have hsub : ‖a - b‖ ≤ 2 := (norm_sub_le a b).trans_eq (by rw [ha, hb]; norm_num)
    have hpol : 2 * (P a b + P b a) = P (a + b) (a + b) - P (a - b) (a - b) := by
      simp only [sub_eq_add_neg, ← neg_one_smul ℝ b, haddL, haddR, hsmulL, hsmulR]
      ring
    have hab : |P a b + P b a| ≤ 4 * D := by
      have h := (abs_sub (P (a + b) (a + b)) (P (a - b) (a - b))).trans
        (add_le_add (hQ₂ _ hsum) (hQ₂ _ hsub))
      rw [← hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith
    calc
      _ = ‖u‖ * ‖v‖ * |P a b + P b a| := by
        have heq : P u v + P v u = (‖u‖ * ‖v‖) * (P a b + P b a) := by
          have huv : P u v = ‖u‖ * (‖v‖ * P a b) := by
            rw [← hsmulR, ← hsmulL, hau, hbv]
          have hvu : P v u = ‖v‖ * (‖u‖ * P b a) := by
            rw [← hsmulR, ← hsmulL, hau, hbv]
          rw [huv, hvu]
          ring
        rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ ‖u‖ * ‖v‖ * (4 * D) :=
        mul_le_mul_of_nonneg_left hab (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      _ = _ := by ring
  rw [iteratedDeriv_two_affine_ray hF, iteratedDeriv_two_affine_ray hF,
    ← bilinearForm_diagonal M, ← bilinearForm_diagonal M]
  change |P (u + v) (u + v) - P u u| ≤ _
  calc
    _ = |(P u v + P v u) + P v v| := by rw [haddL, haddR, haddR]; congr 1; ring
    _ ≤ |P u v + P v u| + |P v v| := abs_add _ _
    _ ≤ 4 * D * ‖u‖ * ‖v‖ + D * ‖v‖ ^ 2 := add_le_add hcross (hQ v)
    _ = _ := by ring

/-- Data of the grouped outer test at the retained row configuration. -/
structure OuterTestParameters (ι κ : Type*) where
  scale : ℝ
  firstCenter : ι → ℝ
  secondCenter : κ → ℝ
  firstGain : ι → ℝ
  secondGain : κ → ℝ
  cutoff : ℝ → ℝ
  offset : ℝ
  firstCoefficient : ℝ
  secondCoefficient : ℝ

/-- The two-family outer test as a function of its positive score factors. -/
def outerTestValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : OuterTestParameters ι κ) (v : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  p.cutoff (outerCutoffArgument
    (groupedOuterRay p.scale p.firstCenter p.firstGain v.1 0)
    (groupedOuterRay p.scale p.secondCenter p.secondGain v.2 0)
    p.scale p.offset p.firstCoefficient p.secondCoefficient 0)

private theorem groupedOuterAt_contDiffAt {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Fintype ι] [Nonempty ι] {x : V} {m : WithTop ℕ∞}
    (v : V → ι → ℝ) (τ : ℝ) (center gain : ι → ℝ)
    (hv : ∀ j, ContDiffAt ℝ m (fun y => v y j) x)
    (hne : ∀ j, v x j ≠ 0) :
    ContDiffAt ℝ m (fun y => groupedOuterRay τ center gain (v y) 0 0) x := by
  let u : ι → V → ℝ := fun j y =>
    Real.exp ((center j + gain j * Real.log (v y j)) / τ)
  let N : V → ℝ := fun y => ∑ j, u j y
  have hu (j : ι) : ContDiffAt ℝ m (u j) x := by
    have hlog : ContDiffAt ℝ m (Real.log ∘ fun y => v y j) x :=
      (Real.contDiffAt_log.mpr (hne j)).comp x (hv j)
    exact Real.contDiff_exp.contDiffAt.comp x
      ((contDiffAt_const.add (contDiffAt_const.mul hlog)).div_const τ)
  have hN : ContDiffAt ℝ m N x := ContDiffAt.sum (fun j _ => hu j)
  have hNpos : 0 < N x := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog : ContDiffAt ℝ m (Real.log ∘ N) x :=
    (Real.contDiffAt_log.mpr hNpos.ne').comp x hN
  have h : ContDiffAt ℝ m (fun y => τ * Real.log (N y)) x := contDiffAt_const.mul hlog
  simpa [groupedOuterRay, outerLogRay, N, u, Pi.zero_apply] using h

private theorem outerTestValue_contDiffAt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (p : OuterTestParameters ι κ)
    {v : (ι → ℝ) × (κ → ℝ)} {m : WithTop ℕ∞} (hχ : ContDiff ℝ m p.cutoff)
    (hFirst : ∀ j, v.1 j ≠ 0) (hSecond : ∀ j, v.2 j ≠ 0) :
    ContDiffAt ℝ m (outerTestValue p) v := by
  have h₁ := groupedOuterAt_contDiffAt (m := m) Prod.fst p.scale p.firstCenter p.firstGain
    (fun j => ((contDiff_apply ℝ ℝ j).comp contDiff_fst).contDiffAt) hFirst
  have h₂ := groupedOuterAt_contDiffAt (m := m) Prod.snd p.scale p.secondCenter p.secondGain
    (fun j => ((contDiff_apply ℝ ℝ j).comp contDiff_snd).contDiffAt) hSecond
  exact hχ.contDiffAt.comp v (contDiffAt_const.add
    (((contDiffAt_const.mul h₁).add (contDiffAt_const.mul h₂)).div_const p.scale))

private theorem outerTestValue_ray_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : OuterTestParameters ι κ) (v w : (ι → ℝ) × (κ → ℝ)) :
    (fun t : ℝ => outerTestValue p (v + t • w)) = p.cutoff ∘ outerCutoffArgument
      (groupedOuterRay p.scale p.firstCenter p.firstGain v.1 w.1)
      (groupedOuterRay p.scale p.secondCenter p.secondGain v.2 w.2)
      p.scale p.offset p.firstCoefficient p.secondCoefficient := by
  funext t
  simp only [outerTestValue, Function.comp_apply, outerCutoffArgument, groupedOuterRay,
    outerLogRay, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero, mul_comm t]

/-- The common positive region for the two groups of score factors. -/
def OuterTestHalfPositive {ι κ : Type*} (v : (ι → ℝ) × (κ → ℝ)) : Prop :=
  (∀ j, 1 / 2 ≤ v.1 j) ∧ (∀ j, 1 / 2 ≤ v.2 j)

private theorem outerTestHalfPositive_ne {ι κ : Type*} {v : (ι → ℝ) × (κ → ℝ)}
    (hv : OuterTestHalfPositive v) : (∀ j, v.1 j ≠ 0) ∧ (∀ j, v.2 j ≠ 0) :=
  ⟨fun j => ne_of_gt (by linarith [hv.1 j]), fun j => ne_of_gt (by linarith [hv.2 j])⟩

set_option maxHeartbeats 1000000 in
/-- The concrete grouped cutoff has controlled first and higher
ray derivatives wherever the normalized score arguments stay above one half. -/
theorem outerTestValue_ray_deriv_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (p : OuterTestParameters ι κ)
    (v w : (ι → ℝ) × (κ → ℝ)) {x K₁ K₂ K₃ : ℝ}
    (hχ : ContDiff ℝ 3 p.cutoff) (hτ : 0 < p.scale) (hτ₁ : p.scale ≤ 1)
    (ha : |p.firstCoefficient| ≤ 1) (hb : |p.secondCoefficient| ≤ 2)
    (hgain : ∀ j, 0 ≤ p.firstGain j ∧ p.firstGain j ≤ 1)
    (hgain' : ∀ j, 0 ≤ p.secondGain j ∧ p.secondGain j ≤ 1)
    (hχ₁ : ∀ y, |deriv p.cutoff y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 p.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 p.cutoff y| ≤ K₃)
    (hPositive : OuterTestHalfPositive (v + x • w)) :
    let f := fun t : ℝ => outerTestValue p (v + t • w)
    let r := ‖w‖ / p.scale
    ContDiffAt ℝ 3 f x ∧ |deriv f x| ≤ 6 * K₁ * r ∧
      |iteratedDeriv 2 f x| ≤ (36 * K₂ + 36 * K₁) * r ^ 2 ∧
      |iteratedDeriv 3 f x| ≤ (216 * K₃ + 648 * K₂ + 336 * K₁) * r ^ 3 := by
  let f := fun t : ℝ => outerTestValue p (v + t • w)
  have h₁ (j : ι) : 1 / 2 ≤ v.1 j + w.1 j * x := by
    simpa only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm x] using hPositive.1 j
  have h₂ (j : κ) : 1 / 2 ≤ v.2 j + w.2 j * x := by
    simpa only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm x] using hPositive.2 j
  have hSlope₁ (j : ι) : |w.1 j| ≤ ‖w‖ :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.1 j : |w.1 j| ≤ ‖w.1‖).trans
      (norm_fst_le w)
  have hSlope₂ (j : κ) : |w.2 j| ≤ ‖w‖ :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.2 j : |w.2 j| ≤ ‖w.2‖).trans
      (norm_snd_le w)
  have hF := groupedOuterRay_deriv_bounds p.firstCenter p.firstGain v.1 w.1 hτ hτ₁
    (norm_nonneg w) (fun j => (hgain j).1) (fun j => (hgain j).2) hSlope₁ h₁
  have hG := groupedOuterRay_deriv_bounds p.secondCenter p.secondGain v.2 w.2 hτ hτ₁
    (norm_nonneg w) (fun j => (hgain' j).1) (fun j => (hgain' j).2) hSlope₂ h₂
  have hf : ContDiffAt ℝ 3 f x := by
    have hL : ContDiff ℝ 3 (fun t : ℝ => v + t • w) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hne := outerTestHalfPositive_ne hPositive
    change ContDiffAt ℝ 3 (outerTestValue p ∘ fun t : ℝ => v + t • w) x
    exact (outerTestValue_contDiffAt p hχ hne.1 hne.2).comp x hL.contDiffAt
  let GA := groupedOuterRay p.scale p.firstCenter p.firstGain v.1 w.1
  let GB := groupedOuterRay p.scale p.secondCenter p.secondGain v.2 w.2
  have hGA : ContDiffAt ℝ 3 GA x :=
    groupedOuterRay_contDiffAt _ _ _ _ _ (fun j => ne_of_gt (by linarith only [h₁ j]))
  have hGB : ContDiffAt ℝ 3 GB x :=
    groupedOuterRay_contDiffAt _ _ _ _ _ (fun j => ne_of_gt (by linarith only [h₂ j]))
  have hBounds := outerCutoffRay_deriv_bounds (offset := p.offset) hGA hGB
    hχ hτ (norm_nonneg w) ha hb hF hG hχ₁ hχ₂ hχ₃
  have heq : f = p.cutoff ∘ outerCutoffArgument GA GB
      p.scale p.offset p.firstCoefficient p.secondCoefficient := outerTestValue_ray_eq p v w
  refine ⟨hf, ?_⟩
  change |deriv f x| ≤ _ ∧ |iteratedDeriv 2 f x| ≤ _ ∧ |iteratedDeriv 3 f x| ≤ _
  rw [heq]
  exact hBounds

private theorem outerTestHalfPositive_one_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : (ι → ℝ) × (κ → ℝ)} (hw : ‖w‖ ≤ 1 / 2) :
    OuterTestHalfPositive ((1, 1) + w) := by
  constructor
  · intro j
    have h₁ := (norm_le_pi_norm w.1 j).trans ((norm_fst_le w).trans hw)
    rw [Real.norm_eq_abs] at h₁
    change 1 / 2 ≤ 1 + w.1 j
    linarith [(abs_le.mp h₁).1]
  · intro j
    have h₂ := (norm_le_pi_norm w.2 j).trans ((norm_snd_le w).trans hw)
    rw [Real.norm_eq_abs] at h₂
    change 1 / 2 ≤ 1 + w.2 j
    linarith [(abs_le.mp h₂).1]

set_option maxHeartbeats 1000000 in
/-- The pointwise outer Taylor remainder of Appendix C.3 from the
weighted scalar moment. The linear, quadratic, and leftover score
vectors may be constructed independently, subject to their norm bounds. -/
theorem outerTestValue_weighted_remainder_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (p : OuterTestParameters ι κ)
    (a e r : (ι → ℝ) × (κ → ℝ)) {q B U D K₁ K₂ K₃ : ℝ}
    (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hB : 0 ≤ B) (hU : 1 ≤ U) (hD : 1 ≤ D)
    (hτ : 0 < p.scale) (hτ₁ : p.scale ≤ 1)
    (ha : |p.firstCoefficient| ≤ 1) (hb : |p.secondCoefficient| ≤ 2)
    (hgain : ∀ j, 0 ≤ p.firstGain j ∧ p.firstGain j ≤ 1)
    (hgain' : ∀ j, 0 ≤ p.secondGain j ∧ p.secondGain j ≤ 1)
    (hχ : ContDiff ℝ 3 p.cutoff) (hχ₀ : ∀ y, |p.cutoff y| ≤ 1)
    (hχ₁ : ∀ y, |deriv p.cutoff y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 p.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 p.cutoff y| ≤ K₃)
    (hD₁ : 6 * K₁ / p.scale ≤ D)
    (hD₂ : (36 * K₂ + 36 * K₁) / p.scale ^ 2 ≤ D / 2)
    (hD₃ : (216 * K₃ + 648 * K₂ + 336 * K₁) / p.scale ^ 3 ≤ D)
    (hA : ‖a‖ ≤ U * B ^ (1 / q)) (hE : ‖e‖ ≤ U * B ^ (2 / q)) (hR : ‖r‖ ≤ 4 * U * B) :
    let v₀ : (ι → ℝ) × (κ → ℝ) := (1, 1)
    let f := fun t : ℝ => outerTestValue p (v₀ + t • (a + e))
    let g := fun t : ℝ => outerTestValue p (v₀ + (a + e) + t • r)
    let L := iteratedDeriv 2 (fun t : ℝ => outerTestValue p (v₀ + t • a)) 0
    |g 1 - f 0 - deriv f 0 - L / 2| ≤ 20480 * D * U ^ 3 * B := by
  let V := (ι → ℝ) × (κ → ℝ)
  let v₀ : V := (1, 1)
  let Φ := outerTestValue p
  let f := fun t : ℝ => Φ (v₀ + t • (a + e))
  let g := fun t : ℝ => Φ (v₀ + (a + e) + t • r)
  let L := iteratedDeriv 2 (fun t : ℝ => Φ (v₀ + t • a)) 0
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hLocal (v w : V) (x : ℝ) (hx : OuterTestHalfPositive (v + x • w)) :
      let F := fun t : ℝ => Φ (v + t • w)
      ContDiffAt ℝ 3 F x ∧ |deriv F x| ≤ D * ‖w‖ ∧
        |iteratedDeriv 2 F x| ≤ (D / 2) * ‖w‖ ^ 2 ∧ |iteratedDeriv 3 F x| ≤ D * ‖w‖ ^ 3 := by
    obtain ⟨hs, h₁, h₂, h₃⟩ := outerTestValue_ray_deriv_bounds p v w hχ hτ hτ₁ ha hb
      hgain hgain' hχ₁ hχ₂ hχ₃ hx
    refine ⟨hs, h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
    · calc
        _ = (6 * K₁ / p.scale) * ‖w‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD₁ (norm_nonneg w)
    · calc
        _ = ((36 * K₂ + 36 * K₁) / p.scale ^ 2) * ‖w‖ ^ 2 := by rw [div_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD₂ (sq_nonneg _)
    · calc
        _ = ((216 * K₃ + 648 * K₂ + 336 * K₁) / p.scale ^ 3) * ‖w‖ ^ 3 := by
          rw [div_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD₃ (pow_nonneg (norm_nonneg _) _)
  have hv₀ : OuterTestHalfPositive v₀ := by
    simpa only [v₀, add_zero] using outerTestHalfPositive_one_add (w := (0 : V)) (by simp)
  have hBase (w : V) : OuterTestHalfPositive (v₀ + (0 : ℝ) • w) := by simpa using hv₀
  have hΦ : ContDiffAt ℝ 2 Φ v₀ := by
    have hn := outerTestHalfPositive_ne hv₀
    exact outerTestValue_contDiffAt p (hχ.of_le (by decide)) hn.1 hn.2
  have hNormAE : ‖a + e‖ ≤ ‖a‖ + ‖e‖ := norm_add_le _ _
  have hDiag (w : V) : |iteratedDeriv 2 (fun t : ℝ => Φ (v₀ + t • w)) 0| ≤
      (D / 2) * ‖w‖ ^ 2 := (hLocal v₀ w 0 (hBase w)).2.2.1
  change |g 1 - f 0 - deriv f 0 - L / 2| ≤ _
  apply weighted_outerTaylor_error_le hq₂ hq₃ hB hU hD (norm_nonneg a) (norm_nonneg e) hA hE hR
  · intro hSmall
    let b := B ^ (1 / q)
    have hq : 0 < q := by linarith
    have hb₀ : 0 ≤ b := Real.rpow_nonneg hB _
    have hU₀ : 0 < U := by linarith
    have hUb : U * b ≤ 1 / 16 := by
      have h := (le_div_iff₀ (show 0 < 16 * U by positivity)).mp hSmall
      change b * (16 * U) ≤ _ at h
      nlinarith only [h]
    have hb₁ : b ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hU hb₀
      nlinarith only [h, hUb]
    have hEq : b ^ q = B := by
      dsimp [b]
      rw [← Real.rpow_mul hB, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hEq₂ : b ^ (2 : ℕ) = B ^ (2 / q) := by
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
      congr 1
      field_simp [hq.ne']
    have hb₂ : b ^ (2 : ℕ) ≤ b := by
      nlinarith only [mul_nonneg hb₀ (sub_nonneg.mpr hb₁)]
    have hB' : B ≤ b := by
      calc
        B = b ^ q := hEq.symm
        _ ≤ b ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hb₀ hb₁ (show (0 : ℝ) ≤ 1 by norm_num) (by linarith)
        _ = b := Real.rpow_one b
    have hNA : ‖a‖ ≤ U * b := hA
    have hNE : ‖e‖ ≤ U * b := by
      rw [← hEq₂] at hE
      exact hE.trans (mul_le_mul_of_nonneg_left hb₂ hU₀.le)
    have hNR : ‖r‖ ≤ 4 * (U * b) := by
      calc
        _ ≤ 4 * U * B := hR
        _ ≤ 4 * U * b := mul_le_mul_of_nonneg_left hB' (by positivity)
        _ = _ := by ring
    have hsmallNorm : ‖a + e‖ + ‖r‖ ≤ 1 / 2 := by
      linarith only [hNormAE, hNA, hNE, hNR, hUb]
    have hP₁ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : OuterTestHalfPositive (v₀ + x • (a + e)) := by
      apply outerTestHalfPositive_one_add
      calc
        _ = x * ‖a + e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
        _ ≤ ‖a + e‖ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hx.2 (norm_nonneg (a + e))
        _ ≤ 1 / 2 := le_of_add_le_of_nonneg_left hsmallNorm (norm_nonneg r)
    have hP₂ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : OuterTestHalfPositive (v₀ + (a + e) + x • r) := by
      rw [add_assoc]
      apply outerTestHalfPositive_one_add
      calc
        _ ≤ ‖a + e‖ + ‖x • r‖ := norm_add_le _ _
        _ ≤ ‖a + e‖ + ‖r‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
          exact add_le_add_left (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hx.2 (norm_nonneg r)) _
        _ ≤ 1 / 2 := hsmallNorm
    have hMixed : |iteratedDeriv 2 f 0 - L| ≤ D * (2 * ‖a‖ * ‖e‖ + ‖e‖ ^ 2) := by
      calc
        _ ≤ (D / 2) * (4 * ‖a‖ * ‖e‖ + ‖e‖ ^ 2) :=
          outerRay_second_difference_le hΦ (by positivity) hDiag a e
        _ ≤ _ := by nlinarith only [mul_nonneg hD₀ (sq_nonneg ‖e‖)]
    refine outerRay_small_remainder_le hD₀ (by simp [f, g])
      (fun x hx => (hLocal _ _ x (hP₁ x hx)).1)
      (fun x hx => ((hLocal _ _ x (hP₂ x hx)).1.differentiableAt (by decide)))
      (fun x hx => (hLocal _ _ x (hP₁ x hx)).2.2.2.trans ?_)
      (fun x hx => (hLocal _ _ x (hP₂ x hx)).2.1) hMixed
    calc
      _ ≤ D * (‖a‖ + ‖e‖) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNormAE 3) hD₀
      _ ≤ _ := by nlinarith only [mul_nonneg hD₀ (pow_nonneg (by positivity : 0 ≤ ‖a‖ + ‖e‖) 3)]
  · intro _
    have hlin := (hLocal v₀ (a + e) 0 (hBase (a + e))).2.1.trans
      (mul_le_mul_of_nonneg_left hNormAE hD₀)
    have hquad : |L| ≤ D * ‖a‖ ^ 2 := (hDiag a).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact outerRay_large_remainder_le hD₀ (hχ₀ _) (hχ₀ _) hlin hquad

end ModerateDeviations
