import ModerateDeviations.HeterogeneousManyGroupFDeriv
import ModerateDeviations.HeterogeneousManyGroupRetainedTest

/-! The dimension-independent derivative bounds along score-factor rays. -/

noncomputable section

namespace ModerateDeviations

open ContinuousLinearMap
open scoped BigOperators

theorem manyGroupL3_nonnegative {C : Type*} [Fintype C] (z : C → ℝ) : 0 ≤ manyGroupL3 z :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem manyGroupL3_add_le {C : Type*} [Fintype C] (z w : C → ℝ) :
    manyGroupL3 (z + w) ≤ manyGroupL3 z + manyGroupL3 w := by
  exact Real.Lp_add_le Finset.univ z w (p := 3) (by norm_num)

theorem manyGroupL3_coord_abs_le {C : Type*} [Fintype C] (z : C → ℝ) (c : C) : |z c| ≤ manyGroupL3 z := by
  have h : |z c| ^ (3 : ℝ) ≤ ∑ i, |z i| ^ (3 : ℝ) :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg (z i)) _) (Finset.mem_univ c)
  calc
    _ = (|z c| ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul (abs_nonneg _), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h (by norm_num)

theorem norm_le_manyGroupL3 {C : Type*} [Fintype C] (z : C → ℝ) : ‖z‖ ≤ manyGroupL3 z := by
  apply (pi_norm_le_iff_of_nonneg (manyGroupL3_nonnegative z)).mpr
  intro c
  rw [Real.norm_eq_abs]
  exact manyGroupL3_coord_abs_le z c

private theorem manyGroupL3_le_const_mul_of_abs_le {C : Type*} [Fintype C] {v w : C → ℝ}
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ c, |v c| ≤ D * |w c|) :
    manyGroupL3 v ≤ D * manyGroupL3 w := by
  rw [← abs_of_nonneg hD, ← manyGroupL3_const_mul]
  unfold manyGroupL3
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _ (by norm_num)
  apply Finset.sum_le_sum
  intro c _
  rw [abs_mul, abs_of_nonneg hD]
  exact Real.rpow_le_rpow (abs_nonneg _) (h c) (by norm_num)

private theorem iteratedDeriv_pi_apply {C : Type*} [Fintype C] {f : ℝ → C → ℝ} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (c : C) :
    (iteratedDeriv k f x) c = iteratedDeriv k (fun t => f t c) x := by
  let P : (C → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have h := P.iteratedFDeriv_comp_left hf (i := k) le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  change P (iteratedFDeriv ℝ k f x (fun _ => 1)) = iteratedFDeriv ℝ k (P ∘ f) x (fun _ => 1)
  rw [h]
  rfl

/-- The actual outer smoother after taking the logarithm of each affine
score factor. -/
def manyGroupOuterLogRay {C : Type*} [Fintype C] (τ : ℝ) (center gain base slope : C → ℝ)
    (x : ℝ) : ℝ := manyGroupSmoothMaximum τ (fun c => outerLogRay (center c) (gain c) (base c) (slope c) x)

/-- The dimension-independent second-order coefficient for a block ray. -/
def manyGroupOuterRaySecondConstant : ℝ := 8 * (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) + 4

/-- The dimension-independent third-order coefficient for a block ray. -/
def manyGroupOuterRayThirdConstant : ℝ :=
  32 * betaCDFProductThirdConstant + 48 * (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) + 16

set_option maxHeartbeats 600000 in
/-- The first three derivatives of the actual beta-smoothed log-score ray
are bounded in the block `ℓ₃` norm on the half-positive region. -/
theorem manyGroupOuterLogRay_deriv_bounds {C : Type*} [Fintype C] [Nonempty C]
    (center gain base slope : C → ℝ) {τ x : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hg : ∀ c, 0 ≤ gain c ∧ gain c ≤ 1) (hbase : ∀ c, 1 / 2 ≤ base c + slope c * x) :
    let f := manyGroupOuterLogRay τ center gain base slope
    let d := manyGroupL3 slope
    ContDiffAt ℝ 3 f x ∧ |deriv f x| ≤ 2 * d ∧
      |iteratedDeriv 2 f x| ≤ manyGroupOuterRaySecondConstant * d ^ 2 / τ ∧
      |iteratedDeriv 3 f x| ≤ manyGroupOuterRayThirdConstant * d ^ 3 / τ ^ 2 := by
  intro f d
  let L (t : ℝ) (c : C) := outerLogRay (center c) (gain c) (base c) (slope c) t
  let F := manyGroupSmoothMaximum (C := C) τ
  let a := deriv L x
  let b := iteratedDeriv 2 L x
  let c := iteratedDeriv 3 L x
  let B := 2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2
  let D := betaCDFProductThirdConstant
  have hd : 0 ≤ d := manyGroupL3_nonnegative slope
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D, betaCDFProductThirdConstant]; positivity
  have hF : ContDiff ℝ 3 F := manyGroupSmoothMaximum_contDiff τ
  have hL : ContDiffAt ℝ 3 L x := contDiffAt_pi.mpr fun j => outerLogRay_contDiffAt
    (ne_of_gt (by linarith only [hbase j]))
  have hL₁ : ContDiffAt ℝ 1 L x := hL.of_le (by decide)
  have hL₂ : ContDiffAt ℝ 2 L x := hL.of_le (by decide)
  have hCoord (j : C) : |a j| ≤ 2 * |slope j| ∧ |b j| ≤ 4 * |slope j| ^ 2 ∧
      |c j| ≤ 16 * |slope j| ^ 3 := by
    have hA : a j = deriv (outerLogRay (center j) (gain j) (base j) (slope j)) x := by
      simpa only [a, L, iteratedDeriv_one] using iteratedDeriv_pi_apply (k := 1) hL₁ j
    have hB' := iteratedDeriv_pi_apply hL₂ j
    have hC' := iteratedDeriv_pi_apply hL j
    rw [hA, show b j = _ from hB', show c j = _ from hC']
    exact outerLogRay_deriv_bounds (hg j).1 (hg j).2 le_rfl (hbase j)
  have ha : manyGroupL3 a ≤ 2 * d := manyGroupL3_le_const_mul_of_abs_le (by norm_num) fun j => (hCoord j).1
  have hb : manyGroupL3 b ≤ 4 * d ^ 2 := by
    have hCoord₂ (j : C) : |b j| ≤ (4 * d) * |slope j| := by
      have hj : |slope j| ≤ d := manyGroupL3_coord_abs_le slope j
      exact (hCoord j).2.1.trans (by nlinarith only [mul_le_mul_of_nonneg_left hj (abs_nonneg (slope j))])
    have hh := manyGroupL3_le_const_mul_of_abs_le (by positivity : 0 ≤ 4 * d) hCoord₂
    exact hh.trans_eq (by change 4 * d * d = _; ring)
  have hc : manyGroupL3 c ≤ 16 * d ^ 3 := by
    have hCoord₃ (j : C) : |c j| ≤ (16 * d ^ 2) * |slope j| := by
      have hj : |slope j| ≤ d := manyGroupL3_coord_abs_le slope j
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hj 2) (abs_nonneg (slope j))
      exact (hCoord j).2.2.trans (by nlinarith only [hh])
    have hh := manyGroupL3_le_const_mul_of_abs_le (by positivity : 0 ≤ 16 * d ^ 2) hCoord₃
    exact hh.trans_eq (by change 16 * d ^ 2 * d = _; ring)
  have hA := (manyGroupSmoothMaximum_fderiv_apply_abs_le hτ (L x) a).trans ((norm_le_manyGroupL3 a).trans ha)
  have hC := (manyGroupSmoothMaximum_fderiv_apply_abs_le hτ (L x) c).trans ((norm_le_manyGroupL3 c).trans hc)
  have hF₁ := (hF.differentiable (by decide) (L x))
  have hLd : DifferentiableAt ℝ L x := hL₁.differentiableAt (by decide)
  have hD₁ : deriv (F ∘ L) x = fderiv ℝ F (L x) a := fderiv_comp_deriv x hF₁ hLd
  have ht₂ : (fun _ : Fin 2 => a) = ![a, a] := by funext i; fin_cases i <;> rfl
  have ht₃ : (fun _ : Fin 3 => a) = ![a, a, a] := by funext i; fin_cases i <;> rfl
  have hFa : |iteratedFDeriv ℝ 2 F (L x) ![a, a]| ≤ B / (τ / 2) * (2 * d) ^ 2 := by
    refine (manyGroupSmoothMaximum_iteratedFDeriv_two_abs_le (L x) a a hτ).trans ?_
    rw [← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (manyGroupL3_nonnegative _) ha _) (by positivity)
  have hFab : |iteratedFDeriv ℝ 2 F (L x) ![a, b]| ≤ B / (τ / 2) * ((2 * d) * (4 * d ^ 2)) := by
    refine (manyGroupSmoothMaximum_iteratedFDeriv_two_abs_le (L x) b a hτ).trans ?_
    rw [mul_comm (manyGroupL3 b)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (manyGroupL3_nonnegative _) (by positivity)) (by positivity)
  have hFba : |iteratedFDeriv ℝ 2 F (L x) ![b, a]| ≤ B / (τ / 2) * ((2 * d) * (4 * d ^ 2)) := by
    refine (manyGroupSmoothMaximum_iteratedFDeriv_two_abs_le (L x) a b hτ).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (manyGroupL3_nonnegative _) (by positivity)) (by positivity)
  have hFaaa : |iteratedFDeriv ℝ 3 F (L x) ![a, a, a]| ≤ D / (τ / 2) ^ 2 * (2 * d) ^ 3 := by
    refine (manyGroupSmoothMaximum_iteratedFDeriv_three_abs_le (L x) a a a hτ).trans ?_
    rw [show manyGroupL3 a * manyGroupL3 a * manyGroupL3 a = manyGroupL3 a ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (manyGroupL3_nonnegative _) ha _) (by positivity)
  have hDb := (manyGroupSmoothMaximum_fderiv_apply_abs_le hτ (L x) b).trans ((norm_le_manyGroupL3 b).trans hb)
  change ContDiffAt ℝ 3 (F ∘ L) x ∧ |deriv (F ∘ L) x| ≤ 2 * d ∧ _
  refine ⟨hF.contDiffAt.comp x hL, ?_, ?_, ?_⟩
  · rwa [← hD₁] at hA
  · change |iteratedDeriv 2 (F ∘ L) x| ≤ _
    rw [iteratedDeriv_vcomp_two (hF.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt hL₂, ht₂]
    refine (abs_add_le _ _).trans ((add_le_add hFa hDb).trans ?_)
    apply (le_div_iff₀ hτ).mpr
    have hEq : (B / (τ / 2) * (2 * d) ^ 2 + 4 * d ^ 2) * τ = 8 * B * d ^ 2 + 4 * d ^ 2 * τ := by
      field_simp [hτ.ne']
      ring
    rw [hEq, manyGroupOuterRaySecondConstant]
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left hτ₁ (show 0 ≤ 4 * d ^ 2 by positivity)]
  · change |iteratedDeriv 3 (F ∘ L) x| ≤ _
    rw [iteratedDeriv_vcomp_three hF.contDiffAt hL, ht₃, nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    let A := iteratedFDeriv ℝ 3 F (L x) ![a, a, a]
    let U := iteratedFDeriv ℝ 2 F (L x) ![b, a]
    let V := iteratedFDeriv ℝ 2 F (L x) ![a, b]
    let W := fderiv ℝ F (L x) c
    change |A + U + 2 * V + W| ≤ _
    have hh : |A + U + 2 * V + W| ≤ |A| + |U| + 2 * |V| + |W| := by
      calc
        _ ≤ |A + U + 2 * V| + |W| := abs_add_le _ _
        _ ≤ |A + U| + |2 * V| + |W| := add_le_add_right (abs_add_le _ _) _
        _ ≤ |A| + |U| + 2 * |V| + |W| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact add_le_add_right (add_le_add_right (abs_add_le _ _) _) _
    refine hh.trans ((add_le_add (add_le_add (add_le_add hFaaa hFba)
      (mul_le_mul_of_nonneg_left hFab (by norm_num))) hC).trans ?_)
    apply (le_div_iff₀ (pow_pos hτ 2)).mpr
    have hEq : (D / (τ / 2) ^ 2 * (2 * d) ^ 3 + B / (τ / 2) * ((2 * d) * (4 * d ^ 2)) +
        2 * (B / (τ / 2) * ((2 * d) * (4 * d ^ 2))) + 16 * d ^ 3) * τ ^ 2 =
        32 * D * d ^ 3 + 48 * B * d ^ 3 * τ + 16 * d ^ 3 * τ ^ 2 := by
      field_simp [hτ.ne']
      ring
    rw [hEq, manyGroupOuterRayThirdConstant]
    have hτ₂ : τ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hτ.le hτ₁ 2
    change 32 * D * d ^ 3 + 48 * B * d ^ 3 * τ + 16 * d ^ 3 * τ ^ 2 ≤
      (32 * D + 48 * B + 16) * d ^ 3
    nlinarith only [mul_le_mul_of_nonneg_left hτ₁ (show 0 ≤ 48 * B * d ^ 3 by positivity),
      mul_le_mul_of_nonneg_left hτ₂ (show 0 ≤ 16 * d ^ 3 by positivity)]

/-- The maximum of the two `ℓ₃` factor-block norms. -/
def manyGroupFactorNorm {C C' : Type*} [Fintype C] [Fintype C']
    (w : (C → ℝ) × (C' → ℝ)) : ℝ := max (manyGroupL3 w.1) (manyGroupL3 w.2)

theorem manyGroupFactorNorm_nonneg {C C' : Type*} [Fintype C] [Fintype C']
    (w : (C → ℝ) × (C' → ℝ)) : 0 ≤ manyGroupFactorNorm w :=
  le_max_of_le_left (manyGroupL3_nonnegative _)

theorem norm_le_manyGroupFactorNorm {C C' : Type*} [Fintype C] [Fintype C']
    (w : (C → ℝ) × (C' → ℝ)) : ‖w‖ ≤ manyGroupFactorNorm w :=
  max_le_max (norm_le_manyGroupL3 _) (norm_le_manyGroupL3 _)

theorem manyGroupFactorNorm_add_le {C C' : Type*} [Fintype C] [Fintype C']
    (v w : (C → ℝ) × (C' → ℝ)) : manyGroupFactorNorm (v + w) ≤
      manyGroupFactorNorm v + manyGroupFactorNorm w := by
  apply max_le
  · exact (manyGroupL3_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (manyGroupL3_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem manyGroupFactorNorm_smul {C C' : Type*} [Fintype C] [Fintype C']
    (k : ℝ) (w : (C → ℝ) × (C' → ℝ)) : manyGroupFactorNorm (k • w) = |k| * manyGroupFactorNorm w := by
  change max (manyGroupL3 (fun i => k * w.1 i)) (manyGroupL3 (fun i => k * w.2 i)) = _
  rw [manyGroupL3_const_mul, manyGroupL3_const_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _)]
  rfl

/-- A uniform enlargement puts the beta block derivatives under the
directional bounds used by the common cutoff argument. -/
def manyGroupOuterRayInflation : ℝ := max 1 (max manyGroupOuterRaySecondConstant manyGroupOuterRayThirdConstant)

private theorem manyGroupOuterRayInflation_ge_one : 1 ≤ manyGroupOuterRayInflation := le_max_left _ _

/-- A common upper bound for the three derivative coefficients of the
outer test, uniform in the number of groups. -/
def manyGroupOuterTaylorConstant (τ K₁ K₂ K₃ : ℝ) : ℝ :=
  let r := manyGroupOuterRayInflation / τ
  1 + 6 * K₁ * r + 2 * (36 * K₂ + 36 * K₁) * r ^ 2 + (216 * K₃ + 648 * K₂ + 336 * K₁) * r ^ 3

theorem manyGroupOuterTaylorConstant_ge_one {τ K₁ K₂ K₃ : ℝ}
    (hτ : 0 < τ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (h₃ : 0 ≤ K₃) :
    1 ≤ manyGroupOuterTaylorConstant τ K₁ K₂ K₃ := by
  have hR : 0 ≤ manyGroupOuterRayInflation / τ :=
    div_nonneg (zero_le_one.trans manyGroupOuterRayInflation_ge_one) hτ.le
  dsimp only [manyGroupOuterTaylorConstant]
  apply le_trans (le_add_of_nonneg_right (show 0 ≤ 6 * K₁ * (manyGroupOuterRayInflation / τ) by positivity))
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 500000 in
/-- Ray derivatives of the actual beta outer test in the factor-block norm. -/
theorem manyGroupOuterTestValue_ray_bounds {C C' : Type*} [Fintype C] [Fintype C']
    [Nonempty C] [Nonempty C'] (p : OuterTestParameters C C')
    (v w : (C → ℝ) × (C' → ℝ)) {x K₁ K₂ K₃ : ℝ}
    (hχ : ContDiff ℝ 3 p.cutoff) (hτ : 0 < p.scale) (hτ₁ : p.scale ≤ 1)
    (ha : |p.firstCoefficient| ≤ 1) (hb : |p.secondCoefficient| ≤ 2)
    (hg : ∀ j, 0 ≤ p.firstGain j ∧ p.firstGain j ≤ 1)
    (hg' : ∀ j, 0 ≤ p.secondGain j ∧ p.secondGain j ≤ 1)
    (hχ₁ : ∀ y, |deriv p.cutoff y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 p.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 p.cutoff y| ≤ K₃)
    (hPositive : OuterTestHalfPositive (v + x • w)) :
    let f := fun t : ℝ => manyGroupOuterTestValue p (v + t • w)
    let d := manyGroupFactorNorm w
    let D := manyGroupOuterTaylorConstant p.scale K₁ K₂ K₃
    ContDiffAt ℝ 3 f x ∧ |deriv f x| ≤ D * d ∧
      |iteratedDeriv 2 f x| ≤ (D / 2) * d ^ 2 ∧ |iteratedDeriv 3 f x| ≤ D * d ^ 3 := by
  intro f d D
  let J := manyGroupOuterRayInflation
  let A := manyGroupOuterLogRay p.scale p.firstCenter p.firstGain v.1 w.1
  let B := manyGroupOuterLogRay p.scale p.secondCenter p.secondGain v.2 w.2
  let S := outerCutoffArgument A B p.scale p.offset p.firstCoefficient p.secondCoefficient
  have hJ : 1 ≤ J := manyGroupOuterRayInflation_ge_one
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hd : 0 ≤ d := manyGroupFactorNorm_nonneg w
  have hJR : 0 ≤ J / p.scale := div_nonneg hJ₀ hτ.le
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans (hχ₁ 0)
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans (hχ₂ 0)
  have hK₃ : 0 ≤ K₃ := (abs_nonneg _).trans (hχ₃ 0)
  have hp₁ (j : C) : 1 / 2 ≤ v.1 j + w.1 j * x := by
    simpa only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm x] using hPositive.1 j
  have hp₂ (j : C') : 1 / 2 ≤ v.2 j + w.2 j * x := by
    simpa only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm x] using hPositive.2 j
  have hFirst := manyGroupOuterLogRay_deriv_bounds p.firstCenter p.firstGain v.1 w.1 hτ hτ₁ hg hp₁
  have hSecond := manyGroupOuterLogRay_deriv_bounds p.secondCenter p.secondGain v.2 w.2 hτ hτ₁ hg' hp₂
  have hFit {g : ℝ → ℝ} {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ d)
      (h₁ : |deriv g x| ≤ 2 * e) (h₂ : |iteratedDeriv 2 g x| ≤ manyGroupOuterRaySecondConstant * e ^ 2 / p.scale)
      (h₃ : |iteratedDeriv 3 g x| ≤ manyGroupOuterRayThirdConstant * e ^ 3 / p.scale ^ 2) :
      |deriv g x| ≤ 2 * (J * d) ∧ |iteratedDeriv 2 g x| ≤ 12 * (J * d) ^ 2 / p.scale ∧
        |iteratedDeriv 3 g x| ≤ 112 * (J * d) ^ 3 / p.scale ^ 2 := by
    have hC₂ : 0 ≤ manyGroupOuterRaySecondConstant := by unfold manyGroupOuterRaySecondConstant; positivity
    have hC₃ : 0 ≤ manyGroupOuterRayThirdConstant := by
      unfold manyGroupOuterRayThirdConstant betaCDFProductThirdConstant
      positivity
    have h₂J : manyGroupOuterRaySecondConstant ≤ J := le_max_of_le_right (le_max_left _ _)
    have h₃J : manyGroupOuterRayThirdConstant ≤ J := le_max_of_le_right (le_max_right _ _)
    have hJ₂ : J ≤ J ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hJ hJ₀]
    have hJ₃ : J ≤ J ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left hJ₂ hJ₀, hJ₂]
    have h₂J' : manyGroupOuterRaySecondConstant ≤ 12 * J ^ 2 := by linarith only [h₂J, hJ₂, sq_nonneg J]
    have h₃J' : manyGroupOuterRayThirdConstant ≤ 112 * J ^ 3 := by
      linarith only [h₃J, hJ₃, pow_nonneg hJ₀ 3]
    refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
    · have h := mul_le_mul_of_nonneg_right hJ hd
      linarith only [he, h]
    · apply div_le_div_of_nonneg_right _ hτ.le
      rw [mul_pow]
      have hh := mul_le_mul h₂J' (pow_le_pow_left₀ he₀ he 2) (sq_nonneg _) (by positivity)
      nlinarith only [hh]
    · apply div_le_div_of_nonneg_right _ (sq_nonneg p.scale)
      rw [mul_pow]
      have hh := mul_le_mul h₃J' (pow_le_pow_left₀ he₀ he 3) (pow_nonneg he₀ _) (by positivity)
      nlinarith only [hh]
  have hA := hFit (manyGroupL3_nonnegative w.1) (le_max_left _ _) hFirst.2.1 hFirst.2.2.1 hFirst.2.2.2
  have hB := hFit (manyGroupL3_nonnegative w.2) (le_max_right _ _) hSecond.2.1 hSecond.2.2.1 hSecond.2.2.2
  have hCut := outerCutoffRay_deriv_bounds (offset := p.offset) hFirst.1 hSecond.1 hχ hτ
    (mul_nonneg hJ₀ hd) ha hb hA hB hχ₁ hχ₂ hχ₃
  have hEq : f = p.cutoff ∘ S := by
    funext t
    simp only [f, manyGroupOuterTestValue, Function.comp_apply, S, outerCutoffArgument, A, B,
      manyGroupOuterLogRay, outerLogRay, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm t]
  have hC : ContDiffAt ℝ 3 f x := by
    have hPath : ContDiff ℝ 3 (fun t : ℝ => v + t • w) := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hn₁ : ∀ j, (v + x • w).1 j ≠ 0 := fun j => ne_of_gt (by linarith [hPositive.1 j])
    have hn₂ : ∀ j, (v + x • w).2 j ≠ 0 := fun j => ne_of_gt (by linarith [hPositive.2 j])
    have hh : ContDiffAt ℝ 3 (manyGroupOuterTestValue p) (v + x • w) :=
      manyGroupOuterTestValue_contDiffAt p (m := 3) hχ hn₁ hn₂
    change ContDiffAt ℝ 3 (manyGroupOuterTestValue p ∘ fun t : ℝ => v + t • w) x
    exact hh.comp x hPath.contDiffAt
  refine ⟨hC, ?_⟩
  rw [hEq]
  have hRatio : J * d / p.scale = (J / p.scale) * d := by ring
  change |deriv (p.cutoff ∘ S) x| ≤ 6 * K₁ * (J * d / p.scale) ∧
    |iteratedDeriv 2 (p.cutoff ∘ S) x| ≤ (36 * K₂ + 36 * K₁) * (J * d / p.scale) ^ 2 ∧
    |iteratedDeriv 3 (p.cutoff ∘ S) x| ≤ (216 * K₃ + 648 * K₂ + 336 * K₁) * (J * d / p.scale) ^ 3 at hCut
  rw [hRatio, mul_pow, mul_pow] at hCut
  have h₁ : 6 * K₁ * (J / p.scale) ≤ D := by
    dsimp only [D, manyGroupOuterTaylorConstant]
    have h₂ : 0 ≤ 2 * (36 * K₂ + 36 * K₁) * (J / p.scale) ^ 2 := by positivity
    have h₃ : 0 ≤ (216 * K₃ + 648 * K₂ + 336 * K₁) * (J / p.scale) ^ 3 := by positivity
    linarith only [h₂, h₃]
  have h₂ : (36 * K₂ + 36 * K₁) * (J / p.scale) ^ 2 ≤ D / 2 := by
    dsimp only [D, manyGroupOuterTaylorConstant]
    have h₁ : 0 ≤ 6 * K₁ * (J / p.scale) := by positivity
    have h₃ : 0 ≤ (216 * K₃ + 648 * K₂ + 336 * K₁) * (J / p.scale) ^ 3 := by positivity
    linarith only [h₁, h₃]
  have h₃ : (216 * K₃ + 648 * K₂ + 336 * K₁) * (J / p.scale) ^ 3 ≤ D := by
    dsimp only [D, manyGroupOuterTaylorConstant]
    have h₁ : 0 ≤ 6 * K₁ * (J / p.scale) := by positivity
    have h₂ : 0 ≤ 2 * (36 * K₂ + 36 * K₁) * (J / p.scale) ^ 2 := by positivity
    linarith only [h₁, h₂]
  exact ⟨hCut.1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ hd),
    hCut.2.1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)),
    hCut.2.2.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg hd _))⟩

end ModerateDeviations
