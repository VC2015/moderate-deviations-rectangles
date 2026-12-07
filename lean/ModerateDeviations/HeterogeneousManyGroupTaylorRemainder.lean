import ModerateDeviations.HeterogeneousManyGroupOuterRay
import ModerateDeviations.HeterogeneousGroupDisplacement

/-! Weighted Taylor errors for the beta-smoothed many-group replacement. -/

noncomputable section

namespace ModerateDeviations

open Set

private theorem manyGroup_halfPositive_one_add {C C' : Type*} [Fintype C] [Fintype C']
    {w : (C → ℝ) × (C' → ℝ)} (hw : manyGroupFactorNorm w ≤ 1 / 2) :
    OuterTestHalfPositive ((1, 1) + w) := by
  have hn := (norm_le_manyGroupFactorNorm w).trans hw
  constructor
  · intro j
    have hj := (norm_le_pi_norm w.1 j).trans ((norm_fst_le w).trans hn)
    rw [Real.norm_eq_abs] at hj
    change 1 / 2 ≤ 1 + w.1 j
    linarith only [(abs_le.mp hj).1]
  · intro j
    have hj := (norm_le_pi_norm w.2 j).trans ((norm_snd_le w).trans hn)
    rw [Real.norm_eq_abs] at hj
    change 1 / 2 ≤ 1 + w.2 j
    linarith only [(abs_le.mp hj).1]

private theorem manyGroup_second_difference_le {C C' : Type*} [Fintype C] [Fintype C']
    {F : ((C → ℝ) × (C' → ℝ)) → ℝ} {x : (C → ℝ) × (C' → ℝ)} {D : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hD : 0 ≤ D)
    (hDiag : ∀ w, |iteratedDeriv 2 (fun t : ℝ => F (x + t • w)) 0| ≤ D * manyGroupFactorNorm w ^ 2)
    (u v : (C → ℝ) × (C' → ℝ)) :
    |iteratedDeriv 2 (fun t : ℝ => F (x + t • (u + v))) 0 -
      iteratedDeriv 2 (fun t : ℝ => F (x + t • u)) 0| ≤
      D * (4 * manyGroupFactorNorm u * manyGroupFactorNorm v + manyGroupFactorNorm v ^ 2) := by
  let V := (C → ℝ) × (C' → ℝ)
  let N : V → ℝ := manyGroupFactorNorm
  let M := fderiv ℝ (fderiv ℝ F) x
  let B (a b : V) := M a b
  have hRay (a : V) : iteratedDeriv 2 (fun t : ℝ => F (x + t • a)) 0 = B a a := by
    rw [iteratedDeriv_two_affine_ray hF, iteratedFDeriv_two_apply]
  have hQ (a : V) : |B a a| ≤ D * N a ^ 2 := by rw [← hRay]; exact hDiag a
  have hQ₂ (a : V) (ha : N a ≤ 2) : |B a a| ≤ 4 * D := by
    calc
      _ ≤ D * N a ^ 2 := hQ a
      _ ≤ D * (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (manyGroupFactorNorm_nonneg a) ha 2) hD
      _ = _ := by ring
  have hCross : |B u v + B v u| ≤ 4 * D * N u * N v := by
    by_cases hu : u = 0
    · simp [hu, B]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD)
        (manyGroupFactorNorm_nonneg _)) (manyGroupFactorNorm_nonneg _)
    by_cases hv : v = 0
    · simp [hv, B]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD)
        (manyGroupFactorNorm_nonneg _)) (manyGroupFactorNorm_nonneg _)
    have hn (a : V) (ha : a ≠ 0) : N a ≠ 0 := by
      exact ne_of_gt ((norm_pos_iff.mpr ha).trans_le (norm_le_manyGroupFactorNorm a))
    let a : V := (N u)⁻¹ • u
    let b : V := (N v)⁻¹ • v
    have ha : N a = 1 := by
      change manyGroupFactorNorm ((N u)⁻¹ • u) = 1
      rw [manyGroupFactorNorm_smul, abs_of_nonneg (inv_nonneg.mpr (manyGroupFactorNorm_nonneg u))]
      exact inv_mul_cancel₀ (hn u hu)
    have hb : N b = 1 := by
      change manyGroupFactorNorm ((N v)⁻¹ • v) = 1
      rw [manyGroupFactorNorm_smul, abs_of_nonneg (inv_nonneg.mpr (manyGroupFactorNorm_nonneg v))]
      exact inv_mul_cancel₀ (hn v hv)
    have hau : N u • a = u := by simp [a, smul_smul, hn u hu]
    have hbv : N v • b = v := by simp [b, smul_smul, hn v hv]
    have hnb : N (-b) = 1 := by
      change manyGroupFactorNorm (-b) = 1
      rw [← neg_one_smul ℝ b, manyGroupFactorNorm_smul, show manyGroupFactorNorm b = 1 from hb]
      norm_num
    have hsum : N (a + b) ≤ 2 := (manyGroupFactorNorm_add_le a b).trans_eq
      (show N a + N b = 2 by rw [ha, hb]; norm_num)
    have hsub : N (a - b) ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (manyGroupFactorNorm_add_le a (-b)).trans_eq
        (show N a + N (-b) = 2 by rw [ha, hnb]; norm_num)
    have hpol : 2 * (B a b + B b a) = B (a + b) (a + b) - B (a - b) (a - b) := by
      simp only [B, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
      ring
    have hab : |B a b + B b a| ≤ 4 * D := by
      have h := (abs_sub (B (a + b) (a + b)) (B (a - b) (a - b))).trans
        (add_le_add (hQ₂ _ hsum) (hQ₂ _ hsub))
      rw [← hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith only [h]
    have hScale : B u v + B v u = (N u * N v) * (B a b + B b a) := by
      conv_lhs => rw [← hau, ← hbv]
      simp only [B, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hScale, abs_mul, abs_of_nonneg (mul_nonneg (manyGroupFactorNorm_nonneg u)
      (manyGroupFactorNorm_nonneg v))]
    calc
      _ ≤ N u * N v * (4 * D) := mul_le_mul_of_nonneg_left hab
        (mul_nonneg (manyGroupFactorNorm_nonneg u) (manyGroupFactorNorm_nonneg v))
      _ = _ := by ring
  rw [hRay, hRay]
  calc
    _ = |(B u v + B v u) + B v v| := by
      simp only [B, map_add, ContinuousLinearMap.add_apply]
      congr 1
      ring
    _ ≤ |B u v + B v u| + |B v v| := abs_add _ _
    _ ≤ 4 * D * N u * N v + D * N v ^ 2 := add_le_add hCross (hQ v)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The pointwise outer Taylor remainder of Appendix C.3 from the
weighted scalar moment. The linear, quadratic, and leftover score
vectors may be constructed independently, subject to their norm bounds. -/
theorem manyGroupOuterTestValue_weighted_remainder_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (p : OuterTestParameters ι κ)
    (a e r : (ι → ℝ) × (κ → ℝ)) {q B U K₁ K₂ K₃ : ℝ}
    (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hB : 0 ≤ B) (hU : 1 ≤ U)
    (hτ : 0 < p.scale) (hτ₁ : p.scale ≤ 1)
    (ha : |p.firstCoefficient| ≤ 1) (hb : |p.secondCoefficient| ≤ 2)
    (hgain : ∀ j, 0 ≤ p.firstGain j ∧ p.firstGain j ≤ 1)
    (hgain' : ∀ j, 0 ≤ p.secondGain j ∧ p.secondGain j ≤ 1)
    (hχ : ContDiff ℝ 3 p.cutoff) (hχ₀ : ∀ y, |p.cutoff y| ≤ 1)
    (hχ₁ : ∀ y, |deriv p.cutoff y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 p.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 p.cutoff y| ≤ K₃)
    (hA : manyGroupFactorNorm a ≤ U * B ^ (1 / q)) (hE : manyGroupFactorNorm e ≤ U * B ^ (2 / q)) (hR : manyGroupFactorNorm r ≤ 4 * U * B) :
    let D := manyGroupOuterTaylorConstant p.scale K₁ K₂ K₃
    let v₀ : (ι → ℝ) × (κ → ℝ) := (1, 1)
    let f := fun t : ℝ => manyGroupOuterTestValue p (v₀ + t • (a + e))
    let g := fun t : ℝ => manyGroupOuterTestValue p (v₀ + (a + e) + t • r)
    let L := iteratedDeriv 2 (fun t : ℝ => manyGroupOuterTestValue p (v₀ + t • a)) 0
    |g 1 - f 0 - deriv f 0 - L / 2| ≤ 20480 * D * U ^ 3 * B := by
  let V := (ι → ℝ) × (κ → ℝ)
  let v₀ : V := (1, 1)
  let Φ := manyGroupOuterTestValue p
  let f := fun t : ℝ => Φ (v₀ + t • (a + e))
  let g := fun t : ℝ => Φ (v₀ + (a + e) + t • r)
  let L := iteratedDeriv 2 (fun t : ℝ => Φ (v₀ + t • a)) 0
  let D := manyGroupOuterTaylorConstant p.scale K₁ K₂ K₃
  have hD : 1 ≤ D := manyGroupOuterTaylorConstant_ge_one hτ
    ((abs_nonneg _).trans (hχ₁ 0)) ((abs_nonneg _).trans (hχ₂ 0)) ((abs_nonneg _).trans (hχ₃ 0))
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hLocal (v w : V) (x : ℝ) (hx : OuterTestHalfPositive (v + x • w)) :=
    manyGroupOuterTestValue_ray_bounds p v w hχ hτ hτ₁ ha hb hgain hgain' hχ₁ hχ₂ hχ₃ hx
  have hv₀ : OuterTestHalfPositive v₀ := ⟨fun _ => by norm_num [v₀], fun _ => by norm_num [v₀]⟩
  have hBase (w : V) : OuterTestHalfPositive (v₀ + (0 : ℝ) • w) := by simpa using hv₀
  have hΦ : ContDiffAt ℝ 2 Φ v₀ :=
    manyGroupOuterTestValue_contDiffAt p (m := 2) (hχ.of_le (by decide))
      (fun _ => one_ne_zero) (fun _ => one_ne_zero)
  have hNormAE : manyGroupFactorNorm (a + e) ≤ manyGroupFactorNorm a + manyGroupFactorNorm e :=
    manyGroupFactorNorm_add_le _ _
  have hDiag (w : V) : |iteratedDeriv 2 (fun t : ℝ => Φ (v₀ + t • w)) 0| ≤
      (D / 2) * manyGroupFactorNorm w ^ 2 := (hLocal v₀ w 0 (hBase w)).2.2.1
  change |g 1 - f 0 - deriv f 0 - L / 2| ≤ _
  apply weighted_outerTaylor_error_le hq₂ hq₃ hB hU hD (manyGroupFactorNorm_nonneg a) (manyGroupFactorNorm_nonneg e) hA hE hR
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
    have hNA : manyGroupFactorNorm a ≤ U * b := hA
    have hNE : manyGroupFactorNorm e ≤ U * b := by
      rw [← hEq₂] at hE
      exact hE.trans (mul_le_mul_of_nonneg_left hb₂ hU₀.le)
    have hNR : manyGroupFactorNorm r ≤ 4 * (U * b) := by
      calc
        _ ≤ 4 * U * B := hR
        _ ≤ 4 * U * b := mul_le_mul_of_nonneg_left hB' (by positivity)
        _ = _ := by ring
    have hsmallNorm : manyGroupFactorNorm (a + e) + manyGroupFactorNorm r ≤ 1 / 2 := by
      linarith only [hNormAE, hNA, hNE, hNR, hUb]
    have hP₁ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : OuterTestHalfPositive (v₀ + x • (a + e)) := by
      apply manyGroup_halfPositive_one_add
      calc
        _ = x * manyGroupFactorNorm (a + e) := by rw [manyGroupFactorNorm_smul, abs_of_nonneg hx.1]
        _ ≤ manyGroupFactorNorm (a + e) := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hx.2 (manyGroupFactorNorm_nonneg (a + e)))
        _ ≤ 1 / 2 := le_of_add_le_of_nonneg_left hsmallNorm (manyGroupFactorNorm_nonneg r)
    have hP₂ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : OuterTestHalfPositive (v₀ + (a + e) + x • r) := by
      rw [add_assoc]
      apply manyGroup_halfPositive_one_add
      calc
        _ ≤ manyGroupFactorNorm (a + e) + manyGroupFactorNorm (x • r) := manyGroupFactorNorm_add_le _ _
        _ ≤ manyGroupFactorNorm (a + e) + manyGroupFactorNorm r := by
          rw [manyGroupFactorNorm_smul, abs_of_nonneg hx.1]
          exact add_le_add_left (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hx.2 (manyGroupFactorNorm_nonneg r)) _
        _ ≤ 1 / 2 := hsmallNorm
    have hMixed : |iteratedDeriv 2 f 0 - L| ≤ D * (2 * manyGroupFactorNorm a * manyGroupFactorNorm e + manyGroupFactorNorm e ^ 2) := by
      calc
        _ ≤ (D / 2) * (4 * manyGroupFactorNorm a * manyGroupFactorNorm e + manyGroupFactorNorm e ^ 2) :=
          manyGroup_second_difference_le hΦ (by positivity) hDiag a e
        _ ≤ _ := by nlinarith only [mul_nonneg hD₀ (sq_nonneg (manyGroupFactorNorm e))]
    refine outerRay_small_remainder_le hD₀ (by simp [f, g])
      (fun x hx => (hLocal _ _ x (hP₁ x hx)).1)
      (fun x hx => ((hLocal _ _ x (hP₂ x hx)).1.differentiableAt (by decide)))
      (fun x hx => (hLocal _ _ x (hP₁ x hx)).2.2.2.trans ?_)
      (fun x hx => (hLocal _ _ x (hP₂ x hx)).2.1) hMixed
    calc
      _ ≤ D * (manyGroupFactorNorm a + manyGroupFactorNorm e) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (manyGroupFactorNorm_nonneg _) hNormAE 3) hD₀
      _ ≤ _ := by
        have hSum := add_nonneg (manyGroupFactorNorm_nonneg a) (manyGroupFactorNorm_nonneg e)
        nlinarith only [mul_nonneg hD₀ (pow_nonneg hSum 3)]
  · intro _
    have hlin := (hLocal v₀ (a + e) 0 (hBase (a + e))).2.1.trans
      (mul_le_mul_of_nonneg_left hNormAE hD₀)
    have hquad : |L| ≤ D * manyGroupFactorNorm a ^ 2 := (hDiag a).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact outerRay_large_remainder_le hD₀ (hχ₀ _) (hχ₀ _) hlin hquad

set_option maxHeartbeats 1000000 in
/-- Pointwise Taylor error for the actual score factors of two prescribed
finite group families. The coefficient is independent of both group counts. -/
theorem manyGroupReplacementScoreFamily_pointwise_remainder_le
    {C C' ι ι' : Type*} [Fintype C] [Nonempty C] [Fintype C'] [Nonempty C']
    [Fintype ι] [Fintype ι'] (p : OuterTestParameters C C')
    (F : ReplacementScoreFamily C ι) (G : ReplacementScoreFamily C' ι')
    (hF : F.Valid) (hG : G.Valid) {q temperature K₁ K₂ K₃ : ℝ}
    (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hT : 0 ≤ temperature)
    (hτ : 0 < p.scale) (hτ₁ : p.scale ≤ 1)
    (ha : |p.firstCoefficient| ≤ 1) (hb : |p.secondCoefficient| ≤ 2)
    (hgain : ∀ c, 0 ≤ p.firstGain c ∧ p.firstGain c ≤ 1)
    (hgain' : ∀ c, 0 ≤ p.secondGain c ∧ p.secondGain c ≤ 1)
    (hχ : ContDiff ℝ 3 p.cutoff) (hχ₀ : ∀ y, |p.cutoff y| ≤ 1)
    (hχ₁ : ∀ y, |deriv p.cutoff y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 p.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 p.cutoff y| ≤ K₃) :
    let a := (F.linear temperature, G.linear temperature)
    let e := (F.quadratic temperature, G.quadratic temperature)
    let U := replacementScalarEnvelope temperature
    let D := manyGroupOuterTaylorConstant p.scale K₁ K₂ K₃
    |manyGroupOuterTestValue p (F.updated temperature, G.updated temperature) -
      replacementRayPolynomial (manyGroupOuterTestValue p) (1, 1) a e| ≤
      20480 * D * U ^ 3 * (F.moment q + G.moment q) := by
  let v₀ : (C → ℝ) × (C' → ℝ) := (1, 1)
  let a := (F.linear temperature, G.linear temperature)
  let e := (F.quadratic temperature, G.quadratic temperature)
  let r := (F.remainder temperature, G.remainder temperature)
  let B := F.moment q + G.moment q
  let U := replacementScalarEnvelope temperature
  let D := manyGroupOuterTaylorConstant p.scale K₁ K₂ K₃
  let f := fun t : ℝ => manyGroupOuterTestValue p (v₀ + t • (a + e))
  let g := fun t : ℝ => manyGroupOuterTestValue p (v₀ + (a + e) + t • r)
  let L := iteratedDeriv 2 (fun t : ℝ => manyGroupOuterTestValue p (v₀ + t • a)) 0
  have hBF : 0 ≤ F.moment q := F.moment_nonneg hF q
  have hBG : 0 ≤ G.moment q := G.moment_nonneg hG q
  have hB : 0 ≤ B := add_nonneg hBF hBG
  have hBF' : F.moment q ≤ B := le_add_of_nonneg_right hBG
  have hBG' : G.moment q ≤ B := le_add_of_nonneg_left hBF
  have hU : 1 ≤ U := by
    have he : 1 ≤ Real.exp (3 * temperature) := Real.one_le_exp (by positivity)
    dsimp only [U, replacementScalarEnvelope]
    calc
      1 = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul he (by nlinarith [sq_nonneg temperature, pow_nonneg hT 3])
        zero_le_one (Real.exp_nonneg _)
  have hU₀ := zero_le_one.trans hU
  obtain ⟨hFA, hFE, hFR⟩ := F.displacement_manyGroupL3_le hF hT hq₂ hq₃
  obtain ⟨hGA, hGE, hGR⟩ := G.displacement_manyGroupL3_le hG hT hq₂ hq₃
  have hPower (z : ℝ) (hz : 0 ≤ z) :
      U * (F.moment q) ^ z ≤ U * B ^ z ∧ U * (G.moment q) ^ z ≤ U * B ^ z :=
    ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hBF hBF' hz) hU₀,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hBG hBG' hz) hU₀⟩
  have hq : 0 < q := by linarith
  have hA : manyGroupFactorNorm a ≤ U * B ^ (1 / q) :=
    max_le (hFA.trans (hPower _ (by positivity)).1) (hGA.trans (hPower _ (by positivity)).2)
  have hE : manyGroupFactorNorm e ≤ U * B ^ (2 / q) :=
    max_le (hFE.trans (hPower _ (by positivity)).1) (hGE.trans (hPower _ (by positivity)).2)
  have hR : manyGroupFactorNorm r ≤ 4 * U * B :=
    max_le (hFR.trans (mul_le_mul_of_nonneg_left hBF' (by positivity)))
      (hGR.trans (mul_le_mul_of_nonneg_left hBG' (by positivity)))
  have hErr : |g 1 - f 0 - deriv f 0 - L / 2| ≤ 20480 * D * U ^ 3 * B :=
    manyGroupOuterTestValue_weighted_remainder_le p a e r hq₂ hq₃ hB hU
      hτ hτ₁ ha hb hgain hgain' hχ hχ₀ hχ₁ hχ₂ hχ₃ hA hE hR
  have hValues : (F.updated temperature, G.updated temperature) = v₀ + (a + e) + r := by
    rw [F.updated_eq hF, G.updated_eq hG]
    apply Prod.ext <;> simp only [v₀, a, e, r, Prod.fst_add, Prod.snd_add, add_assoc]
  change |manyGroupOuterTestValue p (F.updated temperature, G.updated temperature) -
    replacementRayPolynomial (manyGroupOuterTestValue p) v₀ a e| ≤ _
  rw [hValues, replacementRayPolynomial]
  convert hErr using 1
  congr 1
  simp only [f, g, one_smul, zero_smul, add_zero]
  ring

namespace RetainedReplacementStep

/-- The exact many-group test and its quadratic polynomial have a uniform
pointwise weighted-moment error for each retained configuration. -/
theorem manyGroup_pointwise_remainder_le
    {C C' ι : Type*} [Fintype C] [Nonempty C] [Fintype C'] [Nonempty C'] [Fintype ι]
    (R : RetainedReplacementStep C C' ι) (hF : R.first.Valid) (hG : R.second.Valid)
    {q K₁ K₂ K₃ : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hT : 0 ≤ R.temperature)
    (hτ : 0 < R.parameters.scale) (hτ₁ : R.parameters.scale ≤ 1)
    (ha : |R.parameters.firstCoefficient| ≤ 1) (hb : |R.parameters.secondCoefficient| ≤ 2)
    (hgain : ∀ c, 0 ≤ R.parameters.firstGain c ∧ R.parameters.firstGain c ≤ 1)
    (hgain' : ∀ c, 0 ≤ R.parameters.secondGain c ∧ R.parameters.secondGain c ≤ 1)
    (hχ : ContDiff ℝ 3 R.parameters.cutoff) (hχ₀ : ∀ y, |R.parameters.cutoff y| ≤ 1)
    (hχ₁ : ∀ y, |deriv R.parameters.cutoff y| ≤ K₁)
    (hχ₂ : ∀ y, |iteratedDeriv 2 R.parameters.cutoff y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 R.parameters.cutoff y| ≤ K₃) (y : ι → ℝ) :
    |R.manyGroupUpdatedTest y -
      replacementRayPolynomial (manyGroupOuterTestValue R.parameters) (1, 1)
        (R.linearDirection y) (R.quadraticDirection y)| ≤
      20480 * manyGroupOuterTaylorConstant R.parameters.scale K₁ K₂ K₃ *
        replacementScalarEnvelope R.temperature ^ 3 * R.weightedMoment q y :=
  manyGroupReplacementScoreFamily_pointwise_remainder_le R.parameters _ _
    (ReplacementScoreFamily.valid_withIncomingRow hF R.firstScale y)
    (ReplacementScoreFamily.valid_withIncomingRow hG R.secondScale y)
    hq₂ hq₃ hT hτ hτ₁ ha hb hgain hgain' hχ hχ₀ hχ₁ hχ₂ hχ₃

end RetainedReplacementStep

end ModerateDeviations
