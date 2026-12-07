import ModerateDeviations.HeterogeneousOuterRayRemainder
import ModerateDeviations.HeterogeneousRemainder
import ModerateDeviations.HeterogeneousScoreDerivatives

/-!
# Pointwise remainders of the incoming-row replacement

In Appendix C.3, each normalized score factor is an average of the scalar
replacement exponentials at the incoming row. Its Taylor terms retain the
original weights. The outer cutoff is then expanded in these factors.
-/

noncomputable section

namespace ModerateDeviations

open scoped BigOperators

/-- A common bound for the scalar exponential, its first two Taylor
coefficients, and the normalized cubic remainder on the unit interval. -/
def replacementScalarEnvelope (temperature : ℝ) : ℝ :=
  Real.exp (3 * temperature) *
    (1 + 12 * temperature + (144 * temperature ^ 2 + 66 * temperature) +
      (1728 * temperature ^ 3 + 2376 * temperature ^ 2 + 600 * temperature))

private theorem replacementScalarEnvelope_one_le {temperature : ℝ} (hT : 0 ≤ temperature) :
    1 ≤ replacementScalarEnvelope temperature := by
  have he : 1 ≤ Real.exp (3 * temperature) := Real.one_le_exp (by positivity)
  unfold replacementScalarEnvelope
  calc
    1 = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul he (by nlinarith [sq_nonneg temperature, pow_nonneg hT 3])
      zero_le_one (Real.exp_nonneg _)

private theorem replacementScalarEnvelope_bounds
    {t v ν temperature : ℝ} (hv : 1 + |t| ≤ v) (hν : 0 ≤ ν) (hν₂ : ν ≤ 2)
    (hT : 0 ≤ temperature) :
    let f := replacementExponential t v ν temperature
    let M := replacementScalarEnvelope temperature
    (∀ u, |f u| ≤ M) ∧ |deriv f 0| ≤ M ∧ |iteratedDeriv 2 f 0 / 2| ≤ M ∧
      ∀ u, |u| ≤ 1 →
        |f u - 1 - deriv f 0 * u - (iteratedDeriv 2 f 0 / 2) * u ^ 2| ≤ M * |u| ^ 3 := by
  let f := replacementExponential t v ν temperature
  let M := replacementScalarEnvelope temperature
  let c := ν * temperature
  have hc : 0 ≤ c := mul_nonneg hν hT
  have hc' : c ≤ 2 * temperature := mul_le_mul_of_nonneg_right hν₂ hT
  have hc₂ := pow_le_pow_left₀ hc hc' 2
  have hc₃ := pow_le_pow_left₀ hc hc' 3
  have hM₀ : 0 ≤ M := zero_le_one.trans (replacementScalarEnvelope_one_le hT)
  have hExp := Real.exp_nonneg (3 * temperature)
  have h₂ : 36 * c ^ 2 + 33 * c ≤ 144 * temperature ^ 2 + 66 * temperature := by
    nlinarith only [hc', hc₂]
  have h₃ : 216 * c ^ 3 + 594 * c ^ 2 + 300 * c ≤
      1728 * temperature ^ 3 + 2376 * temperature ^ 2 + 600 * temperature := by
    nlinarith only [hc', hc₂, hc₃]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    change |f u| ≤ M
    have hfu : 0 ≤ f u := Real.exp_nonneg _
    rw [abs_of_nonneg hfu]
    calc
      _ ≤ Real.exp (3 * temperature) := replacement_exponential_le hν hν₂ hT t (u / v)
      _ ≤ M := by
        change Real.exp (3 * temperature) ≤ replacementScalarEnvelope temperature
        unfold replacementScalarEnvelope
        nth_rw 1 [← mul_one (Real.exp (3 * temperature))]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg temperature, pow_nonneg hT 3]) hExp
  · calc
      _ ≤ 12 * temperature * Real.exp (3 * temperature) :=
        scaled_replacement_exponential_deriv_abs_le hv (by norm_num) hν hν₂ hT
      _ ≤ M := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ hExp
        nlinarith [sq_nonneg temperature, pow_nonneg hT 3]
  · have h := (replacementExponential_iteratedDeriv_bounds (z := 0) hv (by norm_num) hν hν₂ hT).1
    change |iteratedDeriv 2 f 0 / 2| ≤ M
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ |iteratedDeriv 2 f 0| := by
        exact div_le_self (abs_nonneg _) (by norm_num)
      _ ≤ Real.exp (3 * temperature) * (36 * c ^ 2 + 33 * c) := h
      _ ≤ Real.exp (3 * temperature) * (144 * temperature ^ 2 + 66 * temperature) :=
        mul_le_mul_of_nonneg_left h₂ hExp
      _ ≤ M := by
        apply mul_le_mul_of_nonneg_left _ hExp
        nlinarith [sq_nonneg temperature, pow_nonneg hT 3]
  · intro u hu
    have h := replacementExponential_local_cubic_remainder hv hu hν hν₂ hT
    have hCoeff : Real.exp (3 * temperature) * (216 * c ^ 3 + 594 * c ^ 2 + 300 * c) ≤ M := by
      calc
        _ ≤ Real.exp (3 * temperature) *
            (1728 * temperature ^ 3 + 2376 * temperature ^ 2 + 600 * temperature) :=
          mul_le_mul_of_nonneg_left h₃ hExp
        _ ≤ M := by
          apply mul_le_mul_of_nonneg_left _ hExp
          nlinarith [sq_nonneg temperature, pow_nonneg hT 3]
    exact h.trans ((div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hCoeff (pow_nonneg (abs_nonneg u) _)))

/-- Retained and incoming arrays for one family of weighted score factors.
Zero weights represent coordinates outside a group. -/
structure ReplacementScoreFamily (C ι : Type*) where
  weight : C → ι → ℝ
  retainedRatio : C → ι → ℝ
  groupScale : C → ℝ
  scaledRow : C → ι → ℝ
  frequency : ℝ

namespace ReplacementScoreFamily

variable {C ι : Type*} [Fintype C] [Fintype ι]

/-- Common conditions for the exponential factors and their original weights. -/
structure Valid (F : ReplacementScoreFamily C ι) : Prop where
  weight_nonneg : ∀ c j, 0 ≤ F.weight c j
  weight_sum : ∀ c, ∑ j, F.weight c j = 1
  scale_ge : ∀ c j, 1 + |F.retainedRatio c j| ≤ F.groupScale c
  frequency_nonneg : 0 ≤ F.frequency
  frequency_le : F.frequency ≤ 2

/-- The scalar exponential update within a group. -/
def factor (F : ReplacementScoreFamily C ι) (temperature : ℝ) (c : C) (j : ι) (z : ℝ) : ℝ :=
  replacementExponential (F.retainedRatio c j) (F.groupScale c) F.frequency temperature z

/-- The weight-average of the incoming exponential factors. -/
def updated (F : ReplacementScoreFamily C ι) (temperature : ℝ) (c : C) : ℝ :=
  ∑ j, F.weight c j * F.factor temperature c j (F.scaledRow c j)

/-- Linear Taylor term of each normalized group score factor. -/
def linear (F : ReplacementScoreFamily C ι) (temperature : ℝ) (c : C) : ℝ :=
  ∑ j, F.weight c j * (deriv (F.factor temperature c j) 0 * F.scaledRow c j)

/-- Quadratic Taylor term of each normalized group score factor. -/
def quadratic (F : ReplacementScoreFamily C ι) (temperature : ℝ) (c : C) : ℝ :=
  ∑ j, F.weight c j * (iteratedDeriv 2 (F.factor temperature c j) 0 / 2 * F.scaledRow c j ^ 2)

/-- The remaining terms after expanding the scalar factors. -/
def remainder (F : ReplacementScoreFamily C ι) (temperature : ℝ) (c : C) : ℝ :=
  ∑ j, F.weight c j * (F.factor temperature c j (F.scaledRow c j) - 1 -
    deriv (F.factor temperature c j) 0 * F.scaledRow c j -
    iteratedDeriv 2 (F.factor temperature c j) 0 / 2 * F.scaledRow c j ^ 2)

/-- The weighted incoming moment summed over this family. -/
def moment (F : ReplacementScoreFamily C ι) (q : ℝ) : ℝ :=
  ∑ c, ∑ j, F.weight c j * |F.scaledRow c j| ^ q

theorem moment_nonneg (F : ReplacementScoreFamily C ι) (hF : F.Valid) (q : ℝ) : 0 ≤ F.moment q :=
  Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hF.weight_nonneg c j) (Real.rpow_nonneg (abs_nonneg _) _)))

omit [Fintype C] in
theorem updated_eq (F : ReplacementScoreFamily C ι) (hF : F.Valid) (temperature : ℝ) :
    F.updated temperature = 1 + F.linear temperature + F.quadratic temperature + F.remainder temperature := by
  funext c
  exact weighted_quadratic_expansion (F.factor temperature c) (F.weight c) (F.scaledRow c)
    (fun j => deriv (F.factor temperature c j) 0)
    (fun j => iteratedDeriv 2 (F.factor temperature c j) 0 / 2) (hF.weight_sum c)

omit [Fintype C] in
/-- Each group's own weighted moment controls its score displacements. -/
theorem displacement_abs_le (F : ReplacementScoreFamily C ι) (hF : F.Valid)
    {temperature q : ℝ} (hT : 0 ≤ temperature) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (c : C) :
    let U := replacementScalarEnvelope temperature
    let b := ∑ j, F.weight c j * |F.scaledRow c j| ^ q
    |F.linear temperature c| ≤ U * b ^ (1 / q) ∧
      |F.quadratic temperature c| ≤ U * b ^ (2 / q) ∧
      |F.remainder temperature c| ≤ 4 * U * b := by
  have hscalar (j : ι) := replacementScalarEnvelope_bounds (hF.scale_ge c j)
    hF.frequency_nonneg hF.frequency_le hT
  exact weighted_quadratic_expansion_bounds (F.factor temperature c)
    (F.weight c) (F.scaledRow c) (fun j => deriv (F.factor temperature c j) 0)
    (fun j => iteratedDeriv 2 (F.factor temperature c j) 0 / 2) (hF.weight_nonneg c)
    (hF.weight_sum c) (replacementScalarEnvelope_one_le hT) hq₂ hq₃
    (fun j => (hscalar j).1) (fun j => (hscalar j).2.1)
    (fun j => (hscalar j).2.2.1) (fun j => (hscalar j).2.2.2)

/-- Bounds on the three displacement vectors in terms of any upper bound
on the full family moment. -/
theorem displacement_norms_le (F : ReplacementScoreFamily C ι) (hF : F.Valid)
    {temperature q B : ℝ} (hT : 0 ≤ temperature) (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3)
    (hB : F.moment q ≤ B) :
    let U := replacementScalarEnvelope temperature
    ‖F.linear temperature‖ ≤ U * B ^ (1 / q) ∧
      ‖F.quadratic temperature‖ ≤ U * B ^ (2 / q) ∧
      ‖F.remainder temperature‖ ≤ 4 * U * B := by
  let U := replacementScalarEnvelope temperature
  have hU : 0 ≤ U := zero_le_one.trans (replacementScalarEnvelope_one_le hT)
  have hq : 0 < q := by linarith
  have hB₀ : 0 ≤ B := (F.moment_nonneg hF q).trans hB
  have hGroup (c : C) :
      |F.linear temperature c| ≤ U * B ^ (1 / q) ∧
        |F.quadratic temperature c| ≤ U * B ^ (2 / q) ∧
        |F.remainder temperature c| ≤ 4 * U * B := by
    let b := ∑ j, F.weight c j * |F.scaledRow c j| ^ q
    have hb₀ : 0 ≤ b := Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hF.weight_nonneg c j) (Real.rpow_nonneg (abs_nonneg _) _))
    have hb : b ≤ B := (Finset.single_le_sum (s := Finset.univ)
      (f := fun c => ∑ j, F.weight c j * |F.scaledRow c j| ^ q)
      (fun c _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (hF.weight_nonneg c j) (Real.rpow_nonneg (abs_nonneg _) _)))
      (Finset.mem_univ c)).trans hB
    obtain ⟨h₁, h₂, h₃⟩ := F.displacement_abs_le hF hT hq₂ hq₃ c
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb₀ hb (by positivity)) hU),
      h₂.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb₀ hb (by positivity)) hU),
      h₃.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩
  exact ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun c => by
      simpa only [Real.norm_eq_abs] using (hGroup c).1),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun c => by
      simpa only [Real.norm_eq_abs] using (hGroup c).2.1),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun c => by
      simpa only [Real.norm_eq_abs] using (hGroup c).2.2)⟩

end ReplacementScoreFamily

/-- A single constant for the outer cutoff controls all derivative orders. -/
def replacementCutoffConstant (K₁ K₂ K₃ : ℝ) : ℝ :=
  1 + 6 * K₁ + 2 * (36 * K₂ + 36 * K₁) + (216 * K₃ + 648 * K₂ + 336 * K₁)

private theorem replacementCutoffConstant_bounds {τ K₁ K₂ K₃ : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (h₃ : 0 ≤ K₃) :
    let C := replacementCutoffConstant K₁ K₂ K₃
    let D := C / τ ^ 3
    1 ≤ D ∧ 6 * K₁ / τ ≤ D ∧ (36 * K₂ + 36 * K₁) / τ ^ 2 ≤ D / 2 ∧
      (216 * K₃ + 648 * K₂ + 336 * K₁) / τ ^ 3 ≤ D := by
  let C := replacementCutoffConstant K₁ K₂ K₃
  let D := C / τ ^ 3
  have hP : 0 < τ ^ (3 : ℕ) := pow_pos hτ _
  have hP₁ : τ ^ (3 : ℕ) ≤ τ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hτ.le hτ₁ (show 1 ≤ (3 : ℕ) by decide)
  have hP₂ : τ ^ (3 : ℕ) ≤ τ ^ 2 := pow_le_pow_of_le_one hτ.le hτ₁ (by decide)
  have hC₀ : 1 ≤ C := by dsimp [C, replacementCutoffConstant]; linarith
  have hC₁ : 6 * K₁ ≤ C := by dsimp [C, replacementCutoffConstant]; linarith
  have hC₂ : 2 * (36 * K₂ + 36 * K₁) ≤ C := by dsimp [C, replacementCutoffConstant]; linarith
  have hC₃ : 216 * K₃ + 648 * K₂ + 336 * K₁ ≤ C := by
    dsimp [C, replacementCutoffConstant]
    linarith
  refine ⟨(le_div_iff₀ hP).mpr (by simpa only [one_mul] using hP₁.trans (hτ₁.trans hC₀)),
    ?_, ?_, div_le_div_of_nonneg_right hC₃ hP.le⟩
  · calc
      _ ≤ 6 * K₁ / τ ^ (3 : ℕ) := div_le_div_of_nonneg_left (by positivity) hP hP₁
      _ ≤ D := div_le_div_of_nonneg_right hC₁ hP.le
  · calc
      _ ≤ (36 * K₂ + 36 * K₁) / τ ^ (3 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) hP hP₂
      _ = (2 * (36 * K₂ + 36 * K₁) / τ ^ (3 : ℕ)) / 2 := by ring
      _ ≤ D / 2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hC₂ hP.le) (by norm_num)

/-- The scalar envelope grows at most exponentially in the inner smoothing
parameter, with an explicit absolute constant. -/
theorem replacementScalarEnvelope_le_exp {temperature : ℝ} (ht : 0 ≤ temperature) :
    replacementScalarEnvelope temperature ≤ 4927 * Real.exp (6 * temperature) := by
  let m := Real.exp (3 * temperature)
  have hm₁ : 1 ≤ m := Real.one_le_exp (by positivity)
  have htExp : temperature ≤ Real.exp temperature := by linarith [Real.add_one_le_exp temperature]
  have h₁ : temperature ≤ m := htExp.trans (Real.exp_le_exp.mpr (by linarith))
  have h₂ : temperature ^ 2 ≤ m := by
    calc
      _ ≤ (Real.exp temperature) ^ 2 := pow_le_pow_left₀ ht htExp 2
      _ = Real.exp ((2 : ℝ) * temperature) := by
        rw [← Real.exp_nat_mul]; norm_num
      _ ≤ m := Real.exp_le_exp.mpr (by linarith)
  have h₃ : temperature ^ 3 ≤ m := by
    calc
      _ ≤ (Real.exp temperature) ^ 3 := pow_le_pow_left₀ ht htExp 3
      _ = m := by dsimp [m]; rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ m * (4927 * m) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      linarith only [hm₁, h₁, h₂, h₃]
    _ = _ := by
      dsimp [m]
      rw [show 6 * temperature = 3 * temperature + 3 * temperature by ring, Real.exp_add]
      ring

set_option maxHeartbeats 1000000 in
/-- Pointwise conditional replacement Taylor remainder for the actual
weighted incoming exponential score factors. -/
theorem replacementScoreFamily_pointwise_remainder_le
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
    let v₀ : (C → ℝ) × (C' → ℝ) := (1, 1)
    let a := (F.linear temperature, G.linear temperature)
    let e := (F.quadratic temperature, G.quadratic temperature)
    let B := F.moment q + G.moment q
    let P := outerTestValue p v₀ +
      deriv (fun t : ℝ => outerTestValue p (v₀ + t • (a + e))) 0 +
      iteratedDeriv 2 (fun t : ℝ => outerTestValue p (v₀ + t • a)) 0 / 2
    |outerTestValue p (F.updated temperature, G.updated temperature) - P| ≤
      20480 * (4927 : ℝ) ^ 3 * (replacementCutoffConstant K₁ K₂ K₃ / p.scale ^ 3) *
        Real.exp (18 * temperature) * B := by
  let v₀ : (C → ℝ) × (C' → ℝ) := (1, 1)
  let a := (F.linear temperature, G.linear temperature)
  let e := (F.quadratic temperature, G.quadratic temperature)
  let r := (F.remainder temperature, G.remainder temperature)
  let B := F.moment q + G.moment q
  let U := replacementScalarEnvelope temperature
  let D := replacementCutoffConstant K₁ K₂ K₃ / p.scale ^ 3
  let f := fun t : ℝ => outerTestValue p (v₀ + t • (a + e))
  let g := fun t : ℝ => outerTestValue p (v₀ + (a + e) + t • r)
  let L := iteratedDeriv 2 (fun t : ℝ => outerTestValue p (v₀ + t • a)) 0
  have hBF : 0 ≤ F.moment q := F.moment_nonneg hF q
  have hBG : 0 ≤ G.moment q := G.moment_nonneg hG q
  have hB : 0 ≤ B := add_nonneg hBF hBG
  obtain ⟨hFA, hFE, hFR⟩ := F.displacement_norms_le hF hT hq₂ hq₃
    (show F.moment q ≤ B by dsimp [B]; linarith only [hBG])
  obtain ⟨hGA, hGE, hGR⟩ := G.displacement_norms_le hG hT hq₂ hq₃
    (show G.moment q ≤ B by dsimp [B]; linarith only [hBF])
  have hA : ‖a‖ ≤ U * B ^ (1 / q) := max_le hFA hGA
  have hE : ‖e‖ ≤ U * B ^ (2 / q) := max_le hFE hGE
  have hR : ‖r‖ ≤ 4 * U * B := max_le hFR hGR
  obtain ⟨hD, hD₁, hD₂, hD₃⟩ := replacementCutoffConstant_bounds hτ hτ₁
    ((abs_nonneg _).trans (hχ₁ 0)) ((abs_nonneg _).trans (hχ₂ 0)) ((abs_nonneg _).trans (hχ₃ 0))
  have hErr : |g 1 - f 0 - deriv f 0 - L / 2| ≤ 20480 * D * U ^ 3 * B :=
    outerTestValue_weighted_remainder_le p a e r hq₂ hq₃ hB (replacementScalarEnvelope_one_le hT)
      hD hτ hτ₁ ha hb hgain hgain' hχ hχ₀ hχ₁ hχ₂ hχ₃ hD₁ hD₂ hD₃ hA hE hR
  have hValues : (F.updated temperature, G.updated temperature) = v₀ + (a + e) + r := by
    rw [F.updated_eq hF, G.updated_eq hG]
    apply Prod.ext <;> simp only [v₀, a, e, r, Prod.fst_add, Prod.snd_add, add_assoc]
  have hP : outerTestValue p (F.updated temperature, G.updated temperature) -
      (outerTestValue p v₀ + deriv f 0 + L / 2) = g 1 - f 0 - deriv f 0 - L / 2 := by
    rw [hValues]
    simp only [g, f, one_smul, zero_smul, add_zero]
    ring
  change |outerTestValue p (F.updated temperature, G.updated temperature) -
    (outerTestValue p v₀ + deriv f 0 + L / 2)| ≤ _
  rw [hP]
  have hU := replacementScalarEnvelope_le_exp hT
  calc
    _ ≤ 20480 * D * U ^ 3 * B := hErr
    _ ≤ 20480 * D * (4927 * Real.exp (6 * temperature)) ^ 3 * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (replacementScalarEnvelope_one_le hT)) hU 3)
        (mul_nonneg (by norm_num) (zero_le_one.trans hD))) hB
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
      dsimp [D, B]
      ring

/-- The normalized weight of a retained score in the inner soft maximum. -/
def replacementOriginalWeight {ι : Type*} [Fintype ι] (rate : ℝ) (z : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (rate * z j) / ∑ k, Real.exp (rate * z k)

/-- The original soft maximum weights are an admissible probability vector. -/
theorem replacementOriginalWeight_normalized {ι : Type*} [Fintype ι] [Nonempty ι]
    (rate : ℝ) (z : ι → ℝ) :
    (∀ j, 0 ≤ replacementOriginalWeight rate z j) ∧
      ∑ j, replacementOriginalWeight rate z j = 1 := by
  have hS : 0 < ∑ j, Real.exp (rate * z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun j => div_nonneg (Real.exp_nonneg _) hS.le, ?_⟩
  simp only [replacementOriginalWeight, ← Finset.sum_div, div_self hS.ne']

/-- The positive weighted update factor is the ratio of the incoming to
retained exponential sums. This connects the outer test to the original
inner soft maximum without changing its centers. -/
theorem replacementInnerLogSum_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (rate : ℝ) (z shift : ι → ℝ) :
    rate⁻¹ * Real.log (∑ j, Real.exp (rate * (z j + shift j))) =
      rate⁻¹ * Real.log (∑ j, Real.exp (rate * z j)) +
        rate⁻¹ * Real.log (∑ j, replacementOriginalWeight rate z j * Real.exp (rate * shift j)) := by
  let A := ∑ j, Real.exp (rate * z j)
  let B := ∑ j, Real.exp (rate * (z j + shift j))
  have hA : 0 < A := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hB : 0 < B := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hS : (∑ j, replacementOriginalWeight rate z j * Real.exp (rate * shift j)) = B / A := by
    simp only [replacementOriginalWeight, div_mul_eq_mul_div, ← Finset.sum_div, ← Real.exp_add,
      ← mul_add, A, B]
  rw [hS, Real.log_div hB.ne' hA.ne']
  change rate⁻¹ * Real.log B = rate⁻¹ * Real.log A + rate⁻¹ * (Real.log B - Real.log A)
  ring

end ModerateDeviations
