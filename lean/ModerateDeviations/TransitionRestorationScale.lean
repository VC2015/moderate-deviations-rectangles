import ModerateDeviations.TransitionMaximum

/-! Threshold and moment scales in the restoration of large rows. -/

open MeasureTheory ProbabilityTheory RectangleCLT

namespace ModerateDeviations

noncomputable section

theorem transitionLogScale_lower_bounds {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {x : ℝ} (hx : 1 ≤ x) :
    let H := transitionLogScale n d x
    Real.log (n : ℝ) ≤ H ∧ 1 + x ≤ H ∧ (1 + x) ^ 2 ≤ 4 * H := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one hd
  have hLog : dimensionLog n = 1 + Real.log (n : ℝ) := by
    unfold dimensionLog
    rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (zero_lt_one.trans_le hn')), Real.log_exp]
  dsimp only
  rw [transitionLogScale_eq hn hd x, hLog]
  have hn₀ := Real.log_nonneg hn'
  have hxs : 0 ≤ x * (x - 1) := mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr hx)
  refine ⟨by nlinarith only [hd', sq_nonneg x], by nlinarith only [hn₀, hd', hxs], ?_⟩
  have hs : 0 ≤ (3 * x + 1) * (x - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hx)
  nlinarith only [hn₀, hd', hs]

theorem transitionRectangleRate_eq_normalizedMomentSum {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (μ : Measure Ω) (X : Fin n → Ω → Vector d) (hn : 0 < n) (hd : 0 < d)
    {q x : ℝ} (hq : 0 < q) (hx : 1 ≤ x) :
    transitionRectangleRate n d q (transitionAverageEnvelopeMoment μ X q) x =
      transitionNormalizedMomentSum μ X q * (transitionLogScale n d x / (1 + x)) ^ q := by
  have hM := transitionAverageEnvelopeMoment_nonneg μ X q
  have hx' : 0 < 1 + x := by linarith
  have hH := hx'.le.trans (transitionLogScale_lower_bounds hn hd hx).2.1
  rw [transitionNormalizedMomentSum_eq μ X hn hq, transitionRectangleRate,
    mul_div_assoc, Real.mul_rpow hM (div_nonneg hH hx'.le), mul_assoc]

/-- Substitution of the outer cut-off into the count, second-moment and
standardized third-moment budgets. -/
theorem transitionRestoration_cutoff_scales {Rq H z ε q : ℝ}
    (hRq : 0 ≤ Rq) (hH : 0 < H) (hz : 0 < z) (hε : 0 < ε) (hq : q ≠ 0) :
    let v := ε * z / H
    let η := Rq * (H / z) ^ q
    Rq * v ^ (-q) = ε ^ (-q) * η ∧
      Rq * v ^ (2 - q) = ε ^ (2 - q) * η * (z / H) ^ 2 ∧
      Rq ^ (2 / q) = η ^ (2 / q) * (z / H) ^ 2 ∧
      Rq * v ^ (3 - q) * (H / z) ^ 3 = ε ^ (3 - q) * η := by
  intro v η
  have hzh := div_pos hz hH
  have hhz := div_pos hH hz
  have hInv : (H / z)⁻¹ = z / H := inv_div _ _
  have hNeg : (z / H) ^ (-q) = (H / z) ^ q := by
    rw [← hInv, Real.inv_rpow hhz.le, Real.rpow_neg hhz.le, inv_inv]
  have hv (r : ℝ) : v ^ r = ε ^ r * (z / H) ^ r := by
    rw [show v = ε * (z / H) by unfold v; ring, Real.mul_rpow hε.le hzh.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv, hNeg]
    unfold η
    ring
  · rw [hv, sub_eq_add_neg (2 : ℝ), Real.rpow_add hzh, hNeg, Real.rpow_two]
    unfold η
    ring
  · unfold η
    rw [Real.mul_rpow hRq (Real.rpow_nonneg hhz.le _), ← Real.rpow_mul hhz.le,
      show q * (2 / q) = 2 by field_simp [hq], Real.rpow_two]
    field_simp [hH.ne', hz.ne']
  · rw [hv, sub_eq_add_neg (3 : ℝ), Real.rpow_add hzh, hNeg,
      show (z / H) ^ (3 : ℝ) = (z / H) ^ (3 : ℕ) from Real.rpow_natCast _ 3]
    unfold η
    field_simp [hH.ne', hz.ne']
    ring

/-- In units of the Gaussian relative covariance estimate, the retained
second-moment error is linear in the discard count. Before multiplying by
the tail scale, the error is uniformly small on the moderate-count masks. -/
theorem transitionRestoration_rawMoment_budget {Rq H z ε q r : ℝ}
    (hRq : 0 ≤ Rq) (hH : 0 < H) (hz : 1 ≤ z) (hε : 0 < ε) (hq : q ≠ 0)
    (hHscale : z ^ 2 ≤ 4 * H) (hr : 0 ≤ r) (hr₂ : r ≤ z ^ 2) :
    let v := ε * z / H
    let η := Rq * (H / z) ^ q
    let δ := 2 * Rq * v ^ (2 - q) + r * Rq ^ (2 / q)
    0 ≤ η ∧ 0 ≤ δ ∧
      z ^ 2 * δ ≤ 16 * (2 * ε ^ (2 - q) * η + r * η ^ (2 / q)) ∧
      δ ≤ 16 * (2 * ε ^ (2 - q) * η + η ^ (2 / q)) := by
  intro v η δ
  have hz₀ := zero_lt_one.trans_le hz
  have ⟨_, h₂, hq₂, _⟩ := transitionRestoration_cutoff_scales hRq hH hz₀ hε hq
  change Rq * v ^ (2 - q) = ε ^ (2 - q) * η * (z / H) ^ 2 at h₂
  change Rq ^ (2 / q) = η ^ (2 / q) * (z / H) ^ 2 at hq₂
  have hη : 0 ≤ η := mul_nonneg hRq (Real.rpow_nonneg (div_nonneg hH.le hz₀.le) _)
  have hE : 0 ≤ 2 * ε ^ (2 - q) * η := by positivity
  have hηq : 0 ≤ η ^ (2 / q) := Real.rpow_nonneg hη _
  have hRad : z ^ 2 * (z / H) ^ 2 ≤ 16 := by
    have h := pow_le_pow_left₀ (div_nonneg (sq_nonneg z) hH.le)
      (show z ^ 2 / H ≤ 4 from (div_le_iff₀ hH).mpr hHscale) 2
    calc
      _ = (z ^ 2 / H) ^ 2 := by rw [div_pow, div_pow]; ring
      _ ≤ _ := by norm_num at h ⊢; exact h
  have hδ : δ = (2 * ε ^ (2 - q) * η + r * η ^ (2 / q)) * (z / H) ^ 2 := by
    change 2 * Rq * v ^ (2 - q) + r * Rq ^ (2 / q) = _
    rw [mul_assoc, h₂, hq₂]
    ring
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  refine ⟨hη, hδ₀, ?_, ?_⟩
  · rw [hδ, mul_left_comm, mul_comm 16]
    exact mul_le_mul_of_nonneg_left hRad (add_nonneg hE (mul_nonneg hr hηq))
  · have hz₂ : 1 ≤ z ^ 2 := one_le_pow₀ hz
    have hFirst : (z / H) ^ 2 ≤ 16 :=
      (le_mul_of_one_le_left (sq_nonneg _) hz₂).trans hRad
    calc
      δ = (2 * ε ^ (2 - q) * η) * (z / H) ^ 2 + r * (η ^ (2 / q) * (z / H) ^ 2) := by
        rw [hδ]
        ring
      _ ≤ (2 * ε ^ (2 - q) * η) * 16 + z ^ 2 * (η ^ (2 / q) * (z / H) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hFirst hE) (mul_le_mul_of_nonneg_right hr₂ (by positivity))
      _ = (2 * ε ^ (2 - q) * η) * 16 + η ^ (2 / q) * (z ^ 2 * (z / H) ^ 2) := by ring
      _ ≤ (2 * ε ^ (2 - q) * η) * 16 + η ^ (2 / q) * 16 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hRad hηq) _
      _ = 16 * (2 * ε ^ (2 - q) * η + η ^ (2 / q)) := by ring

theorem Observations.transitionRectangleRate_ge_inv_sample {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}
    (h : Observations μ X) {q x : ℝ} (hq : 2 ≤ q) (hq₃ : q ≤ 3) (hx : 1 ≤ x)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    (n : ℝ)⁻¹ ≤ transitionRectangleRate n d q (transitionAverageEnvelopeMoment μ X q) x := by
  have hn : 0 < n := by have := h.sampleSize; omega
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq₀ : 0 < q := by linarith
  have hScale := (transitionLogScale_lower_bounds hn h.dimension hx).2.1
  have hM := h.transitionAverageEnvelopeMoment_one_le hq hMom
  have hx' : 0 < 1 + x := by linarith
  have hBase : 1 ≤ transitionAverageEnvelopeMoment μ X q * transitionLogScale n d x / (1 + x) := by
    apply (le_div_iff₀ hx').mpr
    simpa only [one_mul] using hScale.trans (le_mul_of_one_le_left (hx'.le.trans hScale) hM)
  have hPower : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (1 - q / 2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  unfold transitionRectangleRate
  exact hPower.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) _)
    (Real.one_le_rpow hBase hq₀.le))

/-- The exponentially small clipped remainder is within the transition
moment budget, once the reference Gaussian exit satisfies its tail floor. -/
theorem transitionRestoration_exp_remainder_le {n : ℕ} (hn : 0 < n)
    {H p C m η : ℝ} (hLog : Real.log (n : ℝ) ≤ H)
    (hFloor : Real.exp (-(C * H)) ≤ p) (hm : C + 1 ≤ m) (hη : (n : ℝ)⁻¹ ≤ η) :
    Real.exp (-(m * H)) / p ≤ η := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH := (Real.log_nonneg hn').trans hLog
  have hp := (Real.exp_pos _).trans_le hFloor
  calc
    _ ≤ Real.exp (-(m * H)) / Real.exp (-(C * H)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hFloor
    _ = Real.exp (-(m * H) - -(C * H)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hm hH, hLog])
    _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hn')]
    _ ≤ η := hη

/-- A single finite signed face gives a uniform Gaussian lower bound at the
moderate threshold scale, including singular correlation matrices. -/
theorem transitionRectangle_gaussianExit_exp_floor {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : ∀ j, (F * F.transpose) j j = 1)
    {I : Finset (TransitionFace d)} (hI : I.Nonempty) {b : TransitionFace d → ℝ}
    {x : ℝ} (hx : 1 ≤ x) (hb : ∀ f ∈ I, b f ≤ 2 * x) :
    let C := 9 + |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
    Real.exp (-(C * x ^ 2)) ≤ gaussianExitProbability (gaussianLaw F) (transitionRectangle I b) := by
  intro C
  let t := (gaussianReal 0 1).real (Set.Ioi (2 * x))
  have hx₀ := zero_le_one.trans hx
  have ht : 0 < t := standardUpperTail_pos (by positivity : 0 ≤ 2 * x)
  have Htail := log_inv_standardUpperTail_le (by positivity : 0 ≤ 2 * x)
  change Real.log (1 / t) ≤
    -Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) + (2 * x + 1) ^ 2 at Htail
  have hSq : (2 * x + 1) ^ 2 ≤ 9 * x ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * x + 1)
      (show 2 * x + 1 ≤ 3 * x by linarith) 2
    nlinarith only [h]
  have hx₂ : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hCost : Real.log (1 / t) ≤ C * x ^ 2 := by
    calc
      _ ≤ |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))| + 9 * x ^ 2 :=
        Htail.trans (add_le_add (neg_le_abs _) hSq)
      _ ≤ _ := by
        have h := le_mul_of_one_le_right
          (abs_nonneg (Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)))) hx₂
        unfold C
        linarith only [h]
  rw [one_div, Real.log_inv] at hCost
  calc
    _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr (by linarith)
    _ = t := Real.exp_log ht
    _ ≤ _ := transitionRectangle_gaussianExit_ge_standardUpperTail F hF hI hb

end

end ModerateDeviations
