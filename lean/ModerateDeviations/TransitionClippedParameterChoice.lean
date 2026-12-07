import ModerateDeviations.TransitionInnerCorridorScale
import ModerateDeviations.TransitionClippedScale
import ModerateDeviations.TransitionClippedGaussianEndpointTail

/-! Simultaneous numerical choices for the clipped comparison. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT

noncomputable section

/-- The dimension-free numerical conditions needed by the three clipping
corridors, after the common powers of the logarithmic scale are extracted. -/
structure TransitionClippedParameterBounds (r m K ε θ L : ℝ) : Prop where
  theta_le_one : θ ≤ 1
  inner_outer : K / ε * θ ≤ 1
  mean_coefficient :
    2 * Real.sqrt (m + 2) * Real.sqrt (4 * θ / ε + 10 / K) +
      4 * ε * (m + 2) + θ / ε ^ 2 ≤ r / 2
  square_coefficient :
    8 * Real.sqrt ((m + 2) * ε * θ) + 16 * (m + 2) * ε ^ 2 ≤ r
  shift_covariance_coefficient : 8 * θ / ε + 20 / K ≤ r ^ 2 / (8 * (m + 1))
  baseline_coefficient : 4 * (9 * θ / ε + 20 / K) ≤ r / 2
  scaled_budget : L * θ ≤ r / 2

/-- First choose the inner-cutoff multiplier and the outer radius. For any
remaining linear error coefficient, choose the allowable value of theta
afterward. The same constants control numerator, denominator and covariance. -/
theorem transitionClipped_parameters_exist {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) :
    ∃ K > 0, ∃ ε > 0, ε ≤ 1 / 4 ∧ ∀ L ≥ 0, ∃ θ₀ > 0,
      ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ θ₀ → TransitionClippedParameterBounds r m K ε θ L := by
  let A := m + 2
  have hA : 0 < A := by dsimp [A]; positivity
  let γ := min (r ^ 2 / (64 * A)) (r / 18)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  let K := 20 / γ
  have hK : 0 < K := by dsimp [K]; positivity
  let ε := min (1 / 4) (r / (64 * A))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₄ : ε ≤ 1 / 4 := min_le_left _ _
  refine ⟨K, hK, ε, hε, hε₄, ?_⟩
  intro L hL
  let θ₁ := min 1 (ε / K)
  let θ₂ := min (ε * γ / 8) (r * ε ^ 2 / 8)
  let θ₃ := min (r ^ 2 / (256 * A * ε)) (r / (2 * (L + 1)))
  let θ₀ := min θ₁ (min θ₂ θ₃)
  have hθ₁ : 0 < θ₁ := lt_min (by norm_num) (by positivity)
  have hθ₂ : 0 < θ₂ := lt_min (by positivity) (by positivity)
  have hθ₃ : 0 < θ₃ := lt_min (by positivity) (by positivity)
  refine ⟨θ₀, lt_min hθ₁ (lt_min hθ₂ hθ₃), ?_⟩
  intro θ hθ hθ₀
  have hθa : θ ≤ θ₁ := hθ₀.trans (min_le_left _ _)
  have hθb : θ ≤ θ₂ := hθ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθc : θ ≤ θ₃ := hθ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hOne : θ ≤ 1 := hθa.trans (min_le_left _ _)
  have hInner : K / ε * θ ≤ 1 := by
    have he := hθa.trans (min_le_right (1 : ℝ) (ε / K))
    calc
      _ ≤ K / ε * (ε / K) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by field_simp [hε.ne', hK.ne']
  have hγL : γ ≤ r ^ 2 / (64 * A) := min_le_left _ _
  have hγR : γ ≤ r / 18 := min_le_right _ _
  have hCoeffK : 10 / K = γ / 2 := by
    dsimp only [K]
    field_simp [hγ.ne']
    ring
  have hCoeffθ : 4 * θ / ε ≤ γ / 2 := by
    have he := hθb.trans (min_le_left (ε * γ / 8) (r * ε ^ 2 / 8))
    refine ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4)) hε.le)).trans_eq ?_
    field_simp [hε.ne']
    ring
  have hCoeff : 4 * θ / ε + 10 / K ≤ γ := by linarith only [hCoeffθ, hCoeffK]
  have hMeanSqrt : 2 * Real.sqrt A * Real.sqrt (4 * θ / ε + 10 / K) ≤ r / 4 := by
    have ha := mul_le_mul_of_nonneg_left (hCoeff.trans hγL) hA.le
    have hS : A * (4 * θ / ε + 10 / K) ≤ (r / 8) ^ 2 := by
      refine ha.trans_eq ?_
      field_simp [hA.ne']
      ring
    have hh := Real.sqrt_le_sqrt hS
    rw [Real.sqrt_mul hA.le, Real.sqrt_sq (by positivity : 0 ≤ r / 8)] at hh
    linarith only [hh]
  have hεR : ε ≤ r / (64 * A) := min_le_right _ _
  have hLin : 4 * ε * A ≤ r / 16 := by
    have h := mul_le_mul_of_nonneg_left hεR (show 0 ≤ 4 * A by positivity)
    have he : 4 * A * (r / (64 * A)) = r / 16 := by field_simp [hA.ne']; ring
    rw [he] at h
    linarith only [h, show 4 * ε * A = 4 * A * ε by ring]
  have hMeanBias : θ / ε ^ 2 ≤ r / 8 := by
    have he := hθb.trans (min_le_right (ε * γ / 8) (r * ε ^ 2 / 8))
    apply (div_le_iff₀ (pow_pos hε _)).2
    exact he.trans_eq (by ring)
  have hVSqrt : 8 * Real.sqrt (A * ε * θ) ≤ r / 2 := by
    have he := hθc.trans (min_le_left (r ^ 2 / (256 * A * ε)) (r / (2 * (L + 1))))
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ A * ε by positivity)
    have hSq : A * ε * θ ≤ (r / 16) ^ 2 := by
      refine h.trans_eq ?_
      field_simp [hA.ne', hε.ne']
      ring
    have h := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_sq (by positivity : 0 ≤ r / 16)] at h
    linarith only [h]
  have hVLin : 16 * A * ε ^ 2 ≤ r / 4 := by
    have he : ε ^ 2 ≤ ε := by
      nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr (show ε ≤ 1 by linarith only [hε₄]))]
    have h := mul_le_mul_of_nonneg_left (he.trans hεR) (show 0 ≤ 16 * A by positivity)
    exact h.trans_eq (by field_simp [hA.ne']; ring)
  have hCov : 8 * θ / ε + 20 / K ≤ r ^ 2 / (8 * (m + 1)) := by
    have hb : 8 * θ / ε + 20 / K ≤ r ^ 2 / (32 * A) := by
      calc
        _ = 2 * (4 * θ / ε + 10 / K) := by ring
        _ ≤ 2 * (r ^ 2 / (64 * A)) :=
          mul_le_mul_of_nonneg_left (hCoeff.trans hγL) (by norm_num)
        _ = _ := by ring_nf
    refine hb.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
    dsimp only [A]
    linarith only [hm]
  have hBase : 4 * (9 * θ / ε + 20 / K) ≤ r / 2 := by
    have h1 : 0 ≤ 10 / K := by positivity
    have h2 := hCoeff.trans hγR
    rw [mul_div_assoc] at h2
    rw [mul_div_assoc, show 20 / K = 2 * (10 / K) by ring]
    linarith only [h1, h2]
  have hScale : L * θ ≤ r / 2 := by
    have he := hθc.trans (min_le_right (r ^ 2 / (256 * A * ε)) (r / (2 * (L + 1))))
    calc
      _ ≤ (L + 1) * θ := mul_le_mul_of_nonneg_right (by linarith) hθ
      _ ≤ (L + 1) * (r / (2 * (L + 1))) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by field_simp [show L + 1 ≠ 0 by positivity]; ring
  refine ⟨hOne, hInner, ?_, ?_, hCov, hBase, hScale⟩
  · change 2 * Real.sqrt A * Real.sqrt (4 * θ / ε + 10 / K) + 4 * ε * A + θ / ε ^ 2 ≤ _
    linarith only [hMeanSqrt, hLin, hMeanBias, hr]
  · change 8 * Real.sqrt (A * ε * θ) + 16 * A * ε ^ 2 ≤ _
    exact (add_le_add hVSqrt hVLin).trans (by linarith only [hr])

/-- The numerical choices give the Bernstein and baseline covariance bounds
at the original scales. -/
theorem transitionClipped_parameter_corridor_bounds
    {r m K ε L x H β : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hK : 0 < K) (hε : 0 < ε) (hε₄ : ε ≤ 1 / 4)
    (hx : 1 ≤ x) (hH : 1 ≤ H) (hβ : 0 < β) (hzH : (1 + x) ^ 2 ≤ 4 * H) :
    let z := 1 + x
    let θ := β * (H / z) ^ 3
    let v := ε * z / H
    let h := K * β * H / z ^ 2
    let u := (m + 2) * H
    TransitionClippedParameterBounds r m K ε θ L →
    0 < v ∧ 0 < h ∧ h ≤ v ∧ z * v ≤ 1 ∧
    2 * Real.sqrt u * Real.sqrt (4 * (β / v) + 10 * β / h) +
        4 * v * u + β / v ^ 2 ≤ r * x ∧
    2 * Real.sqrt u * Real.sqrt (v * β) + 4 * v ^ 2 * u ≤ r ∧
    8 * (β / v) + 20 * β / h ≤ (r ^ 2 / (8 * (m + 1))) * (z ^ 2 / H) ∧
    9 * (β / v) + 20 * β / h ≤ r / 2 := by
  intro z θ v h u hp
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2x : z ≤ 2 * x := by dsimp [z]; linarith only [hx]
  have hA : 0 ≤ m + 2 := by positivity
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  have hh : 0 < h := by dsimp only [h]; positivity
  have hzH' : z ^ 2 / H ≤ 4 := (div_le_iff₀ hH₀).2 (by simpa only [mul_comm] using hzH)
  have hScales := transitionClipped_conditional_scales hH hz hβ.le hε hK.le hzH hp.theta_le_one
  have hRatio : h / v = (K / ε) * θ / H := hScales.1
  have hHv : h ≤ v := by
    apply (div_le_one₀ hv).1
    rw [hRatio]
    exact (div_le_self (by positivity) hH).trans hp.inner_outer
  have hzv : z * v ≤ 1 := by
    change z * (ε * z / H) ≤ 1
    rw [show z * (ε * z / H) = ε * (z ^ 2 / H) by ring]
    have hE := mul_le_mul_of_nonneg_right hε₄ (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [mul_le_mul_of_nonneg_left hzH' hε.le, hE]
  have hB := transitionInnerCorridor_mean_square_scales hH hz hβ hε hK hA hzH
  have hMean :
      2 * Real.sqrt u * Real.sqrt (4 * (β / v) + 10 * β / h) + 4 * v * u + β / v ^ 2 ≤ r * x := by
    refine hB.1.trans ((mul_le_mul_of_nonneg_left hp.mean_coefficient hz.le).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hz2x (show 0 ≤ r / 2 by positivity)]
  have hSquare : 2 * Real.sqrt u * Real.sqrt (v * β) + 4 * v ^ 2 * u ≤ r :=
    hB.2.trans hp.square_coefficient
  have hBeta : β / v ≤ (θ / ε) * (z ^ 2 / H) := by
    have hId : β / v = ((θ / ε) * (z ^ 2 / H)) / H := by
      dsimp only [v, θ]
      field_simp [hH₀.ne', hz.ne', hε.ne']
      ring
    rw [hId]
    exact div_le_self (by positivity) hH
  have hInner : β / h = (z ^ 2 / H) / K := by
    dsimp only [h]
    field_simp [hH₀.ne', hz.ne', hK.ne', hβ.ne']
    ring
  have hCov : 8 * (β / v) + 20 * β / h ≤
      (r ^ 2 / (8 * (m + 1))) * (z ^ 2 / H) := by
    rw [mul_div_assoc, hInner]
    calc
      _ ≤ 8 * ((θ / ε) * (z ^ 2 / H)) + 20 * ((z ^ 2 / H) / K) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hBeta (by norm_num)) _
      _ = (8 * θ / ε + 20 / K) * (z ^ 2 / H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.shift_covariance_coefficient (by positivity)
  have hBaseline : 9 * (β / v) + 20 * β / h ≤ r / 2 := by
    rw [mul_div_assoc, hInner]
    calc
      _ ≤ 9 * ((θ / ε) * (z ^ 2 / H)) + 20 * ((z ^ 2 / H) / K) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hBeta (by norm_num)) _
      _ = (9 * θ / ε + 20 / K) * (z ^ 2 / H) := by ring
      _ ≤ (9 * θ / ε + 20 / K) * 4 :=
        mul_le_mul_of_nonneg_left hzH' (by positivity)
      _ = 4 * (9 * θ / ε + 20 / K) := by ring
      _ ≤ _ := hp.baseline_coefficient
  exact ⟨hv, hh, hHv, hzv, hMean, hSquare, hCov, hBaseline⟩

/-- With the chosen covariance coefficient, the Gaussian mean leaves its
corridor with probability at most the target exponential error. -/
theorem transitionClipped_gaussian_mean_corridor {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ) {r m x H : ℝ}
    (hr : 0 < r) (hm : 0 ≤ m) (hx : 1 ≤ x) (hH : 1 ≤ H) (hDim : dimensionLog d ≤ H)
    (hD : ∀ j, (D * D.transpose) j j ≤
      (r ^ 2 / (8 * (m + 1))) * ((1 + x) ^ 2 / H)) :
    (gaussianLaw D).real {w | r * x < ‖w‖} ≤ Real.exp (-(m * H)) := by
  let z := 1 + x
  let V := (r ^ 2 / (8 * (m + 1))) * (z ^ 2 / H)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hz : 0 < z := by dsimp only [z]; positivity
  have hz2x : z ≤ 2 * x := by dsimp only [z]; linarith only [hx]
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hV : 0 < V := by dsimp only [V]; positivity
  refine gaussianLaw_norm_tail_le_exp_of_dimensionLog_le D hV (mul_nonneg hr.le hx₀.le)
    hD ?_
  apply (le_div_iff₀ (by positivity : 0 < 2 * V)).2
  calc
    _ ≤ ((m + 1) * H) * (2 * V) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [hDim, show (m + 1) * H = m * H + H by ring]
    _ = r ^ 2 * z ^ 2 / 4 := by
      dsimp only [V]
      field_simp [hH₀.ne', show m + 1 ≠ 0 by positivity]
      ring
    _ ≤ (r * x) ^ 2 := by
      have hS := pow_le_pow_left₀ hz.le hz2x 2
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg r))
        (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

/-- The coefficient of theta in the covariance Bernstein radius, after
multiplying the radius by the squared threshold scale. -/
def transitionClippedCovarianceWidthConstant (m K : ℝ) : ℝ :=
  64 * Real.sqrt (m + 2) * Real.sqrt K + 128 * (m + 2) * K ^ 2

/-- The coefficient of theta in the conditional denominator Bernstein radius,
after multiplying the radius by the squared threshold scale. -/
def transitionClippedDenominatorWidthConstant (m K : ℝ) : ℝ :=
  16 * Real.sqrt (2 * (m + 2)) * K + 64 * (m + 2) * K ^ 2

/-- Both actual Bernstein fluctuation radii, and their contribution to the
conditional relative error, have linear bounds in theta. -/
theorem transitionClipped_fluctuation_scales
    {m K ε x H β : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hε : 0 < ε)
    (hx : 1 ≤ x) (hH : 1 ≤ H) (hβ : 0 ≤ β) (hzH : (1 + x) ^ 2 ≤ 4 * H) :
    let z := 1 + x
    let θ := β * (H / z) ^ 3
    let h := K * β * H / z ^ 2
    let u := (m + 2) * H
    let δ := 2 * Real.sqrt u * Real.sqrt (4 * h * β) + 4 * (2 * h ^ 2) * u
    let t := 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u
    θ ≤ 1 →
    z ^ 2 * δ ≤ transitionClippedCovarianceWidthConstant m K * θ ∧
    z ^ 2 * t ≤ transitionClippedDenominatorWidthConstant m K * θ ∧
    h * z ^ 3 + z ^ 2 * δ + z * x * t ≤
      (16 * K + transitionClippedCovarianceWidthConstant m K +
        transitionClippedDenominatorWidthConstant m K) * θ := by
  intro z θ h u δ t hθ₁
  let A := m + 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hz : 0 < z := by dsimp only [z]; linarith only [hx]
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hScales := transitionClipped_conditional_scales hH hz hβ hε hK hzH hθ₁
  obtain ⟨_, hRow, hQS, hQL, hTL, _, _, _⟩ := hScales
  have hδEq : δ = 4 * Real.sqrt A * Real.sqrt (h * β * H) + 8 * A * (h ^ 2 * H) := by
    have hFour : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hRoot : Real.sqrt (4 * h * β) = 2 * Real.sqrt (h * β) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hFour]
    dsimp only [δ, u]
    rw [hRoot, Real.sqrt_mul hA, Real.sqrt_mul (mul_nonneg hh hβ)]
    ring
  have htEq : t = 2 * Real.sqrt (2 * A) * (h * Real.sqrt H) + 4 * A * (h ^ 2 * H) := by
    dsimp only [t, u]
    rw [Real.sqrt_mul hA, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq hh, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hδ : z ^ 2 * δ ≤ transitionClippedCovarianceWidthConstant m K * θ := by
    rw [hδEq]
    calc
      _ = (4 * Real.sqrt A) * (z ^ 2 * Real.sqrt (h * β * H)) +
          (8 * A) * (z ^ 2 * (h ^ 2 * H)) := by ring
      _ ≤ (4 * Real.sqrt A) * (16 * Real.sqrt K * θ) +
          (8 * A) * (16 * K ^ 2 * θ) :=
        add_le_add (mul_le_mul_of_nonneg_left hQS (by positivity))
          (mul_le_mul_of_nonneg_left hQL (by positivity))
      _ = _ := by dsimp only [transitionClippedCovarianceWidthConstant, A]; ring
  have ht : z ^ 2 * t ≤ transitionClippedDenominatorWidthConstant m K * θ := by
    rw [htEq]
    calc
      _ = (2 * Real.sqrt (2 * A)) * (z ^ 2 * (h * Real.sqrt H)) +
          (4 * A) * (z ^ 2 * (h ^ 2 * H)) := by ring
      _ ≤ (2 * Real.sqrt (2 * A)) * (8 * K * θ) +
          (4 * A) * (16 * K ^ 2 * θ) :=
        add_le_add (mul_le_mul_of_nonneg_left hTL (by positivity))
          (mul_le_mul_of_nonneg_left hQL (by positivity))
      _ = _ := by dsimp only [transitionClippedDenominatorWidthConstant, A]; ring
  refine ⟨hδ, ht, ?_⟩
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have hzxt : z * x * t ≤ z ^ 2 * t := by
    have hxz : x ≤ z := by dsimp only [z]; linarith
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hxz hz.le).trans_eq (by ring)) ht₀
  exact (add_le_add (add_le_add hRow hδ) (hzxt.trans ht)).trans_eq (by ring)

/-- An allowance for the two linear coefficients makes both actual fluctuation
radii fit in half the geometric corridor. -/
theorem transitionClipped_parameter_fluctuations_fit
    {r m K ε L x H β : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hε : 0 < ε)
    (hx : 1 ≤ x) (hH : 1 ≤ H) (hβ : 0 ≤ β) (hzH : (1 + x) ^ 2 ≤ 4 * H)
    (hL : transitionClippedCovarianceWidthConstant m K + transitionClippedDenominatorWidthConstant m K ≤ L) :
    let z := 1 + x
    let θ := β * (H / z) ^ 3
    let h := K * β * H / z ^ 2
    let u := (m + 2) * H
    let δ := 2 * Real.sqrt u * Real.sqrt (4 * h * β) + 4 * (2 * h ^ 2) * u
    let t := 2 * Real.sqrt u * Real.sqrt (2 * h ^ 2) + 4 * h ^ 2 * u
    TransitionClippedParameterBounds r m K ε θ L → δ ≤ r / 2 ∧ t ≤ r / 2 := by
  intro z θ h u δ t hp
  have hθ : 0 ≤ θ := by dsimp only [θ, z]; positivity
  have hz : 1 ≤ z := by dsimp only [z]; linarith only [hx]
  have hzSq : 1 ≤ z ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hz 2
  have hh : 0 ≤ h := by dsimp only [h, z]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hδ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have hOne : δ + t ≤ z ^ 2 * (δ + t) :=
    le_mul_of_one_le_left (add_nonneg hδ₀ ht₀) hzSq
  have hScales := transitionClipped_fluctuation_scales hm hK hε hx hH hβ hzH hp.theta_le_one
  have hSum : z ^ 2 * (δ + t) ≤ L * θ := by
    rw [mul_add]
    exact (add_le_add hScales.1 hScales.2.1).trans
      ((le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hL hθ)))
  have hBoth := hOne.trans (hSum.trans hp.scaled_budget)
  exact ⟨(le_add_of_nonneg_right ht₀).trans hBoth, (le_add_of_nonneg_left hδ₀).trans hBoth⟩

end

end ModerateDeviations
