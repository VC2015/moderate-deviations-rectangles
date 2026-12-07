import ModerateDeviations.HeterogeneousGoodState
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor

/-!
# Local derivatives of the heterogeneous replacement score

For the proof headed “Self-normalized comparison with different observation
covariances” (frozen manuscript label `app:hetero`), the score
`g (v_t (h / v_C))` must have uniformly bounded derivatives up to order three
on the local Taylor interval. We use the explicit scalar derivatives to
keep the dependence on the retained group scale visible.
-/

noncomputable section

namespace ModerateDeviations

private def scoreRoot (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

private theorem scoreRoot_pos (x : ℝ) : 0 < scoreRoot x :=
  Real.sqrt_pos.mpr (by positivity)

private theorem scoreRoot_sq (x : ℝ) : scoreRoot x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem scoreRoot_one_le (x : ℝ) : 1 ≤ scoreRoot x := by
  simpa only [scoreRoot, Real.sqrt_one] using
    Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by linarith [sq_nonneg x])

private theorem hasDerivAt_scoreRoot (x : ℝ) :
    HasDerivAt scoreRoot (x / scoreRoot x) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1
    norm_num [id]
  have h := hsq.sqrt hpos.ne'
  change HasDerivAt scoreRoot (2 * x / (2 * scoreRoot x)) x at h
  rw [mul_div_mul_left x (scoreRoot x) (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

private theorem hasDerivAt_invScoreRoot (x : ℝ) :
    HasDerivAt (fun y => (scoreRoot y)⁻¹) (-x / scoreRoot x ^ 3) x := by
  have hn := (scoreRoot_pos x).ne'
  have h := (hasDerivAt_scoreRoot x).inv hn
  convert h using 1
  field_simp [hn] <;> ring_nf <;> simp

private theorem hasDerivAt_invScoreRoot_cube (x : ℝ) :
    HasDerivAt (fun y => (scoreRoot y ^ 3)⁻¹) (-3 * x / scoreRoot x ^ 5) x := by
  have hn := (scoreRoot_pos x).ne'
  convert (hasDerivAt_invScoreRoot x).pow 3 using 1 <;>
    simp only [inv_pow, Nat.cast_ofNat, Nat.reduceSub] <;> field_simp [hn] <;> ring_nf <;> simp

private theorem hasDerivAt_invScoreRoot_fifth (x : ℝ) :
    HasDerivAt (fun y => (scoreRoot y ^ 5)⁻¹) (-5 * x / scoreRoot x ^ 7) x := by
  have hn := (scoreRoot_pos x).ne'
  convert (hasDerivAt_invScoreRoot x).pow 5 using 1 <;>
    simp only [inv_pow, Nat.cast_ofNat, Nat.reduceSub] <;> field_simp [hn] <;> ring_nf <;> simp

/-- The second derivative of the ratio after a scalar row update. -/
def addObservationRatioCurvature (t u : ℝ) : ℝ :=
  -t / scoreRoot u ^ 3 - 3 * u * (1 - t * u) / scoreRoot u ^ 5

/-- The third derivative of the ratio after a scalar row update. -/
def addObservationRatioThird (t u : ℝ) : ℝ :=
  (-3 * (1 - t * u) + 6 * t * u) / scoreRoot u ^ 5 +
    15 * u ^ 2 * (1 - t * u) / scoreRoot u ^ 7

private theorem hasDerivAt_one_sub_mul (t u : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - t * y) (-t) u := by
  simpa only [mul_one, zero_sub] using
    (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul t)

theorem addObservationRatio_iteratedDeriv_two (t u : ℝ) :
    iteratedDeriv 2 (addObservationRatio t) u = addObservationRatioCurvature t u := by
  have hderiv : deriv (addObservationRatio t) =
      fun y => (1 - t * y) * (scoreRoot y ^ 3)⁻¹ := by
    funext y
    simpa only [scoreRoot, div_eq_mul_inv] using (hasDerivAt_addObservationRatio t y).deriv
  change iteratedDeriv (1 + 1) (addObservationRatio t) u = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  have h := (hasDerivAt_one_sub_mul t u).mul (hasDerivAt_invScoreRoot_cube u)
  rw [h.deriv]
  simp only [addObservationRatioCurvature, div_eq_mul_inv]
  ring

theorem addObservationRatio_iteratedDeriv_three (t u : ℝ) :
    iteratedDeriv 3 (addObservationRatio t) u = addObservationRatioThird t u := by
  have hcurvature : iteratedDeriv 2 (addObservationRatio t) =
      fun y => -t * (scoreRoot y ^ 3)⁻¹ - 3 * (y * (1 - t * y)) * (scoreRoot y ^ 5)⁻¹ := by
    funext y
    rw [addObservationRatio_iteratedDeriv_two]
    simp only [addObservationRatioCurvature, div_eq_mul_inv]
    ring
  change iteratedDeriv (2 + 1) (addObservationRatio t) u = _
  rw [iteratedDeriv_succ, hcurvature]
  have h₁ := (hasDerivAt_invScoreRoot_cube u).const_mul (-t)
  have hcoef := ((hasDerivAt_id u).mul (hasDerivAt_one_sub_mul t u)).const_mul 3
  have h₂ := hcoef.mul (hasDerivAt_invScoreRoot_fifth u)
  have hh := (h₁.sub h₂).deriv
  simp only [id_eq] at hh
  rw [hh]
  simp only [addObservationRatioThird, div_eq_mul_inv, id_eq, one_mul]
  ring

private def scoreShift (x : ℝ) : ℝ := x + scoreRoot x

private def scoreShiftSlope (x : ℝ) : ℝ := 1 + x / scoreRoot x

private theorem hasDerivAt_scoreShift (x : ℝ) :
    HasDerivAt scoreShift (scoreShiftSlope x) x :=
  (hasDerivAt_id x).add (hasDerivAt_scoreRoot x)

private theorem hasDerivAt_scoreShiftSlope (x : ℝ) :
    HasDerivAt scoreShiftSlope ((scoreRoot x ^ 3)⁻¹) x := by
  let s := scoreRoot x
  have hs : s ≠ 0 := (scoreRoot_pos x).ne'
  have hsq : s ^ 2 = 1 + x ^ 2 := scoreRoot_sq x
  have h := ((hasDerivAt_id x).div (hasDerivAt_scoreRoot x) hs).const_add 1
  have hnum : 1 * s - x * (x / s) = 1 / s := by
    apply (eq_div_iff hs).mpr
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hs, ← pow_two, hsq]
    ring
  have hderiv : (1 * s - x * (x / s)) / s ^ 2 = (s ^ 3)⁻¹ := by
    rw [hnum, div_div, pow_succ' s 2, one_div]
  rw [← hderiv]
  exact h

/-- The second derivative of the score `g`. -/
def replacementScoreCurvature (x : ℝ) : ℝ :=
  (scoreShiftSlope x ^ 2 + scoreShift x / scoreRoot x ^ 3) / 2

/-- The third derivative of the score `g`. -/
def replacementScoreThird (x : ℝ) : ℝ :=
  (3 * scoreShiftSlope x / scoreRoot x ^ 3 - 3 * x * scoreShift x / scoreRoot x ^ 5) / 2

theorem replacementScore_iteratedDeriv_two (x : ℝ) :
    iteratedDeriv 2 replacementScore x = replacementScoreCurvature x := by
  have hderiv : deriv replacementScore = fun y => scoreShift y * scoreShiftSlope y / 2 := by
    funext y
    exact (hasDerivAt_replacementScore y).deriv
  change iteratedDeriv (1 + 1) replacementScore x = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  have h := ((hasDerivAt_scoreShift x).mul (hasDerivAt_scoreShiftSlope x)).div_const 2
  rw [h.deriv]
  simp only [replacementScoreCurvature, div_eq_mul_inv]
  ring

theorem replacementScore_iteratedDeriv_three (x : ℝ) :
    iteratedDeriv 3 replacementScore x = replacementScoreThird x := by
  have hcurvature : iteratedDeriv 2 replacementScore =
      fun y => (scoreShiftSlope y ^ 2 + scoreShift y * (scoreRoot y ^ 3)⁻¹) / 2 := by
    funext y
    rw [replacementScore_iteratedDeriv_two]
    simp only [replacementScoreCurvature, div_eq_mul_inv]
  change iteratedDeriv (2 + 1) replacementScore x = _
  rw [iteratedDeriv_succ, hcurvature]
  have h₁ := (hasDerivAt_scoreShiftSlope x).pow 2
  have h₂ := (hasDerivAt_scoreShift x).mul (hasDerivAt_invScoreRoot_cube x)
  rw [((h₁.add h₂).div_const 2).deriv]
  simp only [replacementScoreThird, div_eq_mul_inv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [← sub_eq_add_neg, abs_neg] using abs_add a (-b)

private theorem abs_div_scoreRoot_pow_le (a x : ℝ) (m : ℕ) :
    |a / scoreRoot x ^ m| ≤ |a| := by
  have hp := pow_pos (scoreRoot_pos x) m
  have hpow : 1 ≤ scoreRoot x ^ m := one_le_pow₀ (scoreRoot_one_le x)
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (abs_nonneg a)

private theorem abs_le_scoreRoot (x : ℝ) : |x| ≤ scoreRoot x := by
  rw [← Real.sqrt_sq_eq_abs, scoreRoot]
  exact Real.sqrt_le_sqrt (by linarith)

private theorem scoreShift_abs_le (x : ℝ) : |scoreShift x| ≤ 2 * scoreRoot x := by
  unfold scoreShift
  calc
    _ ≤ |x| + |scoreRoot x| := abs_add _ _
    _ = |x| + scoreRoot x := by rw [abs_of_pos (scoreRoot_pos x)]
    _ ≤ _ := by linarith [abs_le_scoreRoot x]

private theorem scoreShiftSlope_abs_le (x : ℝ) : |scoreShiftSlope x| ≤ 2 := by
  have hquot : |x / scoreRoot x| ≤ 1 := by
    rw [abs_div, abs_of_pos (scoreRoot_pos x)]
    exact (div_le_one₀ (scoreRoot_pos x)).mpr (abs_le_scoreRoot x)
  unfold scoreShiftSlope
  exact (abs_add _ _).trans (by linarith [abs_one (α := ℝ)])

/-- Uniform second-derivative bound for the unscaled score. -/
theorem replacementScoreCurvature_abs_le (x : ℝ) : |replacementScoreCurvature x| ≤ 3 := by
  have ha : |scoreShift x / scoreRoot x ^ 3| ≤ 2 := by
    have hp := pow_pos (scoreRoot_pos x) 3
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    exact (scoreShift_abs_le x).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (scoreRoot_one_le x) (by decide)) (by norm_num))
  have hs : |scoreShiftSlope x ^ 2| ≤ 4 := by
    rw [abs_pow]
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (scoreShiftSlope_abs_le x) 2
      _ = _ := by norm_num
  unfold replacementScoreCurvature
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((abs_add _ _).trans (by linarith))

/-- Uniform third-derivative bound for the unscaled score. -/
theorem replacementScoreThird_abs_le (x : ℝ) : |replacementScoreThird x| ≤ 6 := by
  have hfirst : |3 * scoreShiftSlope x / scoreRoot x ^ 3| ≤ 6 := by
    apply (abs_div_scoreRoot_pow_le _ x 3).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [scoreShiftSlope_abs_le x]
  have hsecond : |3 * x * scoreShift x / scoreRoot x ^ 5| ≤ 6 := by
    have hp := pow_pos (scoreRoot_pos x) 5
    rw [abs_div, abs_of_pos hp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (3 * scoreRoot x) * (2 * scoreRoot x) := mul_le_mul
        (mul_le_mul_of_nonneg_left (abs_le_scoreRoot x) (by norm_num))
        (scoreShift_abs_le x) (abs_nonneg _) (mul_nonneg (by norm_num) (scoreRoot_pos x).le)
      _ = 6 * scoreRoot x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (scoreRoot_one_le x) (by decide)) (by norm_num)
  unfold replacementScoreThird
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((abs_sub_le_add_abs _ _).trans (by linarith))

private theorem scoreRoot_contDiff {m : WithTop ℕ∞} : ContDiff ℝ m scoreRoot := by
  have h : ContDiff ℝ m (fun x : ℝ => 1 + x ^ 2) := by fun_prop
  exact h.sqrt (fun x => ne_of_gt (by positivity))

private theorem addObservationRatio_contDiff (t : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (addObservationRatio t) :=
  (contDiff_const.add contDiff_id).div scoreRoot_contDiff (fun x => (scoreRoot_pos x).ne')

private theorem replacementScore_contDiff {m : WithTop ℕ∞} :
    ContDiff ℝ m replacementScore :=
  ((contDiff_id.add scoreRoot_contDiff).pow 2).div_const 4

private theorem scaledUpdate_contDiff (t v : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x => addObservationRatio t (x / v)) :=
  (addObservationRatio_contDiff t).comp (contDiff_id.div_const v)

private theorem scaledUpdate_iteratedDeriv_eq (t v z : ℝ) (m : ℕ) :
    iteratedDeriv m (fun x => addObservationRatio t (x / v)) z =
      v⁻¹ ^ m * iteratedDeriv m (addObservationRatio t) (z / v) := by
  have h := congr_fun
    (iteratedDeriv_comp_const_mul (addObservationRatio_contDiff t) v⁻¹
      (n := m)) z
  simpa only [div_eq_mul_inv, mul_comm v⁻¹] using h

private theorem scaled_variables_bounds {t v z : ℝ} (hv : 1 + |t| ≤ v) (hz : |z| ≤ 1) :
    |z / v| ≤ 1 ∧ |t * (z / v)| ≤ 1 ∧ |1 - t * (z / v)| ≤ 2 := by
  have hv₁ : 1 ≤ v := by linarith [abs_nonneg t]
  have hvpos := zero_lt_one.trans_le hv₁
  have hzv : |z / v| ≤ 1 / v := by
    rw [abs_div, abs_of_pos hvpos]
    exact div_le_div_of_nonneg_right hz hvpos.le
  have htu : |t * (z / v)| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ v * (1 / v) := mul_le_mul (by linarith) hzv (abs_nonneg _) hvpos.le
      _ = _ := by rw [mul_one_div, div_self hvpos.ne']
  refine ⟨hzv.trans ((div_le_one₀ hvpos).mpr hv₁), htu, ?_⟩
  exact (abs_sub_le_add_abs _ _).trans (by linarith [abs_one (α := ℝ)])

private theorem scaledUpdate_abs_le {t v z : ℝ} (hv : 1 + |t| ≤ v) (hz : |z| ≤ 1) :
    |addObservationRatio t (z / v)| ≤ v := by
  have hu : |z / v| ≤ 1 := (scaled_variables_bounds hv hz).1
  calc
    _ ≤ |t + (z / v)| := by
      simpa only [addObservationRatio, scoreRoot, pow_one] using
        abs_div_scoreRoot_pow_le (t + (z / v)) (z / v) 1
    _ ≤ _ := (abs_add _ _).trans (by linarith)

private theorem scaledUpdate_deriv_bounds {t v z : ℝ} (hv : 1 + |t| ≤ v) (hz : |z| ≤ 1) :
    |deriv (fun x => addObservationRatio t (x / v)) z| ≤ 2 / v ∧
      |iteratedDeriv 2 (fun x => addObservationRatio t (x / v)) z| ≤ 7 / v ∧
      |iteratedDeriv 3 (fun x => addObservationRatio t (x / v)) z| ≤ 42 / v ^ 3 := by
  have hv₁ : 1 ≤ v := by linarith [abs_nonneg t]
  have hp : 0 < v := zero_lt_one.trans_le hv₁
  obtain ⟨hu₁, htu, hnum⟩ := scaled_variables_bounds hv hz
  let u := z / v
  have hfirst : |(1 - t * u) / scoreRoot u ^ 3| ≤ 2 :=
    (abs_div_scoreRoot_pow_le _ u 3).trans hnum
  have hsecond : |addObservationRatioCurvature t u| ≤ 7 * v := by
    have ht : |-t / scoreRoot u ^ 3| ≤ |t| := by
      simpa only [abs_neg] using abs_div_scoreRoot_pow_le (-t) u 3
    have hu : |3 * u * (1 - t * u) / scoreRoot u ^ 5| ≤ 6 := by
      apply (abs_div_scoreRoot_pow_le _ u 5).trans
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hu₁ (by norm_num : (0 : ℝ) ≤ 3))
        hnum (abs_nonneg _) (by norm_num)
      norm_num at h
      exact h
    unfold addObservationRatioCurvature
    exact (abs_sub_le_add_abs _ _).trans (by linarith)
  have hthird : |addObservationRatioThird t u| ≤ 42 := by
    have h₁ : |(-3 * (1 - t * u) + 6 * t * u) / scoreRoot u ^ 5| ≤ 12 := by
      apply (abs_div_scoreRoot_pow_le _ u 5).trans
      calc
        _ ≤ |-3 * (1 - t * u)| + |6 * t * u| := abs_add _ _
        _ ≤ 12 := by
          rw [mul_assoc (6 : ℝ), abs_mul, abs_mul]
          norm_num
          linarith
    have h₂ : |15 * u ^ 2 * (1 - t * u) / scoreRoot u ^ 7| ≤ 30 := by
      apply (abs_div_scoreRoot_pow_le _ u 7).trans
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 15)]
      have hu₂ : |u| ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu₁ 2
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hu₂ (by norm_num : (0 : ℝ) ≤ 15))
        hnum (abs_nonneg _) (by norm_num)
      norm_num at h
      simpa only [sq_abs] using h
    unfold addObservationRatioThird
    exact (abs_add _ _).trans (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, scaledUpdate_iteratedDeriv_eq, iteratedDeriv_one,
      (hasDerivAt_addObservationRatio t _).deriv, pow_one, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    simpa only [scoreRoot, u, div_eq_mul_inv, mul_comm v⁻¹] using
      mul_le_mul_of_nonneg_left hfirst (inv_nonneg.mpr hp.le)
  · rw [scaledUpdate_iteratedDeriv_eq, addObservationRatio_iteratedDeriv_two,
      abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hp) 2)]
    calc
      _ ≤ v⁻¹ ^ 2 * (7 * v) := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ = _ := by field_simp [hp.ne'] <;> ring
  · rw [scaledUpdate_iteratedDeriv_eq, addObservationRatio_iteratedDeriv_three,
      abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hp) 3)]
    calc
      _ ≤ v⁻¹ ^ 3 * 42 := mul_le_mul_of_nonneg_left hthird (by positivity)
      _ = _ := by field_simp [hp.ne']

/-- The score as a function of its scaled incoming row coordinate. -/
def scaledReplacementScore (t v z : ℝ) : ℝ :=
  replacementScore (addObservationRatio t (z / v))

private theorem scaledReplacementScore_contDiff (t v : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (scaledReplacementScore t v) :=
  replacementScore_contDiff.comp (scaledUpdate_contDiff t v)

/-- The second and third derivatives of the actual scaled score are bounded
on the unit Taylor interval, independently of the retained ratio. -/
theorem scaledReplacementScore_iteratedDeriv_bounds
    {t v z : ℝ} (hv : 1 + |t| ≤ v) (hz : |z| ≤ 1) :
    |iteratedDeriv 2 (scaledReplacementScore t v) z| ≤ 33 ∧
      |iteratedDeriv 3 (scaledReplacementScore t v) z| ≤ 300 := by
  let u : ℝ → ℝ := fun x => addObservationRatio t (x / v)
  have hv₁ : 1 ≤ v := by linarith [abs_nonneg t]
  have hp := zero_lt_one.trans_le hv₁
  obtain ⟨hu₁, hu₂, hu₃⟩ := scaledUpdate_deriv_bounds hv hz
  have hu₁' : |deriv u z| ≤ 2 := hu₁.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hu₂' : |iteratedDeriv 2 u z| ≤ 7 := hu₂.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hg₁ : |deriv replacementScore (u z)| ≤ 3 * v := by
    rw [(hasDerivAt_replacementScore (u z)).deriv]
    exact (replacementScoreSlope_abs_le _).trans (by linarith [scaledUpdate_abs_le hv hz])
  have hg₂ : |iteratedDeriv 2 replacementScore (u z)| ≤ 3 := by
    rw [replacementScore_iteratedDeriv_two]
    exact replacementScoreCurvature_abs_le _
  have hg₃ : |iteratedDeriv 3 replacementScore (u z)| ≤ 6 := by
    rw [replacementScore_iteratedDeriv_three]
    exact replacementScoreThird_abs_le _
  have hc₂ : ContDiff ℝ 2 u := scaledUpdate_contDiff t v
  have hc₃ : ContDiff ℝ 3 u := scaledUpdate_contDiff t v
  have g₂ : ContDiff ℝ 2 replacementScore := replacementScore_contDiff
  have g₃ : ContDiff ℝ 3 replacementScore := replacementScore_contDiff
  constructor
  · change |iteratedDeriv 2 (replacementScore ∘ u) z| ≤ 33
    rw [iteratedDeriv_comp_two g₂.contDiffAt hc₂.contDiffAt]
    have h₁ : |iteratedDeriv 2 replacementScore (u z) * deriv u z ^ 2| ≤ 12 := by
      rw [abs_mul, abs_pow]
      have h := mul_le_mul hg₂ (pow_le_pow_left₀ (abs_nonneg _) hu₁' 2)
        (pow_nonneg (abs_nonneg _) _) (by norm_num)
      norm_num at h
      simpa only [sq_abs] using h
    have h₂ : |deriv replacementScore (u z) * iteratedDeriv 2 u z| ≤ 21 := by
      rw [abs_mul]
      calc
        _ ≤ (3 * v) * (7 / v) := mul_le_mul hg₁ hu₂ (abs_nonneg _) (by positivity)
        _ = _ := by field_simp [hp.ne'] <;> ring
    exact (abs_add _ _).trans (by linarith)
  · change |iteratedDeriv 3 (replacementScore ∘ u) z| ≤ 300
    rw [iteratedDeriv_comp_three g₃.contDiffAt hc₃.contDiffAt]
    have h₁ : |iteratedDeriv 3 replacementScore (u z) * deriv u z ^ 3| ≤ 48 := by
      rw [abs_mul, abs_pow]
      have h := mul_le_mul hg₃ (pow_le_pow_left₀ (abs_nonneg _) hu₁' 3)
        (pow_nonneg (abs_nonneg _) _) (by norm_num)
      norm_num at h
      exact h
    have h₂ : |3 * iteratedDeriv 2 replacementScore (u z) *
        iteratedDeriv 2 u z * deriv u z| ≤ 126 := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have ht := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hg₂ (by norm_num : (0 : ℝ) ≤ 3))
          hu₂' (abs_nonneg _) (by norm_num)) hu₁' (abs_nonneg _) (by norm_num)
      norm_num at ht
      exact ht
    have h₃ : |deriv replacementScore (u z) * iteratedDeriv 3 u z| ≤ 126 := by
      rw [abs_mul]
      calc
        _ ≤ (3 * v) * (42 / v ^ 3) := mul_le_mul hg₁ hu₃ (abs_nonneg _) (by positivity)
        _ = 126 / v ^ 2 := by field_simp [hp.ne'] <;> ring
        _ ≤ _ := (div_le_iff₀ (pow_pos hp 2)).mpr (by linarith [one_le_pow₀ hv₁ (n := 2)])
    exact (abs_add _ _).trans ((add_le_add_right (abs_add _ _) _).trans (by linarith))

/-- The actual exponential factor in the local Taylor expansion. -/
def replacementExponential (t v ν temperature z : ℝ) : ℝ :=
  Real.exp (ν * temperature * (scaledReplacementScore t v z - replacementScore t))

private theorem exponentialShift_iteratedDeriv_eq (a c x : ℝ) (m : ℕ) :
    iteratedDeriv m (fun y => Real.exp (c * (y - a))) x =
      c ^ m * Real.exp (c * (x - a)) := by
  have h := congr_fun
    (iteratedDeriv_comp_add_const m (fun y => Real.exp (c * y)) (-a)) x
  simpa only [sub_eq_add_neg, iteratedDeriv_exp_const_mul] using h

private theorem exponentialShift_contDiff (a c : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun y => Real.exp (c * (y - a))) := by fun_prop

theorem replacementExponential_iteratedDeriv_two (t v ν temperature z : ℝ) :
    iteratedDeriv 2 (replacementExponential t v ν temperature) z =
      replacementExponential t v ν temperature z *
        ((ν * temperature) ^ 2 * deriv (scaledReplacementScore t v) z ^ 2 +
          ν * temperature * iteratedDeriv 2 (scaledReplacementScore t v) z) := by
  let f := scaledReplacementScore t v
  let g : ℝ → ℝ := fun y => Real.exp (ν * temperature * (y - replacementScore t))
  have hg : ContDiff ℝ 2 g := exponentialShift_contDiff (replacementScore t) _
  have hf : ContDiff ℝ 2 f := scaledReplacementScore_contDiff t v
  change iteratedDeriv 2 (g ∘ f) z = g (f z) *
    ((ν * temperature) ^ 2 * deriv f z ^ 2 + ν * temperature * iteratedDeriv 2 f z)
  rw [iteratedDeriv_comp_two hg.contDiffAt hf.contDiffAt, ← iteratedDeriv_one (f := g)]
  simp only [g, exponentialShift_iteratedDeriv_eq, pow_one]
  ring

theorem replacementExponential_iteratedDeriv_three (t v ν temperature z : ℝ) :
    iteratedDeriv 3 (replacementExponential t v ν temperature) z =
      replacementExponential t v ν temperature z *
        ((ν * temperature) ^ 3 * deriv (scaledReplacementScore t v) z ^ 3 +
          3 * (ν * temperature) ^ 2 * iteratedDeriv 2 (scaledReplacementScore t v) z *
            deriv (scaledReplacementScore t v) z +
          ν * temperature * iteratedDeriv 3 (scaledReplacementScore t v) z) := by
  let f := scaledReplacementScore t v
  let g : ℝ → ℝ := fun y => Real.exp (ν * temperature * (y - replacementScore t))
  have hg : ContDiff ℝ 3 g := exponentialShift_contDiff (replacementScore t) _
  have hf : ContDiff ℝ 3 f := scaledReplacementScore_contDiff t v
  change iteratedDeriv 3 (g ∘ f) z = g (f z) *
    ((ν * temperature) ^ 3 * deriv f z ^ 3 +
      3 * (ν * temperature) ^ 2 * iteratedDeriv 2 f z * deriv f z +
      ν * temperature * iteratedDeriv 3 f z)
  rw [iteratedDeriv_comp_three hg.contDiffAt hf.contDiffAt,
    ← iteratedDeriv_one (f := g)]
  simp only [g, exponentialShift_iteratedDeriv_eq, pow_one]
  ring

/-- Explicit polynomial factors in the exponential derivative bounds used
in the local Taylor expansion. Both bounds are uniform on `|z| ≤ 1`. -/
theorem replacementExponential_iteratedDeriv_bounds
    {t v z ν temperature : ℝ} (hv : 1 + |t| ≤ v) (hz : |z| ≤ 1)
    (hν : 0 ≤ ν) (hν₂ : ν ≤ 2) (hTemperature : 0 ≤ temperature) :
    let c := ν * temperature
    |iteratedDeriv 2 (replacementExponential t v ν temperature) z| ≤
      Real.exp (3 * temperature) * (36 * c ^ 2 + 33 * c) ∧
    |iteratedDeriv 3 (replacementExponential t v ν temperature) z| ≤
      Real.exp (3 * temperature) * (216 * c ^ 3 + 594 * c ^ 2 + 300 * c) := by
  let c := ν * temperature
  let f := scaledReplacementScore t v
  let R := replacementExponential t v ν temperature z
  change |iteratedDeriv 2 (replacementExponential t v ν temperature) z| ≤
      Real.exp (3 * temperature) * (36 * c ^ 2 + 33 * c) ∧
    |iteratedDeriv 3 (replacementExponential t v ν temperature) z| ≤
      Real.exp (3 * temperature) * (216 * c ^ 3 + 594 * c ^ 2 + 300 * c)
  have hc : 0 ≤ c := mul_nonneg hν hTemperature
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hRle : R ≤ Real.exp (3 * temperature) :=
    replacement_exponential_le hν hν₂ hTemperature t (z / v)
  have h₁ : |deriv f z| ≤ 6 := scaled_replacementScore_deriv_abs_le hv hz
  have h₁₂ : |deriv f z| ^ 2 ≤ 36 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    norm_num at h
    simpa only [sq_abs] using h
  have h₁₃ : |deriv f z| ^ 3 ≤ 216 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
    norm_num at h
    exact h
  obtain ⟨h₂, h₃⟩ := scaledReplacementScore_iteratedDeriv_bounds hv hz
  constructor
  · rw [replacementExponential_iteratedDeriv_two]
    change |R * (c ^ 2 * deriv f z ^ 2 + c * iteratedDeriv 2 f z)| ≤ _
    rw [abs_mul, abs_of_nonneg hR]
    apply mul_le_mul hRle _ (abs_nonneg _) (Real.exp_nonneg _)
    calc
      _ ≤ |c ^ 2 * deriv f z ^ 2| + |c * iteratedDeriv 2 f z| := abs_add _ _
      _ = c ^ 2 * |deriv f z| ^ 2 + c * |iteratedDeriv 2 f z| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hc]
      _ ≤ c ^ 2 * 36 + c * 33 :=
        add_le_add (mul_le_mul_of_nonneg_left h₁₂ (sq_nonneg _))
          (mul_le_mul_of_nonneg_left h₂ hc)
      _ = _ := by ring
  · rw [replacementExponential_iteratedDeriv_three]
    change |R * (c ^ 3 * deriv f z ^ 3 +
      3 * c ^ 2 * iteratedDeriv 2 f z * deriv f z + c * iteratedDeriv 3 f z)| ≤ _
    rw [abs_mul, abs_of_nonneg hR]
    apply mul_le_mul hRle _ (abs_nonneg _) (Real.exp_nonneg _)
    calc
      _ ≤ |c ^ 3 * deriv f z ^ 3| + |3 * c ^ 2 * iteratedDeriv 2 f z * deriv f z| +
          |c * iteratedDeriv 3 f z| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ = c ^ 3 * |deriv f z| ^ 3 + 3 * c ^ 2 * |iteratedDeriv 2 f z| * |deriv f z| +
          c * |iteratedDeriv 3 f z| := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hc, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ c ^ 3 * 216 + 3 * c ^ 2 * 33 * 6 + c * 300 := by
        have hm : 0 ≤ 3 * c ^ 2 := by positivity
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁₃ (pow_nonneg hc _))
          (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hm) h₁ (abs_nonneg _)
            (mul_nonneg hm (by norm_num)))) (mul_le_mul_of_nonneg_left h₃ hc)
      _ = _ := by ring

private theorem cubicTaylor_nonneg_bound (f : ℝ → ℝ)
    (hf : ∀ m : ℕ, ContDiff ℝ m f) {C z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 3 f y| ≤ C) :
    |f z - f 0 - deriv f 0 * z - (iteratedDeriv 2 f 0 / 2) * z ^ 2| ≤ C * z ^ 3 / 2 := by
  let s := Set.Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have hwithin (m : ℕ) {y : ℝ} (hy : y ∈ s) :
      iteratedDerivWithin m f s y = iteratedDeriv m f y := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hf m).contDiffAt hy]
  have hwithinBound (y : ℝ) (hy : y ∈ s) : ‖iteratedDerivWithin 3 f s y‖ ≤ C := by
    rw [hwithin 3 hy, Real.norm_eq_abs]
    exact hC y hy
  have hTaylor := taylor_mean_remainder_bound (n := 2) (by norm_num : (0 : ℝ) ≤ 1)
    (hf 3).contDiffOn hz hwithinBound
  have hzero : (0 : ℝ) ∈ s := by simp [s]
  have heval : taylorWithinEval f 2 s 0 z =
      f 0 + deriv f 0 * z + (iteratedDeriv 2 f 0 / 2) * z ^ 2 := by
    change taylorWithinEval f (1 + 1) s 0 z = _
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
      hwithin 2 hzero, hwithin 1 hzero, iteratedDeriv_one]
    norm_num [Nat.factorial, smul_eq_mul] <;> ring
  have hsub : f z - taylorWithinEval f 2 s 0 z =
      f z - f 0 - deriv f 0 * z - (iteratedDeriv 2 f 0 / 2) * z ^ 2 := by
    rw [heval]
    ring
  change ‖f z - taylorWithinEval f 2 s 0 z‖ ≤ _ at hTaylor
  rw [hsub, Real.norm_eq_abs] at hTaylor
  norm_num [Nat.factorial] at hTaylor ⊢
  exact hTaylor

private theorem cubicTaylor_bound (f : ℝ → ℝ)
    (hf : ∀ m : ℕ, ContDiff ℝ m f) {C z : ℝ} (hz : |z| ≤ 1)
    (hC : ∀ y : ℝ, |y| ≤ 1 → |iteratedDeriv 3 f y| ≤ C) :
    |f z - f 0 - deriv f 0 * z - (iteratedDeriv 2 f 0 / 2) * z ^ 2| ≤ C * |z| ^ 3 / 2 := by
  by_cases hp : 0 ≤ z
  · have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hp, (abs_le.mp hz).2⟩
    rw [abs_of_nonneg hp]
    exact cubicTaylor_nonneg_bound f hf hz' (fun y hy =>
      hC y (by simpa only [abs_of_nonneg hy.1] using hy.2))
  · have hzneg : z < 0 := lt_of_not_ge hp
    have hz' : -z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [(abs_le.mp hz).1]⟩
    have hf' (m : ℕ) : ContDiff ℝ m (fun y => f (-y)) := (hf m).comp contDiff_neg
    have hC' (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        |iteratedDeriv 3 (fun x => f (-x)) y| ≤ C := by
      rw [iteratedDeriv_comp_neg]
      have ha : |-y| ≤ 1 := by simpa only [abs_neg, abs_of_nonneg hy.1] using hy.2
      simpa only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hC (-y) ha
    have h := cubicTaylor_nonneg_bound (fun y => f (-y)) hf' hz' hC'
    have h₁ : deriv (fun y => f (-y)) 0 = -deriv f 0 := by
      have h' := iteratedDeriv_comp_neg 1 f 0
      simpa [iteratedDeriv_one, smul_eq_mul] using h'
    have h₂ : iteratedDeriv 2 (fun y => f (-y)) 0 = iteratedDeriv 2 f 0 := by
      have h' := iteratedDeriv_comp_neg 2 f 0
      norm_num [smul_eq_mul] at h' ⊢
      exact h'
    simpa only [neg_neg, neg_zero, h₁, h₂, neg_mul_neg, neg_sq, abs_of_neg hzneg] using h

/-- The actual scalar exponential has the required local cubic remainder,
with the explicit third-derivative bound and the quadratic Taylor coefficients. -/
theorem replacementExponential_local_cubic_remainder
    {t v z ν temperature : ℝ} (hv : 1 + |t| ≤ v) (hz : |z| ≤ 1)
    (hν : 0 ≤ ν) (hν₂ : ν ≤ 2) (hTemperature : 0 ≤ temperature) :
    let R := replacementExponential t v ν temperature
    let c := ν * temperature
    |R z - 1 - deriv R 0 * z - (iteratedDeriv 2 R 0 / 2) * z ^ 2| ≤
      Real.exp (3 * temperature) * (216 * c ^ 3 + 594 * c ^ 2 + 300 * c) * |z| ^ 3 / 2 := by
  let R := replacementExponential t v ν temperature
  have hR (m : ℕ) : ContDiff ℝ m R :=
    (exponentialShift_contDiff (replacementScore t) _).comp (scaledReplacementScore_contDiff t v)
  have hRzero : R 0 = 1 := by
    simp [R, replacementExponential, scaledReplacementScore, addObservationRatio]
  have h := cubicTaylor_bound R hR hz (fun y hy =>
    (replacementExponential_iteratedDeriv_bounds (z := y) hv hy hν hν₂ hTemperature).2)
  simpa only [hRzero] using h

end ModerateDeviations
