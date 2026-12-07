import ModerateDeviations.HeterogeneousScore

/-!
# Incoming moments on the good retained-denominator event

At a deletion step the retained sums of squares and the softmax weights
are fixed. The incoming row is integrated under its own law, with
coordinate moment bounds and no assumption about dependence within the row.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

/-- The scaled incoming displacement in the weighted Taylor expansion. -/
def retainedScaledDisplacement (v Q y : ℝ) : ℝ :=
  v * (y / Real.sqrt Q)

theorem abs_retainedScaledDisplacement_rpow_eq {v Q y q : ℝ} (hv : 0 ≤ v) :
    |retainedScaledDisplacement v Q y| ^ q = (v / Real.sqrt Q) ^ q * |y| ^ q := by
  have habs : |retainedScaledDisplacement v Q y| = (v / Real.sqrt Q) * |y| := by
    rw [retainedScaledDisplacement, abs_mul, abs_of_nonneg hv, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg Q)]
    ring
  rw [habs, Real.mul_rpow (div_nonneg hv (Real.sqrt_nonneg Q)) (abs_nonneg y)]

/-- Conditional expectation of a weighted group moment. The weights are
normalized and every retained denominator is bounded below by `a`. -/
theorem integral_weighted_retained_displacements_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (Y : Ω → ι → ℝ) (w Q : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) {a v q K : ℝ} (ha : 0 < a) (hv : 0 ≤ v)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hQ : ∀ j, a ≤ Q j)
    (hInt : ∀ j, Integrable (fun ω => |Y ω j| ^ q) μ)
    (hMoment : ∀ j, (∫ ω, |Y ω j| ^ q ∂μ) ≤ K) :
    (∫ ω, ∑ j, w j * |retainedScaledDisplacement v (Q j) (Y ω j)| ^ q ∂μ) ≤
      K * (v / Real.sqrt a) ^ q := by
  have hi (j : ι) :
      Integrable (fun ω => w j * |retainedScaledDisplacement v (Q j) (Y ω j)| ^ q) μ := by
    simp only [abs_retainedScaledDisplacement_rpow_eq hv]
    exact ((hInt j).const_mul ((v / Real.sqrt (Q j)) ^ q)).const_mul (w j)
  have hscale (j : ι) : (v / Real.sqrt (Q j)) ^ q ≤ (v / Real.sqrt a) ^ q :=
    Real.rpow_le_rpow (div_nonneg hv (Real.sqrt_nonneg _))
      (div_le_div_of_nonneg_left hv (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt (hQ j))) hq
  rw [integral_finset_sum Finset.univ (fun j _ => hi j)]
  simp only [abs_retainedScaledDisplacement_rpow_eq hv, integral_const_mul]
  calc
    _ ≤ ∑ j, w j * ((v / Real.sqrt a) ^ q * K) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      exact (mul_le_mul_of_nonneg_left (hMoment j)
        (Real.rpow_nonneg (div_nonneg hv (Real.sqrt_nonneg _)) q)).trans
        (mul_le_mul_of_nonneg_right (hscale j) hK)
    _ = _ := by rw [← Finset.sum_mul, hw₁, one_mul, mul_comm]

/-- The good-event denominator threshold gives the exact normalization
of the displacement moment in terms of the sample size. -/
theorem retained_scale_rpow_eq {n v q : ℝ} (hn : 0 < n) (hv : 0 ≤ v) :
    (v / Real.sqrt (n / 2)) ^ q = (2 : ℝ) ^ (q / 2) * n ^ (-(q / 2)) * v ^ q := by
  have hn₂ : 0 ≤ n / 2 := by positivity
  rw [Real.div_rpow hv (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hn₂, show (1 / 2 : ℝ) * q = q / 2 by ring,
    div_eq_mul_inv, ← Real.rpow_neg hn₂,
    Real.div_rpow hn.le (show (0 : ℝ) ≤ 2 by norm_num) (-(q / 2)),
    div_eq_mul_inv, ← Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), neg_neg]
  ring

/-- Summing over the weight families preserves the bound with no factor
depending on the number of coordinates in each family. The factor four
covers the conversion from `n / 2` to `n` for `q ≤ 3`. -/
theorem integral_grouped_good_state_displacements_le
    {Ω G : Type*} [MeasurableSpace Ω] [Fintype G] {ι : G → Type*}
    [∀ g, Fintype (ι g)] (μ : Measure Ω) (Y : Ω → (g : G) → ι g → ℝ)
    (w Q : (g : G) → ι g → ℝ) (v : G → ℝ)
    (hw : ∀ g j, 0 ≤ w g j) (hw₁ : ∀ g, ∑ j, w g j = 1)
    {n q K : ℝ} (hn : 0 < n) (hv : ∀ g, 0 ≤ v g)
    (hq : 0 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hQ : ∀ g j, n / 2 ≤ Q g j)
    (hInt : ∀ g j, Integrable (fun ω => |Y ω g j| ^ q) μ)
    (hMoment : ∀ g j, (∫ ω, |Y ω g j| ^ q ∂μ) ≤ K) :
    (∫ ω, ∑ g, ∑ j, w g j * |retainedScaledDisplacement (v g) (Q g j) (Y ω g j)| ^ q ∂μ) ≤
      4 * K * n ^ (-(q / 2)) * ∑ g, (v g) ^ q := by
  have hi (g : G) (j : ι g) :
      Integrable (fun ω => w g j * |retainedScaledDisplacement (v g) (Q g j) (Y ω g j)| ^ q)
        μ := by
    simp only [abs_retainedScaledDisplacement_rpow_eq (hv g)]
    exact ((hInt g j).const_mul ((v g / Real.sqrt (Q g j)) ^ q)).const_mul (w g j)
  have hn₂ : 0 < n / 2 := by positivity
  have hTwo : (2 : ℝ) ^ (q / 2) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (2 : ℝ) by norm_num) (show q / 2 ≤ (2 : ℝ) by linarith)
    norm_num [Real.rpow_two] at h ⊢
    exact h
  have hscale (g : G) := retained_scale_rpow_eq (q := q) hn (hv g)
  rw [integral_finset_sum Finset.univ (fun g _ =>
    integrable_finset_sum Finset.univ (fun j _ => hi g j))]
  calc
    _ ≤ ∑ g, K * (v g / Real.sqrt (n / 2)) ^ q :=
      Finset.sum_le_sum (fun g _ =>
        integral_weighted_retained_displacements_le μ (fun ω => Y ω g)
          (w g) (Q g) (hw g) (hw₁ g) hn₂ (hv g) hq hK (hQ g) (hInt g) (hMoment g))
    _ = (K * (2 : ℝ) ^ (q / 2) * n ^ (-(q / 2))) * ∑ g, (v g) ^ q := by
      simp_rw [hscale]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hTwo hK
      rw [mul_comm K (4 : ℝ)] at h
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le _))
        (Finset.sum_nonneg (fun g _ => Real.rpow_nonneg (hv g) _))

/-- The actual retained column sum of squares at deletion step `i`. -/
def retainedColumnSquares {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (i : Fin n) (ω : Ω) (j : Fin d) : ℝ :=
  ∑ l ∈ Finset.univ.erase i, (X l ω j) ^ 2

/-- The incoming row is independent of the tuple of retained observations.
Its original marginal law can therefore be used at the deletion step. -/
theorem Observations.indepFun_row_retained
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω}
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (i : Fin n) :
    IndepFun (X i) (fun ω (l : ↥(Finset.univ.erase i)) => X l ω) μ := by
  have hdis : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) := by simp
  have hblocks := iIndepFun.indepFun_finset _ _ hdis h.independent h.measurable
  have hget : Measurable
      (fun x : ↥({i} : Finset (Fin n)) → Vector d => x ⟨i, by simp⟩) :=
    measurable_pi_apply _
  exact hblocks.comp hget measurable_id

/-- The conditional weighted moment for the actual retained squares and
the marginal law of observation `i`, evaluated at a fixed retained state. -/
theorem integral_retained_observationLaw_displacements_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (μ : Measure Ω)
    (X : Fin n → Ω → Vector d) (i : Fin n) (ω₀ : Ω) (hn : 0 < n)
    (hX : Measurable (X i)) (w : Vector d) (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) {v q K : ℝ} (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hQ : ∀ j, (n : ℝ) / 2 ≤ retainedColumnSquares X i ω₀ j)
    (hInt : ∀ j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : ∀ j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) :
    (∫ y, ∑ j, w j * |retainedScaledDisplacement v (retainedColumnSquares X i ω₀ j)
        (y j)| ^ q ∂μ.map (X i)) ≤ K * (v / Real.sqrt ((n : ℝ) / 2)) ^ q := by
  have hmeas (j : Fin d) : Measurable (fun y : Vector d => |y j| ^ q) :=
    (((continuous_apply j).abs).rpow_const (fun _ => Or.inr hq)).measurable
  have hn₂ : 0 < (n : ℝ) / 2 := div_pos (by exact_mod_cast hn) (by norm_num)
  apply integral_weighted_retained_displacements_le (μ.map (X i)) id
    w (retainedColumnSquares X i ω₀) hw hw₁ hn₂ hv hq hK hQ
  · intro j
    exact (integrable_map_measure (hmeas j).aestronglyMeasurable hX.aemeasurable).mpr (hInt j)
  · intro j
    change (∫ y : Vector d, |y j| ^ q ∂μ.map (X i)) ≤ K
    rw [integral_map hX.aemeasurable (hmeas j).aestronglyMeasurable]
    exact hMoment j

/-- The derivative of the score used in the heterogeneous Taylor tests. -/
def replacementScoreSlope (x : ℝ) : ℝ :=
  (x + Real.sqrt (1 + x ^ 2)) * (1 + x / Real.sqrt (1 + x ^ 2)) / 2

theorem hasDerivAt_replacementScore (x : ℝ) :
    HasDerivAt replacementScore (replacementScoreSlope x) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1
    norm_num [id]
  have hroot := hsq.sqrt hpos.ne'
  rw [mul_div_mul_left x (Real.sqrt (1 + x ^ 2)) (by norm_num : (2 : ℝ) ≠ 0)] at hroot
  have hsum := (hasDerivAt_id x).add hroot
  convert (hsum.pow 2).div_const 4 using 1
  norm_num [id, replacementScoreSlope, replacementScore]
  ring

theorem replacementScoreSlope_abs_le (x : ℝ) :
    |replacementScoreSlope x| ≤ 1 + 2 * |x| := by
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hxle : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hroot : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg x, sq_abs x]⟩
  have hratio : |x / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one₀ hpos).mpr hxle
  have hfirst : |x + Real.sqrt (1 + x ^ 2)| ≤ 1 + 2 * |x| := by
    have h := abs_add x (Real.sqrt (1 + x ^ 2))
    rw [abs_of_pos hpos] at h
    linarith
  have hsecond : |1 + x / Real.sqrt (1 + x ^ 2)| ≤ 2 := by
    have h := abs_add (1 : ℝ) (x / Real.sqrt (1 + x ^ 2))
    rw [abs_one] at h
    linarith
  rw [replacementScoreSlope, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact mul_le_mul hfirst hsecond (abs_nonneg _) (by positivity)

private theorem scaled_update_point_bounds (t v z : ℝ) (hscale : 1 + |t| ≤ v) (hz : |z| ≤ 1) :
    |addObservationRatio t (z / v)| ≤ v ∧
      |(1 - t * (z / v)) / Real.sqrt (1 + (z / v) ^ 2) ^ 3| ≤ 2 := by
  let u := z / v
  have hv₁ : 1 ≤ v := by linarith [abs_nonneg t]
  have hv : 0 < v := zero_lt_one.trans_le hv₁
  have hu : |u| ≤ 1 / v := by
    dsimp [u]
    rw [abs_div, abs_of_pos hv]
    exact div_le_div_of_nonneg_right hz hv.le
  have hu₁ : |u| ≤ 1 := hu.trans ((div_le_one₀ hv).mpr hv₁)
  have hprod : |t| * |u| ≤ 1 := by
    calc
      _ ≤ v * (1 / v) := mul_le_mul (by linarith) hu (abs_nonneg _) hv.le
      _ = _ := by rw [mul_one_div, div_self hv.ne']
  have hroot : 1 ≤ Real.sqrt (1 + u ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + u ^ 2 by linarith [sq_nonneg u])
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := zero_lt_one.trans_le hroot
  constructor
  · change |addObservationRatio t u| ≤ v
    rw [addObservationRatio, abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    have hsum := abs_add t u
    have hsumle : |t + u| ≤ v := hsum.trans (by linarith)
    exact hsumle.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot hv.le)
  · change |(1 - t * u) / Real.sqrt (1 + u ^ 2) ^ 3| ≤ 2
    have hnum : |1 - t * u| ≤ 2 := by
      have h := abs_add (1 : ℝ) (-(t * u))
      simp only [← sub_eq_add_neg, abs_neg, abs_one, abs_mul] at h
      linarith
    have hpow : 1 ≤ Real.sqrt (1 + u ^ 2) ^ 3 := one_le_pow₀ hroot
    rw [abs_div, abs_of_pos (pow_pos hpos 3)]
    exact (div_le_iff₀ (pow_pos hpos 3)).mpr (by linarith)

private theorem hasDerivAt_scaled_replacementScore (t v z : ℝ) :
    HasDerivAt (fun x => replacementScore (addObservationRatio t (x / v)))
      (replacementScoreSlope (addObservationRatio t (z / v)) *
        (((1 - t * (z / v)) / Real.sqrt (1 + (z / v) ^ 2) ^ 3) * (1 / v))) z := by
  have h := (hasDerivAt_addObservationRatio t (z / v)).comp z ((hasDerivAt_id z).div_const v)
  exact (hasDerivAt_replacementScore (addObservationRatio t (z / v))).comp z h

/-- The scaled score has dimension-free first derivative on the local
Taylor interval. This applies to the group scale `1 + max |t_j|`. -/
theorem scaled_replacementScore_deriv_abs_le
    {t v z : ℝ} (hscale : 1 + |t| ≤ v) (hz : |z| ≤ 1) :
    |deriv (fun x => replacementScore (addObservationRatio t (x / v))) z| ≤ 6 := by
  have hv₁ : 1 ≤ v := by linarith [abs_nonneg t]
  have hv : 0 < v := zero_lt_one.trans_le hv₁
  obtain ⟨hpoint, hderiv⟩ := scaled_update_point_bounds t v z hscale hz
  have hSlope : |replacementScoreSlope (addObservationRatio t (z / v))| ≤ 3 * v :=
    (replacementScoreSlope_abs_le _).trans (by linarith)
  rw [(hasDerivAt_scaled_replacementScore t v z).deriv]
  simp only [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hv.le)]
  calc
    _ ≤ 3 * v * (2 * (1 / v)) :=
      mul_le_mul hSlope (mul_le_mul_of_nonneg_right hderiv (one_div_nonneg.mpr hv.le))
        (by positivity) (by positivity)
    _ = (6 : ℝ) := by field_simp [hv.ne'] <;> ring

/-- The first derivative of each actual exponential factor is at most
`12 temperature exp(3 temperature)` on the local Taylor interval. -/
theorem scaled_replacement_exponential_deriv_abs_le
    {t v z ν temperature : ℝ} (hscale : 1 + |t| ≤ v) (hz : |z| ≤ 1)
    (hν : 0 ≤ ν) (hν₂ : ν ≤ 2) (hTemperature : 0 ≤ temperature) :
    |deriv (fun x => Real.exp (ν * temperature *
      (replacementScore (addObservationRatio t (x / v)) - replacementScore t))) z| ≤
      12 * temperature * Real.exp (3 * temperature) := by
  let f : ℝ → ℝ := fun x => replacementScore (addObservationRatio t (x / v))
  have hD : HasDerivAt f (deriv f z) z :=
    (hasDerivAt_scaled_replacementScore t v z).differentiableAt.hasDerivAt
  have hExp := ((hD.sub_const (replacementScore t)).const_mul (ν * temperature)).exp
  change |deriv (fun x => Real.exp (ν * temperature * (f x - replacementScore t))) z| ≤ _
  rw [hExp.deriv]
  simp only [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hν,
    abs_of_nonneg hTemperature]
  calc
    _ ≤ Real.exp (3 * temperature) * (ν * temperature * 6) := by
      apply mul_le_mul (replacement_exponential_le hν hν₂ hTemperature t (z / v))
      · exact mul_le_mul_of_nonneg_left (scaled_replacementScore_deriv_abs_le hscale hz)
          (mul_nonneg hν hTemperature)
      · positivity
      · positivity
    _ ≤ Real.exp (3 * temperature) * (2 * temperature * 6) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν₂ hTemperature) (by norm_num)
    _ = _ := by ring

end ModerateDeviations
