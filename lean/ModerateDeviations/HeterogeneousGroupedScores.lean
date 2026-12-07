import ModerateDeviations.HeterogeneousGroupedReplacement

/-!
# The grouped scores before and after a row insertion

The original normalized weights express the change in each inner log-sum
as a log of the weighted scalar factors in the Taylor proof.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators

/-- The unnormalized exponential sum of a group of signed shifted scores. -/
def groupedScoreSum {d : ℕ} (group : Finset (Fin d)) (sign bound x : Vector d) (β : ℝ) : ℝ :=
  ∑ j ∈ group, Real.exp (β * (replacementScore (sign j * x j) - replacementScore (bound j)))

/-- The inner normalized log-sum for a group of signed shifted scores. -/
def groupedInnerScore {d : ℕ} (group : Finset (Fin d)) (sign bound x : Vector d) (β : ℝ) : ℝ :=
  Real.log (groupedScoreSum group sign bound x β) / β

theorem groupedScoreSum_pos {d : ℕ} {group : Finset (Fin d)} (hgroup : group.Nonempty)
    (sign bound x : Vector d) (β : ℝ) : 0 < groupedScoreSum group sign bound x β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hgroup

private def retainedScores {n d : ℕ} (a : Fin n → Vector d) : Vector d :=
  fun j => (∑ l, a l j) / Real.sqrt (∑ l, a l j ^ 2)

private def groupedRetainedScale {n d : ℕ} (group : Finset (Fin d)) (a : Fin n → Vector d) : ℝ :=
  retainedGroupScale (fun j : group => (j : Fin d)) a

/-- The retained ratios and normalized softmax weights used in the
conditional Taylor expansion. Coordinates outside a group have weight zero. -/
def groupedRetainedScoreFamily {C : Type*} {n d : ℕ} (group : C → Finset (Fin d))
    (sign bound : C → Vector d) (a : Fin n → Vector d) (ν lam : ℝ) : ReplacementScoreFamily C (Fin d) where
  weight c j := if j ∈ group c then
    Real.exp ((ν * lam) * (replacementScore (sign c j * retainedScores a j) - replacementScore (bound c j))) /
      groupedScoreSum (group c) (sign c) (bound c) (retainedScores a) (ν * lam) else 0
  retainedRatio c j := if j ∈ group c then sign c j * retainedScores a j else 0
  groupScale c := groupedRetainedScale (group c) a
  scaledRow := 0
  frequency := ν

/-- The group's retained scale, multiplied by the signed incoming
normalization. The scale vanishes outside the group. -/
def groupedRetainedIncomingScale {C : Type*} {n d : ℕ} (group : C → Finset (Fin d))
    (sign : C → Vector d) (a : Fin n → Vector d) (c : C) (j : Fin d) : ℝ :=
  if j ∈ group c then sign c j * (groupedRetainedScale (group c) a / Real.sqrt (∑ l, a l j ^ 2)) else 0

private theorem groupedRetainedScale_nonneg {n d : ℕ} (group : Finset (Fin d)) (a : Fin n → Vector d) :
    0 ≤ groupedRetainedScale group a := by unfold groupedRetainedScale retainedGroupScale; positivity

private theorem groupedRetainedScale_pos {n d : ℕ} (group : Finset (Fin d)) (a : Fin n → Vector d) :
    0 < groupedRetainedScale group a := by unfold groupedRetainedScale retainedGroupScale; positivity

private theorem groupedRetainedScale_ge_one {n d : ℕ} (group : Finset (Fin d)) (a : Fin n → Vector d) :
    1 ≤ groupedRetainedScale group a := by
  unfold groupedRetainedScale retainedGroupScale
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- Actual normalized weights and signed retained ratios satisfy the
remainder theorem's validity assumptions. -/
theorem groupedRetainedScoreFamily_valid {C : Type*} [Fintype C] {n d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    (a : Fin n → Vector d) {ν lam : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν ≤ 2) :
    (groupedRetainedScoreFamily group sign bound a ν lam).Valid := by
  refine ⟨?_, ?_, ?_, hν₀, hν₂⟩
  · intro c j
    simp only [groupedRetainedScoreFamily]
    split_ifs
    · exact div_nonneg (Real.exp_nonneg _) (groupedScoreSum_pos (hgroup c) _ _ _ _).le
    · rfl
  · intro c
    simp only [groupedRetainedScoreFamily]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    exact div_self (groupedScoreSum_pos (hgroup c) _ _ _ _).ne'
  · intro c j
    simp only [groupedRetainedScoreFamily]
    split_ifs with hj
    · rw [abs_mul, hsign, one_mul]
      exact add_abs_retainedRatio_le_retainedGroupScale
        (fun k : group c => (k : Fin d)) a ⟨j, hj⟩
    · simpa only [abs_zero, add_zero] using groupedRetainedScale_ge_one (group c) a

/-- On good states the signed incoming multipliers obey the uniform
lower-denominator estimate used in the weighted moment. -/
theorem groupedRetainedIncomingScale_abs_le {C : Type*} {n d : ℕ} (group : C → Finset (Fin d))
    (sign : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    (a : Fin n → Vector d) {m : ℝ} (hm : 0 < m) (hQ : ∀ j, m ≤ ∑ l, a l j ^ 2) (c : C) (j : Fin d) :
    |groupedRetainedIncomingScale group sign a c j| ≤ groupedRetainedScale (group c) a / Real.sqrt m := by
  unfold groupedRetainedIncomingScale
  split_ifs
  · exact abs_signed_retained_scale_le (groupedRetainedScale_nonneg _ _) hm (hQ j) (hsign c j).le
  · rw [abs_zero]
    exact div_nonneg (groupedRetainedScale_nonneg _ _) (Real.sqrt_nonneg _)

private theorem signed_insertNth_ratio {n d : ℕ} (i : Fin (n + 1)) (a : Fin n → Vector d)
    (y : Vector d) (j : Fin d) (hQ : 0 < ∑ l, a l j ^ 2) {sign : ℝ} (hSign : |sign| = 1) :
    sign * selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k) (i.insertNth y a) j =
      addObservationRatio (sign * retainedScores a j) (sign * (y j / Real.sqrt (∑ l, a l j ^ 2))) := by
  have hSignSq : sign ^ 2 = 1 := by rw [← sq_abs, hSign, one_pow]
  rw [selfNormalizedSum_insertNth_eq_update i y a j hQ]
  simp only [addObservationRatio, retainedScores, mul_pow, hSignSq, one_mul, ← mul_add, mul_div_assoc]

/-- Inserting a row changes the inner log-sum by the log of the normalized
Taylor score factor, with the exact reciprocal temperature. -/
theorem groupedInnerScore_insertNth_eq {C : Type*} [Fintype C] {n d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    (i : Fin (n + 1)) (a : Fin n → Vector d) (y : Vector d) (hQ : ∀ j, 0 < ∑ l, a l j ^ 2)
    (ν lam : ℝ) (c : C) :
    groupedInnerScore (group c) (sign c) (bound c)
        (selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k) (i.insertNth y a)) (ν * lam) =
      groupedInnerScore (group c) (sign c) (bound c) (retainedScores a) (ν * lam) +
        (ν * lam)⁻¹ * Real.log
          (((groupedRetainedScoreFamily group sign bound a ν lam).withIncomingRow
            (groupedRetainedIncomingScale group sign a) y).updated lam c) := by
  let F := (groupedRetainedScoreFamily group sign bound a ν lam).withIncomingRow
    (groupedRetainedIncomingScale group sign a) y
  let x := selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k) (i.insertNth y a)
  let A := groupedScoreSum (group c) (sign c) (bound c) (retainedScores a) (ν * lam)
  let D := groupedScoreSum (group c) (sign c) (bound c) x (ν * lam)
  have hA : 0 < A := groupedScoreSum_pos (hgroup c) _ _ _ _
  have hD : 0 < D := groupedScoreSum_pos (hgroup c) _ _ _ _
  have hUpdate : F.updated lam c = D / A := by
    unfold ReplacementScoreFamily.updated
    have hTerm (j : Fin d) : F.weight c j * F.factor lam c j (F.scaledRow c j) =
        if j ∈ group c then Real.exp ((ν * lam) *
          (replacementScore (sign c j * x j) - replacementScore (bound c j))) / A else 0 := by
      by_cases hj : j ∈ group c
      · let v := groupedRetainedScale (group c) a
        have hv : 0 < v := groupedRetainedScale_pos _ _
        let Q := ∑ l, a l j ^ 2
        have hscaled : sign c j * (v / Real.sqrt Q) * y j / v = sign c j * (y j / Real.sqrt Q) := by
          calc
            _ = sign c j * (y j / Real.sqrt Q) * (v / v) := by ring
            _ = _ := by rw [div_self hv.ne', mul_one]
        simp only [F, ReplacementScoreFamily.withIncomingRow, ReplacementScoreFamily.factor,
          groupedRetainedScoreFamily, groupedRetainedIncomingScale, replacementExponential,
          scaledReplacementScore, hj, if_true]
        change Real.exp _ / A * Real.exp (_ * (replacementScore (addObservationRatio _
          (sign c j * (v / Real.sqrt Q) * y j / v)) - _)) = _
        rw [hscaled, ← signed_insertNth_ratio i a y j (hQ j) (hsign c j), div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring
      · simp [F, ReplacementScoreFamily.withIncomingRow, groupedRetainedScoreFamily, hj]
    simp_rw [hTerm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    rfl
  change Real.log D / (ν * lam) = Real.log A / (ν * lam) + (ν * lam)⁻¹ * Real.log (F.updated lam c)
  rw [hUpdate, Real.log_div hD.ne' hA.ne']
  ring

/-- The outer smooth maximum of the group scores. -/
def groupedSmoothMaximum {C : Type*} [Fintype C] (τ : ℝ) (v : C → ℝ) : ℝ :=
  τ * Real.log (∑ c, Real.exp (v c / τ))

/-- Both rectangle softmax tests are obtained by choosing the offset and
the two coefficients of the smooth maxima at temperatures `lam` and `2*lam`. -/
def groupedScoreTest {C : Type*} [Fintype C] {d : ℕ} (group : C → Finset (Fin d))
    (sign bound : C → Vector d) (τ lam offset first second : ℝ) (χ : ℝ → ℝ) (x : Vector d) : ℝ :=
  χ (offset + (first * groupedSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x lam) +
    second * groupedSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x (2 * lam))) / τ)

theorem measurable_groupedScoreTest {C : Type*} [Fintype C] {d : ℕ} (group : C → Finset (Fin d))
    (sign bound : C → Vector d) (τ lam offset first second : ℝ) {χ : ℝ → ℝ} (hχ : Measurable χ) :
    Measurable (groupedScoreTest group sign bound τ lam offset first second χ) := by
  have hscore : Measurable replacementScore := by unfold replacementScore; fun_prop
  have hinner (β : ℝ) (c : C) : Measurable (fun x : Vector d =>
      groupedInnerScore (group c) (sign c) (bound c) x β) :=
    ((Finset.measurable_sum _ (fun j _ => (measurable_const.mul
      ((hscore.comp (measurable_const.mul (measurable_pi_apply j))).sub measurable_const)).exp)).log).div_const _
  have houter (β : ℝ) : Measurable (fun x : Vector d => groupedSmoothMaximum τ
      (fun c => groupedInnerScore (group c) (sign c) (bound c) x β)) :=
    measurable_const.mul ((Finset.measurable_sum _ (fun c _ => ((hinner β c).div_const _).exp)).log)
  exact hχ.comp (measurable_const.add (((measurable_const.mul (houter lam)).add
    (measurable_const.mul (houter (2 * lam)))).div_const _))

/-- The Taylor parameter data at a fixed retained array for the two inner
temperatures of the actual grouped test. -/
def groupedScoreReplacementStep {C : Type*} {n d : ℕ} (group : C → Finset (Fin d))
    (sign bound : C → Vector d) (τ lam offset first second : ℝ) (χ : ℝ → ℝ)
    (a : Fin n → Vector d) : RetainedReplacementStep C C (Fin d) where
  parameters :=
    { scale := τ
      firstCenter c := groupedInnerScore (group c) (sign c) (bound c) (retainedScores a) lam
      secondCenter c := groupedInnerScore (group c) (sign c) (bound c) (retainedScores a) (2 * lam)
      firstGain := fun _ => lam⁻¹
      secondGain := fun _ => (2 * lam)⁻¹
      cutoff := χ
      offset := offset
      firstCoefficient := first
      secondCoefficient := second }
  first := groupedRetainedScoreFamily group sign bound a 1 lam
  second := groupedRetainedScoreFamily group sign bound a 2 lam
  firstScale := groupedRetainedIncomingScale group sign a
  secondScale := groupedRetainedIncomingScale group sign a
  temperature := lam

/-- The actual vector test agrees with the exact outer cutoff of the
incoming Taylor factors whenever the retained denominators are positive. -/
theorem groupedScoreTest_insertNth_eq {C : Type*} [Fintype C] {n d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    (τ lam offset first second : ℝ) (χ : ℝ → ℝ)
    (i : Fin (n + 1)) (a : Fin n → Vector d) (y : Vector d) (hQ : ∀ j, 0 < ∑ l, a l j ^ 2) :
    groupedScoreTest group sign bound τ lam offset first second χ
      (selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k) (i.insertNth y a)) =
      (groupedScoreReplacementStep group sign bound τ lam offset first second χ a).updatedTest y := by
  unfold groupedScoreTest groupedSmoothMaximum RetainedReplacementStep.updatedTest outerTestValue
    outerCutoffArgument groupedOuterRay outerLogRay groupedScoreReplacementStep
  simp only [mul_zero, add_zero]
  have h₁ (c : C) := groupedInnerScore_insertNth_eq group hgroup sign bound hsign i a y hQ 1 lam c
  have h₂ (c : C) := groupedInnerScore_insertNth_eq group hgroup sign bound hsign i a y hQ 2 lam c
  simp only [one_mul] at h₁
  simp_rw [h₁, h₂]

/-- The actual grouped test has the conditional smoothness data required
by the Taylor telescope for either of the manuscript's cutoff arguments. -/
theorem groupedScoreReplacementStep_smoothBounds {C : Type*} [Fintype C] {n d : ℕ}
    (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    {τ lam offset first second : ℝ} {χ : ℝ → ℝ} (a : Fin n → Vector d)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlam : 1 ≤ lam) (hfirst : |first| ≤ 1) (hsecond : |second| ≤ 2)
    {K₁ K₂ K₃ : ℝ} (hχ : ContDiff ℝ 3 χ) (hχ₁ : ∀ y, |deriv χ y| ≤ K₁)
    (hχ₂ : ∀ y, |iteratedDeriv 2 χ y| ≤ K₂) (hχ₃ : ∀ y, |iteratedDeriv 3 χ y| ≤ K₃) :
    (groupedScoreReplacementStep group sign bound τ lam offset first second χ a).SmoothBounds K₁ K₂ K₃ := by
  have hlam₀ : 0 < lam := zero_lt_one.trans_le hlam
  have htwo : 1 ≤ 2 * lam := by linarith
  refine ⟨groupedRetainedScoreFamily_valid group hgroup sign bound hsign a (by norm_num) (by norm_num),
    groupedRetainedScoreFamily_valid group hgroup sign bound hsign a (by norm_num) (by norm_num),
    hlam₀.le, hτ, hτ₁, hfirst, hsecond, ?_, ?_, hχ, hχ₁, hχ₂, hχ₃⟩
  · exact fun _ => ⟨inv_nonneg.mpr hlam₀.le, inv_le_one_of_one_le₀ hlam⟩
  · exact fun _ => ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ htwo⟩

/-- The self-normalized sum is measurable as a function of the input array. -/
theorem measurable_selfNormalizedArray {N d : ℕ} :
    Measurable (selfNormalizedSum (fun k (v : Fin N → Vector d) => v k)) := by
  have hCoordinate (j : Fin d) (i : Fin N) : Measurable (fun a : Fin N → Vector d => a i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun a : Fin N → Vector d =>
    ordinarySum (fun k (v : Fin N → Vector d) => v k) a j /
      Real.sqrt (empiricalSecondMoment (fun k (v : Fin N → Vector d) => v k) a j))
  have hNum : Measurable (fun a : Fin N → Vector d => ordinarySum (fun k v => v k) a j) := by
    simp only [normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => hCoordinate j i))
  have hDen : Measurable (fun a : Fin N → Vector d => empiricalSecondMoment (fun k v => v k) a j) :=
    measurable_const.mul (Finset.measurable_sum _ (fun i _ => (hCoordinate j i).pow_const 2))
  exact hNum.div hDen.sqrt

namespace Observations

set_option maxHeartbeats 1200000 in
/-- Replacement estimate for the actual signed rectangle score tests. The
constants in the good term come from the cutoff derivatives, and the bad
term is the probability cost of the retained denominator floor. -/
theorem integral_groupedScoreTest_sub_matchedGaussianProduct_le
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (n + 1) → Ω → Vector d} (h : Observations μ X)
    {C : Type*} [Fintype C] [Nonempty C] (group : C → Finset (Fin d)) (hgroup : ∀ c, (group c).Nonempty)
    (sign bound : C → Vector d) (hsign : ∀ c j, |sign c j| = 1)
    {τ lam offset first second : ℝ} {χ : ℝ → ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hlam : 1 ≤ lam) (hfirst : |first| ≤ 1) (hsecond : |second| ≤ 2)
    {K₁ K₂ K₃ : ℝ} (hχ : ContDiff ℝ 3 χ) (hχ₀ : ∀ y, |χ y| ≤ 1)
    (hχ₁ : ∀ y, |deriv χ y| ≤ K₁) (hχ₂ : ∀ y, |iteratedDeriv 2 χ y| ≤ K₂)
    (hχ₃ : ∀ y, |iteratedDeriv 3 χ y| ≤ K₃)
    {q K B : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K) (hB : 0 < B)
    (hXq : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K)
    (hRemoved : ∀ i j, (∫ ω, X i ω j ^ 2 ∂μ) ≤ ((n : ℝ) + 1) / 8)
    (hLoss : B ^ (2 - q) * ((1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * K) ≤ 1 / 8) :
    let N := (n : ℝ) + 1
    let test := groupedScoreTest group sign bound τ lam offset first second χ ∘
      selfNormalizedSum (fun k (v : Fin (n + 1) → Vector d) => v k)
    let D := (20480 * (4927 : ℝ) ^ 3 * (replacementCutoffConstant K₁ K₂ K₃ / τ ^ 3) *
      Real.exp (18 * lam)) * (4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * N ^ (-(q / 2)))
    let L := ∑ c, 2000 * (Real.log (Real.exp 1 * ((group c).card : ℝ))) ^ (q / 2) * (2 * Real.exp 1)
    |(∫ ω, test (fun i => X i ω) ∂μ) - ∫ a, test a
        ∂Measure.pi (fun i => gaussianLaw (h.matchedRowGaussianFactor i))| ≤
      N * (D * (L + L) + 2 * ((d : ℝ) * Real.exp (-N / (40 * B ^ 2)))) := by
  intro N test D L
  let J (c : C) := ↥(group c)
  letI (c : C) : Nonempty (J c) := (hgroup c).to_subtype
  let groupIdx (c : C) (j : J c) : Fin d := j.val
  have hTest : Measurable test :=
    (measurable_groupedScoreTest group sign bound τ lam offset first second hχ.continuous.measurable).comp
      measurable_selfNormalizedArray
  have hBound (a : Fin (n + 1) → Vector d) : |test a| ≤ 1 := hχ₀ _
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans (hχ₁ 0)
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans (hχ₂ 0)
  have hK₃ : 0 ≤ K₃ := (abs_nonneg _).trans (hχ₃ 0)
  let R : Fin (n + 1) → (Fin n → Vector d) → RetainedReplacementStep C C (Fin d) :=
    fun _ a => groupedScoreReplacementStep group sign bound τ lam offset first second χ a
  have hN : 0 < N / 2 := by dsimp [N]; positivity
  have hComp := h.integral_sub_matchedGaussianProduct_le_grouped groupIdx groupIdx test hTest hBound R
    hq₂ hq₃ hK hB hτ hK₁ hK₂ hK₃ hXq hMom hRemoved hLoss
    (fun _ a _ => groupedScoreReplacementStep_smoothBounds group hgroup sign bound hsign a
      hτ hτ₁ hlam hfirst hsecond hχ hχ₁ hχ₂ hχ₃)
    (fun _ _ _ z => hχ₀ z)
    (fun i a ha y => groupedScoreTest_insertNth_eq group hgroup sign bound hsign τ lam offset first second χ
      i a y (fun j => hN.trans_le (ha j)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ a ha c j => groupedRetainedIncomingScale_abs_le group sign hsign a hN ha c j)
    (fun _ a ha c j => groupedRetainedIncomingScale_abs_le group sign hsign a hN ha c j)
  simpa only [J, Fintype.card_coe] using hComp

end Observations

end ModerateDeviations
