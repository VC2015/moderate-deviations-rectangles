import ModerateDeviations.HazardDisplacements
import ModerateDeviations.HeterogeneousGoodState
import RectangleCLTCompanion.SubexponentialGaussian

/-! Dimension-free Gaussian anti-concentration for the transformed maximum. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion Set Filter
open scoped Topology

noncomputable section

/-- One universal constant for the Gaussian score anti-concentration bound. -/
def replacementScoreHazardConstant : ℝ := 512 * Real.exp (3 / 2)

private theorem replacementScoreHazardConstant_pos : 0 < replacementScoreHazardConstant := by
  unfold replacementScoreHazardConstant
  positivity

private theorem abs_lt_scoreRoot (x : ℝ) : |x| < Real.sqrt (1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private theorem replacementScore_pos (x : ℝ) : 0 < replacementScore x := by
  have hx : 0 < x + Real.sqrt (1 + x ^ 2) := by linarith [abs_lt_scoreRoot x, neg_le_abs x]
  exact div_pos (pow_pos hx 2) (by norm_num)

private theorem replacementScoreSlope_eq_div (x : ℝ) :
    replacementScoreSlope x = (x + Real.sqrt (1 + x ^ 2)) ^ 2 / (2 * Real.sqrt (1 + x ^ 2)) := by
  have hr : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt (by positivity)
  unfold replacementScoreSlope
  field_simp
  ring

private theorem replacementScore_strictMono_for_hazard : StrictMono replacementScore := by
  apply strictMono_of_hasDerivAt_pos hasDerivAt_replacementScore
  intro x
  rw [replacementScoreSlope_eq_div]
  have hx : 0 < x + Real.sqrt (1 + x ^ 2) := by linarith [abs_lt_scoreRoot x, neg_le_abs x]
  exact div_pos (pow_pos hx 2) (by positivity)

private theorem negSquare_exp_mul_cube_le (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-(x ^ 2) / 2) * (1 + x) ^ 3 ≤ 64 := by
  have hp : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hSq : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
  have hExp := Real.add_one_le_exp (x ^ 2 / 4)
  have hSq' : (1 + x) ^ 2 ≤ 8 * Real.exp (x ^ 2 / 4) := by linarith only [hSq, hExp]
  have hFour : (1 + x) ^ 4 ≤ 64 * Real.exp (x ^ 2 / 2) := by
    have h := pow_le_pow_left₀ (sq_nonneg (1 + x)) hSq' 2
    rw [mul_pow, ← Real.exp_nat_mul] at h
    norm_num at h
    convert h using 1 <;> ring_nf
  calc
    _ ≤ Real.exp (-(x ^ 2) / 2) * (64 * Real.exp (x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (hp.trans hFour) (Real.exp_pos _).le
    _ = 64 := by rw [mul_left_comm, ← Real.exp_add, show -(x^2)/2 + x^2/2 = 0 by ring, Real.exp_zero, mul_one]

/-- Standard-normal upper-tail hazard is controlled by the score's derivative
at all thresholds, including those tending to minus infinity. -/
theorem normalHazard_le_replacementScoreSlope (x : ℝ) :
    gaussianPDFReal 0 1 x / normalSurvival x ≤
      replacementScoreHazardConstant * replacementScoreSlope x := by
  let r := Real.sqrt (1 + x ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |x| < r := abs_lt_scoreRoot x
  have hplus : 0 < x + r := by linarith [neg_le_abs x]
  have hminus : 0 < r - x := by linarith [le_abs_self x]
  by_cases hx : 0 ≤ x
  · have hr1 : 1 ≤ r := by dsimp [r]; simpa using Real.sqrt_le_sqrt (by linarith only [sq_nonneg x] : (1 : ℝ) ≤ 1 + x^2)
    have hd : (1 + x) / 2 ≤ replacementScoreSlope x := by
      unfold replacementScoreSlope
      change (1 + x) / 2 ≤ (x + r) * (1 + x / r) / 2
      gcongr
      calc
        1 + x ≤ x + r := by linarith
        _ ≤ _ := le_mul_of_one_le_right hplus.le (by linarith [div_nonneg hx hr.le])
    calc
      _ ≤ Real.exp (3 / 2) * (1 + x) := normal_hazard_le_linear x hx
      _ ≤ replacementScoreHazardConstant * replacementScoreSlope x := by
        unfold replacementScoreHazardConstant
        nlinarith only [mul_le_mul_of_nonneg_left hd (Real.exp_pos (3/2)).le,
          mul_nonneg (Real.exp_pos (3/2)).le (show 0 ≤ replacementScoreSlope x by linarith)]
  · have hn := le_of_not_ge hx
    have hProd : (x + r) * (r - x) = 1 := by nlinarith only [hr2]
    have hDenom : 0 < 2 * r * (r - x) ^ 2 := by positivity
    have hRecip : replacementScoreSlope x = 1 / (2 * r * (r - x)^2) := by
      rw [replacementScoreSlope_eq_div]
      change (x + r)^2 / (2*r) = _
      apply (div_eq_div_iff (by positivity : 2*r ≠ 0) hDenom.ne').mpr
      calc
        _ = 2 * r * ((x + r) * (r - x))^2 := by ring
        _ = _ := by rw [hProd]; ring
    have hrUpper : r ≤ 1 - x := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    have hDenomLe : 2 * r * (r - x)^2 ≤ 8 * (1 - x)^3 := by
      have hMinusLe : r - x ≤ 2 * (1 - x) := by linarith
      calc
        _ ≤ (2 * (1 - x)) * (2 * (1 - x))^2 := by gcongr; linarith
        _ = _ := by ring
    have hCompare : Real.exp (-(x^2) / 2) ≤ 512 * replacementScoreSlope x := by
      rw [hRecip, mul_one_div]
      apply (le_div_iff₀ hDenom).mpr
      have hCube := negSquare_exp_mul_cube_le (-x) (by linarith)
      simp only [neg_sq, ← sub_eq_add_neg] at hCube
      calc
        _ ≤ Real.exp (-(x^2)/2) * (8 * (1 - x)^3) :=
          mul_le_mul_of_nonneg_left hDenomLe (Real.exp_pos _).le
        _ ≤ 512 := by linarith only [hCube]
    have hSurv : normalSurvival 0 ≤ normalSurvival x :=
      measureReal_mono (Ioi_subset_Ioi hn) (measure_ne_top _ _)
    have hDensity : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 0 * Real.exp (-(x^2)/2) := by
      simp [gaussianPDFReal]
    calc
      _ ≤ gaussianPDFReal 0 1 x / normalSurvival 0 :=
        div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (normalSurvival_pos _) hSurv
      _ = (gaussianPDFReal 0 1 0 / normalSurvival 0) * Real.exp (-(x^2)/2) := by rw [hDensity]; ring
      _ ≤ Real.exp (3 / 2) * Real.exp (-(x^2)/2) :=
        mul_le_mul_of_nonneg_right (by simpa using normal_hazard_le_linear 0 le_rfl) (Real.exp_pos _).le
      _ ≤ _ := by
        unfold replacementScoreHazardConstant
        linarith only [mul_le_mul_of_nonneg_left hCompare (Real.exp_pos (3/2)).le]

/-- It costs at most a constant times the score displacement to move a
finite threshold along the Gaussian cumulative hazard path. -/
theorem normalCumulativeHazard_diff_le_replacementScore_diff {x y : ℝ} (hxy : x ≤ y) :
    normalCumulativeHazard y - normalCumulativeHazard x ≤
      replacementScoreHazardConstant * (replacementScore y - replacementScore x) := by
  have hMono := monotone_of_hasDerivAt_nonneg
    (fun t => ((hasDerivAt_replacementScore t).const_mul replacementScoreHazardConstant).sub
      (hasDerivAt_normalCumulativeHazard t))
    (fun t => sub_nonneg.mpr (normalHazard_le_replacementScoreSlope t))
  have h := hMono hxy
  change replacementScoreHazardConstant * replacementScore x - normalCumulativeHazard x ≤
    replacementScoreHazardConstant * replacementScore y - normalCumulativeHazard y at h
  rw [mul_sub]
  linarith only [h]

private def inverseReplacementScore (u : ℝ) : ℝ :=
  (2 * Real.sqrt u - (2 * Real.sqrt u)⁻¹) / 2

private theorem replacementScore_inverseReplacementScore {u : ℝ} (hu : 0 < u) :
    replacementScore (inverseReplacementScore u) = u := by
  let v := 2 * Real.sqrt u
  have hv : 0 < v := by dsimp [v]; positivity
  have hv' : v ≠ 0 := hv.ne'
  have hr : Real.sqrt (1 + ((v - v⁻¹) / 2) ^ 2) = (v + v⁻¹) / 2 := by
    rw [show 1 + ((v - v⁻¹) / 2) ^ 2 = ((v + v⁻¹) / 2) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
  change (((v - v⁻¹) / 2) + Real.sqrt (1 + ((v - v⁻¹) / 2) ^ 2)) ^ 2 / 4 = _
  rw [hr, show (v - v⁻¹)/2 + (v + v⁻¹)/2 = v by ring]
  calc
    _ = (Real.sqrt u) ^ 2 := by dsimp [v]; ring
    _ = _ := Real.sq_sqrt hu.le

private def clippedScoreLevel (N : ℕ) (u : ℝ) : ℝ :=
  max (1 / ((N : ℝ) + 1)) u

private theorem clippedScoreLevel_pos (N : ℕ) (u : ℝ) : 0 < clippedScoreLevel N u :=
  (by positivity : 0 < 1 / ((N : ℝ) + 1)).trans_le (le_max_left _ _)

private theorem clippedScoreLevel_diff_le (N : ℕ) {u v : ℝ} (huv : u ≤ v) :
    clippedScoreLevel N v - clippedScoreLevel N u ≤ v - u := by
  unfold clippedScoreLevel
  apply sub_le_iff_le_add.mpr
  apply max_le
  · linarith only [le_max_left (1 / ((N : ℝ) + 1)) u, huv]
  · linarith only [le_max_right (1 / ((N : ℝ) + 1)) u]

/-- The transformed maximum over a finite list of faces with finite thresholds. -/
def gaussianReplacementScoreMaximum {d : ℕ} (b x : Vector d) : ℝ :=
  ⨆ j, replacementScore (x j) - replacementScore (b j)

private theorem scoreMaximum_lt_iff {d : ℕ} [Nonempty (Fin d)]
    (b x : Vector d) (t : ℝ) : t < gaussianReplacementScoreMaximum b x ↔
      ∃ j, t + replacementScore (b j) < replacementScore (x j) := by
  constructor
  · intro h
    by_contra! hAll
    exact (not_lt_of_ge (ciSup_le (fun j => by linarith only [hAll j]))) h
  · rintro ⟨j, hj⟩
    unfold gaussianReplacementScoreMaximum
    exact (lt_sub_iff_add_lt.mpr hj).trans_le (le_ciSup
      (Finite.bddAbove_range (fun k : Fin d => replacementScore (x k) - replacementScore (b k))) j)

private theorem scoreMaximum_measurable {d : ℕ} (b : Vector d) :
    Measurable (gaussianReplacementScoreMaximum b) := by
  have hs : Measurable replacementScore :=
    (continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_replacementScore x).continuousAt)).measurable
  exact Measurable.iSup (fun j => (hs.comp (measurable_pi_apply j)).sub_const _)

private theorem rectangularGaussianLaw_real_exit_eq_faceExit {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℝ) (b : Vector d) :
    (rectangularGaussianLaw A).real {g | ∃ j, b j < g j} = gaussianFaceExit A b := by
  have hm : MeasurableSet {g : Vector d | ∃ j, b j < g j} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  rw [rectangularGaussianLaw, Measure.real, Measure.map_apply (measurable_rectangular_mulVec A) hm]
  rfl

/-- Score-space outward relaxation of a Gaussian exit event costs only the
universal scalar hazard budget times the interval length in the exponent. -/
theorem rectangularGaussianReplacementScoreMaximum_exit_le {d n : ℕ} [Nonempty (Fin d)]
    (A : Matrix (Fin d) (Fin n) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1) (b : Vector d)
    {u v : ℝ} (huv : u < v) :
    (rectangularGaussianLaw A).real {x | u < gaussianReplacementScoreMaximum b x} ≤
      Real.exp (replacementScoreHazardConstant * (v - u)) *
        (rectangularGaussianLaw A).real {x | v < gaussianReplacementScoreMaximum b x} := by
  let μ := rectangularGaussianLaw A
  let K (N : ℕ) (t : ℝ) (j : Fin d) :=
    inverseReplacementScore (clippedScoreLevel N (t + replacementScore (b j)))
  let E (t : ℝ) (N : ℕ) : Set (Vector d) :=
    {x | ∃ j, clippedScoreLevel N (t + replacementScore (b j)) < replacementScore (x j)}
  have hK (N t j) : replacementScore (K N t j) =
      clippedScoreLevel N (t + replacementScore (b j)) :=
    replacementScore_inverseReplacementScore (clippedScoreLevel_pos _ _)
  have hSet (N t) : {x | ∃ j, K N t j < x j} = E t N := by
    ext x
    simp only [mem_setOf_eq, E, ← hK N t, replacementScore_strictMono_for_hazard.lt_iff_lt]
  have hFinite (N) : μ.real (E u N) ≤
      Real.exp (replacementScoreHazardConstant * (v - u)) * μ.real (E v N) := by
    rw [← hSet, ← hSet]
    change (rectangularGaussianLaw A).real _ ≤ _ * (rectangularGaussianLaw A).real _
    rw [rectangularGaussianLaw_real_exit_eq_faceExit, rectangularGaussianLaw_real_exit_eq_faceExit]
    have hNorm : ∀ j, vectorNormSq (A j) = 1 := fun j => by
      simpa only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hUnit j
    apply gaussianFaceExit_le_exp_mul_of_hazardBudget_singular A hNorm _ _
      (mul_pos replacementScoreHazardConstant_pos (sub_pos.mpr huv))
    · intro j
      apply replacementScore_strictMono_for_hazard.le_iff_le.mp
      rw [hK, hK]
      exact max_le_max_left _ (add_le_add_right huv.le _)
    · intro j
      have hKl : K N u j ≤ K N v j := replacementScore_strictMono_for_hazard.le_iff_le.mp
        (by rw [hK, hK]; exact max_le_max_left _ (add_le_add_right huv.le _))
      refine (normalCumulativeHazard_diff_le_replacementScore_diff hKl).trans
        (mul_le_mul_of_nonneg_left ?_ replacementScoreHazardConstant_pos.le)
      rw [hK, hK]
      exact (clippedScoreLevel_diff_le N (add_le_add_right huv.le _)).trans_eq (by ring)
  have hMono (t) : Monotone (E t) := by
    intro N M hNM x hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨j, lt_of_le_of_lt (max_le_max_right _ ?_) hj⟩
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (by exact_mod_cast hNM) _)
  have hUnion (t) : (⋃ N, E t N) = {x | t < gaussianReplacementScoreMaximum b x} := by
    ext x
    rw [mem_iUnion, mem_setOf_eq, scoreMaximum_lt_iff]
    constructor
    · rintro ⟨N, j, hj⟩
      exact ⟨j, (le_max_right _ _).trans_lt hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (replacementScore_pos (x j))
      exact ⟨N, j, max_lt_iff.mpr ⟨hN, hj⟩⟩
  have hLim (t) : Tendsto (fun N => μ.real (E t N)) atTop
      (𝓝 (μ.real {x | t < gaussianReplacementScoreMaximum b x})) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (hMono t)
    rw [hUnion] at h
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h
  exact le_of_tendsto_of_tendsto' (hLim u) ((hLim v).const_mul _) hFinite

/-- The Gaussian mass of every interval of the transformed maximum is at
most its length times a universal constant. The Gaussian law may be singular. -/
theorem rectangularGaussianReplacementScoreMaximum_interval_le {d n : ℕ} [Nonempty (Fin d)]
    (A : Matrix (Fin d) (Fin n) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1) (b : Vector d)
    {u v : ℝ} (huv : u ≤ v) :
    (rectangularGaussianLaw A).real {x | gaussianReplacementScoreMaximum b x ∈ Icc u v} ≤
      replacementScoreHazardConstant * (v - u) := by
  let Y := gaussianReplacementScoreMaximum b
  let μ := rectangularGaussianLaw A
  have hHalfOpen {a c : ℝ} (hac : a < c) : μ.real {x | Y x ∈ Ioc a c} ≤
      replacementScoreHazardConstant * (c - a) := by
    let A₁ : Set (Vector d) := {x | a < Y x}
    let A₂ : Set (Vector d) := {x | c < Y x}
    let z := replacementScoreHazardConstant * (c - a)
    have hm : MeasurableSet A₂ := measurableSet_lt measurable_const (scoreMaximum_measurable b)
    have hSub : A₂ ⊆ A₁ := fun _ h => hac.trans h
    have hDiff : {x | Y x ∈ Ioc a c} = A₁ \ A₂ := by
      ext x
      simp [A₁, A₂, not_lt]
    have hP : μ.real A₁ ≤ Real.exp z * μ.real A₂ :=
      rectangularGaussianReplacementScoreMaximum_exit_le A hUnit b hac
    have hPN : Real.exp (-z) * μ.real A₁ ≤ μ.real A₂ := by
      have h := mul_le_mul_of_nonneg_left hP (Real.exp_pos (-z)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
      exact h
    have hz : 0 ≤ z := mul_nonneg replacementScoreHazardConstant_pos.le (sub_nonneg.mpr hac.le)
    rw [hDiff, measureReal_diff hSub hm (measure_ne_top _ _)]
    calc
      _ ≤ (1 - Real.exp (-z)) * μ.real A₁ := by linarith only [hPN]
      _ ≤ (1 - Real.exp (-z)) * 1 :=
        mul_le_mul_of_nonneg_left measureReal_le_one (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      _ ≤ _ := by change (1 - Real.exp (-z)) * 1 ≤ z; linarith only [Real.add_one_le_exp (-z)]
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := u - ε / replacementScoreHazardConstant
  have hAu : a < u := by dsimp [a]; linarith [div_pos hε replacementScoreHazardConstant_pos]
  have hSub : {x | Y x ∈ Icc u v} ⊆ {x | Y x ∈ Ioc a v} := fun x hx =>
    ⟨hAu.trans_le hx.1, hx.2⟩
  have h := (measureReal_mono hSub (measure_ne_top _ _)).trans (hHalfOpen (hAu.trans_le huv))
  refine h.trans_eq ?_
  dsimp [a]
  field_simp [replacementScoreHazardConstant_pos.ne']
  ring

/-- Anti-concentration for a finite signed list of Gaussian faces. Opposite,
repeated and perfectly correlated faces are all allowed. -/
theorem gaussianSignedReplacementScoreMaximum_interval_le {d : ℕ}
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (A * A.transpose) j j = 1)
    (coord : ι → Fin d) (sign b : ι → ℝ) (hSign : ∀ j, |sign j| = 1)
    {u v : ℝ} (huv : u ≤ v) :
    (gaussianLaw A).real {x | (⨆ j, replacementScore (sign j * x (coord j)) - replacementScore (b j))
        ∈ Icc u v} ≤ replacementScoreHazardConstant * (v - u) := by
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  letI : Nonempty (Fin m) := e.symm.nonempty
  let F (x : Vector d) : Vector m := fun j => sign (e.symm j) * x (coord (e.symm j))
  let B : Matrix (Fin m) (Fin d) ℝ := fun j l => sign (e.symm j) * A (coord (e.symm j)) l
  let bounds : Vector m := fun j => b (e.symm j)
  have hUnitB (j : Fin m) : (B * B.transpose) j j = 1 := by
    have hs : sign (e.symm j) ^ 2 = 1 := by rw [← sq_abs, hSign, one_pow]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, B, ← pow_two, mul_pow, hs, one_mul]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hUnit (coord (e.symm j))
  have hm : Measurable F := measurable_pi_lambda _ fun j => (measurable_pi_apply _).const_mul _
  have hVec : F ∘ A.mulVec = B.mulVec := by
    funext x j
    simp only [Function.comp_apply, F, Matrix.mulVec, dotProduct, B, Finset.mul_sum, mul_assoc]
  have hLaw : (gaussianLaw A).map F = rectangularGaussianLaw B := by
    unfold gaussianLaw rectangularGaussianLaw
    rw [Measure.map_map hm (measurable_mulVec A), hVec]
  let E : Set (Vector m) := {x | gaussianReplacementScoreMaximum bounds x ∈ Icc u v}
  have hE : MeasurableSet E := (scoreMaximum_measurable bounds) measurableSet_Icc
  have hSup (x : Vector d) : gaussianReplacementScoreMaximum bounds (F x) =
      ⨆ j, replacementScore (sign j * x (coord j)) - replacementScore (b j) := by
    let f (j : ι) := replacementScore (sign j * x (coord j)) - replacementScore (b j)
    change (⨆ j : Fin m, f (e.symm j)) = ⨆ j : ι, f j
    refine le_antisymm (ciSup_le fun j => le_ciSup (Finite.bddAbove_range f) (e.symm j)) (ciSup_le ?_)
    intro j
    simpa only [Equiv.symm_apply_apply] using
      le_ciSup (Finite.bddAbove_range (fun l : Fin m => f (e.symm l))) (e j)
  have hPre : F ⁻¹' E =
      {x | (⨆ j, replacementScore (sign j * x (coord j)) - replacementScore (b j)) ∈ Icc u v} := by
    ext x
    simp [E, hSup]
  rw [← hPre, ← map_measureReal_apply hm hE, hLaw]
  exact rectangularGaussianReplacementScoreMaximum_interval_le B hUnitB bounds huv

end

end ModerateDeviations
