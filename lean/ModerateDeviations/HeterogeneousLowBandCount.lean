import ModerateDeviations.MaximumScales
import ModerateDeviations.MaximumSlepian

/-!
# Counting the low-threshold part of a Gaussian band

For a Gaussian family with a one-sided covariance gap, a sublevel event of
positive mass limits the number of its constraints with low physical
thresholds. The proof uses stochastic Slepian and the Gaussian common-factor
comparison, so it applies to singular covariance matrices.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion

/-- A positive lower bound on a Gaussian maximum's distribution function
gives a logarithmic bound on the size of its standardized family. -/
theorem gaussian_oneSidedMaximum_log_dimension_le
    {m : ℕ} (hm : 0 < m) (F : Matrix (Fin m) (Fin m) ℝ)
    (hUnit : ∀ j, (F * F.transpose) j j = 1) {a b p : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1)
    (hGap : ∀ j l, j ≠ l → (F * F.transpose) j l ≤ 1 - a)
    (hb : 0 ≤ b) (hp : 0 < p)
    (hMass : p ≤ (gaussianLaw F).real (oneSidedMaximumRectangle m b).carrier) :
    Real.log (m : ℝ) ≤ maximumCutoffConstant a * (1 + b ^ 2 + Real.log (4 / p)) := by
  let L := Real.log (m : ℝ)
  let t := Real.log (4 / p)
  let J := 1 + b ^ 2 + t
  let u := Real.sqrt (2 * t)
  let v := Real.sqrt L / 2
  let c := gaussianTailLowerConstant
  have hp₁ : p ≤ 1 := hMass.trans measureReal_le_one
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith only [hp₁]))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hm)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc : 0 < c := gaussianTailLowerConstant_pos
  by_contra! hBig
  have hBig' : maximumCutoffConstant a * J ≤ L := hBig.le
  have hLa : 64 * J ≤ L * a := by
    apply (div_le_iff₀ ha).mp
    calc
      _ = (64 / a) * J := by ring
      _ ≤ maximumCutoffConstant a * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ
      _ ≤ L := hBig'
  have hLc : 4 * J ≤ L * c := by
    apply (div_le_iff₀ hc).mp
    calc
      _ = (4 / c) * J := by ring
      _ ≤ maximumCutoffConstant a * J := mul_le_mul_of_nonneg_right (le_max_right _ _) hJ
      _ ≤ L := hBig'
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hu₂ : u ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hv₂ : v ^ 2 = L / 4 := by
    dsimp only [v]
    rw [div_pow, Real.sq_sqrt hL]
    norm_num
  have hNoise : 4 * Real.sqrt J ≤ Real.sqrt a * v := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hv)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hJ, Real.sq_sqrt ha.le, hv₂]
    calc
      4 ^ 2 * J = 64 * J / 4 := by ring
      _ ≤ L * a / 4 := div_le_div_of_nonneg_right hLa (by norm_num)
      _ = a * (L / 4) := by ring
  have hCommon : Real.sqrt (1 - a) * u ≤ 3 * Real.sqrt J := by
    have hs : Real.sqrt (1 - a) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - a ≤ 1 by linarith only [ha])
    apply (mul_le_mul_of_nonneg_right hs hu).trans
    rw [one_mul]
    apply (sq_le_sq₀ hu (by positivity)).mp
    rw [hu₂, mul_pow, Real.sq_sqrt hJ]
    dsimp only [J]
    nlinarith only [ht, sq_nonneg b]
  have hbJ : b < Real.sqrt J := (Real.lt_sqrt hb).mpr (by dsimp only [J]; linarith only [ht])
  have hsep : b < Real.sqrt (1 - a) * (-u) + Real.sqrt a * v := by
    rw [mul_neg]
    linarith only [hNoise, hCommon, hbJ]
  have hTail : Real.exp (-t) = p / 4 := by
    dsimp only [t]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hp), inv_div]
  have hBudget : t ≤ (m : ℝ) * (c * Real.exp (-v ^ 2)) := by
    have hEq : (m : ℝ) * (c * Real.exp (-v ^ 2)) = c * Real.exp (3 * L / 4) := by
      calc
        _ = c * (Real.exp L * Real.exp (-v ^ 2)) := by
          rw [Real.exp_log hm₀]
          ring
        _ = _ := by
          rw [← Real.exp_add, hv₂]
          congr 2
          ring
    rw [hEq]
    calc
      t ≤ c * (3 * L / 4) := by dsimp only [J] at hLc; nlinarith only [hLc, ht, sq_nonneg b]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (3 * L / 4)]) hc.le
  have hMiss : equicorrelatedMissBound m u v ≤ p / 2 := by
    change Real.exp (-u ^ 2 / 2) + Real.exp (-(m : ℝ) * (c * Real.exp (-v ^ 2))) ≤ _
    rw [hu₂, show -(2 * t) / 2 = -t by ring, hTail]
    calc
      _ ≤ p / 4 + Real.exp (-t) := add_le_add_left
        (Real.exp_le_exp.mpr (by linarith only [hBudget])) _
      _ = _ := by rw [hTail]; ring
  have hExit : 1 - p / 2 ≤ maximumExit .oneSided (gaussianLaw F) id b :=
    (sub_le_sub_left hMiss 1).trans ((maximumExit_equicorrelated_lower hm hu hv hsep).trans
      (slepianEquicorrelatedInput_proved hm ha ha₁ F hUnit hGap b))
  change 1 - p / 2 ≤ exitProbability (gaussianLaw F) id (oneSidedMaximumRectangle m b) at hExit
  rw [exitProbability_eq_one_sub _ _ measurable_id, Set.preimage_id] at hExit
  linarith only [hp, hMass, hExit]

/-- A universal coefficient for the low-threshold count. -/
def gaussianLowBandCountConstant : ℝ :=
  20 * max 64 (4 / gaussianTailLowerConstant)

/-- A positive-mass factor-space event contained in the indicated low-threshold
halfspaces limits their number. The finite list of signed rows can be any
subfamily of the faces of the original rectangle. -/
theorem gaussian_lowThreshold_band_card_le {ι : Type*} {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (sites : Finset ι) (coord : ι → Fin d) (sign : ι → ℝ)
    (hSign : ∀ j ∈ sites, |sign j| = 1)
    {a r : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 ≤ r)
    (hGap : ∀ j ∈ sites, ∀ l ∈ sites, j ≠ l →
      sign j * sign l * (F * F.transpose) (coord j) (coord l) ≤ 1 - a)
    (K : Set (Vector d)) (hMass : 0 < (standardGaussian d).real K)
    (hThresholds : ∀ ω ∈ K, ∀ j ∈ sites, sign j * F.mulVec ω (coord j) ≤ 4 * Real.sqrt (1 + r)) :
    (sites.card : ℝ) ≤ Real.exp ((gaussianLowBandCountConstant / a) *
      (1 + r + Real.log (1 / (standardGaussian d).real K))) := by
  by_cases hsites : sites.Nonempty
  · let m := sites.card
    let e : Fin m ≃ ↥sites := sites.equivFin.symm
    let R : Matrix (Fin m) (Fin d) ℝ := fun j l => sign (e j) * F (coord (e j)) l
    let b := 4 * Real.sqrt (1 + r)
    let p := (standardGaussian d).real K
    have hm : 0 < m := Finset.card_pos.mpr hsites
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hPSD : (R * R.transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose R
    obtain ⟨G, hG⟩ := gaussianComparison_factor_exists hPSD
    have hGram (j l : Fin m) : (G * G.transpose) j l =
        sign (e j) * sign (e l) * (F * F.transpose) (coord (e j)) (coord (e l)) := by
      rw [hG]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [R]
      ring
    have hGunit (j : Fin m) : (G * G.transpose) j j = 1 := by
      have hsq : sign (e j) ^ 2 = 1 := by rw [← sq_abs, hSign _ (e j).2, one_pow]
      rw [hGram, hUnit, mul_one, ← pow_two, hsq]
    have hGgap (j l : Fin m) (hjl : j ≠ l) : (G * G.transpose) j l ≤ 1 - a := by
      rw [hGram]
      exact hGap _ (e j).2 _ (e l).2 (fun he => hjl (e.injective (Subtype.ext he)))
    have hR (ω : Vector d) (j : Fin m) : R.mulVec ω j = sign (e j) * F.mulVec ω (coord (e j)) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [R]
      ring
    have hLaw : rectangularGaussianLaw R = gaussianLaw G := rectangularGaussianLaw_eq_gaussianLaw R G hG.symm
    have hSubset : K ⊆ R.mulVec ⁻¹' (oneSidedMaximumRectangle m b).carrier := by
      intro ω hω
      apply (ClosedRectangle.mem_carrier _ _).mpr
      intro j
      refine ⟨bot_le, ?_⟩
      change (↑(R.mulVec ω j) : EReal) ≤ (↑b : EReal)
      rw [EReal.coe_le_coe_iff, hR]
      exact hThresholds ω hω _ (e j).2
    have hGmass : p ≤ (gaussianLaw G).real (oneSidedMaximumRectangle m b).carrier := by
      rw [← hLaw, rectangularGaussianLaw, map_measureReal_apply (measurable_rectangular_mulVec R)
        (oneSidedMaximumRectangle m b).measurableSet_carrier]
      exact measureReal_mono hSubset
    have hLog := gaussian_oneSidedMaximum_log_dimension_le hm G hGunit ha ha₁ hGgap hb hMass hGmass
    let C := max 64 (4 / gaussianTailLowerConstant)
    have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 64).trans (le_max_left _ _)
    have hCutoff : maximumCutoffConstant a ≤ C / a := by
      apply max_le
      · exact div_le_div_of_nonneg_right (le_max_left _ _) ha.le
      · exact (le_max_right _ _).trans ((le_div_iff₀ ha).mpr (by simpa using mul_le_of_le_one_right hC ha₁))
    have hp₁ : p ≤ 1 := measureReal_le_one
    have hInverse : 1 ≤ 1 / p := (le_div_iff₀ hMass).mpr (by simpa using hp₁)
    have hEll : 0 ≤ Real.log (1 / p) := Real.log_nonneg hInverse
    have hT : 0 ≤ Real.log (4 / p) :=
      Real.log_nonneg ((le_div_iff₀ hMass).mpr (by linarith only [hp₁]))
    have hScale : 1 + b ^ 2 + Real.log (4 / p) ≤ 20 * (1 + r + Real.log (1 / p)) := by
      have hb₂ : b ^ 2 = 16 * (1 + r) := by
        dsimp only [b]
        rw [mul_pow, Real.sq_sqrt (by linarith only [hr])]
        norm_num
      have hlog₄ : Real.log 4 ≤ 3 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hEq : Real.log (4 / p) = Real.log 4 + Real.log (1 / p) := by
        rw [Real.log_div (by norm_num) hMass.ne', Real.log_div one_ne_zero hMass.ne', Real.log_one]
        ring
      rw [hb₂, hEq]
      linarith only [hlog₄, hr, hEll]
    have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    change (m : ℝ) ≤ Real.exp ((gaussianLowBandCountConstant / a) * (1 + r + Real.log (1 / p)))
    rw [← Real.exp_log hm₀]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ maximumCutoffConstant a * (1 + b ^ 2 + Real.log (4 / p)) := hLog
      _ ≤ (C / a) * (20 * (1 + r + Real.log (1 / p))) :=
        mul_le_mul hCutoff hScale (by positivity) (div_nonneg hC ha.le)
      _ = _ := by dsimp only [C, gaussianLowBandCountConstant]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsites, Finset.card_empty, Nat.cast_zero]
    exact Real.exp_nonneg _

end ModerateDeviations
