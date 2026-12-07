import ModerateDeviations.ContrastConcentration
import ModerateDeviations.CoordinateNet
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Signed representative coordinates for the intrinsic multiplier argument. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- `true` reverses the sign of a representative. -/
def representativeValue {E : Type*} [Neg E] (negative : Bool) (x : E) : E :=
  if negative then -x else x

/-- Distance between the two unoriented Gaussian coordinate directions. -/
def signedRepresentativeDistance {ι E : Type*} [NormedAddCommGroup E]
    (g : ι → E) (j k : ι) : ℝ := min ‖g j - g k‖ ‖g j + g k‖

/-- The same representative coordinates and signs can be used in any number
of independent blocks. Retained coordinates represent themselves. -/
structure SignedRepresentatives {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (g : ι → E) (τ : ℝ) where
  retained : Finset ι
  representative : ι → {k // k ∈ retained}
  negative : ι → Bool
  separated : ∀ j ∈ retained, ∀ k ∈ retained, j ≠ k → τ < signedRepresentativeDistance g j k
  close : ∀ j, ‖g j - representativeValue (negative j) (g (representative j).val)‖ ≤ τ
  fixed : ∀ j ∈ retained, (representative j).val = j ∧ negative j = false

private theorem signedRepresentativeDistance_comm {ι E : Type*} [NormedAddCommGroup E]
    (g : ι → E) (j k : ι) : signedRepresentativeDistance g j k = signedRepresentativeDistance g k j :=
  congrArg₂ min (norm_sub_rev _ _) (congrArg norm (add_comm _ _))

/-- A largest finite separated family covers every original direction up to a
choice of sign at the same resolution. -/
theorem exists_signedRepresentatives {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] (g : ι → E) {τ : ℝ} (hτ : 0 ≤ τ) :
    Nonempty (SignedRepresentatives g τ) := by
  classical
  let separated (J : Finset ι) := ∀ j ∈ J, ∀ k ∈ J, j ≠ k → τ < signedRepresentativeDistance g j k
  let packs : Finset (Finset ι) := Finset.univ.filter separated
  have hPacks : packs.Nonempty := ⟨∅, by simp [packs, separated]⟩
  obtain ⟨J, hJ, hLargest⟩ := Finset.exists_max_image packs Finset.card hPacks
  have hSep : separated J := (Finset.mem_filter.mp hJ).2
  have hCover (j : ι) : ∃ k ∈ J, signedRepresentativeDistance g j k ≤ τ := by
    by_contra hNo
    have hFar (k : ι) (hk : k ∈ J) : τ < signedRepresentativeDistance g j k :=
      lt_of_not_ge (fun h => hNo ⟨k, hk, h⟩)
    have hNot : j ∉ J := by
      intro hj
      have hSelf : signedRepresentativeDistance g j j ≤ 0 := by
        unfold signedRepresentativeDistance
        exact (min_le_left _ _).trans (by simp)
      exact (not_le_of_gt (hFar j hj)) (hSelf.trans hτ)
    have hAdd : separated (insert j J) := by
      intro i hi k hk hik
      have hiCases : i = j ∨ i ∈ J := Finset.mem_insert.mp hi
      have hkCases : k = j ∨ k ∈ J := Finset.mem_insert.mp hk
      rcases hiCases with he | hiJ
      · rcases hkCases with he' | hkJ
        · exact (hik (he.trans he'.symm)).elim
        · rw [he]
          exact hFar k hkJ
      · rcases hkCases with he | hkJ
        · rw [he, signedRepresentativeDistance_comm]
          exact hFar i hiJ
        · exact hSep i hiJ k hkJ hik
    have hMember : insert j J ∈ packs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdd⟩
    have hCard := hLargest _ hMember
    rw [Finset.card_insert_of_not_mem hNot] at hCard
    omega
  have hChosen (j : ι) : ∃ (k : {k // k ∈ J}) (negative : Bool),
      ‖g j - representativeValue negative (g k.val)‖ ≤ τ ∧
        (j ∈ J → k.val = j ∧ negative = false) := by
    by_cases hj : j ∈ J
    · exact ⟨⟨j, hj⟩, false, by simpa [representativeValue] using hτ, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨k, hk, h⟩ := hCover j
    rcases min_le_iff.mp h with h₁ | h₂
    · exact ⟨⟨k, hk⟩, false, by simpa [representativeValue] using h₁, fun hh => (hj hh).elim⟩
    · exact ⟨⟨k, hk⟩, true, by simpa [representativeValue, sub_neg_eq_add] using h₂,
        fun hh => (hj hh).elim⟩
  choose representative negative hClose hFixed using hChosen
  exact ⟨⟨J, representative, negative, hSep, hClose, hFixed⟩⟩

/-- Logarithmic increment envelope at a given positive resolution. -/
def contrastLogScale (a τ : ℝ) : ℝ := τ * Real.log (Real.exp 1 + 1 / τ) ^ a

/-- Uniform factor for the logarithmic envelope below the resolution. -/
def contrastLogScaleConstant (a : ℝ) : ℝ := Real.exp 1 * (⌈a⌉₊.factorial : ℝ)

/-- A smaller contrast standard deviation has an absolute envelope bounded
by a constant times the envelope at the resolution. -/
theorem contrastLogScale_le_of_le {a s τ : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hsτ : s ≤ τ) :
    contrastLogScale a s ≤ contrastLogScaleConstant a * contrastLogScale a τ := by
  have hτ : 0 < τ := hs.trans_le hsτ
  let x := Real.log (τ / s)
  let L := Real.log (Real.exp 1 + 1 / τ)
  let m : ℕ := ⌈a⌉₊
  have hRatio : 1 ≤ τ / s := (le_div_iff₀ hs).mpr (by simpa using hsτ)
  have hRatioPos : 0 < τ / s := div_pos hτ hs
  have hx : 0 ≤ x := Real.log_nonneg hRatio
  have hExpX : Real.exp x = τ / s := Real.exp_log hRatioPos
  have hL : 1 ≤ L := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))
  have hLog₀ : 0 ≤ Real.log (Real.exp 1 + 1 / s) := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (le_add_of_nonneg_right (by positivity)))
  have hArg : Real.exp 1 + 1 / s ≤ (τ / s) * (Real.exp 1 + 1 / τ) := by
    have he : τ / s * (1 / τ) = 1 / s := by field_simp [hs.ne', hτ.ne'] <;> ring
    rw [mul_add, he]
    exact add_le_add_right (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hRatio (Real.exp_nonneg 1)) _
  have hLog : Real.log (Real.exp 1 + 1 / s) ≤ L * (1 + x) := by
    have h := Real.log_le_log (show 0 < Real.exp 1 + 1 / s by positivity) hArg
    rw [Real.log_mul hRatioPos.ne' (by positivity)] at h
    change Real.log (Real.exp 1 + 1 / s) ≤ x + L at h
    have hxL := mul_le_mul_of_nonneg_right hL hx
    linarith only [h, hxL]
  have hGrowth : (1 + x) ^ a ≤ (m.factorial : ℝ) * Real.exp (1 + x) := by
    have hA := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx) (Nat.le_ceil a)
    change (1 + x) ^ a ≤ (1 + x) ^ (m : ℝ) at hA
    rw [Real.rpow_natCast] at hA
    have hFactorial : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact hA.trans ((div_le_iff₀' hFactorial).mp
      (Real.pow_div_factorial_le_exp (1 + x) (by positivity) m))
  have hFactor : Real.exp (-x) * (1 + x) ^ a ≤ contrastLogScaleConstant a := by
    calc
      _ ≤ Real.exp (-x) * ((m.factorial : ℝ) * Real.exp (1 + x)) :=
        mul_le_mul_of_nonneg_left hGrowth (Real.exp_nonneg _)
      _ = (m.factorial : ℝ) * Real.exp (-x + (1 + x)) := by rw [Real.exp_add (-x) (1 + x)]; ring
      _ = _ := by rw [show -x + (1 + x) = 1 by ring]; simp only [contrastLogScaleConstant, m, mul_comm]
  have hS : s = τ * Real.exp (-x) := by
    rw [Real.exp_neg, hExpX]
    field_simp [hτ.ne', hs.ne']
  change s * Real.log (Real.exp 1 + 1 / s) ^ a ≤ contrastLogScaleConstant a * (τ * L ^ a)
  calc
    _ ≤ s * (L * (1 + x)) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLog₀ hLog ha) hs.le
    _ = (τ * L ^ a) * (Real.exp (-x) * (1 + x) ^ a) := by
      rw [Real.mul_rpow (by linarith only [hL]) (by positivity)]
      nth_rw 1 [hS]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hFactor (by positivity)).trans_eq (mul_comm _ _)

/-- A row of a Gaussian factor, viewed in its Euclidean coefficient space. -/
def clusterGaussianRow {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm (F j)

/-- The squared population chord is exactly the corresponding signed
contrast variance of the Gaussian factor. -/
theorem signedRepresentative_rowNorm_sq {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (negative : Bool) (j k : Fin d) :
    ‖clusterGaussianRow F j - representativeValue negative (clusterGaussianRow F k)‖ ^ 2 =
      signedPairVariance (F * F.transpose) (if negative then 1 else -1) j k := by
  cases negative <;> simp only [representativeValue, Bool.false_eq_true, if_false, if_true, sub_neg_eq_add]
  all_goals
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp only [signedPairVariance, Matrix.mul_apply, Matrix.transpose_apply, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [clusterGaussianRow, WithLp.equiv_symm_pi_apply, PiLp.add_apply, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
    ring

private theorem signedRepresentative_rowNorm_eq {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (negative : Bool) (j k : Fin d) :
    ‖clusterGaussianRow F j - representativeValue negative (clusterGaussianRow F k)‖ =
      Real.sqrt (signedPairVariance (F * F.transpose) (if negative then 1 else -1) j k) := by
  rw [← signedRepresentative_rowNorm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem exists_sampleContrast_for_signedPair {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (negative : Bool) (j k : Fin d) (hjk : j ≠ k) :
    ∃ v : Fin d × Fin d, v.1 ≠ v.2 ∧
      sampleContrastVariance R v = signedPairVariance R (if negative then 1 else -1) j k ∧
      ∀ x : Vector d, |sampleContrast v x| = |x j - representativeValue negative (x k)| := by
  rcases lt_or_gt_of_ne hjk with h | h <;> cases negative
  · refine ⟨(k, j), hjk.symm, ?_, fun x => ?_⟩
    · simp only [sampleContrastVariance, Prod.fst, Prod.snd, if_neg hjk.symm, if_neg (not_lt_of_ge h.le),
        Bool.false_eq_true, if_false, signedPairVariance]
      ring
    · simp only [sampleContrast, Prod.fst, Prod.snd, if_neg hjk.symm, if_neg (not_lt_of_ge h.le),
        representativeValue, Bool.false_eq_true, if_false]
      exact abs_sub_comm _ _
  · exact ⟨(j, k), hjk, by simp [sampleContrastVariance, hjk, h],
      fun x => by simp [sampleContrast, hjk, h, representativeValue, sub_neg_eq_add]⟩
  · exact ⟨(j, k), hjk, by simp [sampleContrastVariance, hjk, not_lt_of_ge h.le],
      fun x => by simp [sampleContrast, hjk, not_lt_of_ge h.le, representativeValue]⟩
  · refine ⟨(k, j), hjk.symm, ?_, fun x => ?_⟩
    · simp only [sampleContrastVariance, Prod.fst, Prod.snd, if_neg hjk.symm, if_pos h, if_true,
        signedPairVariance]
      ring
    · simp [sampleContrast, hjk.symm, h, representativeValue, sub_neg_eq_add, add_comm]

/-- Deterministic resolution-scale displacement for the actual observations,
with all rows and all coordinates on one probability-one event. -/
theorem Observations.exists_signedRepresentatives_ae_displacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K a τ : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hτ : 0 < τ)
    (hEnvelope : ∀ v : Fin d × Fin d, v.1 ≠ v.2 →
      0 < sampleContrastVariance (correlation μ X) v →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast v (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) v))) :
    ∃ reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τ,
      ∀ᵐ ω ∂μ, ∀ i j, |X i ω j - representativeValue (reps.negative j)
        (X i ω (reps.representative j).val)| ≤ K * contrastLogScaleConstant a * contrastLogScale a τ := by
  obtain ⟨reps⟩ := exists_signedRepresentatives (clusterGaussianRow h.gaussianFactor) hτ.le
  refine ⟨reps, ?_⟩
  have hD : 0 ≤ K * contrastLogScaleConstant a * contrastLogScale a τ := by
    unfold contrastLogScaleConstant contrastLogScale
    have hLog : 0 ≤ Real.log (Real.exp 1 + 1 / τ) := Real.log_nonneg
      ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (le_add_of_nonneg_right (by positivity)))
    positivity
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  let k := (reps.representative j).val
  let b := reps.negative j
  change ∀ᵐ ω ∂μ, |X i ω j - representativeValue b (X i ω k)| ≤ _
  by_cases hjk : j = k
  · have hk : k ∈ reps.retained := (reps.representative j).property
    have hb : b = false := (reps.fixed j (hjk.symm ▸ hk)).2
    exact ae_of_all _ fun ω => by simpa [hjk, hb, representativeValue] using hD
  obtain ⟨v, hv, hVar, hAbs⟩ := exists_sampleContrast_for_signedPair (correlation μ X) b j k hjk
  rcases (h.sampleContrastVariance_nonneg v).eq_or_lt with hZero | hPositive
  · filter_upwards [h.ae_sampleContrast_eq_zero] with ω hz
    rw [← hAbs, hz v hZero.symm i, abs_zero]
    exact hD
  · have hChord : ‖clusterGaussianRow h.gaussianFactor j -
        representativeValue b (clusterGaussianRow h.gaussianFactor k)‖ =
          Real.sqrt (sampleContrastVariance (correlation μ X) v) := by
      rw [signedRepresentative_rowNorm_eq, h.gaussianFactor_covariance, hVar]
    have hClose := reps.close j
    change ‖clusterGaussianRow h.gaussianFactor j - representativeValue b
      (clusterGaussianRow h.gaussianFactor k)‖ ≤ τ at hClose
    rw [hChord] at hClose
    filter_upwards [hEnvelope v hv hPositive i] with ω hω
    rw [← hAbs]
    exact hω.trans ((mul_le_mul_of_nonneg_left
      (contrastLogScale_le_of_le ha (Real.sqrt_pos.mpr hPositive) hClose) hK).trans_eq (by ring))

private theorem signedRepresentative_mean_displacement {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (negative : Bool) (j k : Fin d) {D : ℝ}
    (hSample : ∀ i, |sample i j - representativeValue negative (sample i k)| ≤ D) :
    |multiplierSampleMean sample j - representativeValue negative (multiplierSampleMean sample k)| ≤ D := by
  have hEq : multiplierSampleMean sample j - representativeValue negative (multiplierSampleMean sample k) =
      (n : ℝ)⁻¹ * ∑ i, (sample i j - representativeValue negative (sample i k)) := by
    cases negative <;> simp only [representativeValue, multiplierSampleMean, Bool.false_eq_true,
      if_false, if_true, sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hEq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn₀.le)]
  have hSum : |∑ i, (sample i j - representativeValue negative (sample i k))| ≤ (n : ℝ) * D := by
    calc
      _ ≤ ∑ i, |sample i j - representativeValue negative (sample i k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => hSample i)
      _ = _ := by simp [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hn₀.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hn₀.ne', one_mul])

/-- A pointwise sample displacement bounds the Euclidean difference of the
actual unstandardized multiplier coefficient rows, including when centered. -/
theorem signedRepresentative_multiplier_row_displacement {n d : ℕ} (hn : 0 < n)
    (sample : Fin n → Vector d) (negative centered : Bool) (j k : Fin d) {D : ℝ} (hD : 0 ≤ D)
    (hSample : ∀ i, |sample i j - representativeValue negative (sample i k)| ≤ D) :
    let F := multiplierCoefficients centered false sample
    ‖clusterGaussianRow F j - representativeValue negative (clusterGaussianRow F k)‖ ≤
      if centered then 2 * D else D := by
  let η := if centered then 2 * D else D
  let F := multiplierCoefficients centered false sample
  let s := Real.sqrt (n : ℝ)
  have hη : 0 ≤ η := by dsimp [η]; split_ifs <;> positivity
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr hn₀
  have hMean := signedRepresentative_mean_displacement hn sample negative j k hSample
  have hResidual (i : Fin n) : |multiplierResidual centered sample i j -
      representativeValue negative (multiplierResidual centered sample i k)| ≤ η := by
    cases centered
    · simpa [multiplierResidual, η] using hSample i
    · have hEq : multiplierResidual true sample i j - representativeValue negative
          (multiplierResidual true sample i k) =
        (sample i j - representativeValue negative (sample i k)) -
          (multiplierSampleMean sample j - representativeValue negative (multiplierSampleMean sample k)) := by
        cases negative <;> simp only [multiplierResidual, representativeValue, Bool.false_eq_true,
          if_true, if_false, sub_neg_eq_add] <;> ring
      rw [hEq]
      change _ ≤ 2 * D
      have hTri : |(sample i j - representativeValue negative (sample i k)) -
          (multiplierSampleMean sample j - representativeValue negative (multiplierSampleMean sample k))| ≤
          |sample i j - representativeValue negative (sample i k)| +
            |multiplierSampleMean sample j - representativeValue negative (multiplierSampleMean sample k)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (sample i j - representativeValue negative (sample i k)) 0
            (multiplierSampleMean sample j - representativeValue negative (multiplierSampleMean sample k))
      exact hTri.trans ((add_le_add (hSample i) hMean).trans_eq (by ring))
  have hCoeff (i : Fin n) : |F j i - representativeValue negative (F k i)| ≤ η / s := by
    have hEq : F j i - representativeValue negative (F k i) =
        (multiplierResidual centered sample i j - representativeValue negative
          (multiplierResidual centered sample i k)) / s := by
      cases negative <;> simp only [F, multiplierCoefficients, multiplierDenominator, representativeValue,
        Bool.false_eq_true, if_true, if_false, sub_neg_eq_add, add_div, sub_div, s]
    rw [hEq, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hResidual i) hs.le
  change ‖clusterGaussianRow F j - representativeValue negative (clusterGaussianRow F k)‖ ≤ η
  have hNorm : ‖clusterGaussianRow F j - representativeValue negative (clusterGaussianRow F k)‖ =
      Real.sqrt (∑ i, (F j i - representativeValue negative (F k i)) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    cases negative <;> simp only [representativeValue, Bool.false_eq_true, if_false, if_true,
      clusterGaussianRow, WithLp.equiv_symm_pi_apply, PiLp.sub_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
  rw [hNorm]
  apply (Real.sqrt_le_iff).mpr ⟨hη, ?_⟩
  calc
    _ ≤ ∑ _ : Fin n, (η / s) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCoeff i) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
      have hS : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn₀.le
      rw [hS, mul_div_cancel₀ _ hn₀.ne']

/-- The common observation event provides the empirical part of the
signed-coordinate restoration bound for all raw and centered factors. -/
theorem Observations.exists_signedRepresentatives_ae_multiplier_row_displacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K a τ : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hτ : 0 < τ)
    (hEnvelope : ∀ v : Fin d × Fin d, v.1 ≠ v.2 →
      0 < sampleContrastVariance (correlation μ X) v →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast v (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) v))) :
    let D := K * contrastLogScaleConstant a * contrastLogScale a τ
    ∃ reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τ,
      ∀ᵐ ω ∂μ, ∀ (centered : Bool) (j : Fin d),
        let F := multiplierCoefficients centered false (fun i => X i ω)
        ‖clusterGaussianRow F j - representativeValue (reps.negative j)
          (clusterGaussianRow F (reps.representative j).val)‖ ≤ if centered then 2 * D else D := by
  obtain ⟨reps, hSamples⟩ := h.exists_signedRepresentatives_ae_displacement hK ha hτ hEnvelope
  have hn : 0 < n := (by decide : 0 < 2).trans_le h.sampleSize
  refine ⟨reps, ?_⟩
  filter_upwards [hSamples] with ω hω
  intro centered j
  have hD := (abs_nonneg _).trans (hω ⟨0, hn⟩ j)
  exact signedRepresentative_multiplier_row_displacement hn (fun i => X i ω) (reps.negative j) centered
    j (reps.representative j).val hD (fun i => hω i j)

/-- Flip individual interval constraints before collecting them on the retained
coordinates. Reflection preserves connectedness and measurability. -/
def reflectRepresentativeRect {d : ℕ} (negative : Fin d → Bool) (R : Rect d) : Rect d where
  interval j := representativeValue (negative j) ⁻¹' R.interval j
  ordConnected j := by
    change Set.OrdConnected (representativeValue (negative j) ⁻¹' R.interval j)
    generalize negative j = b
    cases b
    · exact (R.ordConnected j).preimage_mono monotone_id
    · exact (R.ordConnected j).preimage_anti (fun _ _ h => neg_le_neg h)
  measurable j := by
    change MeasurableSet (representativeValue (negative j) ⁻¹' R.interval j)
    generalize negative j = b
    cases b
    · exact (R.measurable j).preimage measurable_id
    · exact (R.measurable j).preimage measurable_neg

/-- Signed expansion uses one scalar value per retained coordinate. -/
def signedExpandNetVector {m d : ℕ} (representative : Fin d → Fin m)
    (negative : Fin d → Bool) (z : Vector m) : Vector d :=
  fun j => representativeValue (negative j) (z (representative j))

/-- Signed expansion pulls back a rectangle to a rectangle, including when
constraints from different discarded coordinates are inconsistent. -/
def signedNetPreimageRect {m d : ℕ} (representative : Fin d → Fin m)
    (negative : Fin d → Bool) (R : Rect d) : Rect m :=
  netPreimageRect representative (reflectRepresentativeRect negative R)

theorem mem_signedNetPreimageRect_iff {m d : ℕ} (representative : Fin d → Fin m)
    (negative : Fin d → Bool) (R : Rect d) (z : Vector m) :
    z ∈ (signedNetPreimageRect representative negative R).carrier ↔
      signedExpandNetVector representative negative z ∈ R.carrier := by
  rw [signedNetPreimageRect, mem_netPreimageRect_iff]
  simp only [Rect.carrier, Set.mem_pi, Set.mem_univ, true_implies, reflectRepresentativeRect,
    signedExpandNetVector, Set.mem_preimage, expandNetVector]

/-- A uniform signed-coordinate displacement controls both rectangle
inclusions after first shifting the original constraints. -/
theorem signedNet_rectangle_sandwich {m d : ℕ} (representative : Fin d → Fin m)
    (negative : Fin d → Bool) (R : ClosedRectangle d) {z : Vector m} {x : Vector d} {η : ℝ}
    (hApprox : ∀ j, |x j - signedExpandNetVector representative negative z j| ≤ η) :
    (z ∈ (signedNetPreimageRect representative negative (R.shiftedRect (-η))).carrier →
      x ∈ R.carrier) ∧
    (x ∈ R.carrier → z ∈ (signedNetPreimageRect representative negative (R.shiftedRect η)).carrier) := by
  constructor
  · intro hIn
    exact R.mem_of_mem_contracted hApprox ((mem_signedNetPreimageRect_iff _ _ _ _).mp hIn)
  · intro hIn
    exact (mem_signedNetPreimageRect_iff _ _ _ _).mpr (R.mem_expanded_of_mem hApprox hIn)

/-- Both signed contrasts between distinct retained coordinates have
population standard deviation strictly above the clustering resolution. -/
theorem Observations.retained_sampleContrast_stdDev_gt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {τ : ℝ}
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τ)
    (v : Fin d × Fin d) (hv : v.1 ≠ v.2) (hj : v.1 ∈ reps.retained) (hk : v.2 ∈ reps.retained) :
    τ < Real.sqrt (sampleContrastVariance (correlation μ X) v) := by
  have hSep := reps.separated v.1 hj v.2 hk hv
  unfold signedRepresentativeDistance at hSep
  by_cases hLt : v.1 < v.2
  · have hDist := hSep.trans_le (min_le_right _ _)
    have hRow := signedRepresentative_rowNorm_eq h.gaussianFactor true v.1 v.2
    simp only [representativeValue, if_true, sub_neg_eq_add, h.gaussianFactor_covariance] at hRow
    rw [hRow] at hDist
    simpa only [sampleContrastVariance, if_neg hv, if_pos hLt] using hDist
  · have hDist := hSep.trans_le (min_le_left _ _)
    have hRow := signedRepresentative_rowNorm_eq h.gaussianFactor false v.1 v.2
    simp only [representativeValue, Bool.false_eq_true, if_false, h.gaussianFactor_covariance] at hRow
    rw [hRow] at hDist
    simpa only [sampleContrastVariance, if_neg hv, if_neg hLt] using hDist

/-- The normalized contrasts of retained coordinates obey the single
logarithmic envelope at the clustering resolution. -/
theorem Observations.ae_retained_standardized_sampleContrast_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {K a τ : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hτ : 0 < τ)
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τ)
    (v : Fin d × Fin d) (hv : v.1 ≠ v.2) (hj : v.1 ∈ reps.retained) (hk : v.2 ∈ reps.retained)
    (i : Fin n)
    (hEnvelope : 0 < sampleContrastVariance (correlation μ X) v →
      ∀ᵐ ω ∂μ, |sampleContrast v (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) v))) :
    ∀ᵐ ω ∂μ, |standardizedSampleContrast μ X v i ω| ≤ K * Real.log (Real.exp 1 + 1 / τ) ^ a := by
  let σ := Real.sqrt (sampleContrastVariance (correlation μ X) v)
  have hσt : τ < σ := h.retained_sampleContrast_stdDev_gt reps v hv hj hk
  have hσ : 0 < σ := hτ.trans hσt
  have hσv : 0 < sampleContrastVariance (correlation μ X) v := Real.sqrt_pos.mp hσ
  have hArg : Real.exp 1 + 1 / σ ≤ Real.exp 1 + 1 / τ :=
    add_le_add_left (one_div_le_one_div_of_le hτ hσt.le) _
  have hLog₀ : 0 ≤ Real.log (Real.exp 1 + 1 / σ) := Real.log_nonneg
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (le_add_of_nonneg_right (by positivity)))
  have hPow := Real.rpow_le_rpow hLog₀ (Real.log_le_log (by positivity) hArg) ha
  filter_upwards [hEnvelope hσv] with ω hω
  change |sampleContrast v (X i ω) / σ| ≤ _
  rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
  calc
    _ ≤ K * contrastLogScale a σ := hω
    _ = K * σ * Real.log (Real.exp 1 + 1 / σ) ^ a := by unfold contrastLogScale; ring
    _ ≤ K * σ * Real.log (Real.exp 1 + 1 / τ) ^ a := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by ring

end

end ModerateDeviations
