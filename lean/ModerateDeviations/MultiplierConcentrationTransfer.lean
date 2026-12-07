import ModerateDeviations.MultiplierNormalization
import ModerateDeviations.OppositeGram

/-! Deterministic passage from the Appendix B squared-moment event to corrected
multiplier factors. -/

namespace ModerateDeviations

open RectangleCLT
open scoped BigOperators

noncomputable section

/-- The variance estimate of Appendix B bounds the standard-deviation error,
including when the population variance vanishes. -/
theorem abs_sub_le_of_sq_deviation {a b δ K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (h : |a ^ 2 - b ^ 2| ≤ K * (b * δ + δ ^ 2)) :
    |a - b| ≤ (2 * K + 1) * δ := by
  by_cases hSmall : b ≤ δ
  · have hbSq := (sq_le_sq₀ hb hδ).mpr hSmall
    have hbδ : b * δ ≤ δ ^ 2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hSmall hδ
    have hA : a ≤ (K + 1) * δ := by
      apply (sq_le_sq₀ ha (by positivity)).mp
      have hError := mul_le_mul_of_nonneg_left (add_le_add_right hbδ (δ ^ 2)) hK
      nlinarith only [hbSq, hError, (abs_le.mp h).2, sq_nonneg (K * δ)]
    exact abs_le.mpr ⟨by nlinarith only [ha, hSmall, mul_nonneg hK hδ],
      by nlinarith only [hA, hb, mul_nonneg hK hδ]⟩
  · have hbPos : 0 < b := hδ.trans_lt (lt_of_not_ge hSmall)
    have hMul : |a - b| * b ≤ |a ^ 2 - b ^ 2| := by
      calc
        _ ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left
          (by linarith only [ha]) (abs_nonneg _)
        _ = _ := by
          rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]
          congr 1
          ring
    have hδb : δ ^ 2 ≤ b * δ := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (lt_of_not_ge hSmall).le hδ
    have hFact : K * (b * δ + δ ^ 2) ≤ (2 * K * δ) * b := by
      have hError := mul_le_mul_of_nonneg_left (add_le_add_left hδb (b * δ)) hK
      nlinarith only [hError]
    have hAbs : |a - b| ≤ 2 * K * δ :=
      le_of_mul_le_mul_right (hMul.trans (h.trans hFact)) hbPos
    nlinarith only [hAbs, hδ]

private def l2Row {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm (F j)

private theorem l2Row_norm {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    ‖l2Row F j‖ = Real.sqrt (∑ i, (F j i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [l2Row, Real.norm_eq_abs, sq_abs]

private theorem l2Row_sub_norm {d n : ℕ} (F G : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    ‖l2Row F j - l2Row G j‖ = Real.sqrt (∑ i, (F j i - G j i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [l2Row, Real.norm_eq_abs, sq_abs]

private theorem l2Row_norm_sq {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    ‖l2Row F j‖ ^ 2 = (F * F.transpose) j j := by
  rw [l2Row_norm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), Matrix.mul_apply]
  simp only [Matrix.transpose_apply, pow_two]

private theorem l2Row_add_norm_sq {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) (j l : Fin d) :
    ‖l2Row F j + l2Row F l‖ ^ 2 = signedPairVariance (F * F.transpose) 1 j l := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [signedPairVariance, Matrix.mul_apply, Matrix.transpose_apply, one_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [l2Row, WithLp.equiv_symm_pi_apply, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
  ring

private theorem l2Row_add_norm {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) (j l : Fin d) :
    ‖l2Row F j + l2Row F l‖ = Real.sqrt (signedPairVariance (F * F.transpose) 1 j l) := by
  rw [← l2Row_add_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem signedPairVariance_gram_unit {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (hDiag : ∀ j, (F * F.transpose) j j = 1) (j l : Fin d) :
    signedPairVariance (F * F.transpose) 1 j l = 2 * (1 + (F * F.transpose) j l) := by
  have hSym : (F * F.transpose) l j = (F * F.transpose) j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [signedPairVariance, hDiag, hDiag, hSym]
  ring

private theorem norm_add_sub_norm_add_le {E : Type*} [NormedAddCommGroup E]
    (x y a b : E) : |‖x+y‖ - ‖a+b‖| ≤ ‖x-a‖ + ‖y-b‖ := by
  calc
    _ ≤ ‖(x+y)-(a+b)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(x-a)+(y-b)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

/-- On the squared covariance event, all four multipliers admit corrected factors.
The hypotheses are the absolute variance errors for coordinates and plus contrasts. -/
theorem exists_corrected_multiplier_factors_of_raw_variance_bounds {n d : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin d) (Fin d) ℝ) (sample : Fin n → Vector d)
    {c K δ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hSmall : 6 * ((2 * K + 1) * δ) ≤ 1 / 2)
    (hA : ∀ j, (A * A.transpose) j j = 1)
    (hGap : ∀ j l, j ≠ l → (A * A.transpose) j l ≤ 1 - c)
    (hDiag : ∀ (centered : Bool) j,
      |covariance (multiplierLaw centered false sample) id j j - 1| ≤ K * (δ + δ ^ 2))
    (hPlus : ∀ (centered : Bool) j l, j ≠ l →
      |signedPairVariance (covariance (multiplierLaw centered false sample) id) 1 j l -
        signedPairVariance (A * A.transpose) 1 j l| ≤
        K * (Real.sqrt (signedPairVariance (A * A.transpose) 1 j l) * δ + δ ^ 2)) :
    ∃ C : Bool → Matrix (Fin d) (Fin n) ℝ,
      (∀ (centered : Bool) j, (C centered * (C centered).transpose) j j = 1) ∧
      (∀ (centered standardized : Bool) j,
        (∑ i, (multiplierCoefficients centered standardized sample j i - C centered j i) ^ 2) ≤
          (4 * (6 * ((2 * K + 1) * δ))) ^ 2) ∧
      (∀ centered, SignedContrastError (C centered * (C centered).transpose) (A * A.transpose)
        (56 * (6 * ((2 * K + 1) * δ)) / c)) := by
  let η := (2 * K + 1) * δ
  let ε := 6 * η
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hηε : η ≤ ε := by dsimp only [ε]; linarith only [hη]
  have hn₀ : 0 < n := (by decide : 0 < 2).trans_le hn
  let a (centered : Bool) := multiplierCoefficients centered false sample
  let b (centered : Bool) := multiplierCoefficients centered true sample
  have hRawNorm (centered : Bool) (j : Fin d) : |‖l2Row (a centered) j‖ - 1| ≤ η := by
    apply abs_sub_le_of_sq_deviation (norm_nonneg _) zero_le_one hδ hK
    rw [l2Row_norm_sq, one_pow, one_mul, ← multiplierLaw_covariance centered false sample]
    exact hDiag centered j
  have hDenom (centered : Bool) (j : Fin d) : 0 < multiplierDenominator centered true sample j := by
    apply multiplierDenominator_pos_of_raw_row_norm hn₀
    rw [← l2Row_norm]
    exact (hRawNorm centered j).trans (hηε.trans hSmall)
  have hB (centered : Bool) (j : Fin d) : (b centered * (b centered).transpose) j j = 1 :=
    multiplierCoefficients_standardized_gram_diagonal centered sample j (hDenom centered j)
  have hMove (centered : Bool) (j : Fin d) : ‖l2Row (b centered) j - l2Row (a centered) j‖ ≤ η := by
    rw [norm_sub_rev, l2Row_sub_norm]
    change Real.sqrt (∑ i, (multiplierCoefficients centered false sample j i -
      multiplierCoefficients centered true sample j i) ^ 2) ≤ η
    rw [multiplierCoefficients_raw_standardized_row_distance hn₀ centered sample j (hDenom centered j)]
    exact (l2Row_norm (a centered) j ▸ hRawNorm centered j)
  have hRawChord (centered : Bool) (j l : Fin d) (hjl : j ≠ l) :
      |‖l2Row (a centered) j + l2Row (a centered) l‖ - ‖l2Row A j + l2Row A l‖| ≤ η := by
    apply abs_sub_le_of_sq_deviation (norm_nonneg _) (norm_nonneg _) hδ hK
    rw [l2Row_add_norm_sq, l2Row_add_norm_sq, l2Row_add_norm A, ← multiplierLaw_covariance centered false sample]
    exact hPlus centered j l hjl
  have hStdChord (centered : Bool) (j l : Fin d) (hjl : j ≠ l) :
      |‖l2Row (b centered) j + l2Row (b centered) l‖ - ‖l2Row A j + l2Row A l‖| ≤ 3 * η := by
    let bs := ‖l2Row (b centered) j + l2Row (b centered) l‖
    let as := ‖l2Row (a centered) j + l2Row (a centered) l‖
    let ps := ‖l2Row A j + l2Row A l‖
    change |bs - ps| ≤ _
    have hm : |bs - as| ≤ 2 * η := by
      calc
        _ ≤ ‖l2Row (b centered) j - l2Row (a centered) j‖ +
            ‖l2Row (b centered) l - l2Row (a centered) l‖ := norm_add_sub_norm_add_le _ _ _ _
        _ ≤ η + η := add_le_add (hMove centered j) (hMove centered l)
        _ = _ := by ring
    exact (abs_sub_le bs as ps).trans ((add_le_add hm (hRawChord centered j l hjl)).trans_eq (by ring))
  have hEntry (centered : Bool) (j l : Fin d) :
      |(b centered * (b centered).transpose) j l - (A * A.transpose) j l| ≤ ε := by
    by_cases hjl : j = l
    · subst l
      rw [hB, hA, sub_self, abs_zero]
      exact hε
    · let s := ‖l2Row (b centered) j + l2Row (b centered) l‖
      let t := ‖l2Row A j + l2Row A l‖
      have hsSq : s ^ 2 = 2 * (1 + (b centered * (b centered).transpose) j l) := by
        dsimp only [s]
        rw [l2Row_add_norm_sq, signedPairVariance_gram_unit _ (hB centered)]
      have htSq : t ^ 2 = 2 * (1 + (A * A.transpose) j l) := by
        dsimp only [t]
        rw [l2Row_add_norm_sq, signedPairVariance_gram_unit _ hA]
      have hUnit {q : ℕ} (F : Matrix (Fin d) (Fin q) ℝ)
          (hF : ∀ j, (F * F.transpose) j j = 1) (i : Fin d) : ‖l2Row F i‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [l2Row_norm_sq, hF, one_pow]
      have hsLe : s ≤ 2 := (norm_add_le _ _).trans_eq (by rw [hUnit _ (hB centered), hUnit _ (hB centered)]; norm_num)
      have htLe : t ≤ 2 := (norm_add_le _ _).trans_eq (by rw [hUnit _ hA, hUnit _ hA]; norm_num)
      have hMul : |(s - t) * (s + t)| ≤ (3 * η) * 4 := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hStdChord centered j l hjl) (by linarith only [hsLe, htLe])
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      have hEq : (s - t) * (s + t) =
          2 * ((b centered * (b centered).transpose) j l - (A * A.transpose) j l) := by
        nlinarith only [hsSq, htSq]
      rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hMul
      change _ ≤ 6 * η
      linarith only [hMul]
  have hFactor (centered : Bool) := exists_corrected_multiplier_factor hn A (b centered)
    hc hc₁ hε hSmall hA (hB centered) hGap (hEntry centered) (by
      intro j l hjl _
      have hStd := hStdChord centered j l hjl
      rw [l2Row_add_norm, l2Row_add_norm, signedPairVariance_gram_unit _ (hB centered),
        signedPairVariance_gram_unit _ hA, abs_sub_comm] at hStd
      exact hStd.trans (by dsimp only [ε]; linarith only [hη]))
  let C (centered : Bool) := Classical.choose (hFactor centered)
  have hSpec (centered : Bool) := Classical.choose_spec (hFactor centered)
  refine ⟨C, fun centered => (hSpec centered).1, ?_, fun centered => (hSpec centered).2.2.2⟩
  apply multiplierCoefficients_corrected_row_bound hn₀ sample C hε hSmall
    (fun centered j => (l2Row_norm (a centered) j ▸ hRawNorm centered j).trans hηε)
  intro centered j
  change Real.sqrt (∑ i, (b centered j i - C centered j i) ^ 2) ≤ 3 * ε
  rw [show (∑ i, (b centered j i - C centered j i) ^ 2) =
      ∑ i, (C centered j i - b centered j i) ^ 2 by
    apply Finset.sum_congr rfl
    intro i _
    ring]
  exact (hSpec centered).2.1 j

end

end ModerateDeviations
