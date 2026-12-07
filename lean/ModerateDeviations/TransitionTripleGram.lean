import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! The adjugate lower bound for three compatible faces near a common threshold. -/

noncomputable section

namespace ModerateDeviations

open Matrix
open scoped Matrix BigOperators

private def tripleCorrelation (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, b; a, 1, d; b, d, 1]

private theorem tripleCorrelation_eq {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 1) :
    H = tripleCorrelation (H 0 1) (H 0 2) (H 1 2) := by
  have hSym (i j : Fin 3) : H j i = H i j := by
    have h := congr_fun (congr_fun hH.eq i) j
    simpa only [conjTranspose_apply, star_trivial] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tripleCorrelation, hDiag, hSym 0 1, hSym 0 2, hSym 1 2]

private theorem tripleCorrelation_ones_adjugate (a b d : ℝ) :
    dotProduct (fun _ => (1 : ℝ)) ((tripleCorrelation a b d).adjugate *ᵥ (fun _ => 1)) =
      (tripleCorrelation a b d).det + 2 * (1 - a) * (1 - b) * (1 - d) := by
  rw [Matrix.det_fin_three, Matrix.adjugate_fin_three]
  simp [tripleCorrelation, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

private theorem tripleCorrelation_adjugate_diagonal (a b d : ℝ) :
    (tripleCorrelation a b d).adjugate 0 0 = 1 - d ^ 2 ∧
    (tripleCorrelation a b d).adjugate 1 1 = 1 - b ^ 2 ∧
    (tripleCorrelation a b d).adjugate 2 2 = 1 - a ^ 2 := by
  rw [Matrix.adjugate_fin_three]
  simp [tripleCorrelation, pow_two]

private theorem real_adjugate_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) : H.adjugate.PosSemidef := by
  have hd := hH.det_pos
  have he : H.adjugate = H.det • H⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  rw [he]
  refine ⟨?_, fun x => ?_⟩
  · show (H.det • H⁻¹)ᴴ = H.det • H⁻¹
    rw [Matrix.conjTranspose_smul, star_trivial, hH.inv.isHermitian.eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hd.le (hH.inv.posSemidef.2 x)

private theorem real_posSemidef_quadratic_nonneg {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (v : ι → ℝ) :
    0 ≤ dotProduct v (B *ᵥ v) := by
  have he : star v = v := by ext i; simp only [Pi.star_apply, star_trivial]
  simpa only [he] using hB.2 v

private theorem real_posSemidef_abs_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (i j : ι) :
    |B i j| ≤ (B i i + B j j) / 2 := by
  have hs : B j i = B i j := by
    have h := congr_fun (congr_fun hB.isHermitian.eq i) j
    simpa only [conjTranspose_apply, star_trivial] using h
  have hplus := real_posSemidef_quadratic_nonneg hB (Pi.single i 1 + Pi.single j 1)
  have hminus := real_posSemidef_quadratic_nonneg hB (Pi.single i 1 - Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    mulVec_single_one, transpose_apply, one_mul, hs] at hplus
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, single_dotProduct,
    mulVec_single_one, transpose_apply, one_mul, hs] at hminus
  exact abs_le.mpr ⟨by linarith only [hplus], by linarith only [hminus]⟩

/-- The adjugate's quadratic form on the common-threshold vector is the
determinant plus twice the product of the three pairwise correlation deficits. -/
theorem transitionTriple_ones_adjugate_eq {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 1) :
    dotProduct (fun _ => (1 : ℝ)) (H.adjugate *ᵥ (fun _ => 1)) =
      H.det + 2 * (1 - H 0 1) * (1 - H 0 2) * (1 - H 1 2) := by
  conv_lhs => rw [tripleCorrelation_eq hH hDiag]
  rw [tripleCorrelation_ones_adjugate, ← tripleCorrelation_eq hH hDiag]

private theorem transitionTriple_ones_adjugate_lower_bounds
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.PosDef) (hDiag : ∀ i, H i i = 1)
    {c : ℝ} (hc : 0 < c) (hGap : ∀ i j, i ≠ j → H i j ≤ 1 - c) :
    let D := dotProduct (fun _ => (1 : ℝ)) (H.adjugate *ᵥ (fun _ => 1))
    2 * c ^ 3 ≤ D ∧ ∀ i, c ^ 2 * H.adjugate i i ≤ D := by
  let a := 1 - H 0 1
  let b := 1 - H 0 2
  let d := 1 - H 1 2
  let D := dotProduct (fun _ => (1 : ℝ)) (H.adjugate *ᵥ (fun _ => 1))
  have ha : c ≤ a := by dsimp [a]; linarith only [hGap 0 1 (by decide)]
  have hb : c ≤ b := by dsimp [b]; linarith only [hGap 0 2 (by decide)]
  have hd : c ≤ d := by dsimp [d]; linarith only [hGap 1 2 (by decide)]
  have ha₀ := hc.le.trans ha
  have hb₀ := hc.le.trans hb
  have hd₀ := hc.le.trans hd
  have hD : 2 * (a * b * d) ≤ D := by
    have he := transitionTriple_ones_adjugate_eq hH.isHermitian hDiag
    change D = H.det + 2 * a * b * d at he
    linarith only [he, hH.det_pos]
  have hAB : c ^ 2 ≤ a * b := by
    simpa only [pow_two] using mul_le_mul ha hb hc.le ha₀
  have hAD : c ^ 2 ≤ a * d := by
    simpa only [pow_two] using mul_le_mul ha hd hc.le ha₀
  have hBD : c ^ 2 ≤ b * d := by
    simpa only [pow_two] using mul_le_mul hb hd hc.le hb₀
  refine ⟨?_, ?_⟩
  · have hp := mul_le_mul hAB hd hc.le (mul_nonneg ha₀ hb₀)
    nlinarith only [hp, hD]
  · have hdiagH := tripleCorrelation_adjugate_diagonal (H 0 1) (H 0 2) (H 1 2)
    rw [← tripleCorrelation_eq hH.isHermitian hDiag] at hdiagH
    have hCo (g z : ℝ) (he : g = 1 - z) : 1 - z ^ 2 ≤ 2 * g := by
      nlinarith only [he, sq_nonneg (1 - z)]
    intro i
    fin_cases i
    · change c ^ 2 * H.adjugate 0 0 ≤ D
      rw [hdiagH.1]
      have h := mul_le_mul_of_nonneg_left (hCo d (H 1 2) rfl) (sq_nonneg c)
      have h' := mul_le_mul_of_nonneg_right hAB hd₀
      nlinarith only [h, h', hD]
    · change c ^ 2 * H.adjugate 1 1 ≤ D
      rw [hdiagH.2.1]
      have h := mul_le_mul_of_nonneg_left (hCo b (H 0 2) rfl) (sq_nonneg c)
      have h' := mul_le_mul_of_nonneg_right hAD hb₀
      nlinarith only [h, h', hD]
    · change c ^ 2 * H.adjugate 2 2 ≤ D
      rw [hdiagH.2.2]
      have h := mul_le_mul_of_nonneg_left (hCo a (H 0 1) rfl) (sq_nonneg c)
      have h' := mul_le_mul_of_nonneg_right hBD ha₀
      nlinarith only [h, h', hD]

private theorem transitionTriple_perturbation_quadratic_le
    {B : Matrix (Fin 3) (Fin 3) ℝ} {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hB : ∀ i j, |B i j| ≤ D / c ^ 2) (e : Fin 3 → ℝ)
    (he : ∀ i, |e i| ≤ c / 12) :
    dotProduct e (B *ᵥ e) ≤ D / 16 := by
  have hOne (i j : Fin 3) : e i * (B i j * e j) ≤ D / 144 := by
    calc
      _ ≤ |e i * (B i j * e j)| := le_abs_self _
      _ ≤ (c / 12) * ((D / c ^ 2) * (c / 12)) := by
        simp only [abs_mul]
        exact mul_le_mul (he i)
          (mul_le_mul (hB i j) (he j) (abs_nonneg _) (by positivity))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by field_simp [hc.ne']; ring
  unfold dotProduct Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum, Fin.sum_univ_three]
  linarith only [hOne 0 0, hOne 0 1, hOne 0 2, hOne 1 0, hOne 1 1, hOne 1 2,
    hOne 2 0, hOne 2 1, hOne 2 2]

/-- The exponent on the three-face density remains large as the determinant
goes to zero, even when each threshold differs from (x) by (cx/12). -/
theorem transitionTriple_quadratic_inv_lower_bound
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.PosDef) (hDiag : ∀ i, H i i = 1)
    {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hGap : ∀ i j, i ≠ j → H i j ≤ 1 - c)
    (t : Fin 3 → ℝ) (ht : ∀ i, |t i - x| ≤ c / 12 * x) :
    c ^ 3 * x ^ 2 / H.det ≤ dotProduct t (H⁻¹ *ᵥ t) := by
  let B := H.adjugate
  let one : Fin 3 → ℝ := fun _ => 1
  let D := dotProduct one (B *ᵥ one)
  let e : Fin 3 → ℝ := fun i => (t i - x) / x
  have he (i : Fin 3) : |e i| ≤ c / 12 := by
    change |(t i - x) / x| ≤ _
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]
    exact ht i
  obtain ⟨hD, hdiagB⟩ := transitionTriple_ones_adjugate_lower_bounds hH hDiag hc hGap
  change 2 * c ^ 3 ≤ D at hD
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ 2 * c ^ 3).trans hD
  have hB := real_adjugate_posSemidef hH
  have hBd (i : Fin 3) : B i i ≤ D / c ^ 2 := by
    apply (le_div_iff₀ (pow_pos hc 2)).mpr
    rw [mul_comm]
    exact hdiagB i
  have hBij (i j : Fin 3) : |B i j| ≤ D / c ^ 2 :=
    (real_posSemidef_abs_entry_le hB i j).trans (by linarith only [hBd i, hBd j])
  have heQ := transitionTriple_perturbation_quadratic_le hc hD₀ hBij e he
  have hPos := real_posSemidef_quadratic_nonneg hB (one + (4 : ℝ) • e)
  have hExpand (r : ℝ) :
      dotProduct (one + r • e) (B *ᵥ (one + r • e)) =
        D + r * (dotProduct one (B *ᵥ e) + dotProduct e (B *ᵥ one)) +
          r ^ 2 * dotProduct e (B *ᵥ e) := by
    simp only [D, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  rw [hExpand] at hPos
  have hMain : c ^ 3 ≤ dotProduct (one + e) (B *ᵥ (one + e)) := by
    rw [← one_smul ℝ e, hExpand]
    have hp : 0 ≤ D + 4 * (dotProduct one (B *ᵥ e) + dotProduct e (B *ᵥ one)) +
        16 * dotProduct e (B *ᵥ e) := by exact_mod_cast hPos
    norm_num only [one_mul, one_pow]
    have hAlgebra {u v w z : ℝ} (hu : 0 ≤ u) (h₀ : 2 * z ≤ u) (h₁ : w ≤ u / 16)
        (h₂ : 0 ≤ u + 4 * v + 16 * w) : z ≤ u + v + w := by
      linarith only [hu, h₀, h₁, h₂]
    exact hAlgebra hD₀ hD heQ hp
  have ht' : t = x • (one + e) := by
    funext i
    change t i = x * (1 + (t i - x) / x)
    field_simp [hx.ne']
  have htQuad : c ^ 3 * x ^ 2 ≤ dotProduct t (B *ᵥ t) := by
    rw [ht']
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hMain (sq_nonneg x)]
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left htQuad (inv_nonneg.mpr hH.det_pos.le)

end ModerateDeviations
