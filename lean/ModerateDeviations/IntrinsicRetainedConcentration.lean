import ModerateDeviations.IntrinsicContrastMetric
import ModerateDeviations.IntrinsicIidFeatureChaining
import ModerateDeviations.IntrinsicRetainedEnvelopes
import ModerateDeviations.IntrinsicRetainedPacking
import ModerateDeviations.IntrinsicRetainedWidth

/-! Chaining the standardized contrast and square classes of the actual iid retained mixture. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 GenericChaining
open scoped BigOperators

universe u

noncomputable section

private theorem normalizedSignedContrastRowWithZero_norm_le {d m : ℕ}
    (F : Matrix (Fin d) (Fin m) ℝ) (v : Option (Fin d × Fin d)) :
    ‖normalizedSignedContrastRowWithZero F v‖ ≤ 1 := by
  cases v with
  | none => simp [normalizedSignedContrastRowWithZero]
  | some v =>
    let a := signedContrastCoefficient F v
    change ‖_‖ ≤ 1
    simp only [normalizedSignedContrastRowWithZero, Option.elim_some, normalizedSignedContrastRows,
      Equiv.symm_apply_apply]
    change ‖‖a‖⁻¹ • a‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases ha : ‖a‖ = 0 <;> simp [ha]

private theorem log_featureCount_le {m : ℕ} (hm : 0 < m) :
    Real.log (Fintype.card (Option (Fin m × Fin m)) : ℝ) ≤ Real.log 2 + 2 * Real.log (m : ℝ) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : 1 ≤ (m : ℝ) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hmR 2
  have hCard : (Fintype.card (Option (Fin m × Fin m)) : ℝ) = (m : ℝ) ^ 2 + 1 := by
    simp [pow_two, Nat.cast_add, Nat.cast_mul]
  rw [hCard]
  calc
    _ ≤ Real.log (2 * (m : ℝ) ^ 2) := Real.log_le_log (by positivity) (by linarith)
    _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num

set_option maxHeartbeats 700000 in
/-- The actual iid retained mixture satisfies the width-sensitive concentration
input of Theorem 3.1, simultaneously for the means and the squares. -/
theorem intrinsicRetainedMixtureConcentrationInput_proved (B K a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ IntrinsicRetainedMixtureConcentrationInput.{u} B K a C := by
  obtain ⟨J, hJ, hBernstein⟩ := copyMeasure_centeredFeatureAverage_tail_of_gaussianWidth
  obtain ⟨D, hD, hPacking⟩ := intrinsic_retained_log_card_le
  let V := max 1 (max B (K * (2 : ℝ)^a))
  have hV : 1 ≤ V := le_max_left ..
  let C := J * (1 + V + 2 * (1 + D) * V ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro hK ha Ω _ μ _ n d X h hEnvelope hContrastEnvelope reps s hs
  classical
  let select := signedRetainedSelect reps
  let m := Fintype.card {j // j ∈ reps.retained}
  let hm : 0 < m := signedRetainedSelect_dimension_pos reps h.dimension
  let hNet := h.netObservations hm select
  let P := hNet.contrastMomentMixture
  let A := hNet.gaussianFactor
  let F := h.gaussianFactor
  let R := correlation μ (netObservationArray select X)
  letI : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, hm⟩, ⟨0, hm⟩⟩⟩
  let T := Option (Fin m × Fin m)
  letI : Fintype T := inferInstanceAs (Fintype (Option (Fin m × Fin m)))
  letI : Nonempty T := ⟨none⟩
  let f : T → EuclideanSpace ℝ (Fin m) := normalizedSignedContrastRowWithZero A
  let G (sq : Bool) (v : T) (z : Vector m) :=
    if sq then contrastMomentCoordinateWithZero R v z ^ 2 else contrastMomentCoordinateWithZero R v z
  let w := standardizedSignedContrastWidth F
  let ℓ := dimensionLog n
  let L := max 1 (max B (K * (2 * ℓ)^a))
  let e := intrinsicRetainedEmpiricalRate n a w s
  let b := J * (L * (gaussianWidth f + Real.sqrt s) / Real.sqrt (n : ℝ) +
    L ^ 2 * (Real.log (Fintype.card T : ℝ) + s) / (n : ℝ))
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  letI : NeZero n := ⟨hn.ne'⟩
  letI (i : Fin n) : IsProbabilityMeasure (μ.map (netObservationArray select X i)) :=
    isProbabilityMeasure_map (hNet.measurable i).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  have hℓ : 1 ≤ ℓ := log_exp_mul_nat_ge_one hn
  have hℓₐ : 1 ≤ ℓ ^ a := Real.one_le_rpow hℓ ha
  have hL : 1 ≤ L := le_max_left ..
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr (zero_lt_one.trans_le hs)
  have hw : 0 ≤ w := gaussianWidth_nonneg _
  have hf₀ : 0 ≤ gaussianWidth f := gaussianWidth_nonneg _
  have hInj : Function.Injective select := by
    intro i j hij
    apply (Fintype.equivFin {l // l ∈ reps.retained}).symm.injective
    exact Subtype.ext hij
  have hGram : A * A.transpose = retainedGaussianFactor select F * (retainedGaussianFactor select F).transpose := by
    ext j k
    rw [hNet.gaussianFactor_covariance, retainedGaussianFactor_gram_apply, h.gaussianFactor_covariance,
      h.correlation_netObservations hm select]
  have hfWidth : gaussianWidth f ≤ w := anchoredContrastWidth_retained_le select hInj F A hGram
  have hUnit (j : Fin d) : (F * F.transpose) j j = 1 := by
    rw [h.gaussianFactor_covariance, h.correlation_diagonal]
  have hLogm : Real.log (m : ℝ) ≤ D * w ^ 2 * ℓ := by
    simpa only [m, Fintype.card_coe] using hPacking h.dimension hn F hUnit reps
  have hLscale : L ≤ V * ℓ ^ a := by
    have hV' : V ≤ V * ℓ ^ a := le_mul_of_one_le_right (zero_le_one.trans hV) hℓₐ
    have hB : B ≤ V := (le_max_left B _).trans (le_max_right 1 _)
    have hK₂ : K * (2 : ℝ)^a ≤ V := (le_max_right B _).trans (le_max_right 1 _)
    refine max_le ((le_max_left 1 _).trans hV') (max_le (hB.trans hV') ?_)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hℓ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK₂ (zero_le_one.trans hℓₐ)
  have hLogT : Real.log (Fintype.card T : ℝ) + s ≤ 2 * (1 + D) * (w ^ 2 * ℓ + s) := by
    have hBound := log_featureCount_le hm
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    dsimp only [T]
    nlinarith only [hBound, hLogm, hlog2, hs, mul_nonneg hD.le (zero_le_one.trans hs),
      mul_nonneg (sq_nonneg w) (zero_le_one.trans hℓ)]
  have hRate : 0 < e := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    change 0 < ℓ ^ a * (w + Real.sqrt s) / Real.sqrt (n : ℝ) +
      ℓ ^ (2 * a) * (w ^ 2 * ℓ + s) / (n : ℝ)
    positivity
  have hRadius : b < C * e := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs₀ := zero_le_one.trans hs
    have hℓ₀ := zero_le_one.trans hℓ
    have hL₂ : L ^ 2 ≤ V ^ 2 * ℓ ^ (2 * a) := by
      have h := pow_le_pow_left₀ (zero_le_one.trans hL) hLscale 2
      rwa [mul_pow, ← Real.rpow_mul_natCast hℓ₀, Nat.cast_ofNat, mul_comm a] at h
    have hCard₀ : 0 ≤ Real.log (Fintype.card T : ℝ) + s := by
      apply add_nonneg _ hs₀
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ Fintype.card T by simp [T])
    have hFirst : L * (gaussianWidth f + Real.sqrt s) / Real.sqrt (n : ℝ) ≤
        V * (ℓ ^ a * (w + Real.sqrt s) / Real.sqrt (n : ℝ)) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul hLscale (add_le_add_right hfWidth _)
        (by positivity) (by positivity)) (by positivity)).trans_eq ?_
      ring
    have hSecond : L ^ 2 * (Real.log (Fintype.card T : ℝ) + s) / (n : ℝ) ≤
        (2 * (1 + D) * V ^ 2) * (ℓ ^ (2 * a) * (w ^ 2 * ℓ + s) / (n : ℝ)) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul hL₂ hLogT hCard₀ (by positivity))
        hn'.le).trans_eq ?_
      ring
    have hN₁ : 0 ≤ ℓ ^ a * (w + Real.sqrt s) / Real.sqrt (n : ℝ) := by positivity
    have hN₂ : 0 ≤ ℓ ^ (2 * a) * (w ^ 2 * ℓ + s) / (n : ℝ) := by positivity
    let x := ℓ ^ a * (w + Real.sqrt s) / Real.sqrt (n : ℝ)
    let y := ℓ ^ (2 * a) * (w ^ 2 * ℓ + s) / (n : ℝ)
    let c := 2 * (1 + D) * V ^ 2
    have hExtras : 0 ≤ V * y + c * x := add_nonneg (mul_nonneg (by positivity) hN₂)
      (mul_nonneg (by dsimp [c]; positivity) hN₁)
    have he : e = x + y := rfl
    calc
      _ ≤ J * (V * x + c * y) := mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hJ.le
      _ < J * ((1 + V + c) * e) := by
        apply mul_lt_mul_of_pos_left _ hJ
        have hxy : 0 < x + y := he ▸ hRate
        rw [he]
        exact (lt_add_of_pos_right _ hxy).trans_le (by nlinarith only [hExtras])
      _ = _ := (mul_assoc J (1 + V + c) e).symm
  have hCoordinateBound :
      ∀ᵐ z ∂P, ∀ v : T, |contrastMomentCoordinateWithZero R v z| ≤ L := by
    filter_upwards [h.ae_intrinsicRetainedMixture_contrastMomentCoordinate_le
      (zero_le_one.trans hK) ha hEnvelope hContrastEnvelope reps] with z hz v
    cases v with
    | none => simpa [contrastMomentCoordinateWithZero] using zero_le_one.trans hL
    | some v =>
      exact (hz v).trans (le_max_right 1 _)
  have hT : 2 ≤ Fintype.card T := by
    have hm₂ : 0 < m * m := Nat.mul_pos hm hm
    simp only [T, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  let exceptional (sq : Bool) := {y : Fin n → Vector m | ∃ t : T,
    b < |(n : ℝ)⁻¹ * (∑ i, G sq t (y i)) - ∫ z, G sq t z ∂P|}
  have hEach (sq : Bool) : (copyMeasure n P).real (exceptional sq) ≤ Real.exp (-s) := by
    have hMeas (t : T) : Measurable (G sq t) := by
      cases sq with
      | false => exact measurable_contrastMomentCoordinateWithZero R t
      | true => exact (measurable_contrastMomentCoordinateWithZero R t).pow_const 2
    have hBound : ∀ᵐ z ∂P, ∀ t : T, |G sq t z| ≤ L ^ 2 := by
      filter_upwards [hCoordinateBound] with z hz t
      cases sq
      · have h := (hz t).trans (by nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)] : L ≤ L ^ 2)
        exact h
      · dsimp only [G, if_true]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (contrastMomentCoordinateWithZero R t z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz t) 2
    have hVariance (v t : T) : (∫ z, (G sq v z - G sq t z) ^ 2 ∂P) ≤ (2 * L * ‖f v - f t‖)^2 := by
      cases sq with
      | false =>
        change (∫ z, (contrastMomentCoordinateWithZero R v z -
          contrastMomentCoordinateWithZero R t z)^2 ∂P) ≤ _
        rw [hNet.integral_contrastMomentCoordinateWithZero_sub_sq v t]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      | true =>
        simpa only [G, if_true, mul_pow] using
          hNet.integral_contrastMomentCoordinateWithZero_sq_sub_sq_le
            (fun v => hCoordinateBound.mono fun _ hz => hz v) v t
    have hAnchor (z : Vector m) : G sq none z = 0 := by simp [G, contrastMomentCoordinateWithZero]
    exact hBernstein P hn hT (G sq) f hMeas none hAnchor rfl
      (normalizedSignedContrastRowWithZero_norm_le A) hL hs hBound hVariance
  change (copyMeasure n P).real {y | C * e ≤ hNet.empiricalContrastMomentDiscrepancy y} ≤ _
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le (exceptional false) (exceptional true)).trans
      ((add_le_add (hEach false) (hEach true)).trans_eq (by ring)))
  intro y hy
  apply Classical.byContradiction
  intro hOutside
  have hAll (sq : Bool) (v : T) :
      |(n : ℝ)⁻¹ * (∑ i, G sq v (y i)) - ∫ z, G sq v z ∂P| ≤ b := by
    apply le_of_not_gt
    intro hFail
    cases sq
    · exact hOutside (Or.inl ⟨v, hFail⟩)
    · exact hOutside (Or.inr ⟨v, hFail⟩)
  have hb : 0 ≤ b := by
    dsimp only [b]
    positivity
  have hDiscrepancy : hNet.empiricalContrastMomentDiscrepancy y ≤ b := by
    change ‖fun j => (n : ℝ)⁻¹ * (∑ i, contrastMomentFeature R j (y i)) -
      ∫ z, contrastMomentFeature R j z ∂P‖ ≤ b
    apply (pi_norm_le_iff_of_nonneg hb).2
    intro j
    change |(n : ℝ)⁻¹ * (∑ i, contrastMomentFeature R j (y i)) -
      ∫ z, contrastMomentFeature R j z ∂P| ≤ b
    let q := (Fintype.equivFin (Bool × (Fin m × Fin m))).symm j
    have hEval (z : Vector m) : contrastMomentFeature R j z = G q.1 (some q.2) z := rfl
    simpa only [hEval] using hAll q.1 (some q.2)
  exact (not_le_of_gt hRadius) (hy.trans hDiscrepancy)

end

end ModerateDeviations
