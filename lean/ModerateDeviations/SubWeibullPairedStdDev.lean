import ModerateDeviations.SubWeibullPairedMoments
import ModerateDeviations.MultiplierPairedStdDevRelative

/-! Relative paired standard deviations for the actual raw and centered multipliers. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

noncomputable section

/-- Radius covering the signed contrast errors and the paired standard-deviation
errors under the same sub-Weibull log-scale condition. -/
def subWeibullPairedStdDevRadius (K γ : ℝ) (n d : ℕ) (u : ℝ) : ℝ :=
  let L := signedContrastLogScale d u
  max (subWeibullContrastNormRadius K γ n d u)
    (8 * subWeibullContrastConstant (Real.sqrt 2 * (K + 1)) *
      (Real.sqrt (L / (n : ℝ)) + L ^ (2 / γ) / (n : ℝ)))

/-- On nonnegative confidence scales, the new radius has the same two rate
terms as the original signed-contrast radius. -/
theorem subWeibullPairedStdDevRadius_eq_mul {K γ u : ℝ} {n d : ℕ}
    (hL : 0 ≤ signedContrastLogScale d u) :
    subWeibullPairedStdDevRadius K γ n d u =
      max (4 * subWeibullContrastConstant (K + 1))
        (8 * subWeibullContrastConstant (Real.sqrt 2 * (K + 1))) *
      (Real.sqrt (signedContrastLogScale d u / (n : ℝ)) +
        signedContrastLogScale d u ^ (2 / γ) / (n : ℝ)) := by
  unfold subWeibullPairedStdDevRadius subWeibullContrastNormRadius
  exact (max_mul_of_nonneg _ _ (by positivity)).symm

private theorem pairedScalarSampleVariance_neg {n : ℕ} (centered : Bool) (z : Fin n → ℝ) :
    pairedScalarSampleVariance centered (fun i => -z i) = pairedScalarSampleVariance centered z := by
  cases centered <;> simp [pairedScalarSampleVariance, scalarSampleMean, scalarSampleSecondMoment,
    Finset.sum_neg_distrib, neg_div, neg_sq]

private theorem pairedVariance_difference_of_good {n : ℕ} (centered : Bool) {a b T M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x y : Fin n → ℝ)
    (hGood : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      let Z i := pairedContrastRotation s ((x i + y i) / a) ((y i - x i) / b)
      |scalarSampleSecondMoment Z - 1| ≤ T ∧ scalarSampleMean Z ^ 2 ≤ M) :
    |pairedScalarSampleVariance centered y - pairedScalarSampleVariance centered x| ≤
      a * b * (T + M) := by
  let R (s : ℝ) (i : Fin n) := pairedContrastRotation s ((x i + y i) / a) ((y i - x i) / b)
  have hOne (s : ℝ) (hs : s = 1 ∨ s = -1) :
      |pairedScalarSampleVariance centered (R s) - 1| ≤ T + M := by
    have h := hGood s hs
    have hT : 0 ≤ M := (sq_nonneg _).trans h.2
    cases centered
    · simpa only [pairedScalarSampleVariance, Bool.false_eq_true, if_false, sub_zero] using
        h.1.trans (le_add_of_nonneg_right hT)
    · unfold pairedScalarSampleVariance
      simp only [if_true]
      rw [sub_right_comm]
      exact (abs_sub _ _).trans (add_le_add h.1 (by
        rw [abs_of_nonneg (sq_nonneg (scalarSampleMean (R s)))]
        exact h.2))
  rw [pairedScalarSampleVariance_sub_eq_polarization centered ha.ne' hb.ne', abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a * b / 2)]
  have hTriangle : |pairedScalarSampleVariance centered (R 1) -
      pairedScalarSampleVariance centered (R (-1))| ≤ (T + M) + (T + M) :=
    (abs_sub_le _ 1 _).trans (add_le_add (hOne 1 (Or.inl rfl))
      (by rw [abs_sub_comm]; exact hOne (-1) (Or.inr rfl)))
  exact (mul_le_mul_of_nonneg_left hTriangle (by positivity)).trans_eq (by ring)

private theorem covariance_multiplier_diag_eq_pairedVariance {n d : ℕ}
    (hn : n ≠ 0) (sample : Fin n → Vector d) (centered : Bool) (j : Fin d) :
    covariance (multiplierLaw centered false sample) id j j =
      pairedScalarSampleVariance centered (fun i => sample i j) := by
  simpa only [sampleContrastVariance, sampleContrast, Prod.fst, Prod.snd, if_pos rfl,
    pairedScalarSampleVariance] using multiplierLaw_sampleContrastVariance hn centered sample (j, j)

private theorem signedPairVariance_comm_local {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (j k : Fin d) : signedPairVariance R s j k = signedPairVariance R s k j := by
  unfold signedPairVariance
  ring

/-- Simultaneous signed contrast and paired standard-deviation concentration
for both actual unstandardized Gaussian multiplier laws. -/
theorem Observations.multiplier_pairedStdDev_tail_subWeibull
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    {K γ u : ℝ} (hK : 0 ≤ K) (hγ : 1 ≤ γ) (hu : 1 ≤ u)
    (hL : signedContrastLogScale d u ≤ (n : ℝ))
    (hNorm : ∀ v, 0 < sampleContrastVariance (correlation μ X) v → ∀ i,
      orliczNorm μ (standardizedSampleContrast μ X v i) γ ≤ ENNReal.ofReal K)
    (hSmall : subWeibullPairedStdDevRadius K γ n d u ≤ 1 / 2) :
    μ.real (multiplierPairedStdDevEvent μ X (subWeibullPairedStdDevRadius K γ n d u))ᶜ ≤
      6 * Real.exp (-u) := by
  classical
  let R := correlation μ X
  let L := signedContrastLogScale d u
  let t := signedContrastConfidence d u
  let K' := Real.sqrt 2 * (K + 1)
  let C := subWeibullContrastConstant K'
  let T := C * (Real.sqrt (t / (n : ℝ)) + t ^ (2 / γ) / (n : ℝ))
  let M := C * (t / (n : ℝ))
  let δ₀ := subWeibullContrastNormRadius K γ n d u
  let δ := subWeibullPairedStdDevRadius K γ n d u
  have hK₁ : 0 < K + 1 := by positivity
  have hK' : 0 < K' := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hK₁
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.sampleSize; omega)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dimension
  have ht : 1 ≤ t := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (d : ℝ) ^ 2 by nlinarith only [hd, sq_nonneg ((d : ℝ) - 1)])
    exact hu.trans (le_add_of_nonneg_left hh)
  have htL : t ≤ 2 * L := signedContrastConfidence_le h.dimension hu
  have htN : t ≤ 2 * (n : ℝ) := htL.trans (by linarith only [hL])
  have hL₀ : 0 ≤ L := by linarith only [ht, htL]
  have hC : 0 ≤ C := by unfold C subWeibullContrastConstant subWeibullSumConstant; positivity
  have hδ₀δ : δ₀ ≤ δ := le_max_left _ _
  have hTM : 2 * (T + M) ≤ δ := by
    have hx : 0 ≤ L / (n : ℝ) := div_nonneg hL₀ hn.le
    have hx₁ : L / (n : ℝ) ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using hL)
    have hroot₁ : Real.sqrt (L / (n : ℝ)) ≤ 1 := Real.sqrt_le_one.mpr hx₁
    have hxroot : L / (n : ℝ) ≤ Real.sqrt (L / (n : ℝ)) := by
      simpa only [← pow_two, Real.sq_sqrt hx, mul_one] using
        mul_le_mul_of_nonneg_left hroot₁ (Real.sqrt_nonneg (L / (n : ℝ)))
    have htDiv : t / (n : ℝ) ≤ 2 * (L / (n : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right htL hn.le
    have hroot : Real.sqrt (t / (n : ℝ)) ≤ 2 * Real.sqrt (L / (n : ℝ)) := by
      calc
        _ ≤ Real.sqrt (4 * (L / (n : ℝ))) := Real.sqrt_le_sqrt (htDiv.trans (by linarith only [hx]))
        _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by norm_num]
    have hpow : t ^ (2 / γ) / (n : ℝ) ≤ 4 * (L ^ (2 / γ) / (n : ℝ)) := by
      have hγ₀ : 0 < γ := zero_lt_one.trans_le hγ
      have hEx : 2 / γ ≤ (2 : ℝ) := (div_le_iff₀ hγ₀).mpr (by linarith only [hγ])
      have h2 : (2 : ℝ) ^ (2 / γ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hEx).trans_eq (by
          rw [Real.rpow_two]; norm_num)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn.le
      calc
        _ ≤ (2 * L) ^ (2 / γ) := Real.rpow_le_rpow (zero_le_one.trans ht) htL (by positivity)
        _ = _ := Real.mul_rpow (by norm_num) hL₀
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL₀ _)
    have hm := htDiv.trans (mul_le_mul_of_nonneg_left hxroot (by norm_num : (0 : ℝ) ≤ 2))
    refine le_trans ?_ (le_max_right _ _)
    dsimp only [T, M]
    nlinarith only [mul_le_mul_of_nonneg_left hroot hC, mul_le_mul_of_nonneg_left hpow hC,
      mul_le_mul_of_nonneg_left hm hC]
  have hδ : 0 ≤ δ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (add_nonneg (by dsimp only [T]; positivity) (mul_nonneg hC (div_nonneg (zero_le_one.trans ht) hn.le)))).trans hTM
  let U (j k : Fin d) := standardizedSampleContrast μ X (j, k)
  let rot (j k : Fin d) (s : Bool) (i : Fin n) (ω : Ω) :=
    pairedContrastRotation (if s then 1 else -1) (U j k i ω) (U k j i ω)
  let P (v : (Fin d × Fin d) × Bool) : Set Ω := {ω |
    v.1.1 < v.1.2 ∧ 0 < sampleContrastVariance R (v.1.1, v.1.2) ∧
    0 < sampleContrastVariance R (v.1.2, v.1.1) ∧
    (T < |scalarSampleSecondMoment (fun i => rot v.1.1 v.1.2 v.2 i ω) - 1| ∨
      M < scalarSampleMean (fun i => rot v.1.1 v.1.2 v.2 i ω) ^ 2)}
  have hP (v : (Fin d × Fin d) × Bool) : μ.real (P v) ≤ 4 * Real.exp (-t) := by
    rcases v with ⟨⟨j,k⟩,s⟩
    by_cases hCase : j < k ∧ 0 < sampleContrastVariance R (j,k) ∧ 0 < sampleContrastVariance R (k,j)
    · obtain ⟨hjk, hp, hm⟩ := hCase
      let sign : ℝ := if s then 1 else -1
      have hsign : sign ^ 2 = 1 := by cases s <;> norm_num [sign]
      obtain ⟨hF, hFmean, hFLp, hFvar⟩ := h.standardizedContrast_scalar_data (j,k) hp
      obtain ⟨hG, hGmean, hGLp, hGvar⟩ := h.standardizedContrast_scalar_data (k,j) hm
      obtain ⟨hRm, hRmean, hRLp, hRvar⟩ := pairedContrastRotation_scalar_data hsign
        hF hG hFmean hGmean hFLp hGLp hFvar hGvar (h.standardizedContrast_pair_cross_zero hjk)
      let f (v : Fin d × Fin d) (z : Vector d) := sampleContrast v z / Real.sqrt (sampleContrastVariance R v)
      have hf (v : Fin d × Fin d) : Measurable (f v) := by
        have hm (l : Fin d) : Measurable (fun z : Vector d => z l) := measurable_pi_apply l
        unfold f sampleContrast
        split_ifs
        · exact (hm v.1).div_const _
        · exact ((hm v.1).add (hm v.2)).div_const _
        · exact ((hm v.1).sub (hm v.2)).div_const _
      let F (z : Vector d) := pairedContrastRotation sign (f (j,k) z) (f (k,j) z)
      have hFm : Measurable F := ((hf _).add ((hf _).const_mul _)).div_const _
      have hInd : iIndepFun (rot j k s) μ := h.independent.comp (fun _ => F) (fun _ => hFm)
      have hMom (v : Fin d × Fin d) (hv : 0 < sampleContrastVariance R v) (i : Fin n) :
          OrliczMomentBound μ (standardizedSampleContrast μ X v i) (K + 1) γ :=
        OrliczMomentBound.of_orliczNorm_le ((hf v).comp (h.measurable i)) hK
          (lt_add_of_pos_right _ zero_lt_one) (zero_le_one.trans hγ) (hNorm v hv i)
      have hEnv (i : Fin n) : OrliczMomentBound μ (rot j k s i) K' γ :=
        (hMom (j,k) hp i).rotated_pair (hMom (k,j) hm i) hγ hsign
      obtain ⟨hQ, hM⟩ := subWeibullContrastConcentrationInput_of_orlicz hK' hγ μ (rot j k s)
        h.sampleSize hRm hInd hRmean hRLp hRvar hEnv t ht htN
      calc
        _ ≤ μ.real ({ω | T < |scalarSampleSecondMoment (fun i => rot j k s i ω) - 1|} ∪
          {ω | M < scalarSampleMean (fun i => rot j k s i ω) ^ 2}) :=
            measureReal_mono (fun ω hω => hω.2.2.2)
        _ ≤ 2 * Real.exp (-t) + 2 * Real.exp (-t) := (measureReal_union_le _ _).trans (add_le_add hQ hM)
        _ = _ := by ring
    · have hEmpty : P ((j, k), s) = ∅ := by
        ext ω
        simp only [P, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hω => hCase ⟨hω.1,hω.2.1,hω.2.2.1⟩
      rw [hEmpty, measureReal_empty]
      positivity
  let Bad := {ω | ¬ ∀ centered : Bool, SignedContrastError
    (covariance (multiplierLaw centered false (fun i => X i ω)) id) R δ₀}
  have hBad : μ.real Bad ≤ 2 * Real.exp (-u) :=
    h.multiplier_signedContrast_tail_subWeibull_of_orliczNorm hK hγ hu hL hNorm
  have hAllP : μ.real (⋃ v, P v) ≤ 4 * Real.exp (-u) := by
    calc
      _ ≤ ∑ v, μ.real (P v) := measureReal_iUnion_fintype_le P
      _ ≤ ∑ _ : (Fin d × Fin d) × Bool, 4 * Real.exp (-t) := Finset.sum_le_sum fun v _ => hP v
      _ = (2 * (d : ℝ) ^ 2) * (4 * Real.exp (-t)) := by simp [nsmul_eq_mul, pow_two]; ring
      _ = _ := by
        have h := signedContrastConfidence_probability h u
        change 2 * (d : ℝ) ^ 2 * (2 * Real.exp (-t)) = 2 * Real.exp (-u) at h
        linear_combination 2 * h
  have hSubset : ∀ᵐ ω ∂μ, (¬ ∀ centered : Bool,
      let S := covariance (multiplierLaw centered false (fun i => X i ω)) id
      SignedContrastError S R δ ∧ ∀ j k, j ≠ k → ∀ s : ℝ, (s = -1 ∨ s = 1) →
        |Real.sqrt (S j j) - Real.sqrt (S k k)| ≤ δ * Real.sqrt (signedPairVariance R s j k)) →
      ω ∈ Bad ∪ ⋃ v, P v := by
    filter_upwards [h.ae_sampleContrast_eq_zero] with ω hZero
    intro hBadω
    by_contra hOutside
    apply hBadω
    intro centered
    let S := covariance (multiplierLaw centered false (fun i => X i ω)) id
    let x i j := X i ω j
    have hS₀ : SignedContrastError S R δ₀ := by
      by_contra hh
      exact hOutside (Or.inl (fun hh' => hh (hh' centered)))
    have hS : SignedContrastError S R δ := by
      apply (signedContrastError_iff_sampleContrastVariance _ _ _).mpr
      intro v
      exact ((signedContrastError_iff_sampleContrastVariance _ _ _).mp hS₀ v).trans
        (mul_le_mul_of_nonneg_right hδ₀δ (h.sampleContrastVariance_nonneg v))
    have hDiag (j : Fin d) : 1 / 2 ≤ S j j := by
      have hh := (abs_le.mp (hS.coordinate j)).1
      change - (δ * R j j) ≤ S j j - R j j at hh
      rw [show R j j = 1 from h.correlation_diagonal j, mul_one] at hh
      linarith only [hh, hSmall]
    have hOrdered (j k : Fin d) (hjk : j < k) (s : ℝ) (hs : s = -1 ∨ s = 1) :
        |Real.sqrt (S j j) - Real.sqrt (S k k)| ≤ δ * Real.sqrt (signedPairVariance R s j k) := by
      let p := sampleContrastVariance R (j,k)
      let m := sampleContrastVariance R (k,j)
      let a := Real.sqrt p
      let b := Real.sqrt m
      have hPvar : p = signedPairVariance R 1 j k := by simp [p, sampleContrastVariance, hjk, hjk.ne]
      have hMvar : m = signedPairVariance R (-1) j k := by
        rw [← signedPairVariance_comm_local R (-1) k j]
        simp [m, sampleContrastVariance, hjk.ne.symm, hjk.asymm]
      have hp₀ : 0 ≤ p := h.sampleContrastVariance_nonneg (j,k)
      have hm₀ : 0 ≤ m := h.sampleContrastVariance_nonneg (k,j)
      have hBoth : p + m = 4 := by
        rw [hPvar, hMvar]
        unfold signedPairVariance
        rw [show R j j = 1 from h.correlation_diagonal j, show R k k = 1 from h.correlation_diagonal k]
        ring
      have ha₂ : a ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hBoth, hm₀])
      have hb₂ : b ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hBoth, hp₀])
      have hnNat : n ≠ 0 := by have := h.sampleSize; omega
      have hV (l : Fin d) : S l l = pairedScalarSampleVariance centered (fun i => x i l) :=
        covariance_multiplier_diag_eq_pairedVariance hnNat (fun i => X i ω) centered l
      have hNondeg (hp : 0 < p) (hm : 0 < m) : |S k k - S j j| ≤ a * b * (T + M) := by
        rw [hV k, hV j]
        apply pairedVariance_difference_of_good centered (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hm)
        intro z hz
        have hGood (flag : Bool) := fun hp' : ω ∈ P ((j,k),flag) =>
          hOutside (Or.inr (Set.mem_iUnion.mpr ⟨((j,k),flag),hp'⟩))
        rcases hz with rfl | rfl
        · have hGood' : ¬ (T < |scalarSampleSecondMoment (fun i => rot j k true i ω) - 1| ∨
              M < scalarSampleMean (fun i => rot j k true i ω) ^ 2) :=
            fun hh => hGood true ⟨hjk, hp, hm, hh⟩
          simp only [not_or, not_lt] at hGood'
          simpa only [rot, if_true, U, standardizedSampleContrast, x, a, b, p, m,
            sampleContrast, Prod.fst, Prod.snd, if_neg hjk.ne, if_neg hjk.ne.symm, if_pos hjk,
            if_neg hjk.asymm] using hGood'
        · have hGood' : ¬ (T < |scalarSampleSecondMoment (fun i => rot j k false i ω) - 1| ∨
              M < scalarSampleMean (fun i => rot j k false i ω) ^ 2) :=
            fun hh => hGood false ⟨hjk, hp, hm, hh⟩
          simp only [not_or, not_lt] at hGood'
          simpa only [rot, Bool.false_eq_true, if_false, U, standardizedSampleContrast, x, a, b, p, m,
            sampleContrast, Prod.fst, Prod.snd, if_neg hjk.ne, if_neg hjk.ne.symm, if_pos hjk,
            if_neg hjk.asymm] using hGood'
      have hSmallGap : |S k k - S j j| ≤ δ * Real.sqrt (signedPairVariance R s j k) := by
        by_cases hp : 0 < p
        · by_cases hm : 0 < m
          · have hTM₀ : 0 ≤ T + M := by
              exact add_nonneg (by dsimp only [T]; positivity) (mul_nonneg hC (div_nonneg (zero_le_one.trans ht) hn.le))
            apply (hNondeg hp hm).trans
            rcases hs with rfl | rfl
            · rw [← hMvar]
              calc
                _ = (a * (T + M)) * b := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_right ha₂ hTM₀).trans hTM) (Real.sqrt_nonneg _)
            · rw [← hPvar]
              calc
                _ = (b * (T + M)) * a := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_right hb₂ hTM₀).trans hTM) (Real.sqrt_nonneg _)
          · have hm' : m = 0 := le_antisymm (le_of_not_gt hm) hm₀
            have hEq (i : Fin n) : x i k = x i j := by
              have hh := hZero (k,j) hm' i
              simp only [sampleContrast, Prod.fst, Prod.snd, if_neg hjk.ne.symm, if_neg hjk.asymm] at hh
              exact sub_eq_zero.mp hh
            rw [hV k, hV j]
            simp only [hEq, sub_self, abs_zero]
            positivity
        · have hp' : p = 0 := le_antisymm (le_of_not_gt hp) hp₀
          have hEq (i : Fin n) : x i k = -x i j := by
            have hh := hZero (j,k) hp' i
            simp only [sampleContrast, Prod.fst, Prod.snd, if_neg hjk.ne, if_pos hjk] at hh
            linarith only [hh]
          rw [hV k, hV j]
          simp only [hEq, pairedScalarSampleVariance_neg, sub_self, abs_zero]
          positivity
      have hRoot (l : Fin d) : (1 / 2 : ℝ) ≤ Real.sqrt (S l l) :=
        Real.le_sqrt_of_sq_le ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans (hDiag l))
      have hRootSum : 1 ≤ Real.sqrt (S j j) + Real.sqrt (S k k) := by
        linarith only [hRoot j, hRoot k]
      calc
        _ ≤ |Real.sqrt (S j j) - Real.sqrt (S k k)| * (Real.sqrt (S j j) + Real.sqrt (S k k)) :=
          le_mul_of_one_le_right (abs_nonneg _) hRootSum
        _ = |S k k - S j j| := by
          rw [← abs_of_nonneg (zero_le_one.trans hRootSum), ← abs_mul,
            show (Real.sqrt (S j j) - Real.sqrt (S k k)) * (Real.sqrt (S j j) + Real.sqrt (S k k)) =
              Real.sqrt (S j j) ^ 2 - Real.sqrt (S k k) ^ 2 by ring,
            Real.sq_sqrt (by linarith only [hDiag j]), Real.sq_sqrt (by linarith only [hDiag k]), abs_sub_comm]
        _ ≤ _ := hSmallGap
    refine ⟨hS, fun j k hjk s hs => ?_⟩
    rcases lt_or_gt_of_ne hjk with hh | hh
    · exact hOrdered j k hh s hs
    · rw [abs_sub_comm, signedPairVariance_comm_local R s j k]
      exact hOrdered k j hh s hs
  calc
    _ ≤ μ.real (Bad ∪ ⋃ v, P v) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
    _ ≤ μ.real Bad + μ.real (⋃ v, P v) := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hBad hAllP).trans_eq (by ring)

end

end ModerateDeviations
