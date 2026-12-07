import ModerateDeviations.StudentCalibration
import ModerateDeviations.StudentHazard
import ModerateDeviations.HeterogeneousSingleGapEndpoints
import ModerateDeviations.HeterogeneousCoordinateProjection
import ModerateDeviations.EnvelopeTrimmingGaussian

/-! Normal Bonferroni calibration of the maximal Student score. -/

namespace ModerateDeviations

open Asymptotics Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Topology

universe u

noncomputable section

private theorem studentInverse_nonneg_local (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ studentInverse n x := mul_nonneg hx (Real.sqrt_nonneg _)

private theorem studentInverse_le_double {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 ≤ x) :
    studentInverse n x ≤ 2 * x := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hn)
  let D := (n : ℝ) - 1 + x ^ 2
  have hD : 0 < D := by dsimp only [D]; linarith only [hn₂, sq_nonneg x]
  have hSqrt : Real.sqrt ((n : ℝ) / D) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    apply (div_le_iff₀ hD).mpr
    dsimp only [D]
    linarith only [hn₂, sq_nonneg x]
  unfold studentInverse
  exact (mul_le_mul_of_nonneg_left hSqrt hx).trans_eq (mul_comm x 2)

private theorem studentInverse_sq_le_sampleSize {n : ℕ} (hn : 1 < n) (x : ℝ) :
    studentInverse n x ^ 2 ≤ (n : ℝ) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) ≤ n := (zero_lt_one.trans hn₁).le
  have hD : 0 < (n : ℝ) - 1 + x ^ 2 := by linarith only [hn₁, sq_nonneg x]
  rw [studentInverse, mul_pow, Real.sq_sqrt (div_nonneg hn₀ hD.le), ← mul_div_assoc]
  apply (div_le_iff₀ hD).mpr
  nlinarith only [mul_nonneg hn₀ (show 0 ≤ (n : ℝ) - 1 by linarith)]

private theorem studentBonferroni_normalSurvival_le {n : ℕ} (hn : 1 < n) {x : ℝ} (hx : 0 ≤ x) :
    normalSurvival (studentInverse n x) ≤
      Real.exp (4 * Real.exp (3 / 2) * (1 + x) ^ 4 / (n : ℝ)) * normalSurvival x := by
  have hMono : Antitone normalSurvival := fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)
  have hBound := (div_le_iff₀ (normalSurvival_pos _)).mp (normalSurvival_studentInverse_ratio_le hn hx)
  exact (hMono (min_le_right _ _)).trans (hBound.trans
    (mul_le_mul_of_nonneg_left (hMono (le_max_left _ _)) (Real.exp_nonneg _)))

private theorem studentBonferroni_hazard_tendsto_one {cutoff : ℕ → ℝ} {q : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hCutoff₀ : ∀ n, 0 ≤ cutoff n)
    (hCutoff : cutoff =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    Tendsto (fun n => Real.exp (4 * Real.exp (3 / 2) * (1 + cutoff n) ^ 4 / (n : ℝ))) atTop (𝓝 1) := by
  let D (n : ℕ) := 4 * Real.exp (3 / 2) * (1 + cutoff n) ^ 4 / (n : ℝ)
  have hq₀ : 0 < q := lt_trans (by norm_num) hq
  have hExp : (q - 2) / (2 * q) ≤ 1 / 6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hq₃]
  have hPow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hUpper := hPow.const_mul (64 * Real.exp (3 / 2))
  rw [mul_zero] at hUpper
  have hD : Tendsto D atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (by linarith only [hCutoff₀ n]) _)) (Nat.cast_nonneg _)) _ hUpper
    filter_upwards [eventually_ge_atTop (1 : ℕ), hCutoff.tendsto_div_nhds_zero.eventually_le_const zero_lt_one]
      with n hn hSmall
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
    have hCutoff : cutoff n ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mp hSmall
      rw [one_mul] at h
      exact h.trans (Real.rpow_le_rpow_of_exponent_le hn₁ hExp)
    have hBound : 1 + cutoff n ≤ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      linarith only [hCutoff, Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    calc
      D n ≤ 4 * Real.exp (3 / 2) * (2 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 4 / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith only [hCutoff₀ n]) hBound 4) (by positivity)) hn₀.le
      _ = (64 * Real.exp (3 / 2)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hn₀.le,
          show (1 / 6 : ℝ) * ((4 : ℕ) : ℝ) = 2 / 3 by norm_num]
        rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub hn₀, Real.rpow_one]
        ring
  simpa only [D, Function.comp_apply, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hD

private theorem studentBonferroni_norm_fin_one (z : Vector 1) : ‖z‖ = |z 0| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j
    rw [Fin.eq_zero j, Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm z 0

private theorem studentBonferroni_scalarGaussian_absolute_le (A : Matrix (Fin 1) (Fin 1) ℝ)
    (hUnit : ∀ j, (A * A.transpose) j j = 1) (x : ℝ) :
    maximumExit .absolute (gaussianLaw A) id x ≤ 2 * normalSurvival x := by
  rw [maximumExit_eq_tail .absolute Nat.one_pos]
  have hEvent : {z : Vector 1 | x < MaximumKind.absolute.value Nat.one_pos (id z)} =
      {z : Vector 1 | x < z 0} ∪ {z : Vector 1 | x < -z 0} := by
    ext z
    change x < ‖z‖ ↔ x < z 0 ∨ x < -z 0
    rw [studentBonferroni_norm_fin_one, abs_eq_max_neg, lt_max_iff]
  rw [hEvent]
  have hPlus : (gaussianLaw A).real {z : Vector 1 | x < z 0} = normalSurvival x := by
    simpa only [envelopeSignedCoordinates, Fin.append_left, normalSurvival] using
      envelopeSigned_gaussian_marginal_tail A hUnit x (Fin.castAdd 1 0)
  have hMinus : (gaussianLaw A).real {z : Vector 1 | x < -z 0} = normalSurvival x := by
    simpa only [envelopeSignedCoordinates, Fin.append_right, Pi.neg_apply, normalSurvival] using
      envelopeSigned_gaussian_marginal_tail A hUnit x (Fin.natAdd 1 0)
  exact (measureReal_union_le _ _).trans_eq (by rw [hPlus, hMinus, two_mul])

/-- The marginal normal Bonferroni cutoff controls the maximal Student
score at relative size `1 + ε` in the scalar moderate-deviation range. -/
theorem eventually_student_bonferroni_penalty {d : ℕ → ℕ} {α cutoff : ℕ → ℝ} {q K ε : ℝ}
    (hq : 2 < q) (hq₃ : q ≤ 3) (hε : 0 < ε) (hCutoff₀ : ∀ n, 0 ≤ cutoff n)
    (hInput : ∀ᶠ n in atTop, 0 < d n ∧ normalSurvival (cutoff n) = α n / (2 * (d n : ℝ)))
    (hCutoff : cutoff =o[atTop] fun n => (n : ℝ) ^ ((q - 2) / (2 * q))) :
    ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector (d n)) (_h : Observations μ X),
        (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
        (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
        ∀ (m σ : Vector (d n)), (∀ j, 0 < σ j) →
          let Y := fun ω i j => σ j * X i ω j + m j
          μ.real {ω | ∃ j, (cutoff n : EReal) < columnStudent (fun i => Y ω i j) (m j) ∨
            columnStudent (fun i => Y ω i j) (m j) < - (cutoff n : EReal)} ≤ (1 + ε) * α n := by
  let δ := min (1 : ℝ) (ε / 3)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₃ : 3 * δ ≤ ε := by have h := min_le_right (1 : ℝ) (ε / 3); linarith only [h]
  have hBoth : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    nlinarith only [hδ₃, mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  have hCompare := eventually_heterogeneousSingleGap_maximum_relative.{u}
    (K := K) (c := 1) hq hq₃ zero_lt_one le_rfl hδ
    (fun n => mul_nonneg (by norm_num) (hCutoff₀ n)) (hCutoff.const_mul_left 2)
  have hHazard := (studentBonferroni_hazard_tendsto_one hq hq₃ hCutoff₀ hCutoff).eventually_le_const
    (show 1 < 1 + δ by linarith only [hδ])
  filter_upwards [hInput, eventually_gt_atTop (1 : ℕ), hCompare, hHazard]
    with n hnInput hn hCompare hHazard
  intro Ω _ μ _ X h hIntegrable hMoment m σ hσ Y
  obtain ⟨hd, hNominal⟩ := hnInput
  let t := studentInverse n (cutoff n)
  let E (j : Fin (d n)) : Set Ω := {ω | t < |selfNormalizedSum X ω j|}
  have hE : {ω | ∃ j, (cutoff n : EReal) < columnStudent (fun i => Y ω i j) (m j) ∨
      columnStudent (fun i => Y ω i j) (m j) < - (cutoff n : EReal)} = ⋃ j, E j := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    apply exists_congr
    intro j
    rw [← studentTransform_inverse hn (cutoff n),
      columnStudent_abs_cutoff_lt_iff hn _ _ _ (studentInverse_sq_le_sampleSize hn _),
      columnRatioAbout_affine_eq_selfNormalizedSum (by omega) X m σ ω j (hσ j)]
  have hGaussian : normalSurvival t ≤ (1 + δ) * normalSurvival (cutoff n) :=
    (studentBonferroni_normalSurvival_le hn (hCutoff₀ n)).trans
      (mul_le_mul_of_nonneg_right hHazard (normalSurvival_pos _).le)
  have hBound (j : Fin (d n)) : μ.real (E j) ≤ (1 + ε) * (2 * normalSurvival (cutoff n)) := by
    let select : Fin 1 → Fin (d n) := fun _ => j
    let Xj := netObservationArray select X
    let hj := h.netObservations Nat.one_pos select
    have hGap (a b : Fin 1) (hab : a ≠ b) : correlation μ Xj a b ≤ 1 - (1 : ℝ) :=
      (hab (Subsingleton.elim _ _)).elim
    have hInt (i : Fin n) (a : Fin 1) : Integrable (fun ω => |Xj i ω a| ^ q) μ :=
      hIntegrable i j
    have hMom (i : Fin n) (a : Fin 1) : (∫ ω, |Xj i ω a| ^ q ∂μ) ≤ K := hMoment i j
    have hUnit (a : Fin 1) : (hj.gaussianFactor * hj.gaussianFactor.transpose) a a = 1 := by
      rw [hj.gaussianFactor_covariance, hj.correlation_diagonal]
    let p := maximumExit .absolute hj.gaussianTarget id t
    have hp : 0 < p := (normalSurvival_pos t).trans_le
      (gaussianMaximumExit_ge_standardUpperTail Nat.one_pos .absolute hj.gaussianFactor hUnit (le_refl t))
    have hpBound : p ≤ 2 * normalSurvival t :=
      studentBonferroni_scalarGaussian_absolute_le hj.gaussianFactor hUnit t
    have h := hCompare 1 Ω μ Xj hj hGap hInt hMom .absolute t (studentInverse_le_double hn (hCutoff₀ n))
    have hSampling : maximumExit .absolute μ (selfNormalizedSum Xj) t ≤ (1 + δ) * p := by
      have hU := (abs_le.mp h).2
      apply (div_le_iff₀ hp).mp
      linarith only [hU]
    have hEvent : maximumExit .absolute μ (selfNormalizedSum Xj) t = μ.real (E j) := by
      rw [maximumExit_eq_tail .absolute Nat.one_pos, selfNormalizedSum_netObservationArray]
      congr 1
      ext ω
      change t < ‖netCoordinates select (selfNormalizedSum X ω)‖ ↔ t < |selfNormalizedSum X ω j|
      rw [studentBonferroni_norm_fin_one]
      rfl
    rw [hEvent] at hSampling
    calc
      _ ≤ (1 + δ) * (2 * normalSurvival t) := hSampling.trans
        (mul_le_mul_of_nonneg_left hpBound (by positivity))
      _ ≤ (1 + δ) * (2 * ((1 + δ) * normalSurvival (cutoff n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGaussian (by norm_num)) (by positivity)
      _ = ((1 + δ) * (1 + δ)) * (2 * normalSurvival (cutoff n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBoth (by have := normalSurvival_pos (cutoff n); positivity)
  rw [hE]
  calc
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin (d n), (1 + ε) * (2 * normalSurvival (cutoff n)) :=
      Finset.sum_le_sum (fun j _ => hBound j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNominal]
      field_simp [(Nat.cast_pos.mpr hd : 0 < (d n : ℝ)).ne']
      ring

end

end ModerateDeviations
