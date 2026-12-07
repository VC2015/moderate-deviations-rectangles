import ModerateDeviations.TransitionAntipodalSampleRemainder

/-! Averaging the conditional remainder for the actual antipodal sample law. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4 Filter
open scoped ENNReal Topology

noncomputable section

private theorem antipodalConditionalSampleTail_integral_sampleLaw {n : ℕ}
    (p : ℝ≥0∞) (hp : p ≤ 1) (a x : ℝ) :
    (∫ s : Fin n → ActivationRowState n,
      antipodalConditionalSampleTail (m := n) p a x (fun i => (s i).1)
        ∂activationSampleLaw n n p hp) =
    (activationSampleLaw n n p hp).real {s | x < ‖selfNormalizedSum (antipodalSampleRows p a) s‖} := by
  let μ := activationSampleLaw n n p hp
  let ν := copyMeasure n (PMF.bernoulli p hp).toMeasure
  let η := copyMeasure n (activationPatternLaw (n + 1))
  let split := fun s : Fin n → ActivationRowState n => (fun i => (s i).1, fun i => (s i).2)
  let F := antipodalConditionalSampleTail (n := n) (m := n) p a x
  have hMap : μ.map split = ν.prod η :=
    (measurePreserving_arrowProdEquivProdArrow Bool (Fin (n + 1) → Bool) (Fin n)
      (fun _ => (PMF.bernoulli p hp).toMeasure) (fun _ => activationPatternLaw (n + 1))).map_eq
  change (∫ s, (F ∘ Prod.fst) (split s) ∂μ) = _
  rw [← integral_map (measurable_of_finite split).aemeasurable
    (measurable_of_finite (F ∘ Prod.fst)).aestronglyMeasurable, hMap]
  simp only [Function.comp_apply, integral_fun_fst, measureReal_univ_eq_one, one_smul]
  exact (antipodalSample_absoluteTail_eq_integral p hp a x).symm

/-- Integrating the conditional approximation keeps the first-order exact
centered count and retains the exceptional mass and centered moment. -/
theorem antipodalPrintedSampleTail_average_remainder {n : ℕ} (hn : 0 < n) {q ν x : ℝ}
    (hq : 0 < q) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1) (hx : 0 ≤ x)
    {u b e L : ℝ} (he : 0 ≤ e) (hu : u < x) (hub : x + u ≤ b) (hb : 0 ≤ b)
    (hSmall : moderateTailSmallConstant * ((1 / Real.sqrt n) * (1 + b)) ≤ 1)
    (hCalib : rademacherRelativeTailError n b ≤ 1)
    (hLocal : ∀ y : ℝ, |y - x| ≤ u →
      |antipodalGaussianBaseTailFormula n y - antipodalGaussianBaseTailFormula n x -
        (x - y) * antipodalGaussianBaseDensity n x| ≤ e * (|x - y| * |antipodalGaussianBaseDensity n x|))
    (hTail : ∀ y : ℝ, |y - x| ≤ u → 0 < antipodalGaussianBaseTailFormula n y ∧
      antipodalGaussianBaseTailFormula n y ≤ 2 * antipodalGaussianBaseTailFormula n x) :
    let p := antipodalActivationProbability n ν
    let μ := activationSampleLaw n n p (antipodalActivationProbability_le_one hn hν₁)
    let h := antipodalShiftScale n q
    let P := antipodalGaussianBaseTailFormula n x
    let D := antipodalGaussianBaseDensity n x
    let E : Set (Fin n → ActivationRowState n) := {s | L < (activationSampleCount s : ℝ)}
    3 * h ^ 2 * (L + ν) < 1 → (h + x * (3 * h ^ 2)) * (L + ν) ≤ u →
      |antipodalPrintedSampleTail n q ν hν₁ x - P - D * h * (2 * ν * (1 - ν / (n : ℝ)) ^ n)| ≤
        |D| * (e * h * (2 * ν) + (1 + e) * x * (3 * h ^ 2) * (2 * ν)) +
          (Real.exp 1 * rademacherRelativeTailError n b) * (2 * P) + μ.real E +
        |D| * h * (∫ s in E, |(activationSampleCount s : ℝ) - ν| ∂μ) := by
  intro p μ h P D E hDen hRad
  let a := antipodalAmplitude n q
  let A := 2 * ν * (1 - ν / (n : ℝ)) ^ n
  let N (s : Fin n → ActivationRowState n) : ℝ := (activationSampleCount s : ℝ)
  let C (s : Fin n → ActivationRowState n) := antipodalConditionalSampleTail (m := n) p a x (fun i => (s i).1)
  let f (s : Fin n → ActivationRowState n) := C s - P - D * h * |N s - ν|
  let err := Real.exp 1 * rademacherRelativeTailError n b
  let g (s : Fin n → ActivationRowState n) :=
    |D| * (e * h * |N s - ν| + (1 + e) * x * (3 * h ^ 2) * (N s + ν)) + err * (2 * P)
  let w (s : Fin n → ActivationRowState n) := 1 + |D| * h * |N s - ν|
  have hh : 0 < h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hA : 1 ≤ a := antipodalAmplitude_ge_one hn hq
  have hMean : (n : ℝ) * p.toReal = ν := by
    unfold p
    rw [antipodalActivationProbability_toReal n hν]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hP : 0 ≤ P ∧ P ≤ 1 := by
    unfold P
    rw [← antipodalGaussianBaseTail_eq n hx]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hI : ∫ s, |N s - ν| ∂μ = A := by
    have hh := antipodalCenteredCount_integral_abs (m := n) p (antipodalActivationProbability_le_one hn hν₁) hν hν₁ hMean
    have hpEq : p.toReal = ν / (n : ℝ) := antipodalActivationProbability_toReal n hν
    rwa [hpEq] at hh
  have hIC : ∫ s, C s ∂μ = antipodalPrintedSampleTail n q ν hν₁ x :=
    antipodalConditionalSampleTail_integral_sampleLaw p (antipodalActivationProbability_le_one hn hν₁) a x
  have hN : ∫ s, N s + ν ∂μ = 2 * ν := by
    change (∫ s, N s + ν ∂activationSampleLaw n n p _) = _
    rw [integral_add Integrable.of_finite (integrable_const _), activationSampleCount_mean,
      hMean, integral_const, measureReal_univ_eq_one, one_smul]
    ring
  have hA₁ : A ≤ 2 * ν := by
    have hDen₀ : 0 ≤ ν / (n : ℝ) := div_nonneg hν (Nat.cast_nonneg _)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hDen₁ : ν / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).2 (hν₁.trans hn₁)
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr hDen₁) (sub_le_self _ hDen₀))
  have hShift : a / Real.sqrt (n : ℝ) = h := (antipodalShiftScale_eq hn q).symm
  have hAmplitude : a ^ 2 / (n : ℝ) = h ^ 2 := by
    rw [← hShift, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hg (s : Fin n → ActivationRowState n) : 0 ≤ g s := by
    unfold g err rademacherRelativeTailError
    have hConst := moderateTailRemainderConstant_bounds.1.le
    have hCount : 0 ≤ N s := Nat.cast_nonneg _
    have hP₀ := hP.1
    positivity
  have hPt (s : Fin n → ActivationRowState n) : |f s| ≤ g s + E.indicator w s := by
    by_cases hs : s ∈ E
    · rw [Set.indicator_of_mem hs]
      have hC₀ : 0 ≤ C s := measureReal_nonneg
      have hC₁ : C s ≤ 1 := measureReal_le_one
      have hPdiff : |C s - P| ≤ 1 := abs_le.mpr ⟨by linarith [hP.2], by linarith [hP.1]⟩
      calc
        _ ≤ |C s - P| + abs (D * h * |N s - ν|) := abs_sub _ _
        _ ≤ 1 + |D| * h * |N s - ν| := by
          simp only [abs_mul, abs_of_pos hh, abs_abs]
          exact add_le_add_right hPdiff _
        _ ≤ _ := le_add_of_nonneg_left (hg s)
    · rw [Set.indicator_of_not_mem hs, add_zero]
      have hk : N s ≤ L := le_of_not_gt hs
      have hδ : 3 * h ^ 2 * (N s + ν) < 1 :=
        (mul_le_mul_of_nonneg_left (add_le_add_right hk _) (by positivity)).trans_lt hDen
      have hK : |N s - ν| ≤ N s + ν := by
        have hN₀ : 0 ≤ N s := Nat.cast_nonneg _
        simpa only [abs_of_nonneg hN₀, abs_of_nonneg hν] using abs_sub (N s) ν
      have ho : h * |N s - ν| + x * (3 * h ^ 2 * (N s + ν)) ≤ u := by
        calc
          _ ≤ h * (N s + ν) + x * (3 * h ^ 2 * (N s + ν)) := by gcongr
          _ = (h + x * (3 * h ^ 2)) * (N s + ν) := by ring
          _ ≤ (h + x * (3 * h ^ 2)) * (L + ν) := by gcongr
          _ ≤ _ := hRad
      have hr := antipodalConditionalSampleTail_remainder hn p (antipodalActivationProbability_le_one hn hν₁)
        hA hx (fun i => (s i).1) he hSmall hCalib hLocal hTail
      dsimp only at hr
      have hCount : (((Finset.univ.filter fun i => (s i).1 = true).card : ℕ) : ℝ) = N s := rfl
      simp only [hCount, hMean, hShift, hAmplitude] at hr
      have hR := hr hδ ho hu hub
      change |C s - (P + D * (h * |N s - ν|))| ≤ _ at hR
      convert hR using 1
      · unfold f
        congr 1
        ring
      · unfold g err P D
        ring
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hInt := integral_mono (Integrable.of_finite : Integrable (fun s => |f s|) μ)
    (Integrable.of_finite : Integrable (fun s => g s + E.indicator w s) μ) hPt
  have hf : (∫ s, f s ∂μ) = antipodalPrintedSampleTail n q ν hν₁ x - P - D * h * A := by
    unfold f
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite (integrable_const _), hIC, integral_const,
      measureReal_univ_eq_one, one_smul, integral_const_mul, hI]
  have hgI : (∫ s, g s ∂μ) ≤
      |D| * (e * h * (2 * ν) + (1 + e) * x * (3 * h ^ 2) * (2 * ν)) + err * (2 * P) := by
    unfold g
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const,
      measureReal_univ_eq_one, one_smul, integral_const_mul,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul, hI, hN]
    gcongr
  have hw : (∫ s, E.indicator w s ∂μ) = μ.real E + |D| * h * (∫ s in E, |N s - ν| ∂μ) := by
    unfold w
    rw [integral_indicator hE, integral_add (integrable_const _) Integrable.of_finite,
      setIntegral_const, smul_eq_mul, mul_one, integral_const_mul]
  have hFin := (abs_integral_le_integral_abs (μ := μ) (f := f)).trans hInt
  rw [hf, integral_add Integrable.of_finite Integrable.of_finite, hw] at hFin
  have hAdd := add_le_add_right hgI (μ.real E + |D| * h * (∫ s in E, |N s - ν| ∂μ))
  exact hFin.trans (by simpa only [add_assoc] using hAdd)

end

end ModerateDeviations
