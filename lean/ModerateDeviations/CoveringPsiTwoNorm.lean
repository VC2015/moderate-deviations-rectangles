import ModerateDeviations.CoveringComparison
import ModerateDeviations.OrliczAdditive

/-! Correspondence between the infimum definition of the ψ₂ norm and the covering certificates. -/

namespace ModerateDeviations

open Filter MeasureTheory RectangleCLT
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private theorem psiTwoEnergy_eq (K x : ℝ) : weibullEnergy K 2 x = (x / K) ^ 2 := by
  rw [weibullEnergy, Real.rpow_two, div_pow, sq_abs, div_pow]

/-- An admissible scale bounds the infimum-based Orlicz norm. -/
theorem OrliczMomentBound.orliczNorm_le {K γ : ℝ} (h : OrliczMomentBound μ X K γ) :
    orliczNorm μ X γ ≤ ENNReal.ofReal K := by
  have hK : K ∈ orliczScales μ X γ := ⟨h.scale_pos, h.integrable_exp, h.integral_exp_le⟩
  rw [orliczNorm, if_pos (show (orliczScales μ X γ).Nonempty from ⟨K, hK⟩)]
  exact ENNReal.ofReal_le_ofReal (csInf_le ⟨0, fun _ hs => hs.1.le⟩ hK)

/-- A positive finite ψ₂ norm attains the infimum of the admissible scales. -/
theorem orliczNorm_two_attained (hX : Measurable X) (hfinite : orliczNorm μ X 2 ≠ ∞)
    (hpositive : orliczNorm μ X 2 ≠ 0) :
    OrliczMomentBound μ X (orliczNorm μ X 2).toReal 2 := by
  let a := (orliczNorm μ X 2).toReal
  let s (i : ℕ) := a + 1 / ((i : ℝ) + 1)
  let f (b : ℝ) (ω : Ω) := Real.exp (weibullEnergy b 2 (X ω))
  let F (i : ℕ) (ω : Ω) := ENNReal.ofReal (f (s i) ω)
  have ha : 0 < a := ENNReal.toReal_pos hpositive hfinite
  have hs (i : ℕ) : a < s i := by
    exact lt_add_of_pos_right _ (by positivity)
  have hCert (i : ℕ) : OrliczMomentBound μ X (s i) 2 :=
    OrliczMomentBound.of_orliczNorm_le hX ha.le (hs i) (by norm_num)
      ((ENNReal.ofReal_toReal hfinite).symm.le)
  have hMeas (b : ℝ) : Measurable (f b) := by
    unfold f
    simp only [psiTwoEnergy_eq]
    exact Real.continuous_exp.measurable.comp ((hX.div_const b).pow_const 2)
  have hFMeas (i : ℕ) : Measurable (F i) := (hMeas (s i)).ennreal_ofReal
  have hMono : Monotone F := by
    intro i j hij ω
    have hden : s j ≤ s i := add_le_add_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hij) 1)) a
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold weibullEnergy
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (ha.trans (hs i)).le)
      (div_le_div_of_nonneg_left (abs_nonneg _) (ha.trans (hs j)) hden) (by norm_num)
  have hScaleLim : Tendsto s atTop (𝓝 a) := by
    simpa only [s, add_zero] using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hPoint (ω : Ω) : Tendsto (fun i => F i ω) atTop (𝓝 (ENNReal.ofReal (f a ω))) := by
    have hDiv : Tendsto (fun i => X ω / s i) atTop (𝓝 (X ω / a)) :=
      tendsto_const_nhds.div hScaleLim ha.ne'
    simpa only [F, f, psiTwoEnergy_eq, Function.comp_apply] using
      ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp (hDiv.pow 2))
  have hSup (ω : Ω) : (⨆ i, F i ω) = ENNReal.ofReal (f a ω) :=
    tendsto_nhds_unique (tendsto_atTop_iSup (fun i j hij => hMono hij ω)) (hPoint ω)
  have hFBound (i : ℕ) : (∫⁻ ω, F i ω ∂μ) ≤ 2 := by
    change (∫⁻ ω, ENNReal.ofReal (f (s i) ω) ∂μ) ≤ 2
    rw [← ofReal_integral_eq_lintegral_ofReal (hCert i).integrable_exp
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hCert i).integral_exp_le
  have hBound : (∫⁻ ω, ENNReal.ofReal (f a ω) ∂μ) ≤ 2 := by
    simp_rw [← hSup]
    rw [lintegral_iSup hFMeas hMono]
    exact iSup_le hFBound
  have hInt : Integrable (f a) μ := by
    refine ⟨(hMeas a).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [f, Real.norm_eq_abs, Real.abs_exp]
    exact hBound.trans_lt (by simp)
  refine ⟨hX, ha, hInt, (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => Real.exp_nonneg _)]
  simpa only [ENNReal.ofReal_ofNat] using hBound

private theorem OrliczMomentBound.square_integral_le_two {K : ℝ} (h : OrliczMomentBound μ X K 2) :
    Integrable (fun ω => X ω ^ 2) μ ∧ (∫ ω, X ω ^ 2 ∂μ) ≤ 2 * K ^ 2 := by
  let f (ω : Ω) := K ^ 2 * Real.exp (weibullEnergy K 2 (X ω))
  have hf : Integrable f μ := h.integrable_exp.const_mul _
  have hDom (ω : Ω) : X ω ^ 2 ≤ f ω := by
    have hh : (X ω / K) ^ 2 ≤ Real.exp ((X ω / K) ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ = K ^ 2 * (X ω / K) ^ 2 := by
        rw [div_pow]
        field_simp [h.scale_pos.ne']
      _ ≤ f ω := by
        unfold f
        rw [psiTwoEnergy_eq]
        exact mul_le_mul_of_nonneg_left hh (sq_nonneg K)
  have hInt : Integrable (fun ω => X ω ^ 2) μ := by
    apply hf.mono' (h.measurable.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hDom ω
  refine ⟨hInt, (integral_mono hInt hf hDom).trans ?_⟩
  unfold f
  rw [integral_const_mul, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h.integral_exp_le (sq_nonneg _)

/-- A zero ψ₂ norm gives an exactly vanishing variable almost surely. -/
theorem ae_zero_of_orliczNorm_two_eq_zero (hX : Measurable X) (hNorm : orliczNorm μ X 2 = 0) :
    X =ᵐ[μ] fun _ => 0 := by
  have hCert {s : ℝ} (hs : 0 < s) : OrliczMomentBound μ X s 2 :=
    OrliczMomentBound.of_orliczNorm_le hX (K := 0) le_rfl hs (by norm_num) (by simp [hNorm])
  have hInt := (hCert zero_lt_one).square_integral_le_two.1
  let q := ∫ ω, X ω ^ 2 ∂μ
  have hq₀ : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hq : q = 0 := by
    by_contra hne
    have hPos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hne)
    have hs : 0 < Real.sqrt q / 2 := div_pos (Real.sqrt_pos.mpr hPos) (by norm_num)
    have hh : q ≤ 2 * (Real.sqrt q / 2) ^ 2 := (hCert hs).square_integral_le_two.2
    rw [div_pow, Real.sq_sqrt hq₀] at hh
    linarith only [hh, hPos]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω)) hInt).mp hq]
    with ω hω using pow_eq_zero hω

variable [IsProbabilityMeasure μ]

/-- A variable that vanishes almost surely has ψ₂ norm zero. -/
theorem orliczNorm_two_eq_zero_of_ae_zero (hX : X =ᵐ[μ] fun _ => 0) : orliczNorm μ X 2 = 0 := by
  have hAdm {s : ℝ} (hs : 0 < s) : s ∈ orliczScales μ X 2 := by
    have he : (fun ω => Real.exp (weibullEnergy s 2 (X ω))) =ᵐ[μ] fun _ => 1 :=
      hX.mono fun ω hw => by
        change X ω = 0 at hw
        simp only [hw, psiTwoEnergy_eq, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), Real.exp_zero]
    refine ⟨hs, (integrable_const (1 : ℝ)).congr he.symm, ?_⟩
    rw [integral_congr_ae he]
    simp
  have hNe : (orliczScales μ X 2).Nonempty := ⟨1, hAdm zero_lt_one⟩
  have hLower : BddBelow (orliczScales μ X 2) := ⟨0, fun _ hs => hs.1.le⟩
  have hInf : sInf (orliczScales μ X 2) = 0 := by
    apply le_antisymm _ (le_csInf hNe (fun _ hs => hs.1.le))
    by_contra! hPos
    have hHalf : 0 < sInf (orliczScales μ X 2) / 2 := div_pos hPos (by norm_num)
    have hh := csInf_le hLower (hAdm hHalf)
    linarith only [hPos, hh]
  rw [orliczNorm, if_pos hNe, hInf, ENNReal.ofReal_zero]

section Covering

variable {n d : ℕ} {Y : Fin n → Ω → Vector d}

/-- The manuscript's quadratic mean of the individual ψ₂ norms of coordinate increments. -/
def CoveringPsiTwoNorm (h : Observations μ Y) (K : ℝ) : Prop :=
  ∀ j l : Fin d,
    ((∑ i : Fin n, (orliczNorm μ (fun ω => Y i ω j - Y i ω l) 2) ^ 2) / (n : ℝ≥0∞)) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (K * gaussianCoordinateDistance h.gaussianFactor j l)

private def CoveringPsiTwoSquaredNorm (h : Observations μ Y) (K : ℝ) : Prop :=
  ∀ j l : Fin d,
    (∑ i : Fin n, (orliczNorm μ (fun ω => Y i ω j - Y i ω l) 2) ^ 2) / (n : ℝ≥0∞) ≤
      ENNReal.ofReal ((K * gaussianCoordinateDistance h.gaussianFactor j l) ^ 2)

private theorem coe_coveringPsiTwo_average (hn : (n : ℝ≥0) ≠ 0) (s : Fin n → ℝ≥0) :
    (((∑ i, (s i) ^ 2) / (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      (∑ i, (s i : ℝ≥0∞) ^ 2) / (n : ℝ≥0∞) := by
  rw [ENNReal.coe_div hn, ENNReal.coe_finset_sum, ENNReal.coe_natCast]
  simp only [ENNReal.coe_pow]

private theorem coveringPsiTwo_iff_squared_orliczNorm (h : Observations μ Y) (K : ℝ) :
    CoveringPsiTwo h K ↔ CoveringPsiTwoSquaredNorm h K := by
  have hn : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr ((by decide : 0 < 2).trans_le h.sampleSize).ne'
  constructor
  · intro hΨ j l
    obtain ⟨s, hs, hBudget⟩ := hΨ j l
    have hNorm (i : Fin n) : orliczNorm μ (fun ω => Y i ω j - Y i ω l) 2 ≤ (s i : ℝ≥0∞) := by
      rcases hs i with hCert | hZero
      · simpa only [ENNReal.ofReal_coe_nnreal] using hCert.orliczNorm_le
      · rw [orliczNorm_two_eq_zero_of_ae_zero hZero]
        exact zero_le _
    have hSum : (∑ i, (orliczNorm μ (fun ω => Y i ω j - Y i ω l) 2) ^ 2) ≤
        ∑ i, (s i : ℝ≥0∞) ^ 2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left' (hNorm i) 2
    refine (ENNReal.div_le_div_right hSum _).trans ?_
    rw [← coe_coveringPsiTwo_average hn s]
    exact ENNReal.coe_le_coe.mpr hBudget
  · intro hΨ j l
    let ν (i : Fin n) := orliczNorm μ (fun ω => Y i ω j - Y i ω l) 2
    have hBudget : (∑ i, ν i ^ 2) / (n : ℝ≥0∞) ≤
        ENNReal.ofReal ((K * gaussianCoordinateDistance h.gaussianFactor j l) ^ 2) := hΨ j l
    have hSum : (∑ i, ν i ^ 2) ≠ ∞ := by
      intro hTop
      rw [hTop, ENNReal.top_div_of_ne_top (by simp)] at hBudget
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hBudget
    have hFinite (i : Fin n) : ν i ≠ ∞ := by
      have hTerm := ENNReal.sum_ne_top.mp hSum i (Finset.mem_univ i)
      intro hTop
      rw [hTop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hTerm
      exact hTerm rfl
    let s (i : Fin n) := (ν i).toNNReal
    refine ⟨s, ?_, ?_⟩
    · intro i
      have hMeas : Measurable (fun ω => Y i ω j - Y i ω l) :=
        ((measurable_pi_apply j).comp (h.measurable i)).sub
          ((measurable_pi_apply l).comp (h.measurable i))
      by_cases hZero : ν i = 0
      · exact Or.inr (ae_zero_of_orliczNorm_two_eq_zero hMeas hZero)
      · exact Or.inl (orliczNorm_two_attained hMeas (hFinite i) hZero)
    · apply ENNReal.coe_le_coe.mp
      rw [coe_coveringPsiTwo_average hn s]
      have hScale (i : Fin n) : (s i : ℝ≥0∞) = ν i := ENNReal.coe_toNNReal (hFinite i)
      simpa only [hScale] using hBudget

/-- The covering certificate is equivalent to the original ψ₂ norm assumption. -/
theorem coveringPsiTwo_iff_orliczNorm (h : Observations μ Y) {K : ℝ} (hK : 0 ≤ K) :
    CoveringPsiTwo h K ↔ CoveringPsiTwoNorm h K := by
  rw [coveringPsiTwo_iff_squared_orliczNorm]
  unfold CoveringPsiTwoSquaredNorm CoveringPsiTwoNorm
  apply forall_congr' fun j => forall_congr' fun l => ?_
  have hNonneg : 0 ≤ K * gaussianCoordinateDistance h.gaussianFactor j l :=
    mul_nonneg hK (norm_nonneg _)
  rw [ENNReal.ofReal_pow hNonneg]
  rw [← ENNReal.rpow_le_rpow_iff (show 0 < (1 / 2 : ℝ) by norm_num)]
  rw [← ENNReal.rpow_two (ENNReal.ofReal (K * gaussianCoordinateDistance h.gaussianFactor j l)),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

end Covering

end

end ModerateDeviations
