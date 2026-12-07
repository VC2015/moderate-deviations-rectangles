import ModerateDeviations.HeterogeneousGaussianBridgeGrid
import ModerateDeviations.HeterogeneousBridgeReverse

/-! The Gaussian bridge energy as a function of its terminal point. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators ENNReal

/-- The energy from one dyadic band, conditional on a terminal point. -/
def gaussianHighBandEndpointBandEnergy {d : ℕ} (K : Set (Vector d)) (k : ℕ) (x : Vector d) : ℝ≥0∞ :=
  let t := gaussianHighBandBridgeRemaining k
  ∫⁻ g, ENNReal.ofReal (t * ∑ j, (gaussianBridgeDrift
    ((1 - t) • x + Real.sqrt (t * (1 - t)) • g) t K j) ^ 2) ∂standardGaussian d

theorem measurable_gaussianHighBandEndpointBandEnergy {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) (k : ℕ) : Measurable (gaussianHighBandEndpointBandEnergy K k) := by
  let t := gaussianHighBandBridgeRemaining k
  let F (x : Vector d × Vector d) := (1 - t) • x.1 + Real.sqrt (t * (1 - t)) • x.2
  have hF : Measurable F := by dsimp only [F]; fun_prop
  exact ((measurable_gaussianBridgeDrift_energy t hK).comp hF).lintegral_prod_right'

/-- The conditional endpoint energy uses the ratio of a geometric bridge
step to the remaining time. -/
def gaussianHighBandEndpointEnergy {d : ℕ} (K : Set (Vector d)) (bands : Finset ℕ)
    (x : Vector d) : ℝ≥0∞ :=
  ENNReal.ofReal (3 / 4) * ∑ k ∈ bands, gaussianHighBandEndpointBandEnergy K k x

theorem measurable_gaussianHighBandEndpointEnergy {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) (bands : Finset ℕ) : Measurable (gaussianHighBandEndpointEnergy K bands) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_gaussianHighBandEndpointBandEnergy hK k)

theorem gaussianHighBandEndpointBandEnergy_ne_top {d : ℕ} {K : Set (Vector d)} {bands : Finset ℕ}
    {x : Vector d} (hE : gaussianHighBandEndpointEnergy K bands x ≠ ⊤) {k : ℕ} (hk : k ∈ bands) :
    gaussianHighBandEndpointBandEnergy K k x ≠ ⊤ := by
  have hSum : (∑ k ∈ bands, gaussianHighBandEndpointBandEnergy K k x) ≠ ⊤ := by
    intro h
    exact hE (ENNReal.mul_eq_top.mpr (Or.inl ⟨ENNReal.ofReal_ne_zero_iff.mpr (by norm_num), h⟩))
  exact ENNReal.sum_ne_top.mp hSum k hk

theorem gaussianHighBandEndpointEnergy_toReal_eq {d : ℕ} {K : Set (Vector d)} {bands : Finset ℕ}
    {x : Vector d} (hE : gaussianHighBandEndpointEnergy K bands x ≠ ⊤) :
    (gaussianHighBandEndpointEnergy K bands x).toReal =
      (3 / 4) * ∑ k ∈ bands, (gaussianHighBandEndpointBandEnergy K k x).toReal := by
  rw [gaussianHighBandEndpointEnergy, ENNReal.toReal_ofReal_mul _ _ (by norm_num),
    ENNReal.toReal_sum (fun k hk => gaussianHighBandEndpointBandEnergy_ne_top hE hk)]

private theorem gaussianHighBandEndpointBandEnergy_lintegral_eq {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) (hK₀ : standardGaussian d K ≠ 0) (k : ℕ) :
    (∫⁻ x, gaussianHighBandEndpointBandEnergy K k x ∂((standardGaussian d)[|K])) =
      ENNReal.ofReal (gaussianHighBandBridgeEnergy K k) := by
  let t := gaussianHighBandBridgeRemaining k
  let f (y : Vector d) := t * ∑ j, gaussianBridgeDrift y t K j ^ 2
  let μ := gaussianBridgeFirstPoint (0 : Vector d) (1 - t) t K
  have ht : 0 ≤ t := (gaussianHighBandBridgeRemaining_pos k).le
  have ht₁ : t ≤ 1 := (gaussianHighBandBridgeRemaining_le_eighth k).trans (by norm_num)
  have hI : Integrable f μ := (gaussianHighBandBridgeEnergy_integrable hK hK₀ k).const_mul t
  change (∫⁻ x, (∫⁻ g, ENNReal.ofReal (f ((1 - t) • x + Real.sqrt (t * (1 - t)) • g))
      ∂standardGaussian d) ∂((standardGaussian d)[|K])) = _
  rw [← gaussianBridge_firstPoint_lintegral_reverse ht ht₁ hK (fun y => ENNReal.ofReal (f y))
    (measurable_gaussianBridgeDrift_energy t hK), ← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun _ => mul_nonneg ht (Finset.sum_nonneg fun _ _ => sq_nonneg _)), integral_const_mul]
  rfl

/-- The terminal endpoint energy is integrable in the nonnegative sense
and has mean at most twice the terminal entropy. -/
theorem gaussianHighBandEndpointEnergy_lintegral_le {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) (hK₀ : standardGaussian d K ≠ 0) (bands : Finset ℕ) :
    let γ := standardGaussian d
    let p := (γ K).toReal
    (∫⁻ x in K, gaussianHighBandEndpointEnergy K bands x ∂γ) ≤
      ENNReal.ofReal (2 * p * Real.log (1 / p)) := by
  intro γ p
  have hR : γ.restrict K = γ K • (γ[|K]) := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hK₀ (measure_ne_top _ _), one_smul]
  have hN (k : ℕ) : 0 ≤ gaussianHighBandBridgeEnergy K k := mul_nonneg
    (gaussianHighBandBridgeRemaining_pos k).le
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBudget := gaussianHighBandBridgeEnergy_sum_le hK hK₀ bands
  have hP : 0 < p := ENNReal.toReal_pos hK₀ (measure_ne_top _ _)
  unfold gaussianHighBandEndpointEnergy
  rw [hR, lintegral_smul_measure, smul_eq_mul, lintegral_const_mul _
    (Finset.measurable_sum _ fun k _ => measurable_gaussianHighBandEndpointBandEnergy hK k),
    lintegral_finset_sum _ (fun k _ => measurable_gaussianHighBandEndpointBandEnergy hK k)]
  change γ K * (ENNReal.ofReal (3 / 4) * ∑ k ∈ bands,
    ∫⁻ x, gaussianHighBandEndpointBandEnergy K k x ∂(γ[|K])) ≤ _
  have hSum : (∑ k ∈ bands, ∫⁻ x, gaussianHighBandEndpointBandEnergy K k x ∂(γ[|K])) =
      ENNReal.ofReal (∑ k ∈ bands, gaussianHighBandBridgeEnergy K k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hN k]
    exact Finset.sum_congr rfl fun k _ => gaussianHighBandEndpointBandEnergy_lintegral_eq hK hK₀ k
  rw [hSum, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_toReal (measure_ne_top γ K),
    ← ENNReal.ofReal_mul hP.le]
  apply ENNReal.ofReal_le_ofReal
  have hEq : 2 * p * Real.log (1 / p) = p * (2 * -Real.log p) := by
    rw [one_div, Real.log_inv]
    ring
  rw [hEq]
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith only [hBudget]

/-- A real endpoint energy can be padded to have precisely the terminal
entropy mean. A nonnegative fallback can be used wherever the unpadded
nonnegative energy is infinite. -/
theorem gaussianHighBandEndpointEnergy_exists_exact_mean {d : ℕ} {K : Set (Vector d)}
    (hK : MeasurableSet K) (hK₀ : standardGaussian d K ≠ 0) (bands : Finset ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    let γ := standardGaussian d
    let p := (γ K).toReal
    ∃ v : Vector d → ℝ, IntegrableOn v K γ ∧ (∀ x, 0 ≤ v x) ∧
      (∫ x in K, v x ∂γ) = 2 * p * Real.log (1 / p) ∧
      (∀ x, gaussianHighBandEndpointEnergy K bands x ≠ ⊤ →
        (gaussianHighBandEndpointEnergy K bands x).toReal ≤ v x) ∧
      (∀ x, gaussianHighBandEndpointEnergy K bands x = ⊤ → B ≤ v x) := by
  intro γ p
  let q := 2 * p * Real.log (1 / p)
  let V := gaussianHighBandEndpointEnergy K bands
  let u (x : Vector d) := if V x = ⊤ then B else (V x).toReal
  let w := (q - ∫ x in K, u x ∂γ) / p
  have hP : 0 < p := ENNReal.toReal_pos hK₀ (measure_ne_top _ _)
  have hp₁ : p ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := γ) (s := K))
  have hq : 0 ≤ q := mul_nonneg (by positivity) (Real.log_nonneg ((le_div_iff₀ hP).mpr (by simpa)))
  have hV : Measurable V := measurable_gaussianHighBandEndpointEnergy hK bands
  have hLe : (∫⁻ x in K, V x ∂γ) ≤ ENNReal.ofReal q := gaussianHighBandEndpointEnergy_lintegral_le hK hK₀ bands
  have hFinite : ∀ᵐ x ∂γ.restrict K, V x < ⊤ := ae_lt_top hV (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe)
  have hEq : (fun x => ENNReal.ofReal ((V x).toReal)) =ᵐ[γ.restrict K] V :=
    hFinite.mono fun _ hx => ENNReal.ofReal_toReal hx.ne
  have hInt : IntegrableOn (fun x => (V x).toReal) K γ :=
    (lintegral_ofReal_ne_top_iff_integrable hV.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).mp (by
        rw [lintegral_congr_ae hEq]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe)
  have hu : IntegrableOn u K γ := hInt.congr (hFinite.mono fun _ hx => by simp [u, hx.ne])
  have huLe : (∫ x in K, u x ∂γ) ≤ q := by
    rw [integral_congr_ae (hFinite.mono (fun x hx => show u x = (V x).toReal by simp [u, hx.ne]))]
    apply (ENNReal.ofReal_le_ofReal_iff hq).mp
    rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
      lintegral_congr_ae hEq]
    exact hLe
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr huLe) hP.le
  refine ⟨fun x => u x + w, hu.add (integrable_const _), ?_, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (by unfold u; split <;> first | exact hB | exact ENNReal.toReal_nonneg) hw
  · rw [integral_add hu (integrable_const _), integral_const]
    change (∫ x in K, u x ∂γ) + ((γ.restrict K).real Set.univ) * w = _
    rw [measureReal_def, Measure.restrict_apply_univ]
    change (∫ x in K, u x ∂γ) + p * ((q - ∫ x in K, u x ∂γ) / p) = q
    field_simp [hP.ne']
  · intro x hx
    change V x ≠ ⊤ at hx
    simp only [u, hx, if_false]
    exact le_add_of_nonneg_right hw
  · intro x hx
    change V x = ⊤ at hx
    simp only [u, hx, if_true]
    exact le_add_of_nonneg_right hw

end ModerateDeviations
