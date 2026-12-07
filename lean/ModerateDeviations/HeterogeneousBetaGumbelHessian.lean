import ModerateDeviations.HeterogeneousBetaGumbelMaximum
import ModerateDeviations.HeterogeneousBetaJitterThird
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! The Gumbel expectation preserves the beta-jittered mixed second derivative bound. -/

noncomputable section

namespace ModerateDeviations

open MeasureTheory Filter Set
open scoped BigOperators Topology

private theorem measurable_deriv_parameter {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (x : ℝ) (hMeas : ∀ t, Measurable (F t))
    (hDiff : ∀ g, DifferentiableAt ℝ (fun t => F t g) x) :
    Measurable (fun g => deriv (fun t => F t g) x) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
      change 0 < a n
      dsimp [a]
      positivity⟩
  refine measurable_of_tendsto_metrizable
    (f := fun n g => (a n)⁻¹ * (F (x + a n) g - F x g))
    (fun n => measurable_const.mul ((hMeas _).sub (hMeas _))) ?_
  refine tendsto_pi_nhds.mpr fun g => ?_
  simpa only [Function.comp_def, smul_eq_mul] using
    (hDiff g).hasDerivAt.tendsto_slope_zero_right.comp ha

private theorem hasDerivAt_integral_of_uniform_deriv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℝ → Ω → ℝ) (x B : ℝ)
    (hMeas : ∀ t, Measurable (F t)) (hInt : Integrable (F x) μ)
    (hDiff : ∀ t g, DifferentiableAt ℝ (fun r => F r g) t)
    (hBound : ∀ t g, ‖deriv (fun r => F r g) t‖ ≤ B) :
    Integrable (fun g => deriv (fun r => F r g) x) μ ∧
      HasDerivAt (fun t => ∫ g, F t g ∂μ) (∫ g, deriv (fun r => F r g) x ∂μ) x :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (ε := 1)
    (bound := fun _ => B) (by norm_num) (Eventually.of_forall fun t => (hMeas t).aestronglyMeasurable)
    hInt (measurable_deriv_parameter F x hMeas (hDiff x)).aestronglyMeasurable
    (ae_of_all _ fun g t _ => hBound t g) (integrable_const _)
    (ae_of_all _ fun g t _ => (hDiff t g).hasDerivAt)

private theorem finiteMaximum_add_lipschitz {C : Type*} [Fintype C] [Nonempty C]
    (z w b : C → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty (fun i => z i + b i)) ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i => w i + b i)) + ‖z - w‖ := by
  apply Finset.sup'_le Finset.univ_nonempty
  intro i hi
  have hzw : z i - w i ≤ ‖z - w‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z - w) i)
  have hw := Finset.le_sup' (fun i => w i + b i) hi
  linarith only [hzw, hw]

/-- The beta-jittered maximum is Lipschitz in the sup norm. -/
theorem betaJitteredMaximum_lipschitz {C : Type*} [Fintype C] [Nonempty C]
    {s : ℝ} (hs : 0 ≤ s) : LipschitzWith 1 (fun z : C → ℝ => betaJitteredMaximum z s) := by
  have h (z w : C → ℝ) : betaJitteredMaximum z s ≤ betaJitteredMaximum w s + ‖z-w‖ := by
    have hz := integrable_betaJitteredMaximumValue z hs
    have hw := integrable_betaJitteredMaximumValue w hs
    have hM := integral_mono hz (hw.add (integrable_const ‖z-w‖)) (fun u =>
      finiteMaximum_add_lipschitz z w (fun i => s * u i))
    calc
      betaJitteredMaximum z s ≤ ∫ x, betaJitteredMaximumValue w s x + ‖z-w‖ ∂smoothMaximumBetaProduct C := hM
      _ = betaJitteredMaximum w s + ‖z-w‖ := by
        rw [integral_add hw (integrable_const ‖z-w‖), integral_const, measureReal_univ_eq_one, one_smul]
        rfl
  refine lipschitzWith_iff_dist_le_mul.mpr fun z w => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h' := h w z
    rw [norm_sub_rev] at h'
    linarith only [h']
  · linarith only [h z w]

private theorem betaJitteredMaximum_line_differentiable {C : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] (z u : C → ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    DifferentiableAt ℝ (fun β => betaJitteredMaximum (fun i => z i + β * u i) s) t := by
  let z₀ (i : C) := z i + t * u i
  let m := Finset.univ.sup' Finset.univ_nonempty z₀
  let R := ‖u‖
  let a := m - R
  let b := m + s + R
  let ν := volume.restrict (Icc a b)
  let W (β : ℝ) (i : C) := z i + β * u i
  let T (x : ℝ) (i : C) := (x - z i) / s
  let U (i : C) := -u i / s
  let G (β x : ℝ) := ∏ i, smoothMaximumBetaCDF (T x i + β * U i)
  let D (β x : ℝ) := betaCDFProductFirst (fun i => T x i + β * U i) U
  have hT (i : C) : Measurable (fun x => T x i) := (measurable_id.sub_const _).div_const _
  have hG (β : ℝ) : Measurable (G β) :=
    Finset.measurable_prod _ fun i _ => measurable_betaCDF.comp ((hT i).add_const _)
  have hD (β : ℝ) : Measurable (D β) :=
    measurable_betaCDFProductFirst _ (fun i => (hT i).add_const _) U
  have hIG : Integrable (G t) ν := (integrable_const (1 : ℝ)).mono'
    (hG t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (smoothMaximumBetaCDF_mem_Icc _).1)]
      exact Finset.prod_le_one (fun i _ => (smoothMaximumBetaCDF_mem_Icc _).1)
        (fun i _ => (smoothMaximumBetaCDF_mem_Icc _).2))
  have hGD : HasDerivAt (fun β => ∫ x, G β x ∂ν) (∫ x, D t x ∂ν) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (ε := 1)
      (bound := fun _ => 140 * ∑ i, |U i|) (by norm_num)
      (Eventually.of_forall fun β => (hG β).aestronglyMeasurable)
      hIG (hD t).aestronglyMeasurable
      (ae_of_all _ fun x β _ => by
        rw [Real.norm_eq_abs]
        exact betaCDFProductFirst_abs_le _ _)
      (integrable_const _) (ae_of_all _ fun x β _ => betaCDFProduct_line_hasDerivAt (T x) U β)).2
  have hEq : (fun β => betaJitteredMaximum (W β) s) =ᶠ[𝓝 t]
      fun β => b - ∫ x, G β x ∂ν := by
    have hSmall : ∀ᶠ β in 𝓝 t, |β - t| ≤ 1 :=
      have h : ∀ᶠ β in 𝓝 t, β ∈ Metric.ball t 1 := Metric.ball_mem_nhds t (by norm_num)
      h.mono fun β hβ => by
        rw [Metric.mem_ball, Real.dist_eq] at hβ
        exact hβ.le
    filter_upwards [hSmall] with β hβ
    have hCoord (i : C) : |W β i - z₀ i| ≤ R := by
      rw [show W β i - z₀ i = (β - t) * u i by dsimp [W, z₀]; ring, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hβ).trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i)
    let M := Finset.univ.sup' Finset.univ_nonempty (W β)
    have hLower : a ≤ M := by
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z₀
      have hM : W β i ≤ M := Finset.le_sup' (W β) hi
      change m - R ≤ M
      rw [show m = z₀ i from he]
      linarith only [hM, (abs_le.mp (hCoord i)).1]
    have hUpper : M + s ≤ b := by
      have hM : M ≤ m + R := Finset.sup'_le Finset.univ_nonempty (W β) (fun i hi => by
        have hi₀ : z₀ i ≤ m := Finset.le_sup' z₀ hi
        linarith only [hi₀, (abs_le.mp (hCoord i)).2])
      change M + s ≤ m + s + R
      linarith only [hM]
    rw [betaJitteredMaximum_eq_sub_integral_cdf (W β) hs hLower hUpper]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => Finset.prod_congr rfl fun i _ => by
      congr 1
      dsimp [T, U, W]
      ring)
  exact (((hasDerivAt_const t b).sub hGD).congr_of_eventuallyEq hEq).differentiableAt

private theorem norm_deriv_betaJitteredMaximum_line_le {C : Type*} [Fintype C] [Nonempty C]
    (z u : C → ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    ‖deriv (fun β => betaJitteredMaximum (fun i => z i + β * u i) s) t‖ ≤ ‖u‖ := by
  apply norm_deriv_le_of_lip' (norm_nonneg _)
  apply Eventually.of_forall
  intro β
  have h := (lipschitzWith_iff_dist_le_mul.mp (betaJitteredMaximum_lipschitz hs))
    (fun i => z i + β * u i) (fun i => z i + t * u i)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
  refine h.trans_eq ?_
  rw [show (fun i => z i + β * u i) - (fun i => z i + t * u i) = (β-t) • u by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring, norm_smul, mul_comm]

private theorem betaJitteredMaximum_mixedSecond_at_abs_le {C : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] (z u v : C → ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    let D (α : ℝ) := deriv (fun β => betaJitteredMaximum (fun i => z i + α * v i + β * u i) s) 0
    DifferentiableAt ℝ D t ∧ ‖deriv D t‖ ≤
      (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / s * (manyGroupL3 u * manyGroupL3 v) := by
  intro D
  let z₀ (i : C) := z i + t * v i
  let D₀ (α : ℝ) := deriv (fun β => betaJitteredMaximum (fun i => z₀ i + α * v i + β * u i) s) 0
  obtain ⟨L, hL, hBound⟩ := betaJitteredMaximum_mixedSecond_abs_le z₀ u v hs
  have hAt : HasDerivAt D₀ L (t - t) := by simpa only [sub_self] using hL
  have hId : HasDerivAt (fun α : ℝ => α - t) 1 t := (hasDerivAt_id t).sub_const t
  have hShift := HasDerivAt.comp (h := fun α : ℝ => α - t) t hAt hId
  have hEq : D₀ ∘ (fun α => α - t) = D := by
    funext α
    change deriv _ 0 = deriv _ 0
    congr 1
    funext β
    apply congrArg (fun z => betaJitteredMaximum z s)
    funext i
    dsimp [z₀]
    ring
  have hD : HasDerivAt D L t := by
    rw [← hEq]
    simpa only [id_eq, mul_one] using hShift
  exact ⟨hD.differentiableAt, by rw [hD.deriv, Real.norm_eq_abs]; exact hBound⟩

set_option maxHeartbeats 600000 in
private theorem manyGroupSmoothMaximum_mixedSecond_integral {C : Type*} [Fintype C] [Nonempty C]
    (z u v : C → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let τ := manyGroupSmoothMaximumScale C δ
    let D (α : ℝ) (g : C → ℝ) := deriv (fun β => betaJitteredMaximum
      (fun i => z i + α * v i + τ * g i + β * u i) (δ / 2)) 0
    let L := ∫ g, deriv (fun α => D α g) 0 ∂independentGumbelLaw C
    Integrable (fun g => deriv (fun α => D α g) 0) (independentGumbelLaw C) ∧
    HasDerivAt (fun α => deriv (fun β =>
      manyGroupSmoothMaximum δ (fun i => z i + α * v i + β * u i)) 0) L 0 ∧
    |L| ≤ (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / (δ / 2) *
      (manyGroupL3 u * manyGroupL3 v) := by
  classical
  dsimp only
  let ν := independentGumbelLaw C
  let τ := manyGroupSmoothMaximumScale C δ
  let s := δ / 2
  let B := (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / s * (manyGroupL3 u * manyGroupL3 v)
  let K := τ * (∫ g : ℝ, g ∂standardGumbelLaw)
  let W (α β : ℝ) (i : C) := z i + α * v i + β * u i
  let Z (α : ℝ) (g : C → ℝ) (i : C) := z i + α * v i + τ * g i
  let F (α β : ℝ) (g : C → ℝ) := betaJitteredMaximum (fun i => Z α g i + β * u i) s
  let D (α : ℝ) (g : C → ℝ) := deriv (fun β => F α β g) 0
  have hs : 0 < s := by dsimp [s]; positivity
  have hFComm (α β : ℝ) (g : C → ℝ) :
      F α β g = betaJitteredMaximum (fun i => W α β i + τ * g i) s := by
    unfold F
    congr 1
    funext i
    dsimp [W, Z]
    ring
  have hFMeas (α β : ℝ) : Measurable (F α β) := by
    have hC : Continuous (fun g : C → ℝ => fun i => Z α g i + β * u i) := by
      dsimp [Z]
      fun_prop
    exact ((betaJitteredMaximum_lipschitz hs.le).continuous.comp hC).measurable
  have hDiff (α β : ℝ) (g : C → ℝ) : DifferentiableAt ℝ (fun r => F α r g) β :=
    betaJitteredMaximum_line_differentiable (Z α g) u hs β
  have hInner (α : ℝ) : Integrable (D α) ν ∧
      deriv (fun β => manyGroupSmoothMaximum δ (W α β)) 0 = ∫ g, D α g ∂ν := by
    have hFInt : Integrable (F α 0) ν := by
      simpa only [F, Z, zero_mul, add_zero] using
        integrable_betaJitteredMaximum_gumbel hδ (fun i => z i + α * v i)
    have h := hasDerivAt_integral_of_uniform_deriv ν (F α) 0 ‖u‖ (hFMeas α) hFInt (hDiff α)
      (fun β g => norm_deriv_betaJitteredMaximum_line_le (Z α g) u hs.le β)
    refine ⟨h.1, ?_⟩
    have hFun : (fun β => manyGroupSmoothMaximum δ (W α β)) = fun β => (∫ g, F α β g ∂ν) - K := by
      funext β
      rw [show (fun g => F α β g) = fun g => betaJitteredMaximum (fun i => W α β i + τ * g i) s
        from funext (hFComm α β)]
      exact eq_sub_of_add_eq (manyGroupSmoothMaximum_add_gumbel_mean_eq hδ (W α β))
    rw [hFun]
    exact (h.2.sub_const K).deriv
  have hDMeas (α : ℝ) : Measurable (D α) := measurable_deriv_parameter (F α) 0 (hFMeas α) (hDiff α 0)
  have hD (α : ℝ) (g : C → ℝ) :
      DifferentiableAt ℝ (fun t => D t g) α ∧ ‖deriv (fun t => D t g) α‖ ≤ B := by
    have hFun : (fun t => D t g) = fun t => deriv (fun β =>
      betaJitteredMaximum (fun i => (z i + τ * g i) + t * v i + β * u i) s) 0 := by
      funext t
      change deriv _ 0 = deriv _ 0
      congr 1
      funext β
      unfold F
      apply congrArg (fun z => betaJitteredMaximum z s)
      funext i
      dsimp [Z]
      ring
    rw [hFun]
    exact betaJitteredMaximum_mixedSecond_at_abs_le (fun i => z i + τ * g i) u v hs α
  have h := hasDerivAt_integral_of_uniform_deriv ν D 0 B hDMeas (hInner 0).1
    (fun α g => (hD α g).1) (fun α g => (hD α g).2)
  refine ⟨h.1, ?_, ?_⟩
  · change HasDerivAt (fun α => deriv (fun β => manyGroupSmoothMaximum δ (W α β)) 0) _ 0
    simp_rw [fun α => (hInner α).2]
    exact h.2
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
        integral_mono h.1.norm (integrable_const B) (fun g => (hD 0 g).2))

/-- The many-group smooth maximum satisfies the dimension-independent mixed
second derivative estimate of its beta-jittered representation. -/
theorem manyGroupSmoothMaximum_mixedSecond_abs_le {C : Type*} [Fintype C] [Nonempty C]
    (z u v : C → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, HasDerivAt (fun α => deriv (fun β =>
      manyGroupSmoothMaximum δ (fun i => z i + α * v i + β * u i)) 0) L 0 ∧
      |L| ≤ (2 * Real.exp 1 * 420 + 2 * Real.exp 2 * 140 ^ 2) / (δ / 2) *
        (manyGroupL3 u * manyGroupL3 v) :=
  ⟨_, (manyGroupSmoothMaximum_mixedSecond_integral z u v hδ).2⟩

private theorem betaJitteredMaximum_mixedThird_at_abs_le {C : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] (z u v w : C → ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    let E (γ : ℝ) := deriv (fun α => deriv (fun β => betaJitteredMaximum
      (fun i => z i + γ * w i + α * v i + β * u i) s) 0) 0
    DifferentiableAt ℝ E t ∧ ‖deriv E t‖ ≤
      betaCDFProductThirdConstant / s ^ 2 * (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w) := by
  intro E
  let z₀ (i : C) := z i + t * w i
  let E₀ (γ : ℝ) := deriv (fun α => deriv (fun β => betaJitteredMaximum
    (fun i => z₀ i + γ * w i + α * v i + β * u i) s) 0) 0
  obtain ⟨L, hL, hBound⟩ := betaJitteredMaximum_mixedThird_abs_le z₀ u v w hs
  have hAt : HasDerivAt E₀ L (t - t) := by simpa only [sub_self] using hL
  have hId : HasDerivAt (fun γ : ℝ => γ - t) 1 t := (hasDerivAt_id t).sub_const t
  have hShift := HasDerivAt.comp (h := fun γ : ℝ => γ - t) t hAt hId
  have hEq : E₀ ∘ (fun γ => γ - t) = E := by
    funext γ
    change deriv _ 0 = deriv _ 0
    congr 1
    funext α
    congr 1
    funext β
    apply congrArg (fun z => betaJitteredMaximum z s)
    funext i
    dsimp [z₀]
    ring
  have hE : HasDerivAt E L t := by
    rw [← hEq]
    simpa only [id_eq, mul_one] using hShift
  exact ⟨hE.differentiableAt, by rw [hE.deriv, Real.norm_eq_abs]; exact hBound⟩

set_option maxHeartbeats 1000000 in
/-- The actual mixed third derivative of the many-group smooth maximum has
the dimension-independent bound obtained from beta jittering. -/
theorem manyGroupSmoothMaximum_mixedThird_abs_le {C : Type*} [Fintype C] [Nonempty C]
    (z u v w : C → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, HasDerivAt (fun γ => deriv (fun α => deriv (fun β =>
      manyGroupSmoothMaximum δ (fun i => z i + γ * w i + α * v i + β * u i)) 0) 0) L 0 ∧
      |L| ≤ betaCDFProductThirdConstant / (δ / 2) ^ 2 *
        (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w) := by
  classical
  let ν := independentGumbelLaw C
  let τ := manyGroupSmoothMaximumScale C δ
  let s := δ / 2
  let B := betaCDFProductThirdConstant / s ^ 2 * (manyGroupL3 u * manyGroupL3 v * manyGroupL3 w)
  let Z (γ : ℝ) (g : C → ℝ) (i : C) := z i + γ * w i + τ * g i
  let F (γ α β : ℝ) (g : C → ℝ) := betaJitteredMaximum (fun i => Z γ g i + α * v i + β * u i) s
  let D (γ α : ℝ) (g : C → ℝ) := deriv (fun β => F γ α β g) 0
  let E (γ : ℝ) (g : C → ℝ) := deriv (fun α => D γ α g) 0
  have hs : 0 < s := by dsimp [s]; positivity
  have hFMeas (γ α β : ℝ) : Measurable (F γ α β) := by
    have hC : Continuous (fun g : C → ℝ => fun i => Z γ g i + α * v i + β * u i) := by
      dsimp [Z]
      fun_prop
    exact ((betaJitteredMaximum_lipschitz hs.le).continuous.comp hC).measurable
  have hDMeas (γ α : ℝ) : Measurable (D γ α) :=
    measurable_deriv_parameter (F γ α) 0 (hFMeas γ α) (fun g =>
      betaJitteredMaximum_line_differentiable (fun i => Z γ g i + α * v i) u hs 0)
  have hEMeas (γ : ℝ) : Measurable (E γ) :=
    measurable_deriv_parameter (D γ) 0 (hDMeas γ) (fun g =>
      (betaJitteredMaximum_mixedSecond_at_abs_le (Z γ g) u v hs 0).1)
  have hE (γ : ℝ) :
      Integrable (E γ) ν ∧
      deriv (fun α => deriv (fun β => manyGroupSmoothMaximum δ
        (fun i => z i + γ * w i + α * v i + β * u i)) 0) 0 = ∫ g, E γ g ∂ν := by
    have h := manyGroupSmoothMaximum_mixedSecond_integral (fun i => z i + γ * w i) u v hδ
    dsimp only at h
    have hEq : E γ = fun g => deriv (fun α => deriv (fun β => betaJitteredMaximum
        (fun i => z i + γ * w i + α * v i + τ * g i + β * u i) s) 0) 0 := by
      funext g
      change deriv _ 0 = deriv _ 0
      apply congrArg (fun f : ℝ → ℝ => deriv f 0)
      funext α
      change deriv _ 0 = deriv _ 0
      apply congrArg (fun f : ℝ → ℝ => deriv f 0)
      funext β
      unfold F
      apply congrArg (fun z => betaJitteredMaximum z s)
      funext i
      dsimp [Z]
      ring
    rw [hEq]
    exact ⟨h.1, h.2.1.deriv⟩
  have hDiff (γ : ℝ) (g : C → ℝ) :
      DifferentiableAt ℝ (fun t => E t g) γ ∧ ‖deriv (fun t => E t g) γ‖ ≤ B := by
    have hEq : (fun t => E t g) = fun t => deriv (fun α => deriv (fun β => betaJitteredMaximum
        (fun i => z i + τ * g i + t * w i + α * v i + β * u i) s) 0) 0 := by
      funext t
      change deriv _ 0 = deriv _ 0
      apply congrArg (fun f : ℝ → ℝ => deriv f 0)
      funext α
      change deriv _ 0 = deriv _ 0
      apply congrArg (fun f : ℝ → ℝ => deriv f 0)
      funext β
      unfold F
      apply congrArg (fun z => betaJitteredMaximum z s)
      funext i
      dsimp [Z]
      ring
    rw [hEq]
    exact betaJitteredMaximum_mixedThird_at_abs_le (fun i => z i + τ * g i) u v w hs γ
  have h := hasDerivAt_integral_of_uniform_deriv ν E 0 B hEMeas (hE 0).1
    (fun γ g => (hDiff γ g).1) (fun γ g => (hDiff γ g).2)
  refine ⟨(∫ g, deriv (fun γ => E γ g) 0 ∂ν), ?_, ?_⟩
  · simp_rw [fun γ => (hE γ).2]
    exact h.2
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
        integral_mono h.1.norm (integrable_const B) (fun g => (hDiff 0 g).2))

end ModerateDeviations
