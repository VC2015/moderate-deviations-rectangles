import ModerateDeviations.Model
import ModerateDeviations.StudentZeroVariance
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Integration

/-! Adjacent observation pairs and the zero sample variance estimate in Section 5.1. -/

noncomputable section

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators Topology NNReal ENNReal

private theorem map_eval_probability_pi {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (k : ι) :
    (Measure.pi ν).map (fun z : ι → E => z k) = ν k := by
  classical
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (measurable_pi_apply k) hS]
  change Measure.pi ν (Function.eval k ⁻¹' S) = ν k S
  rw [← Set.univ_pi_update_univ, Measure.pi_pi]
  have h (i : ι) : ν i (Function.update (fun _ => Set.univ) k S i) =
      Function.update (fun _ => (1 : ℝ≥0∞)) k (ν k S) i := by
    by_cases hi : i = k
    · subst i
      simp
    · simp [Function.update_of_ne hi]
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ k)]
  simp

/-- Grouping independent observations into disjoint pairs preserves joint
independence of their differences. -/
theorem iIndepFun_pairedDifference {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (left right : Fin m → Fin n) (hInj : Function.Injective (Sum.elim left right)) :
    iIndepFun (pairedDifference X left right) μ := by
  let F (i : Fin m ⊕ Fin m) := X (Sum.elim left right i)
  have hF (i : Fin m ⊕ Fin m) : Measurable (F i) := hX _
  let ν (i : Fin m ⊕ Fin m) := μ.map (F i)
  letI (i : Fin m ⊕ Fin m) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (hF i).aemeasurable
  have hLaw : μ.map (fun ω i => F i ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable)).mp (hIndep.precomp hInj)
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)
  let p := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  let G (k : Fin m) (ω : Ω) := (X (left k) ω, X (right k) ω)
  let ρ (k : Fin m) := (ν (.inl k)).prod (ν (.inr k))
  have hComp : (fun ω k => G k ω) = p.symm ∘ e ∘ (fun ω i => F i ω) := rfl
  have hF' : Measurable (fun ω i => F i ω) := measurable_pi_lambda _ hF
  have hG (k : Fin m) : Measurable (G k) := (hX _).prodMk (hX _)
  have hPush : μ.map (fun ω k => G k ω) = Measure.pi ρ := by
    rw [hComp, ← Measure.map_map p.symm.measurable (e.measurable.comp hF'),
      ← Measure.map_map e.measurable hF', hLaw]
    change ((Measure.pi ν).map e).map p.symm = _
    rw [(measurePreserving_sumPiEquivProdPi ν).map_eq]
    exact (MeasurePreserving.symm p (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun k => ν (.inl k)) (fun k => ν (.inr k)))).map_eq
  have hMarginal (k : Fin m) : μ.map (G k) = ρ k := by
    rw [show G k = (fun z : Fin m → ℝ × ℝ => z k) ∘ (fun ω i => G i ω) from rfl,
      ← Measure.map_map (measurable_pi_apply k) (measurable_pi_lambda _ hG), hPush]
    exact map_eval_probability_pi ρ k
  have hGind : iIndepFun G μ := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (hG k).aemeasurable)).mpr (by simp only [hPush, hMarginal])
  exact hGind.comp (fun (_ : Fin m) (z : ℝ × ℝ) => z.2 - z.1)
    (fun _ => measurable_snd.sub measurable_fst)

/-- Row index in an adjacent pair. The final row of an odd sample is unused. -/
def adjacentPairRow (n : ℕ) (k : Fin (n / 2)) (j : Fin 2) : Fin n :=
  Fin.castLE (by omega) (finProdFinEquiv (k, j))

private theorem adjacentPairRow_injective (n : ℕ) :
    Function.Injective (fun kj : Fin (n / 2) × Fin 2 => adjacentPairRow n kj.1 kj.2) :=
  (Fin.castLE_injective (by omega : n / 2 * 2 ≤ n)).comp finProdFinEquiv.injective

/-- The differences used in Section 5.1, one per disjoint adjacent pair. -/
abbrev adjacentDifference {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) :=
  pairedDifference X (fun i => adjacentPairRow n i 0) (fun i => adjacentPairRow n i 1)

theorem iIndepFun_adjacentDifference {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) :
    iIndepFun (adjacentDifference X) μ := by
  apply iIndepFun_pairedDifference hX hIndep
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · have he : (a, (0 : Fin 2)) = (b, 0) := adjacentPairRow_injective n hab
    exact congrArg Sum.inl (congrArg Prod.fst he)
  · have he : (a, (0 : Fin 2)) = (b, 1) := adjacentPairRow_injective n hab
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he))
  · have he : (a, (1 : Fin 2)) = (b, 0) := adjacentPairRow_injective n hab
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd he))
  · have he : (a, (1 : Fin 2)) = (b, 1) := adjacentPairRow_injective n hab
    exact congrArg Sum.inr (congrArg Prod.fst he)

private theorem sum_adjacentPair_and_remainder {n : ℕ} (v : Fin n → ℝ) :
    ∃ rem : Fin (n % 2) → Fin n,
      (∑ i, v i) =
        (∑ i : Fin (n / 2), (v (adjacentPairRow n i 0) + v (adjacentPairRow n i 1))) +
          ∑ i, v (rem i) := by
  have hSize : n / 2 * 2 + n % 2 = n := by omega
  let e := finCongr hSize
  refine ⟨fun i => e (Fin.natAdd (n / 2 * 2) i), ?_⟩
  rw [← e.sum_comp v, Fin.sum_univ_add]
  congr 1
  calc
    _ = ∑ kj : Fin (n / 2) × Fin 2, v (adjacentPairRow n kj.1 kj.2) :=
      (finProdFinEquiv.sum_comp (fun i => v (e (Fin.castAdd (n % 2) i)))).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]

private theorem integral_sub_sq_eq_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hind : IndepFun f g μ)
    (hcenter : ∫ ω, f ω ∂μ = 0) :
    (∫ ω, (g ω - f ω) ^ 2 ∂μ) = (∫ ω, f ω ^ 2 ∂μ) + ∫ ω, g ω ^ 2 ∂μ := by
  have hfg := hf.integrable_mul hg
  have hzero : ∫ ω, f ω * g ω ∂μ = 0 := by
    rw [show (fun ω => f ω * g ω) = f * g from rfl,
      hind.integral_mul_of_integrable (hf.integrable (by norm_num)) (hg.integrable (by norm_num)),
      hcenter, zero_mul]
  simp_rw [show ∀ ω, (g ω - f ω) ^ 2 = (f ω ^ 2 + g ω ^ 2) - 2 * (f ω * g ω) from
    fun ω => by ring]
  have hSum : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) μ := hf.integrable_sq.add hg.integrable_sq
  have hProd : Integrable (fun ω => 2 * (f ω * g ω)) μ := hfg.const_mul 2
  rw [integral_sub hSum hProd,
    integral_add hf.integrable_sq hg.integrable_sq, integral_const_mul, hzero, mul_zero, sub_zero]

private theorem integral_sq_le_one_add_of_q_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {q K : ℝ}
    (hq : 2 ≤ q) (hf : MemLp f 2 μ)
    (hqf : Integrable (fun ω => |f ω| ^ q) μ) (hK : (∫ ω, |f ω| ^ q ∂μ) ≤ K) :
    (∫ ω, f ω ^ 2 ∂μ) ≤ 1 + K := by
  have hBound (ω : Ω) : f ω ^ 2 ≤ 1 + |f ω| ^ q := by
    by_cases hw : |f ω| ≤ 1
    · have hs := pow_le_pow_left₀ (abs_nonneg (f ω)) hw 2
      rw [sq_abs, one_pow] at hs
      exact hs.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hw) hq
      rw [Real.rpow_two, sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_left (by norm_num))
  have hUp : Integrable (fun ω => 1 + |f ω| ^ q) μ := (integrable_const _).add hqf
  have hi := integral_mono hf.integrable_sq hUp hBound
  rw [integral_add (integrable_const (1 : ℝ)) hqf, integral_const,
    measureReal_univ_eq_one, one_smul] at hi
  exact hi.trans (add_le_add_left hK _)

private theorem q_moment_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} {q K : ℝ} (hq : 2 ≤ q)
    (hf : Measurable f) (hg : Measurable g)
    (hF : Integrable (fun ω => |f ω| ^ q) μ) (hG : Integrable (fun ω => |g ω| ^ q) μ)
    (hKf : (∫ ω, |f ω| ^ q ∂μ) ≤ K) (hKg : (∫ ω, |g ω| ^ q ∂μ) ≤ K) :
    Integrable (fun ω => |g ω - f ω| ^ q) μ ∧ (∫ ω, |g ω - f ω| ^ q ∂μ) ≤ 2 ^ q * K := by
  let c : ℝ := 2 ^ (q - 1)
  have hBound (ω : Ω) : |g ω - f ω| ^ q ≤ c * (|g ω| ^ q + |f ω| ^ q) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by linarith)).trans ?_
    let a : ℝ≥0 := ⟨|g ω|, abs_nonneg _⟩
    let b : ℝ≥0 := ⟨|f ω|, abs_nonneg _⟩
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow a b (show 1 ≤ q by linarith)
    exact_mod_cast h
  have hUp : Integrable (fun ω => c * (|g ω| ^ q + |f ω| ^ q)) μ := (hG.add hF).const_mul c
  have hAbs : Measurable (fun ω => |g ω - f ω|) := by
    simpa only [Real.norm_eq_abs] using (hg.sub hf).norm
  have hA : AEStronglyMeasurable (fun ω => |g ω - f ω| ^ q) μ :=
    ((Real.continuous_rpow_const (show 0 ≤ q by linarith)).measurable.comp hAbs).aestronglyMeasurable
  have hInt : Integrable (fun ω => |g ω - f ω| ^ q) μ :=
    hUp.mono' hA (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hBound ω)
  refine ⟨hInt, (integral_mono hInt hUp hBound).trans ?_⟩
  rw [integral_const_mul, integral_add hG hF]
  calc
    _ ≤ c * (K + K) := mul_le_mul_of_nonneg_left (add_le_add hKg hKf) (by positivity)
    _ = 2 ^ q * K := by
      have he : c * 2 = (2 : ℝ) ^ q := by
        dsimp only [c]
        calc
          _ = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
      rw [← he]
      ring

/-- The sample-variance failure bound on the actual independent array.
The cutoff M and all constants in the exponent may be chosen using only q and K. -/
theorem Observations.measure_zero_sampleVariance_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} {X : Fin n → Ω → Vector d}
    (h : Observations μ X) {q K M : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K) (hM : 1 ≤ M)
    (hCutoff : M ^ (2 - q) * ((2 : ℝ) ^ q * K) ≤ 1 / 4)
    (hn : 4 * (1 + K) ≤ (n : ℝ))
    (hInt : ∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMoment : ∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) :
    μ.real {ω | ∃ j, columnSampleVariance (fun i => X i ω j) = 0} ≤
      (d : ℝ) * Real.exp (-(1 / (16 * M ^ 2 * (1 + K))) * (n : ℝ)) := by
  classical
  let δ : ℝ := 1 / (4 * M ^ 2)
  let U : ℝ := 2 * (1 + K)
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hδ : 0 ≤ δ := by positivity
  have hU : 0 < U := by positivity
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * M ^ 2)).mpr
    nlinarith only [pow_le_pow_left₀ zero_le_one hM 2]
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from (by decide : 0 < 2).trans_le h.sampleSize)
  apply measure_any_sampleVariance_eq_zero_le
  intro j
  let f (i : Fin n) (ω : Ω) := X i ω j
  let D := adjacentDifference f
  let w (i : Fin n) := ∫ ω, f i ω ^ 2 ∂μ
  let v (k : Fin (n / 2)) := ∫ ω, D k ω ^ 2 ∂μ
  have hf (i : Fin n) : Measurable (f i) := (measurable_pi_apply j).comp (h.measurable i)
  have hfInd : iIndepFun f μ := h.independent.comp (fun _ (z : Vector d) => z j)
    (fun _ => measurable_pi_apply j)
  have hfm (i : Fin n) : MemLp (f i) 2 μ := h.squareIntegrable i j
  have hD (k : Fin (n / 2)) : Measurable (D k) := (hf _).sub (hf _)
  have hDind : iIndepFun D μ := iIndepFun_adjacentDifference hf hfInd
  have hD₂ (k : Fin (n / 2)) : Integrable (fun ω => D k ω ^ 2) μ :=
    ((hfm (adjacentPairRow n k 1)).sub (hfm (adjacentPairRow n k 0))).integrable_sq
  have hDq (k : Fin (n / 2)) : Integrable (fun ω => |D k ω| ^ q) μ ∧
      (∫ ω, |D k ω| ^ q ∂μ) ≤ (2 : ℝ) ^ q * K :=
    q_moment_sub_le hq (hf _) (hf _) (hInt _ j) (hInt _ j) (hMoment _ j) (hMoment _ j)
  have hRow (i : Fin n) : w i ≤ 1 + K := integral_sq_le_one_add_of_q_moment hq
    (hfm i) (hInt i j) (hMoment i j)
  have hPair (k : Fin (n / 2)) :
      v k = w (adjacentPairRow n k 0) + w (adjacentPairRow n k 1) := by
    have hne : adjacentPairRow n k 0 ≠ adjacentPairRow n k 1 := by
      intro he
      have hh : (k, (0 : Fin 2)) = (k, 1) := adjacentPairRow_injective n he
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hh)
    exact integral_sub_sq_eq_of_indep (hfm _) (hfm _) (hfInd.indepFun hne) (h.centered _ j)
  have hCap (k : Fin (n / 2)) : v k ≤ U := by
    rw [hPair]
    exact (add_le_add (hRow _) (hRow _)).trans_eq (by dsimp [U]; ring)
  have hAll : (∑ i, w i) = (n : ℝ) := by
    have hv := h.aggregateVariance j
    change (1 / (n : ℝ)) * (∑ i, w i) = 1 at hv
    rw [one_div, ← div_eq_inv_mul] at hv
    exact (div_eq_iff hnR.ne').mp hv |>.trans (one_mul _)
  obtain ⟨rem, hSplit⟩ := sum_adjacentPair_and_remainder w
  simp_rw [← hPair] at hSplit
  have hRemNat : n % 2 ≤ 1 := by omega
  have hRem : (∑ i, w (rem i)) ≤ 1 + K := by
    calc
      _ ≤ ∑ _ : Fin (n % 2), (1 + K) := Finset.sum_le_sum fun i _ => hRow (rem i)
      _ = (↑(n % 2) : ℝ) * (1 + K) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (↑(n % 2) : ℝ) ≤ 1 by exact_mod_cast hRemNat) (by positivity)
  have hTotal : (n : ℝ) - (1 + K) ≤ ∑ k, v k := by linarith only [hRem, hSplit, hAll]
  have hm : 2 * (n / 2) ≤ n := by omega
  have hHalf : (↑(n / 2) : ℝ) ≤ (n : ℝ) / 2 := by
    have hh : (2 : ℝ) * (↑(n / 2) : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  let good : Finset (Fin (n / 2)) := Finset.univ.filter (fun k => 1 / 2 ≤ v k)
  have hSize : (n : ℝ) / (2 * U) ≤ (good.card : ℝ) :=
    large_pair_second_moment_count v hU hCap hHalf hn hTotal
  let e := good.equivFin.symm
  let ix (k : Fin good.card) : Fin (n / 2) := (e k).val
  have hix : Function.Injective ix := Subtype.val_injective.comp e.injective
  have hChance (k : Fin good.card) : δ ≤ μ.real {ω | D (ix k) ω ≠ 0} := by
    have hV : 1 / 2 ≤ v (ix k) := (Finset.mem_filter.mp (e k).property).2
    have hh := measure_nonzero_ge_of_second_and_q_moment μ (D (ix k)) (hD _) (hD₂ _) hq hMpos
      (hDq _).1 hV (hDq _).2 (hCutoff.trans_eq (by norm_num : (1 / 4 : ℝ) = (1 / 2) / 2))
    convert hh using 1
    dsimp [δ]
    field_simp [hMpos.ne'] <;> ring
  have hGoodInd : iIndepFun (fun k : Fin good.card => D (ix k)) μ := hDind.precomp hix
  have hBound := measure_sampleVariance_eq_zero_le_of_pair_differences μ h.sampleSize f
    (fun k => adjacentPairRow n (ix k) 0) (fun k => adjacentPairRow n (ix k) 1)
    (fun k => hD (ix k)) hGoodInd hδ₁ hChance
  have hConstant : δ / (2 * U) = 1 / (16 * M ^ 2 * (1 + K)) := by
    dsimp [δ, U]
    rw [div_div]
    congr 1
    ring
  refine hBound.trans (Real.exp_le_exp.mpr ?_)
  calc
    -δ * (good.card : ℝ) ≤ -δ * ((n : ℝ) / (2 * U)) :=
      mul_le_mul_of_nonpos_left hSize (neg_nonpos.mpr hδ)
    _ = -(δ / (2 * U)) * (n : ℝ) := by ring
    _ = _ := by rw [hConstant]

universe u

/-- Uniform exponential zero-variance failure for marginal qth moments.
The exponential constant is chosen before the data law and the dimensions. -/
theorem exists_zero_sampleVariance_exp_rate {q K : ℝ} (hq : 2 < q) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n d : ℕ} {X : Fin n → Ω → Vector d}, Observations μ X →
      4 * (1 + K) ≤ (n : ℝ) →
      (∀ i j, Integrable (fun ω => |X i ω j| ^ q) μ) →
      (∀ i j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) →
      μ.real {ω | ∃ j, columnSampleVariance (fun i => X i ω j) = 0} ≤
        (d : ℝ) * Real.exp (-c * (n : ℝ)) := by
  have hDecay : Tendsto (fun M : ℝ => M ^ (2 - q) * ((2 : ℝ) ^ q * K)) atTop (𝓝 0) := by
    have hPow := tendsto_rpow_neg_atTop (sub_pos.mpr hq)
    simpa only [neg_sub, zero_mul] using hPow.mul_const ((2 : ℝ) ^ q * K)
  obtain ⟨M, hM, hCutoff⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨1 / (16 * M ^ 2 * (1 + K)), by positivity, ?_⟩
  intro Ω _ μ _ n d X h hn hInt hMoment
  exact h.measure_zero_sampleVariance_le hq.le hK hM hCutoff hn hInt hMoment

end ModerateDeviations
