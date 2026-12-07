import ModerateDeviations.Multipliers
import ModerateDeviations.Replication
import RectangleCLTCompanion.SubexponentialGaussian

/-! Replicated couplings of actual and corrected Gaussian multiplier factors. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators

noncomputable section

/-- A bound for the common-draw difference between two rectangular Gaussian
factors. The copies use independent draws, shared between the two factors. -/
theorem replicated_gaussian_factor_coupling_tail {n d : ℕ} (k : ℕ)
    (A C : Matrix (Fin d) (Fin n) ℝ) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hRows : ∀ j, (∑ i, (A j i - C j i) ^ 2) ≤ τ ^ 2) :
    (copyMeasure k (standardGaussian n)).real
      {e | ∃ r, τ * Real.sqrt (2 * s) < ‖A.mulVec (e r) - C.mulVec (e r)‖} ≤
      2 * (k : ℝ) * (d : ℝ) * Real.exp (-s) := by
  let S : Set (Vector n) := {z | τ * Real.sqrt (2 * s) < ‖A.mulVec z - C.mulVec z‖}
  let E (r : Fin k) := (fun e : Fin k → Vector n => e r) ⁻¹' S
  have hMeasurable (B : Matrix (Fin d) (Fin n) ℝ) : Measurable B.mulVec :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((hMeasurable A).sub (hMeasurable C)).norm
  have hTail : (standardGaussian n).real S ≤ 2 * (d : ℝ) * Real.exp (-s) := by
    have hDiff : ∀ j, (∑ i, ((A - C) j i) ^ 2) ≤ τ ^ 2 := hRows
    simpa only [S, Matrix.sub_mulVec] using standardGaussian_rectangular_norm_tail (A - C) hτ hs hDiff
  have hEach (r : Fin k) :
      (copyMeasure k (standardGaussian n)).real (E r) ≤ 2 * (d : ℝ) * Real.exp (-s) := by
    have hMap : ((copyMeasure k (standardGaussian n)).map
        (fun e : Fin k → Vector n => e r)).real S = (standardGaussian n).real S :=
      congrArg (fun μ : Measure (Vector n) => μ.real S)
        (map_copy_eval k (standardGaussian n) r)
    have hEval : Measurable (fun e : Fin k → Vector n => e r) := measurable_pi_apply r
    rw [← hMap, Measure.real, Measure.map_apply hEval hS] at hTail
    exact hTail
  have hUnion :
      {e : Fin k → Vector n | ∃ r, τ * Real.sqrt (2 * s) <
        ‖A.mulVec (e r) - C.mulVec (e r)‖} = ⋃ r, E r := by
    ext e
    simp only [S, E, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_preimage]
  rw [hUnion]
  calc
    _ ≤ ∑ r, (copyMeasure k (standardGaussian n)).real (E r) :=
      measureReal_iUnion_fintype_le E
    _ ≤ ∑ _r : Fin k, 2 * (d : ℝ) * Real.exp (-s) :=
      Finset.sum_le_sum fun r _ => hEach r
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- One common replicated Gaussian draw controls all four multiplier variants.
The corrected factor can depend on centering, and each row's displacement
from either version with that centering is bounded by `τ`. -/
theorem replicated_multiplier_corrected_coupling_tail {n d : ℕ} (k : ℕ)
    (sample : Fin n → Vector d) (corrected : Bool → Matrix (Fin d) (Fin n) ℝ)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (hRows : ∀ (centered standardized : Bool) j,
      (∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2) ≤
        τ ^ 2) :
    (copyMeasure k (standardGaussian n)).real
      {e | ∃ (centered standardized : Bool), ∃ r,
        τ * Real.sqrt (2 * s) <
          ‖multiplierDraw centered standardized sample (e r) -
            (corrected centered).mulVec (e r)‖} ≤
      8 * (k : ℝ) * (d : ℝ) * Real.exp (-s) := by
  let E (variant : Bool × Bool) : Set (Fin k → Vector n) := {e | ∃ r,
    τ * Real.sqrt (2 * s) <
      ‖multiplierDraw variant.1 variant.2 sample (e r) - (corrected variant.1).mulVec (e r)‖}
  have hEach (variant : Bool × Bool) :
      (copyMeasure k (standardGaussian n)).real (E variant) ≤
        2 * (k : ℝ) * (d : ℝ) * Real.exp (-s) :=
    replicated_gaussian_factor_coupling_tail k
      (multiplierCoefficients variant.1 variant.2 sample) (corrected variant.1)
      hτ hs (hRows variant.1 variant.2)
  have hUnion :
      {e : Fin k → Vector n | ∃ (centered standardized : Bool), ∃ r,
        τ * Real.sqrt (2 * s) <
          ‖multiplierDraw centered standardized sample (e r) -
            (corrected centered).mulVec (e r)‖} = ⋃ variant, E variant := by
    ext e
    constructor
    · rintro ⟨centered, standardized, r, hr⟩
      exact Set.mem_iUnion.mpr ⟨(centered, standardized), r, hr⟩
    · intro h
      obtain ⟨⟨centered, standardized⟩, r, hr⟩ := Set.mem_iUnion.mp h
      exact ⟨centered, standardized, r, hr⟩
  rw [hUnion]
  calc
    _ ≤ ∑ variant, (copyMeasure k (standardGaussian n)).real (E variant) :=
      measureReal_iUnion_fintype_le E
    _ ≤ ∑ _variant : Bool × Bool, 2 * (k : ℝ) * (d : ℝ) * Real.exp (-s) :=
      Finset.sum_le_sum fun variant _ => hEach variant
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- The simultaneous exceptional probability is at most n⁻² at the
explicit Gaussian coupling radius. -/
theorem replicated_multiplier_corrected_coupling_nsq {n d k : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (sample : Fin n → Vector d) (corrected : Bool → Matrix (Fin d) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hRows : ∀ (centered standardized : Bool) j,
      (∑ i, (multiplierCoefficients centered standardized sample j i - corrected centered j i) ^ 2) ≤
        τ ^ 2) :
    let s := Real.log (8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2)
    (copyMeasure k (standardGaussian n)).real
      {e | ∃ (centered standardized : Bool), ∃ r,
        τ * Real.sqrt (2 * s) <
          ‖multiplierDraw centered standardized sample (e r) -
            (corrected centered).mulVec (e r)‖} ≤ 1 / (n : ℝ) ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnSq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  let M := 8 * (k : ℝ) * (d : ℝ) * (n : ℝ) ^ 2
  have hM : 1 ≤ M := by
    have h8 : (1 : ℝ) ≤ 8 := by norm_num
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h8 hkR) hdR) hnSq
  have h := replicated_multiplier_corrected_coupling_tail k sample corrected hτ
    (Real.log_nonneg hM) hRows
  refine h.trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hM)]
  dsimp only [M]
  field_simp [ne_of_gt (zero_lt_one.trans_le hnR), ne_of_gt (zero_lt_one.trans_le hdR),
    ne_of_gt (zero_lt_one.trans_le hkR)]

end

end ModerateDeviations
