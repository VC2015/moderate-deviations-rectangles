import ModerateDeviations.HeterogeneousGaussianMoment
import ModerateDeviations.HeterogeneousReplacementIntegral

/-!
# Good-state moment bound for the heterogeneous replacement

The original row's marginal moment bound controls both weighted moments
in the replacement error. The retained denominator bound supplies the
usual sample-size factor, and the group scales retain the manuscript's
sensitivity to grouping.
-/

noncomputable section

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT
open scoped BigOperators

/-- A retained square lower bound controls the signed incoming scale. -/
theorem abs_signed_retained_scale_le {v Q a σ : ℝ}
    (hv : 0 ≤ v) (ha : 0 < a) (hQ : a ≤ Q) (hσ : |σ| ≤ 1) :
    |σ * (v / Real.sqrt Q)| ≤ v / Real.sqrt a := by
  have hvQ : 0 ≤ v / Real.sqrt Q := div_nonneg hv (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg hvQ]
  calc
    _ ≤ 1 * (v / Real.sqrt Q) := mul_le_mul_of_nonneg_right hσ hvQ
    _ ≤ _ := by
      rw [one_mul]
      exact div_le_div_of_nonneg_left hv (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hQ)

namespace RetainedReplacementStep

variable {C C' : Type*} [Fintype C] [Fintype C']

private theorem integral_scaled_family_le
    {Ω C ι : Type*} [MeasurableSpace Ω] [Fintype C] [Fintype ι]
    (μ : Measure Ω) (Y : Ω → ι → ℝ) (F : ReplacementScoreFamily C ι)
    (hF : F.Valid) (s : C → ι → ℝ) {n q K : ℝ}
    (hn : 0 < n) (hq : 0 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K)
    (hv : ∀ c, 0 ≤ F.groupScale c)
    (hs : ∀ c j, |s c j| ≤ F.groupScale c / Real.sqrt (n / 2))
    (hY : ∀ j, Integrable (fun ω => |Y ω j| ^ q) μ)
    (hMom : ∀ j, (∫ ω, |Y ω j| ^ q ∂μ) ≤ K) :
    Integrable (fun ω => (F.withIncomingRow s (Y ω)).moment q) μ ∧
      (∫ ω, (F.withIncomingRow s (Y ω)).moment q ∂μ) ≤
        4 * K * n ^ (-(q / 2)) * ∑ c, (F.groupScale c) ^ q := by
  let g := fun c j ω => F.weight c j * (|s c j| ^ q * |Y ω j| ^ q)
  have hEq (ω : Ω) : (F.withIncomingRow s (Y ω)).moment q = ∑ c, ∑ j, g c j ω := by
    simp only [ReplacementScoreFamily.moment, ReplacementScoreFamily.withIncomingRow, g,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hg (c : C) (j : ι) : Integrable (g c j) μ :=
    ((hY j).const_mul (|s c j| ^ q)).const_mul (F.weight c j)
  have hg₁ (c : C) : Integrable (fun ω => ∑ j, g c j ω) μ :=
    integrable_finset_sum Finset.univ (fun j _ => hg c j)
  have hg₂ : Integrable (fun ω => ∑ c, ∑ j, g c j ω) μ :=
    integrable_finset_sum Finset.univ (fun c _ => hg₁ c)
  refine ⟨hg₂.congr (ae_of_all _ fun ω => (hEq ω).symm), ?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum Finset.univ (fun c _ => hg₁ c)]
  have hGroup (c : C) : (∫ ω, ∑ j, g c j ω ∂μ) ≤
      4 * K * n ^ (-(q / 2)) * (F.groupScale c) ^ q := by
    rw [integral_finset_sum Finset.univ (fun j _ => hg c j)]
    have hTwo : (2 : ℝ) ^ (q / 2) ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show q / 2 ≤ (2 : ℝ) by linarith)
      norm_num [Real.rpow_two] at h
      exact h
    calc
      _ ≤ ∑ j, F.weight c j * ((F.groupScale c / Real.sqrt (n / 2)) ^ q * K) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [g, integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (hF.weight_nonneg c j)
        exact (mul_le_mul_of_nonneg_left (hMom j) (Real.rpow_nonneg (abs_nonneg _) _)).trans
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hs c j) hq) hK)
      _ = K * ((2 : ℝ) ^ (q / 2)) * n ^ (-(q / 2)) * (F.groupScale c) ^ q := by
        rw [← Finset.sum_mul, hF.weight_sum, one_mul, retained_scale_rpow_eq hn (hv c)]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hTwo hK
        rw [mul_comm K (4 : ℝ)] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le _))
          (Real.rpow_nonneg (hv c) _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun c _ => hGroup c)

/-- The good retained denominator bound controls the original and matched
Gaussian contributions to the scaled moment by their pooled group scales. -/
theorem integral_weightedMoment_add_rowGaussian_le_good_denominators
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (hX : Observations μ X) (i : Fin n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = covariance μ (X i))
    (R : RetainedReplacementStep C C' (Fin d)) (hF : R.first.Valid) (hG : R.second.Valid)
    {q K : ℝ} (hq₂ : 2 ≤ q) (hq₃ : q ≤ 3) (hK : 0 ≤ K)
    (hFirst : ∀ c j, |R.firstScale c j| ≤ R.first.groupScale c / Real.sqrt ((n : ℝ) / 2))
    (hSecond : ∀ c j, |R.secondScale c j| ≤ R.second.groupScale c / Real.sqrt ((n : ℝ) / 2))
    (hXq : ∀ j, Integrable (fun ω => |X i ω j| ^ q) μ)
    (hMom : ∀ j, (∫ ω, |X i ω j| ^ q ∂μ) ≤ K) :
    (∫ ω, R.weightedMoment q (X i ω) ∂μ) + (∫ z, R.weightedMoment q z ∂gaussianLaw A) ≤
      4 * K * (1 + ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1) * (n : ℝ) ^ (-(q / 2)) *
        ((∑ c, (R.first.groupScale c) ^ q) + ∑ c, (R.second.groupScale c) ^ q) := by
  let kG := ∫ x : ℝ, |x| ^ q ∂gaussianReal 0 1
  have hkG : 0 ≤ kG := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hn : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hX.sampleSize
  have hq : 0 ≤ q := by linarith
  let j₀ : Fin d := ⟨0, hX.dimension⟩
  have hvF (c : C) : 0 ≤ R.first.groupScale c := by linarith [hF.scale_ge c j₀, abs_nonneg (R.first.retainedRatio c j₀)]
  have hvG (c : C') : 0 ≤ R.second.groupScale c := by linarith [hG.scale_ge c j₀, abs_nonneg (R.second.retainedRatio c j₀)]
  have hGq := rowGaussian_integrable_abs_rpow A hq
  have hGMom (j : Fin d) : (∫ z : Vector d, |z j| ^ q ∂gaussianLaw A) ≤ kG * K :=
    (hX.integral_rowGaussian_abs_rpow_le i A hA hq₂ j (hXq j)).trans
      (mul_le_mul_of_nonneg_left (hMom j) hkG)
  obtain ⟨hIntXF, hXF⟩ := integral_scaled_family_le μ (X i) R.first hF R.firstScale
    hn hq hq₃ hK hvF hFirst hXq hMom
  obtain ⟨hIntXS, hXS⟩ := integral_scaled_family_le μ (X i) R.second hG R.secondScale
    hn hq hq₃ hK hvG hSecond hXq hMom
  obtain ⟨hIntGF, hGF⟩ := integral_scaled_family_le (gaussianLaw A) id R.first hF R.firstScale
    hn hq hq₃ (mul_nonneg hkG hK) hvF hFirst hGq hGMom
  obtain ⟨hIntGS, hGS⟩ := integral_scaled_family_le (gaussianLaw A) id R.second hG R.secondScale
    hn hq hq₃ (mul_nonneg hkG hK) hvG hSecond hGq hGMom
  simp only [id_eq] at hIntGF hGF hIntGS hGS
  unfold weightedMoment
  rw [integral_add hIntXF hIntXS, integral_add hIntGF hIntGS]
  exact (add_le_add (add_le_add hXF hXS) (add_le_add hGF hGS)).trans_eq (by dsimp [kG]; ring)

end RetainedReplacementStep

end ModerateDeviations
