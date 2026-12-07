import ModerateDeviations.Replication
import Mathlib.Probability.Distributions.Uniform

/-! The active-sign occupancy calculation in Appendix C.2. -/

namespace ModerateDeviations

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private def fairActivationSign : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance fairActivationSign_probability : IsProbabilityMeasure fairActivationSign :=
  PMF.toMeasure.isProbabilityMeasure _

/-- The product of independent fair signs on the active rows in one column. -/
def activationPatternLaw (k : ℕ) : Measure (Fin k → Bool) := copyMeasure k fairActivationSign

instance activationPatternLaw_probability (k : ℕ) : IsProbabilityMeasure (activationPatternLaw k) :=
  inferInstanceAs (IsProbabilityMeasure (copyMeasure k fairActivationSign))

/-- Every active sign pattern has probability `2⁻ᵏ`. -/
theorem activationPatternLaw_singleton {k : ℕ} (p : Fin k → Bool) :
    (activationPatternLaw k).real {p} = (1 / 2 : ℝ) ^ k := by
  have hSingleton : ({p} : Set (Fin k → Bool)) = Set.univ.pi (fun i => {p i}) := by
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
  have hFair (x : Bool) : fairActivationSign {x} = (2 : ℝ≥0∞)⁻¹ := by
    rw [fairActivationSign, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  rw [Measure.real, activationPatternLaw, copyMeasure, hSingleton, Measure.pi_pi]
  simp only [hFair, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- With independent columns, the probability of missing a particular
pattern is the printed power of its one-column miss probability. -/
theorem activationPatternLaw_miss {k d : ℕ} (p : Fin k → Bool) :
    (copyMeasure d (activationPatternLaw k)).real {x | ∀ j, x j ≠ p} =
      (1 - (1 / 2 : ℝ) ^ k) ^ d := by
  have h := copy_survival_probability d (activationPatternLaw k) (f := id)
    measurable_id (measurableSet_singleton p).compl
  simpa only [id_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Set.preimage_id,
    compl_compl, activationPatternLaw_singleton] using h

/-- The failure probability that at least one active sign pattern is
missing. The event is over the exact product of the (d) column laws. -/
theorem activationPatternLaw_missing_le {k d : ℕ} :
    (copyMeasure d (activationPatternLaw k)).real {x | ∃ p, ∀ j, x j ≠ p} ≤
      (2 : ℝ) ^ k * Real.exp (-(d : ℝ) * (1 / 2 : ℝ) ^ k) := by
  let P := (1 / 2 : ℝ) ^ k
  have hP : 0 ≤ P := by positivity
  have hP₁ : P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hScalar : 1 - P ≤ Real.exp (-P) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-P)
  have hPow : (1 - P) ^ d ≤ Real.exp (-(d : ℝ) * P) := by
    calc
      _ ≤ Real.exp (-P) ^ d := pow_le_pow_left₀ (sub_nonneg.mpr hP₁) hScalar d
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  change (copyMeasure d (activationPatternLaw k)).real {x | ∃ p, ∀ j, x j ≠ p} ≤
    (2 : ℝ) ^ k * Real.exp (-(d : ℝ) * P)
  rw [Set.setOf_exists]
  calc
    _ ≤ ∑ p : Fin k → Bool, (copyMeasure d (activationPatternLaw k)).real {x | ∀ j, x j ≠ p} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin k → Bool, Real.exp (-(d : ℝ) * P) :=
      Finset.sum_le_sum (fun p _ => (activationPatternLaw_miss p).le.trans hPow)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end

end ModerateDeviations
