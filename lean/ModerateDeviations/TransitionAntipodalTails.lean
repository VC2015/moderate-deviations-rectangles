import ModerateDeviations.TransitionAntipodalGaussian
import ModerateDeviations.SharpnessActivationSampling
import ModerateDeviations.HazardPath

/-! Exact normal and Rademacher base tails and the conditional sample
sandwich in the nearly opposite coordinate example. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLT.Companion.SplitV4
open scoped BigOperators ENNReal NNReal

noncomputable section

private theorem antipodal_abs_tail_eq_two_of_flip {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (flip : Ω → Ω) (hFlip : MeasurePreserving flip μ μ) (hNeg : ∀ z, Y (flip z) = -Y z)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z | t < |Y z|} = 2 * μ.real {z | t < Y z} := by
  let A := {z | t < Y z}
  let B := {z | t < -Y z}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hY
  have hB : MeasurableSet B := measurableSet_lt measurable_const hY.neg
  have hEq : {z | t < |Y z|} = A ∪ B := by
    ext z
    simp only [A, B, Set.mem_setOf_eq, Set.mem_union, lt_abs]
  have hDisj : Disjoint A B := Set.disjoint_left.mpr fun z hA' hB' => by
    have hy : t < Y z := hA'
    have hn : t < -Y z := hB'
    linarith only [hy, hn, ht]
  have hPre : flip ⁻¹' A = B := by
    ext z
    simp only [Set.mem_preimage, A, B, Set.mem_setOf_eq, hNeg]
  have hMass : μ.real B = μ.real A := by
    rw [← hPre, ← map_measureReal_apply hFlip.measurable hA, hFlip.map_eq]
  rw [hEq, measureReal_union hDisj hB, hMass]
  ring

/-- Independent coordinates turn the absolute maximum tail into the binomial
complement of the absolute scalar tail. -/
theorem antipodal_copyMeasure_absMaximum_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (copyMeasure m μ).real {z | t < ‖fun j => Y (z j)‖} =
      1 - (1 - μ.real {z | t < |Y z|}) ^ m := by
  let E := {z | t < |Y z|}
  let A := Set.univ.pi (fun _ : Fin m => Eᶜ)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hY.abs
  have hA : MeasurableSet A := (measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => hE.compl)
  have hEq : {z | t < ‖fun j : Fin m => Y (z j)‖} = Aᶜ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, A, Set.mem_univ_pi, E, not_lt]
    rw [← not_le, pi_norm_le_iff_of_nonneg ht]
    simp only [Real.norm_eq_abs]
  have hMass : (copyMeasure m μ).real A = (μ.real Eᶜ) ^ m := by
    simp only [copyMeasure, A, Measure.real, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [hEq, measureReal_compl hA, measureReal_univ_eq_one, hMass, measureReal_compl hE,
    measureReal_univ_eq_one]

/-- The scalar fair-sign tail after taking absolute values. -/
theorem antipodal_familyRademacher_absolute_tail (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (familySignLaw n).real {z | t < |familyRademacherScalarSum z|} =
      2 * familyRademacherUpperTail n t := by
  apply antipodal_abs_tail_eq_two_of_flip (familySignLaw n) familyRademacherScalarSum
    (measurable_of_finite _) familySignFlip (familySignFlip_preserving n) _ ht
  intro z
  simp only [familyRademacherScalarSum, familySignFlip, familySign_not, Finset.sum_neg_distrib, mul_neg]

/-- The undisplaced independent fair-sign maximum at a fixed indicator vector. -/
def antipodalRademacherBaseTail (n m : ℕ) (t : ℝ) : ℝ :=
  (copyMeasure m (familySignLaw n)).real {z | t < ‖fun j => familyRademacherScalarSum (z j)‖}

theorem antipodalRademacherBaseTail_eq (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    antipodalRademacherBaseTail n m t = 1 - (1 - 2 * familyRademacherUpperTail n t) ^ m := by
  rw [antipodalRademacherBaseTail, antipodal_copyMeasure_absMaximum_tail _ _
    (measurable_of_finite _) m ht, antipodal_familyRademacher_absolute_tail n ht]

theorem antipodalSignSum_section_tail_eq {n m : ℕ} (b : Fin n → Bool) (t : ℝ) :
    (copyMeasure n (activationPatternLaw (m + 1))).real
      {z | t < ‖antipodalSignSum (fun i => (b i, z i))‖} = antipodalRademacherBaseTail n m t := by
  let transpose := fun z : Fin n → Fin (m + 1) → Bool => fun j : Fin m => fun i : Fin n => z i j.succ
  let E := {z : Fin m → Fin n → Bool | t < ‖fun j => familyRademacherScalarSum (z j)‖}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hMap : (copyMeasure n (activationPatternLaw (m + 1))).map transpose =
      copyMeasure m (familySignLaw n) := by
    rw [← activationPatternLaw_eq_familySignLaw n]
    exact activationSignSample_activeColumns_map (d := m) (Function.Embedding.refl (Fin n))
  have hPre : {z : Fin n → Fin (m + 1) → Bool | t < ‖antipodalSignSum (fun i => (b i, z i))‖} =
      transpose ⁻¹' E := by
    ext z
    have hSign : ∀ u : Bool, familySign u = activationSign u := by
      intro u
      cases u <;> rfl
    have hVec : antipodalSignSum (fun i => (b i, z i)) =
        (fun j => familyRademacherScalarSum (transpose z j)) := by
      funext j
      simp only [antipodalSignSum, familyRademacherScalarSum, transpose, hSign, one_div_mul_eq_div]
    change t < ‖antipodalSignSum (fun i => (b i, z i))‖ ↔
      t < ‖fun j => familyRademacherScalarSum (transpose z j)‖
    rw [hVec]
  rw [hPre, ← map_measureReal_apply (measurable_of_finite transpose) hE, hMap]
  rfl

def antipodalConditionalSampleTail {n m : ℕ} (p : ℝ≥0∞) (a x : ℝ) (b : Fin n → Bool) : ℝ :=
  (copyMeasure n (activationPatternLaw (m + 1))).real
    {z | x < ‖selfNormalizedSum (antipodalSampleRows p a) (fun i => (b i, z i))‖}

theorem antipodalConditionalSampleTail_sandwich {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (p : ℝ≥0∞) (hp : p ≤ 1) {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x)
    (b : Fin n → Bool) :
    let k := (Finset.univ.filter fun i => b i = true).card
    let δ := (3 * (a ^ 2 / (n : ℝ))) * ((k : ℝ) + (n : ℝ) * p.toReal)
    let t := (a / Real.sqrt (n : ℝ)) * |(k : ℝ) - (n : ℝ) * p.toReal|
    δ < 1 →
      antipodalRademacherBaseTail n m (x - t + x * δ) ≤ antipodalConditionalSampleTail (m := m) p a x b ∧
      antipodalConditionalSampleTail (m := m) p a x b ≤ antipodalRademacherBaseTail n m (x - t - x * δ) := by
  intro k δ t hδ
  simp only [← antipodalSignSum_section_tail_eq b]
  have hPoint (z : Fin n → Fin (m + 1) → Bool) :
      (x - t + x * δ < ‖antipodalSignSum (fun i => (b i, z i))‖ →
        x < ‖selfNormalizedSum (antipodalSampleRows p a) (fun i => (b i, z i))‖) ∧
      (x < ‖selfNormalizedSum (antipodalSampleRows p a) (fun i => (b i, z i))‖ →
        x - t - x * δ < ‖antipodalSignSum (fun i => (b i, z i))‖) := by
    have hCount : activationSampleCount (fun i => (b i, z i)) = k := rfl
    have h := antipodalSample_absoluteMaximum_sandwich hn hm p hp ha hx (fun i => (b i, z i))
    dsimp only at h
    rw [hCount] at h
    exact h hδ
  constructor
  · exact measureReal_mono (fun z hz => (hPoint z).1 hz)
  · exact measureReal_mono (fun z hz => (hPoint z).2 hz)

/-- Conditioning on the indicator vector accounts for the actual sample
probability under the product law. -/
theorem antipodalSample_absoluteTail_eq_integral {n m : ℕ}
    (p : ℝ≥0∞) (hp : p ≤ 1) (a x : ℝ) :
    (activationSampleLaw n m p hp).real {s | x < ‖selfNormalizedSum (antipodalSampleRows p a) s‖} =
      ∫ b, antipodalConditionalSampleTail (m := m) (n := n) p a x b ∂copyMeasure n (PMF.bernoulli p hp).toMeasure :=
  activationSampleLaw_real_eq_bits_integral p hp _

private theorem antipodal_gaussianReal_map_neg :
    (gaussianReal 0 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
  have hv : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 := by
    apply NNReal.coe_injective
    norm_num
  simpa only [neg_one_mul, mul_zero, hv] using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))

/-- The printed Gaussian base survival `p_0`, for nonnegative thresholds. -/
def antipodalGaussianBaseTailFormula (m : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - 2 * normalSurvival t) ^ m

theorem antipodalGaussianBaseTail_eq (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    antipodalGaussianBaseTail m t = antipodalGaussianBaseTailFormula m t := by
  have hAbs : (gaussianReal 0 1).real {z | t < |z|} = 2 * normalSurvival t :=
    antipodal_abs_tail_eq_two_of_flip (gaussianReal 0 1) id measurable_id (fun z => -z)
      ⟨measurable_id.neg, antipodal_gaussianReal_map_neg⟩ (fun _ => rfl) ht
  change (copyMeasure m (gaussianReal 0 1)).real {z | t < ‖fun j => id (z j)‖} = _
  rw [antipodal_copyMeasure_absMaximum_tail _ _ measurable_id m ht, antipodalGaussianBaseTailFormula]
  simpa only [id_eq, hAbs]

/-- The derivative magnitude in the two first-order expansions. -/
def antipodalGaussianBaseDensity (m : ℕ) (t : ℝ) : ℝ :=
  2 * (m : ℝ) * gaussianPDFReal 0 1 t * (1 - 2 * normalSurvival t) ^ (m - 1)

theorem hasDerivAt_antipodalGaussianBaseTailFormula (m : ℕ) (t : ℝ) :
    HasDerivAt (antipodalGaussianBaseTailFormula m) (-(antipodalGaussianBaseDensity m t)) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_normalSurvival t).const_mul 2)).pow m)
  convert h using 1
  unfold antipodalGaussianBaseDensity
  ring

end

end ModerateDeviations
