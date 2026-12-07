import ModerateDeviations.Model
import RectangleCLTArxivV1.BernsteinMixedTail

/-! Bernstein bounds for the empirical denominators of bounded observations. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

/-- Bernstein radius for the normalized coordinate W_j. -/
def ordinarySumRadius (B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt u * (2 * Real.sqrt (n : ℝ)) + u * (2 * B)) / Real.sqrt (n : ℝ)

/-- Coordinatewise Bernstein radius for V_j - 1 at confidence parameter u. -/
def empiricalSecondMomentRadius (B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt u * (2 * (B * Real.sqrt (n : ℝ))) + u * (2 * B ^ 2)) / (n : ℝ)

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
  {μ : Measure Ω} {X : Fin n → Ω → Vector d}

private theorem sampleSize_cast_pos (h : Observations μ X) : 0 < (n : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize)

private theorem aggregateSqSum (h : Observations μ X) (j : Fin d) :
    (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) = (n : ℝ) := by
  have ha : (∑ i, ∫ ω, X i ω j ^ 2 ∂μ) / (n : ℝ) = 1 := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using h.aggregateVariance j
  exact ((div_eq_iff h.sampleSize_cast_pos.ne').mp ha).trans (one_mul _)

variable [IsProbabilityMeasure μ]

/-- The normalized ordinary coordinate satisfies Bernstein's two-sided bound. -/
theorem ordinarySum_coordinate_tail (h : Observations μ X)
    {B u : ℝ} (hB : 0 ≤ B) (henvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hu : 0 < u) (j : Fin d) :
    μ.real {ω | ordinarySumRadius B n u < |ordinarySum X ω j|} ≤ 2 * Real.exp (-u) := by
  let Z : Fin n → Ω → ℝ := fun i ω => X i ω j
  let s : ℝ≥0 := ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩
  have hvar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (s : ℝ) ^ 2 := by
    simpa only [Z, s, NNReal.coe_mk, Real.sq_sqrt h.sampleSize_cast_pos.le] using
      (h.aggregateSqSum j).le
  have hh := bounded_sum_abs_tail_of_bound Z (fun i => (measurable_pi_apply j).comp (h.measurable i))
    (h.independent.comp (fun _ (x : Vector d) => x j) (fun _ => measurable_pi_apply j))
    (fun i => h.centered i j) B hB s
    (fun i => (h.boundedIndependent hB henvelope).abs_coordinate_le i j) hvar hu
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr h.sampleSize_cast_pos
  have hnormalized (ω : Ω) :
      ordinarySum X ω j = (∑ i, Z i ω) / Real.sqrt (n : ℝ) := by
    simp only [ordinarySum, normalizedObservationSum, sumVector, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Z, div_eq_mul_inv, mul_comm]
  have hevent :
      {ω | ordinarySumRadius B n u < |ordinarySum X ω j|} =
        {ω | Real.sqrt u * (2 * (s : ℝ)) + u * (2 * B) < |∑ i, Z i ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hnormalized, ordinarySumRadius, abs_div, abs_of_pos hs,
      div_lt_div_iff_of_pos_right hs, s, NNReal.coe_mk]
  rwa [hevent]

/-- A bounded centered square has variance at most its mean times the squared
envelope. Summing keeps the aggregate variance scale at B²n. -/
theorem empiricalSecondMoment_coordinate_tail (h : Observations μ X)
    {B u : ℝ} (hB : 0 ≤ B) (henvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hu : 0 < u) (j : Fin d) :
    μ.real {ω | empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|} ≤
      2 * Real.exp (-u) := by
  let Q : Fin n → Ω → ℝ := fun i ω => X i ω j ^ 2
  let m : Fin n → ℝ := fun i => ∫ ω, Q i ω ∂μ
  let Z : Fin n → Ω → ℝ := fun i ω => Q i ω - m i
  have hcoord : Measurable (fun x : Vector d => x j) := measurable_pi_apply j
  have hQm (i : Fin n) : Measurable (Q i) :=
    (hcoord.comp (h.measurable i)).pow_const 2
  have hQnonneg (i : Fin n) (ω : Ω) : 0 ≤ Q i ω := sq_nonneg _
  have hQbound (i : Fin n) : ∀ᵐ ω ∂μ, Q i ω ≤ B ^ 2 := by
    filter_upwards [(h.boundedIndependent hB henvelope).abs_coordinate_le i j] with ω hω
    simpa only [Q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hQi (i : Fin n) : Integrable (Q i) μ ∧ Integrable (fun ω => Q i ω ^ 2) μ :=
    integrable_and_sq_of_ae_bound (Q i) (hQm i) (B ^ 2) (sq_nonneg _)
      ((hQbound i).mono fun ω hω => by rwa [abs_of_nonneg (hQnonneg i ω)])
  have hm_nonneg (i : Fin n) : 0 ≤ m i := integral_nonneg (hQnonneg i)
  have hm_le (i : Fin n) : m i ≤ B ^ 2 := by
    have hh := integral_mono_ae (hQi i).1 (integrable_const (B ^ 2)) (hQbound i)
    simpa [m] using hh
  have hZm (i : Fin n) : Measurable (Z i) := (hQm i).sub_const _
  have hind : iIndepFun Z μ := by
    exact h.independent.comp (fun i (x : Vector d) => x j ^ 2 - m i)
      (fun i => (hcoord.pow_const 2).sub_const (m i))
  have hZmean (i : Fin n) : (∫ ω, Z i ω ∂μ) = 0 := by
    dsimp only [Z]
    rw [integral_sub (hQi i).1 (integrable_const (m i))]
    simp [m]
  have hZbound (i : Fin n) : ∀ᵐ ω ∂μ, |Z i ω| ≤ B ^ 2 := by
    filter_upwards [hQbound i] with ω hω
    change |Q i ω - m i| ≤ B ^ 2
    exact abs_le.mpr ⟨by linarith [hQnonneg i ω, hm_le i], by linarith [hm_nonneg i]⟩
  have hZsecond (i : Fin n) : (∫ ω, Z i ω ^ 2 ∂μ) ≤ B ^ 2 * m i := by
    have hLp := (memLp_two_iff_integrable_sq (hQm i).aestronglyMeasurable).mpr (hQi i).2
    calc
      _ = variance (Q i) μ := (variance_eq_integral (hQm i).aemeasurable).symm
      _ = (∫ ω, Q i ω ^ 2 ∂μ) - m i ^ 2 := variance_def' hLp
      _ ≤ (∫ ω, Q i ω ^ 2 ∂μ) := sub_le_self _ (sq_nonneg _)
      _ ≤ (∫ ω, B ^ 2 * Q i ω ∂μ) := by
        apply integral_mono_ae (hQi i).2 ((hQi i).1.const_mul _)
        filter_upwards [hQbound i] with ω hω
        simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hω (hQnonneg i ω)
      _ = _ := integral_const_mul _ _
  have hn : 0 < (n : ℝ) := h.sampleSize_cast_pos
  have hsum : (∑ i, m i) = (n : ℝ) := h.aggregateSqSum j
  let s : ℝ≥0 := ⟨B * Real.sqrt (n : ℝ), mul_nonneg hB (Real.sqrt_nonneg _)⟩
  have hvar : (∑ i, ∫ ω, Z i ω ^ 2 ∂μ) ≤ (s : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ i, B ^ 2 * m i := Finset.sum_le_sum (fun i _ => hZsecond i)
      _ = B ^ 2 * (n : ℝ) := by rw [← Finset.mul_sum, hsum]
      _ = _ := by simp only [s, NNReal.coe_mk, mul_pow, Real.sq_sqrt hn.le]
  have hZsum (ω : Ω) : (∑ i, Z i ω) = (n : ℝ) * (empiricalSecondMoment X ω j - 1) := by
    simp only [Z, Finset.sum_sub_distrib, hsum, Q, empiricalSecondMoment]
    field_simp [hn.ne'] <;> ring
  have hevent :
      {ω | empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|} =
        {ω | Real.sqrt u * (2 * (s : ℝ)) + u * (2 * B ^ 2) < |∑ i, Z i ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq, empiricalSecondMomentRadius, div_lt_iff₀ hn, hZsum,
      abs_mul, abs_of_pos hn, s, NNReal.coe_mk]
    rw [mul_comm (n : ℝ) |empiricalSecondMoment X ω j - 1|]
  rw [hevent]
  exact bounded_sum_abs_tail_of_bound Z hZm hind hZmean (B ^ 2) (sq_nonneg _) s hZbound hvar hu

/-- The denominator bounds hold simultaneously across all coordinates. This
also applies to the concatenated observation array of independent copies. -/
theorem empiricalSecondMoment_tail (h : Observations μ X)
    {B u : ℝ} (hB : 0 ≤ B) (henvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (hu : 0 < u) :
    μ.real {ω | ∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|} ≤
      2 * (d : ℝ) * Real.exp (-u) := by
  let E (j : Fin d) := {ω | empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|}
  have hE :
      {ω | ∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|} =
        ⋃ j, E j := by
    ext ω
    simp [E]
  rw [hE]
  calc
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin d, 2 * Real.exp (-u) :=
      Finset.sum_le_sum (fun j _ => h.empiricalSecondMoment_coordinate_tail hB henvelope hu j)
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- The ordinary-coordinate and empirical-variance bounds hold on one event. -/
theorem ordinarySum_empiricalSecondMoment_tail (h : Observations μ X)
    {B u : ℝ} (hB : 0 ≤ B) (henvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) (hu : 0 < u) :
    μ.real {ω | (∃ j, ordinarySumRadius B n u < |ordinarySum X ω j|) ∨
      (∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|)} ≤
      4 * (d : ℝ) * Real.exp (-u) := by
  let E (j : Fin d) := {ω | ordinarySumRadius B n u < |ordinarySum X ω j|}
  let D := {ω | ∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|}
  have hE : μ.real (⋃ j, E j) ≤ 2 * (d : ℝ) * Real.exp (-u) := by
    calc
      _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _ : Fin d, 2 * Real.exp (-u) :=
        Finset.sum_le_sum (fun j _ => h.ordinarySum_coordinate_tail hB henvelope hu j)
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  have hevent :
      {ω | (∃ j, ordinarySumRadius B n u < |ordinarySum X ω j|) ∨
        (∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|)} =
        (⋃ j, E j) ∪ D := by
    ext ω
    simp [E, D]
  rw [hevent]
  calc
    _ ≤ μ.real (⋃ j, E j) + μ.real D := measureReal_union_le _ _
    _ ≤ 2 * (d : ℝ) * Real.exp (-u) + 2 * (d : ℝ) * Real.exp (-u) :=
      add_le_add hE (h.empiricalSecondMoment_tail hB henvelope hu)
    _ = _ := by ring

/-- Taking u = 2 log n + log d gives a single exceptional event of
probability at most 4/n², with no restriction on d. -/
theorem ordinarySum_empiricalSecondMoment_log_tail (h : Observations μ X)
    {B : ℝ} (hB : 0 ≤ B) (henvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
    μ.real {ω | (∃ j, ordinarySumRadius B n u < |ordinarySum X ω j|) ∨
      (∃ j, empiricalSecondMomentRadius B n u < |empiricalSecondMoment X ω j - 1|)} ≤
      4 / (n : ℝ) ^ 2 := by
  let u := 2 * Real.log (n : ℝ) + Real.log (d : ℝ)
  have hn : 1 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) h.sampleSize)
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from h.dimension)
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd
  have hu : 0 < u := by
    dsimp [u]
    linarith [Real.log_pos hn, Real.log_nonneg hd]
  have he : Real.exp (-u) = (((n : ℝ) ^ 2) * (d : ℝ))⁻¹ := by
    rw [show -u = -((Real.log (n : ℝ) + Real.log (n : ℝ)) + Real.log (d : ℝ)) by
      dsimp [u]
      ring, Real.exp_neg, Real.exp_add, Real.exp_add,
      Real.exp_log h.sampleSize_cast_pos, Real.exp_log hd0, pow_two]
  have hh := h.ordinarySum_empiricalSecondMoment_tail hB henvelope hu
  have heq : 4 * (d : ℝ) * Real.exp (-u) = 4 / (n : ℝ) ^ 2 := by
    rw [he]
    field_simp [h.sampleSize_cast_pos.ne', hd0.ne'] <;> ring
  exact hh.trans_eq heq

end Observations

/-- The reciprocal square root is Lipschitz on the needed window about one. -/
theorem abs_inv_sqrt_sub_one_le {v : ℝ} (h : |v - 1| ≤ 1 / 2) :
    |(Real.sqrt v)⁻¹ - 1| ≤ 2 * |v - 1| := by
  have hv : 0 < v := by linarith [(abs_le.mp h).1]
  let w := Real.sqrt v
  have hw : 0 < w := Real.sqrt_pos.mpr hv
  have hw2 : w ^ 2 = v := Real.sq_sqrt hv.le
  have hwlow : (1 / 2 : ℝ) ≤ w := by
    exact Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp h).1])
  have hdenom : 0 < w * (1 + w) := by positivity
  have hdenom_low : (1 / 2 : ℝ) ≤ w * (1 + w) := by nlinarith [sq_nonneg w]
  have heq : w⁻¹ - 1 = (1 - v) / (w * (1 + w)) := by
    apply (eq_div_iff hdenom.ne').2
    rw [sub_mul, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    nlinarith [hw2]
  change |w⁻¹ - 1| ≤ 2 * |v - 1|
  rw [heq, abs_div, abs_of_pos hdenom, abs_sub_comm 1 v, div_le_iff₀ hdenom]
  calc
    |v - 1| = (2 * |v - 1|) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdenom_low (by positivity)

/-- A simultaneous bound for the ordinary sum and the empirical denominators
gives a coordinatewise perturbation bound for the self-normalized vector. -/
theorem selfNormalizedSum_sub_le {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (ω : Ω) (j : Fin d) {q r : ℝ}
    (hW : |ordinarySum X ω j| ≤ q) (hV : |empiricalSecondMoment X ω j - 1| ≤ r)
    (hr : r ≤ 1 / 2) :
    |selfNormalizedSum X ω j - ordinarySum X ω j| ≤ 2 * q * r := by
  have heq :
      selfNormalizedSum X ω j - ordinarySum X ω j =
        ordinarySum X ω j * ((Real.sqrt (empiricalSecondMoment X ω j))⁻¹ - 1) := by
    unfold selfNormalizedSum
    rw [div_eq_mul_inv]
    ring
  rw [heq, abs_mul]
  have hs := (abs_inv_sqrt_sub_one_le (hV.trans hr)).trans
    (mul_le_mul_of_nonneg_left hV (by norm_num : 0 ≤ (2 : ℝ)))
  calc
    _ ≤ q * (2 * r) := mul_le_mul hW hs (abs_nonneg _) ((abs_nonneg _).trans hW)
    _ = _ := by ring

/-- Move every face outward by eta. A negative eta contracts the
rectangle and can leave an empty interval. Infinite faces stay absent. -/
def ClosedRectangle.shiftedRect {d : ℕ} (A : ClosedRectangle d) (η : ℝ) : Rect d where
  interval := fun j =>
    (fun x : ℝ => ((x + η : ℝ) : EReal)) ⁻¹' Set.Ici (A.lower j) ∩
      (fun x : ℝ => ((x - η : ℝ) : EReal)) ⁻¹' Set.Iic (A.upper j)
  ordConnected := fun _ =>
    (Set.ordConnected_Ici.preimage_mono (fun _ _ hxy =>
      EReal.coe_le_coe_iff.mpr (add_le_add_right hxy _))).inter
      (Set.ordConnected_Iic.preimage_mono (fun _ _ hxy =>
        EReal.coe_le_coe_iff.mpr (sub_le_sub_right hxy _)))
  measurable := fun _ =>
    ((isClosed_Ici.preimage (continuous_coe_real_ereal.comp
      (continuous_id.add continuous_const))).inter
      (isClosed_Iic.preimage (continuous_coe_real_ereal.comp
        (continuous_id.sub continuous_const)))).measurableSet

theorem ClosedRectangle.mem_shiftedRect {d : ℕ}
    (A : ClosedRectangle d) (η : ℝ) (z : Vector d) :
    z ∈ (A.shiftedRect η).carrier ↔
      ∀ j, A.lower j ≤ ((z j + η : ℝ) : EReal) ∧ ((z j - η : ℝ) : EReal) ≤ A.upper j := by
  simp [ClosedRectangle.shiftedRect, Rect.carrier, Set.mem_pi]

/-- Shifted faces still define a closed rectangle. If a contraction crosses
two endpoints, its carrier is represented by an empty extended-real interval. -/
theorem ClosedRectangle.exists_carrier_eq_shiftedRect {d : ℕ} (hd : 0 < d)
    (A : ClosedRectangle d) (η : ℝ) :
    ∃ Q : ClosedRectangle d, Q.carrier = (A.shiftedRect η).carrier := by
  let lower (j : Fin d) := A.lower j + ((-η : ℝ) : EReal)
  let upper (j : Fin d) := A.upper j + (η : EReal)
  have hMem (z : Vector d) : z ∈ (A.shiftedRect η).carrier ↔
      ∀ j, lower j ≤ (z j : EReal) ∧ (z j : EReal) ≤ upper j := by
    rw [A.mem_shiftedRect]
    refine forall_congr' fun j => and_congr ?_ ?_
    · simpa only [lower, ← EReal.coe_add, add_neg_cancel_right] using
        ((EReal.addLECancellable_coe (-η)).add_le_add_iff_right
          (b := A.lower j) (c := ((z j + η : ℝ) : EReal))).symm
    · simpa only [upper, ← EReal.coe_add, sub_add_cancel] using
        ((EReal.addLECancellable_coe η).add_le_add_iff_right
          (b := ((z j - η : ℝ) : EReal)) (c := A.upper j)).symm
  by_cases h : ∀ j, lower j ≤ upper j
  · refine ⟨⟨lower, upper, h⟩, Set.ext fun z => ?_⟩
    exact ((ClosedRectangle.mem_carrier _ z)).trans (hMem z).symm
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    let empty : ClosedRectangle d := ⟨fun _ => ⊤, fun _ => ⊤, fun _ => le_rfl⟩
    refine ⟨empty, Set.ext fun z => iff_of_false ?_ ?_⟩
    · intro hz
      exact (not_le_of_gt (EReal.coe_lt_top (z ⟨0, hd⟩)))
        (((empty.mem_carrier z).mp hz ⟨0, hd⟩).1)
    · intro hz
      obtain ⟨hl, hu⟩ := (hMem z).mp hz j
      exact (not_le_of_gt hj) (hl.trans hu)

/-- A perturbation of at most eta cannot leave A when it starts in the
rectangle with all faces contracted by eta. -/
theorem ClosedRectangle.mem_of_mem_contracted {d : ℕ}
    (A : ClosedRectangle d) {x y : Vector d} {η : ℝ}
    (hxy : ∀ j, |y j - x j| ≤ η) (hx : x ∈ (A.shiftedRect (-η)).carrier) :
    y ∈ A.carrier := by
  apply (A.mem_carrier y).mpr
  intro j
  have h := abs_le.mp (hxy j)
  have hxj := (A.mem_shiftedRect (-η) x).mp hx j
  exact ⟨hxj.1.trans (EReal.coe_le_coe_iff.mpr (by linarith [h.1])),
    (EReal.coe_le_coe_iff.mpr (by linarith [h.2])).trans hxj.2⟩

/-- A perturbation lying in A forces its starting point into the expanded
rectangle with all faces moved outward by eta. -/
theorem ClosedRectangle.mem_expanded_of_mem {d : ℕ}
    (A : ClosedRectangle d) {x y : Vector d} {η : ℝ}
    (hxy : ∀ j, |y j - x j| ≤ η) (hy : y ∈ A.carrier) :
    x ∈ (A.shiftedRect η).carrier := by
  apply (A.mem_shiftedRect η x).mpr
  intro j
  have h := abs_le.mp (hxy j)
  have hyj := (A.mem_carrier y).mp hy j
  exact ⟨hyj.1.trans (EReal.coe_le_coe_iff.mpr (by linarith [h.2])),
    (EReal.coe_le_coe_iff.mpr (by linarith [h.1])).trans hyj.2⟩

theorem selfNormalizedSum_rectangle_sandwich {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) (ω : Ω) (A : ClosedRectangle d) {q r : ℝ}
    (hW : ∀ j, |ordinarySum X ω j| ≤ q)
    (hV : ∀ j, |empiricalSecondMoment X ω j - 1| ≤ r) (hr : r ≤ 1 / 2) :
    (ordinarySum X ω ∈ (A.shiftedRect (-(2 * q * r))).carrier →
      selfNormalizedSum X ω ∈ A.carrier) ∧
    (selfNormalizedSum X ω ∈ A.carrier →
      ordinarySum X ω ∈ (A.shiftedRect (2 * q * r)).carrier) := by
  have hη j := selfNormalizedSum_sub_le X ω j (hW j) (hV j) hr
  exact ⟨A.mem_of_mem_contracted hη, A.mem_expanded_of_mem hη⟩

end

end ModerateDeviations
