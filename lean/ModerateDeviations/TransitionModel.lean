import ModerateDeviations.Model
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The signed rectangle class and averaged envelope in the nearby-threshold theorem. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1
open scoped BigOperators NNReal
open Classical

noncomputable section

universe u

/-- A signed coordinate face. The second entry is true for an upper face. -/
abbrev TransitionFace (d : ℕ) := Fin d × Bool


/-- The real coefficient of a signed coordinate face. -/
def transitionFaceSign {d : ℕ} (f : TransitionFace d) : ℝ :=
  if f.2 then 1 else -1

@[simp] theorem abs_transitionFaceSign {d : ℕ} (f : TransitionFace d) :
    |transitionFaceSign f| = 1 := by
  obtain ⟨_, s⟩ := f
  cases s <;> norm_num [transitionFaceSign]

theorem transitionFace_index_sign_injective {d : ℕ} :
    Function.Injective (fun f : TransitionFace d => (f.1, transitionFaceSign f)) := by
  rintro ⟨j, s⟩ ⟨k, t⟩ h
  have hj : j = k := congrArg Prod.fst h
  have hs : transitionFaceSign (j, s) = transitionFaceSign (k, t) := congrArg Prod.snd h
  apply Prod.ext hj
  cases s <;> cases t
  · rfl
  · change (-1 : ℝ) = 1 at hs
    norm_num at hs
  · change (1 : ℝ) = -1 at hs
    norm_num at hs
  · rfl

/-- Enumerate the selected faces without repetition. -/
def transitionEnumerateFace {d : ℕ} (I : Finset (TransitionFace d)) (j : Fin I.card) :
    TransitionFace d :=
  (I.equivFin.symm j).1

@[simp] theorem transitionEnumerateFace_mem {d : ℕ} (I : Finset (TransitionFace d)) (j : Fin I.card) :
    transitionEnumerateFace I j ∈ I :=
  (I.equivFin.symm j).2

theorem transitionEnumerateFace_injective {d : ℕ} (I : Finset (TransitionFace d)) :
    Function.Injective (transitionEnumerateFace I) :=
  Subtype.val_injective.comp I.equivFin.symm.injective

theorem transitionEnumerateFace_surjOn {d : ℕ} (I : Finset (TransitionFace d)) :
    Set.SurjOn (transitionEnumerateFace I) Set.univ (I : Set (TransitionFace d)) := by
  intro f hf
  exact ⟨I.equivFin ⟨f, hf⟩, Set.mem_univ _, by rw [transitionEnumerateFace, Equiv.symm_apply_apply]⟩

def transitionSignedValue {d : ℕ} (f : TransitionFace d) (y : Vector d) : ℝ :=
  if f.2 then y f.1 else -y f.1


theorem transitionSignedValue_eq_sign_mul {d : ℕ} (f : TransitionFace d) (y : Vector d) :
    transitionSignedValue f y = transitionFaceSign f * y f.1 := by
  obtain ⟨_, s⟩ := f
  cases s <;> simp [transitionSignedValue, transitionFaceSign]

private def transitionLower {d : ℕ} (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (j : Fin d) : EReal :=
  if (j, false) ∈ I then ((-b (j, false) : ℝ) : EReal) else ⊥

private def transitionUpper {d : ℕ} (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ)
    (j : Fin d) : EReal :=
  if (j, true) ∈ I then (b (j, true) : EReal) else ⊤

/-- The finite included face thresholds define a closed rectangle. Omitting
a face leaves the corresponding side unrestricted. Inconsistent included
bounds give the empty rectangle. -/
def transitionRectangle {d : ℕ} (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    ClosedRectangle d :=
  if h : ∀ j, transitionLower I b j ≤ transitionUpper I b j then
    ⟨transitionLower I b, transitionUpper I b, h⟩
  else ⟨fun _ => ⊤, fun _ => ⊤, fun _ => le_rfl⟩

theorem mem_transitionRectangle {d : ℕ} (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) (y : Vector d) :
    y ∈ (transitionRectangle I b).carrier ↔ ∀ f ∈ I, transitionSignedValue f y ≤ b f := by
  have hPoint (j : Fin d) :
      transitionLower I b j ≤ (y j : EReal) ∧ (y j : EReal) ≤ transitionUpper I b j ↔
        ((j, false) ∈ I → -y j ≤ b (j, false)) ∧ ((j, true) ∈ I → y j ≤ b (j, true)) := by
    by_cases hL : (j, false) ∈ I <;> by_cases hU : (j, true) ∈ I <;>
      simp only [transitionLower, transitionUpper, hL, hU, if_true, if_false,
        EReal.coe_le_coe_iff, bot_le, le_top, true_and, and_true, false_implies, true_implies, neg_le]
  have hAll :
      (∀ j, transitionLower I b j ≤ (y j : EReal) ∧ (y j : EReal) ≤ transitionUpper I b j) ↔
        ∀ f ∈ I, transitionSignedValue f y ≤ b f := by
    constructor
    · intro hy f hf
      obtain ⟨j, s⟩ := f
      cases s
      · exact ((hPoint j).1 (hy j)).1 hf
      · exact ((hPoint j).1 (hy j)).2 hf
    · intro hy j
      exact (hPoint j).2 ⟨fun hj => hy (j, false) hj, fun hj => hy (j, true) hj⟩
  by_cases hOrd : ∀ j, transitionLower I b j ≤ transitionUpper I b j
  · rw [transitionRectangle, dif_pos hOrd, ClosedRectangle.mem_carrier]
    exact hAll
  · rw [transitionRectangle, dif_neg hOrd, ClosedRectangle.mem_carrier]
    constructor
    · intro hy
      have hJ : ∃ j, ¬ transitionLower I b j ≤ transitionUpper I b j := not_forall.mp hOrd
      obtain ⟨j, _⟩ := hJ
      exact ((EReal.coe_ne_top (y j)) (top_le_iff.mp (hy j).1)).elim
    · intro hy
      exact (hOrd fun j => ((hAll.2 hy j).1).trans (hAll.2 hy j).2).elim

theorem preimage_compl_transitionRectangle {Ω : Type*} {d : ℕ} (Y : Ω → Vector d)
    (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ) :
    (Y ⁻¹' (transitionRectangle I b).carrier)ᶜ =
      {ω | ∃ f ∈ I, b f < transitionSignedValue f (Y ω)} := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_preimage, mem_transitionRectangle,
    Set.mem_setOf_eq, not_forall, Classical.not_imp, not_le, exists_prop]


private theorem standardGaussianReal_map_neg :
    (gaussianReal 0 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
  have hv : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = 1 := by
    apply NNReal.coe_injective
    norm_num
  simpa only [neg_one_mul, mul_zero, hv] using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))

/-- Every included sign inherits the standard normal coordinate marginal,
even when the covariance matrix of the Gaussian vector is singular. -/
theorem transitionSignedGaussian_marginal_tail {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ j, (A * A.transpose) j j = 1) (f : TransitionFace d) (v : ℝ) :
    (gaussianLaw A).real {y | v < transitionSignedValue f y} =
      (gaussianReal 0 1).real (Set.Ioi v) := by
  obtain ⟨j, s⟩ := f
  cases s
  · have hj : Measurable (fun y : Vector d => y j) := measurable_pi_apply j
    change (gaussianLaw A).real {y | v < -(y j)} = _
    calc
      _ = ((gaussianLaw A).map (fun y : Vector d => -y j)).real (Set.Ioi v) :=
        (map_measureReal_apply hj.neg measurableSet_Ioi).symm
      _ = (((gaussianLaw A).map (fun y : Vector d => y j)).map (fun t : ℝ => -t)).real (Set.Ioi v) := by
        rw [Measure.map_map (show Measurable (fun t : ℝ => -t) from measurable_id.neg) hj]
        rfl
      _ = _ := by rw [gaussianLaw_map_eval_eq_standard A j (hA j), standardGaussianReal_map_neg]
  · change (gaussianLaw A).real {y | v < y j} = _
    rw [← gaussianLaw_map_eval_eq_standard A j (hA j)]
    exact (map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioi).symm

/-- The normal tail at the largest allowed face threshold bounds the actual
rectangle exit probability from below. -/
theorem transitionRectangle_gaussianExit_ge_standardUpperTail {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A * A.transpose) j j = 1)
    {I : Finset (TransitionFace d)} (hI : I.Nonempty) {b : TransitionFace d → ℝ} {v : ℝ}
    (hb : ∀ f ∈ I, b f ≤ v) :
    (gaussianReal 0 1).real (Set.Ioi v) ≤ gaussianExitProbability (gaussianLaw A)
      (transitionRectangle I b) := by
  obtain ⟨f, hf⟩ := hI
  rw [← transitionSignedGaussian_marginal_tail A hA f v, gaussianExitProbability, exitProbability,
    preimage_compl_transitionRectangle]
  exact measureReal_mono (fun y hy => ⟨f, hf, (hb f hf).trans_lt hy⟩)

/-- The two-sided gap is imposed only between distinct original coordinates. -/
def transitionTwoSidedGap {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ j k, j ≠ k → |R j k| ≤ 1 - c

def transitionTolerance (c : ℝ) : ℝ := c / 1024

def TransitionNearbyThresholds {d : ℕ} (c x : ℝ) (I : Finset (TransitionFace d))
    (b : TransitionFace d → ℝ) : Prop :=
  ∀ f ∈ I, |b f - x| ≤ transitionTolerance c * x

theorem TransitionNearbyThresholds.bounds {d : ℕ} {c x : ℝ} {I : Finset (TransitionFace d)}
    {b : TransitionFace d → ℝ} (h : TransitionNearbyThresholds c x I b) {f : TransitionFace d}
    (hf : f ∈ I) :
    (1 - transitionTolerance c) * x ≤ b f ∧ b f ≤ (1 + transitionTolerance c) * x := by
  have hAbs := abs_le.mp (h f hf)
  constructor <;> linarith only [hAbs.1, hAbs.2]

/-- The `q`-th power of the averaged row-envelope norm. -/
def transitionMeanEnvelopeMoment {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (q : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, ∫ ω, ‖X i ω‖ ^ q ∂μ

/-- The manuscript's averaged row-envelope norm `M_q`. -/
def transitionAverageEnvelopeMoment {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (q : ℝ) : ℝ :=
  (transitionMeanEnvelopeMoment μ X q) ^ (1 / q)

/-- The manuscript's moment sum `R_q` for the actual normalized rows. -/
def transitionNormalizedMomentSum {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (q : ℝ) : ℝ :=
  ∑ i, ∫ ω, ‖normalizedObservationArray X i ω‖ ^ q ∂μ

theorem transitionMeanEnvelopeMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (q : ℝ) :
    0 ≤ transitionMeanEnvelopeMoment μ X q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _)

theorem transitionAverageEnvelopeMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (q : ℝ) :
    0 ≤ transitionAverageEnvelopeMoment μ X q :=
  Real.rpow_nonneg (transitionMeanEnvelopeMoment_nonneg μ X q) _

theorem transitionAverageEnvelopeMoment_rpow {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) {q : ℝ} (hq : q ≠ 0) :
    transitionAverageEnvelopeMoment μ X q ^ q = transitionMeanEnvelopeMoment μ X q := by
  unfold transitionAverageEnvelopeMoment
  rw [← Real.rpow_mul (transitionMeanEnvelopeMoment_nonneg μ X q), one_div_mul_cancel hq, Real.rpow_one]

theorem transitionNormalizedMomentSum_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) (X : Fin n → Ω → Vector d) (hn : 0 < n) {q : ℝ} (hq : 0 < q) :
    transitionNormalizedMomentSum μ X q =
      (n : ℝ) ^ (1 - q / 2) * transitionAverageEnvelopeMoment μ X q ^ q := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hScale : (Real.sqrt (n : ℝ))⁻¹ ^ q = (n : ℝ) ^ (-q / 2) := by
    rw [Real.inv_rpow (Real.sqrt_nonneg _), ← Real.rpow_neg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have hRow (i : Fin n) :
      (∫ ω, ‖normalizedObservationArray X i ω‖ ^ q ∂μ) =
        (n : ℝ) ^ (-q / 2) * ∫ ω, ‖X i ω‖ ^ q ∂μ := by
    calc
      _ = ∫ ω, (n : ℝ) ^ (-q / 2) * ‖X i ω‖ ^ q ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun ω => by
          change ‖(Real.sqrt (n : ℝ))⁻¹ • X i ω‖ ^ q = _
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _), hScale]
      _ = _ := integral_const_mul _ _
  unfold transitionNormalizedMomentSum
  simp_rw [hRow]
  rw [← Finset.mul_sum, transitionAverageEnvelopeMoment_rpow μ X hq.ne',
    transitionMeanEnvelopeMoment, sub_eq_add_neg, neg_div, Real.rpow_add hN, Real.rpow_one]
  field_simp [hN.ne']
  ring


/-- The unit aggregate coordinate variances bound the averaged envelope norm
below by one. Jensen is applied first within each row and then across rows. -/
theorem Observations.transitionAverageEnvelopeMoment_one_le {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}
    (h : Observations μ X) {q : ℝ} (hq : 2 ≤ q)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) :
    1 ≤ transitionAverageEnvelopeMoment μ X q := by
  let j : Fin d := ⟨0, h.dimension⟩
  let p := q / 2
  let Y (i : Fin n) := ∫ ω, X i ω j ^ 2 ∂μ
  have hp : 1 ≤ p := by unfold p; linarith
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.sampleSize)
  have hConv := convexOn_rpow hp
  have hY (i : Fin n) : 0 ≤ Y i := integral_nonneg (fun _ => sq_nonneg _)
  have hRow (i : Fin n) : Y i ^ p ≤ ∫ ω, ‖X i ω‖ ^ q ∂μ := by
    have hm : Measurable (fun ω => X i ω j) := (measurable_pi_apply j).comp (h.measurable i)
    have hSq : Integrable (fun ω => X i ω j ^ 2) μ :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 (h.squareIntegrable i j)
    have hPoint (ω : Ω) : (X i ω j ^ 2) ^ p ≤ ‖X i ω‖ ^ q := by
      rw [← sq_abs (X i ω j), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      have he : ((2 : ℕ) : ℝ) * p = q := by unfold p; norm_num; ring
      rw [he]
      exact Real.rpow_le_rpow (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _) (by linarith)
    have hInt : Integrable (fun ω => (X i ω j ^ 2) ^ p) μ := by
      apply (hMom i).mono' (((Real.continuous_rpow_const hp₀).measurable.comp
        (hm.pow_const 2)).aestronglyMeasurable)
      exact ae_of_all μ fun ω => by
        change ‖(X i ω j ^ 2) ^ p‖ ≤ ‖X i ω‖ ^ q
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
        exact hPoint ω
    have hJensen : Y i ^ p ≤ ∫ ω, (X i ω j ^ 2) ^ p ∂μ :=
      hConv.map_integral_le (Real.continuous_rpow_const hp₀).continuousOn isClosed_Ici
        (ae_of_all μ fun ω => show X i ω j ^ 2 ∈ Set.Ici (0 : ℝ) from
          Set.mem_Ici.mpr (sq_nonneg _)) hSq hInt
    exact hJensen.trans (integral_mono hInt (hMom i) hPoint)
  have hWeights : (∑ _i : Fin n, 1 / (n : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hN.ne'
  have hAvg : (∑ i, (1 / (n : ℝ)) * Y i) = 1 := by
    rw [← Finset.mul_sum]
    exact h.aggregateVariance j
  have hFinite : (∑ i, (1 / (n : ℝ)) * Y i) ^ p ≤ ∑ i, (1 / (n : ℝ)) * Y i ^ p := by
    simpa only [smul_eq_mul] using hConv.map_sum_le (t := (Finset.univ : Finset (Fin n)))
      (w := fun _ => 1 / (n : ℝ)) (p := Y) (fun _ _ => by positivity)
      hWeights (fun i _ => hY i)
  have hMoment : 1 ≤ transitionMeanEnvelopeMoment μ X q := by
    calc
      _ = (∑ i, (1 / (n : ℝ)) * Y i) ^ p := by rw [hAvg, Real.one_rpow]
      _ ≤ _ := hFinite
      _ ≤ ∑ i, (1 / (n : ℝ)) * ∫ ω, ‖X i ω‖ ^ q ∂μ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hRow i) (by positivity)
      _ = _ := by rw [transitionMeanEnvelopeMoment, Finset.mul_sum]
  exact Real.one_le_rpow hMoment (by positivity : 0 ≤ 1 / q)

/-- The `H_x` in the nearby-threshold theorem. -/
def transitionLogScale (n d : ℕ) (x : ℝ) : ℝ :=
  Real.log (Real.exp 1 * (n : ℝ) * (d : ℝ)) + x ^ 2

/-- The theorem's smallness parameter `η` at the actual threshold. -/
def transitionRectangleRate (n d : ℕ) (q M x : ℝ) : ℝ :=
  (n : ℝ) ^ (1 - q / 2) * (M * transitionLogScale n d x / (1 + x)) ^ q

/-- The sharp transition rate after substituting `H_x ≍ (1 + x)²`. -/
def transitionMaximumRate (n : ℕ) (q M x : ℝ) : ℝ :=
  M ^ q * (n : ℝ) ^ (1 - q / 2) * (1 + x) ^ q

/-- The exact nearby-threshold comparison on the actual self-normalized
law. The analytic assertion is a proposition so the subsequent reductions
can use the same probability model and constants. -/
def TransitionRectangleComparisonInput (a c q C η₀ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
    transitionTwoSidedGap (correlation μ X) c →
    (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
    ∀ {x : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 →
    ∀ (I : Finset (TransitionFace d)) (b : TransitionFace d → ℝ),
      I.Nonempty → TransitionNearbyThresholds c x I b →
      transitionRectangleRate n d q (transitionAverageEnvelopeMoment μ X q) x ≤ η₀ →
      |exitProbability μ (selfNormalizedSum X) (transitionRectangle I b) /
        gaussianExitProbability h.gaussianTarget (transitionRectangle I b) - 1| ≤
        C * transitionRectangleRate n d q (transitionAverageEnvelopeMoment μ X q) x

/-- The manuscript's theorem with constants depending only on the fixed
dimension-scale constant, the gap, and the moment exponent. -/
def TransitionRectangleTheorem : Prop :=
  ∀ {a c q : ℝ}, 0 < a → 0 < c → c ≤ 1 → 2 < q → q ≤ 3 →
    ∃ C η₀ : ℝ, 0 < C ∧ 0 < η₀ ∧ TransitionRectangleComparisonInput.{u} a c q C η₀

end

end ModerateDeviations
