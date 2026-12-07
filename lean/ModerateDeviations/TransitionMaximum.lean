import ModerateDeviations.TransitionModel
import ModerateDeviations.MaximumReduction
import ModerateDeviations.BoundedRelative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Relative error for the one-sided and absolute maxima at the transition. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT Asymptotics Filter
open scoped Topology

noncomputable section

universe u

/-- The two choices of finite faces giving the one-sided and absolute maxima. -/
def MaximumKind.transitionFaces (kind : MaximumKind) (d : ℕ) : Finset (TransitionFace d) :=
  match kind with
  | .oneSided => Finset.univ.filter (fun f => f.2 = true)
  | .absolute => Finset.univ

theorem MaximumKind.transitionFaces_nonempty (kind : MaximumKind) {d : ℕ} (hd : 0 < d) :
    (kind.transitionFaces d).Nonempty := by
  let j : Fin d := ⟨0, hd⟩
  refine ⟨(j, true), ?_⟩
  cases kind <;> simp [MaximumKind.transitionFaces]

theorem MaximumKind.transitionRectangle_carrier (kind : MaximumKind) {d : ℕ} {x : ℝ}
    (hx : 0 ≤ x) :
    (transitionRectangle (kind.transitionFaces d) (fun _ => x)).carrier =
      (kind.rectangle d x).carrier := by
  ext y
  rw [mem_transitionRectangle, ClosedRectangle.mem_carrier]
  cases kind
  · simp only [MaximumKind.transitionFaces, MaximumKind.rectangle, oneSidedMaximumRectangle,
      bot_le, true_and, EReal.coe_le_coe_iff, Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro h j
      exact h (j, true) rfl
    · rintro h ⟨j, s⟩ hs
      cases s
      · exact (Bool.false_ne_true hs).elim
      · exact h j
  · simp only [MaximumKind.transitionFaces, Finset.mem_univ, true_implies,
      MaximumKind.rectangle, absoluteMaximumRectangle, dif_pos hx, EReal.coe_le_coe_iff]
    constructor
    · intro h j
      exact ⟨neg_le.mp (h (j, false)), h (j, true)⟩
    · rintro h ⟨j, s⟩
      cases s
      · exact neg_le.mpr (h j).1
      · exact (h j).2

theorem MaximumKind.transitionNearbyThresholds (kind : MaximumKind) (d : ℕ) {c x : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) :
    TransitionNearbyThresholds c x (kind.transitionFaces d) (fun _ => x) := by
  intro f _
  simp only [sub_self, abs_zero]
  unfold transitionTolerance
  positivity

/-- The log-scale comparison uses fixed lower scale constants
`a log(ed) ≤ x²` and `κ log(en) ≤ log(ed)`. -/
def transitionScaleFactor (a κ : ℝ) : ℝ := 1 + (1 + κ⁻¹) / a

theorem transitionScaleFactor_pos {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    0 < transitionScaleFactor a κ := by
  unfold transitionScaleFactor
  positivity

theorem transitionLogScale_eq {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (x : ℝ) :
    transitionLogScale n d x = dimensionLog n + dimensionLog d - 1 + x ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold transitionLogScale dimensionLog
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hn').ne' hd'.ne',
    Real.log_mul (Real.exp_pos _).ne' hd'.ne', Real.log_exp]
  ring

theorem transitionLogScale_comparable {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {a κ x : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hx : 1 ≤ x)
    (hdim : a * dimensionLog d ≤ x ^ 2) (hsample : κ * dimensionLog n ≤ dimensionLog d) :
    (1 + x) ^ 2 / 4 ≤ transitionLogScale n d x ∧
      transitionLogScale n d x ≤ transitionScaleFactor a κ * (1 + x) ^ 2 := by
  have hℓn : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
  have hℓd : 1 ≤ dimensionLog d := log_exp_mul_nat_ge_one hd
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hLower : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x) (show 1 + x ≤ 2 * x by linarith) 2
    nlinarith only [h]
  have hUpper : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx₀ (le_add_of_nonneg_left zero_le_one) 2
  rw [transitionLogScale_eq hn hd]
  constructor
  · linarith only [hℓn, hℓd, hLower]
  · have hD : dimensionLog d ≤ x ^ 2 / a :=
      (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hdim)
    have hN : dimensionLog n ≤ dimensionLog d / κ :=
      (le_div_iff₀ hκ).2 (by simpa only [mul_comm] using hsample)
    have hND : dimensionLog n ≤ (x ^ 2 / a) / κ :=
      hN.trans (div_le_div_of_nonneg_right hD hκ.le)
    calc
      _ ≤ (x ^ 2 / a) / κ + x ^ 2 / a + x ^ 2 := by linarith only [hD, hND]
      _ = transitionScaleFactor a κ * x ^ 2 := by
        unfold transitionScaleFactor
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUpper (transitionScaleFactor_pos ha hκ).le


/-- At the actual Gaussian exit level, the rectangle logarithm has the
transition threshold scale. This uses a single included face as a tail floor. -/
theorem transitionRectangle_gaussianExit_logScale_comparable {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (F : Matrix (Fin d) (Fin d) ℝ)
    (hF : ∀ j, (F * F.transpose) j j = 1)
    {a A κ c x : ℝ} (ha : 0 < a) (hA : 0 < A) (hκ : 0 < κ) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hx : 1 ≤ x) (hdim : a * dimensionLog d ≤ x ^ 2) (hTop : x ^ 2 ≤ A * dimensionLog d)
    (hsample : κ * dimensionLog n ≤ dimensionLog d)
    {I : Finset (TransitionFace d)} (hI : I.Nonempty) {b : TransitionFace d → ℝ}
    (hb : TransitionNearbyThresholds c x I b) :
    let p := gaussianExitProbability (gaussianLaw F) (transitionRectangle I b)
    let C := |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
    0 < p ∧ (1 + x) ^ 2 / (4 * A) ≤ rectangleLogScale n d p ∧
      rectangleLogScale n d p ≤ (transitionScaleFactor a κ + C + 4) * (1 + x) ^ 2 := by
  let p := gaussianExitProbability (gaussianLaw F) (transitionRectangle I b)
  let C := |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1))|
  let v := (1 + transitionTolerance c) * x
  let t := (gaussianReal 0 1).real (Set.Ioi v)
  let z := 1 + x
  let B := Real.log (Real.exp 1 * (n : ℝ) * (d : ℝ))
  let K := transitionScaleFactor a κ
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hδ₀ : 0 ≤ transitionTolerance c := by unfold transitionTolerance; positivity
  have hδ₁ : transitionTolerance c ≤ 1 := by unfold transitionTolerance; linarith only [hc₁]
  have hv : 0 ≤ v := by unfold v; positivity
  have ht : 0 < t := standardUpperTail_pos hv
  have hFloor : t ≤ p := transitionRectangle_gaussianExit_ge_standardUpperTail F hF hI
    (fun _ hf => (hb.bounds hf).2)
  have hp : 0 < p := ht.trans_le hFloor
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hLog : rectangleLogScale n d p = B + Real.log (1 / p) := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    unfold rectangleLogScale B
    rw [div_eq_mul_one_div, Real.log_mul (by positivity : Real.exp 1 * (n : ℝ) * (d : ℝ) ≠ 0)
      (one_div_pos.mpr hp).ne']
  have hLogp₀ : 0 ≤ Real.log (1 / p) := Real.log_nonneg
    ((le_div_iff₀ hp).2 (by simpa only [one_mul] using hp₁))
  have hB : B = dimensionLog n + dimensionLog d - 1 := by
    simpa only [transitionLogScale, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      transitionLogScale_eq hn hd 0
  have hD : dimensionLog d ≤ B := by
    rw [hB]
    have hℓn : 1 ≤ dimensionLog n := log_exp_mul_nat_ge_one hn
    linarith only [hℓn]
  have hBMax : B ≤ K * z ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg x)).trans
      (transitionLogScale_comparable hn hd ha hκ hx hdim hsample).2
  have hz₂ : 1 ≤ z ^ 2 := by unfold z; nlinarith only [hx, sq_nonneg x]
  have hvz : v + 1 ≤ 2 * z := by
    have h := mul_le_mul_of_nonneg_right hδ₁ hx₀
    unfold v z
    linarith only [h, hx₀]
  have hSq : (v + 1) ^ 2 ≤ 4 * z ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ v + 1) hvz 2]
  have hCost : Real.log (1 / p) ≤ (C + 4) * z ^ 2 := by
    have h := Real.log_le_log (one_div_pos.mpr hp) (one_div_le_one_div_of_le ht hFloor)
    have hTail := log_inv_standardUpperTail_le hv
    change Real.log (1 / t) ≤ -Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) + (v + 1) ^ 2 at hTail
    have hC : C ≤ C * z ^ 2 := le_mul_of_one_le_right (abs_nonneg _) hz₂
    have habs : -Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) ≤ C := neg_le_abs _
    calc
      _ ≤ Real.log (1 / t) := h
      _ ≤ _ := hTail
      _ ≤ C * z ^ 2 + 4 * z ^ 2 := add_le_add (habs.trans hC) hSq
      _ = _ := by rw [add_mul]
  change 0 < p ∧ z ^ 2 / (4 * A) ≤ rectangleLogScale n d p ∧
    rectangleLogScale n d p ≤ (K + C + 4) * z ^ 2
  rw [hLog]
  refine ⟨hp, ?_, ?_⟩
  · have hSqx : z ^ 2 ≤ 4 * x ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (by unfold z; positivity : 0 ≤ z)
        (show z ≤ 2 * x by unfold z; linarith) 2]
    have hSqB : z ^ 2 ≤ B * (4 * A) := by
      have h := mul_le_mul_of_nonneg_left hD hA.le
      nlinarith only [hSqx, hTop, h]
    exact ((div_le_iff₀ (by positivity : 0 < 4 * A)).2 hSqB).trans
      (le_add_of_nonneg_right hLogp₀)
  · calc
      _ ≤ K * z ^ 2 + (C + 4) * z ^ 2 := add_le_add hBMax hCost
      _ = _ := by ring

/-- The normalized threshold in the smallness condition of the corollary. -/
def transitionNormalizedThreshold (n : ℕ) (q M x : ℝ) : ℝ :=
  M * (1 + x) / (n : ℝ) ^ (1 / 2 - 1 / q)

theorem transitionNormalizedThreshold_nonneg (n : ℕ) (q : ℝ) {M x : ℝ}
    (hM : 0 ≤ M) (hx : 0 ≤ x) : 0 ≤ transitionNormalizedThreshold n q M x := by
  unfold transitionNormalizedThreshold
  positivity

theorem transitionNormalizedThreshold_rpow {n : ℕ} (_hn : 0 < n) {q M x : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) (hx : 0 ≤ x) :
    transitionNormalizedThreshold n q M x ^ q = transitionMaximumRate n q M x := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX : 0 ≤ 1 + x := by positivity
  have he : (1 / 2 - 1 / q) * q = -(1 - q / 2) := by
    rw [sub_mul, one_div_mul_cancel hq.ne']
    ring
  unfold transitionNormalizedThreshold transitionMaximumRate
  rw [Real.div_rpow (mul_nonneg hM hX) (Real.rpow_nonneg hN _), Real.mul_rpow hM hX,
    ← Real.rpow_mul hN, he, Real.rpow_neg hN, div_inv_eq_mul]
  ring

theorem transitionRectangleRate_comparable {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {a κ q M x : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hq : 0 < q) (hM : 0 ≤ M) (hx : 1 ≤ x)
    (hdim : a * dimensionLog d ≤ x ^ 2) (hsample : κ * dimensionLog n ≤ dimensionLog d) :
    (1 / 4 : ℝ) ^ q * transitionMaximumRate n q M x ≤ transitionRectangleRate n d q M x ∧
      transitionRectangleRate n d q M x ≤ transitionScaleFactor a κ ^ q * transitionMaximumRate n q M x := by
  let H := transitionLogScale n d x
  let K := transitionScaleFactor a κ
  let z := 1 + x
  have hz : 0 < z := by unfold z; linarith
  have hK : 0 < K := transitionScaleFactor_pos ha hκ
  obtain ⟨hLo, hHi⟩ := transitionLogScale_comparable hn hd ha hκ hx hdim hsample
  change z ^ 2 / 4 ≤ H at hLo
  change H ≤ K * z ^ 2 at hHi
  have hH : 0 ≤ H := (by positivity : 0 ≤ z ^ 2 / 4).trans hLo
  have hLo' : z / 4 ≤ H / z := (le_div_iff₀ hz).2 (by nlinarith only [hLo])
  have hHi' : H / z ≤ K * z := (div_le_iff₀ hz).2 (by nlinarith only [hHi])
  have hR : transitionRectangleRate n d q M x =
      ((n : ℝ) ^ (1 - q / 2) * M ^ q) * (H / z) ^ q := by
    unfold transitionRectangleRate
    change (n : ℝ) ^ (1 - q / 2) * (M * H / z) ^ q = _
    rw [mul_div_assoc, Real.mul_rpow hM (div_nonneg hH hz.le), mul_assoc]
  have hS : transitionMaximumRate n q M x = ((n : ℝ) ^ (1 - q / 2) * M ^ q) * z ^ q := by
    unfold transitionMaximumRate z
    ring
  have hFactor : 0 ≤ (n : ℝ) ^ (1 - q / 2) * M ^ q :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hM _)
  rw [hR, hS]
  constructor
  · calc
      _ = ((n : ℝ) ^ (1 - q / 2) * M ^ q) * ((1 / 4 : ℝ) * z) ^ q := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hz.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by rw [mul_comm, mul_one_div]; exact hLo') hq.le) hFactor
  · calc
      _ ≤ ((n : ℝ) ^ (1 - q / 2) * M ^ q) * (K * z) ^ q :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hH hz.le) hHi' hq.le) hFactor
      _ = _ := by rw [Real.mul_rpow hK.le hz.le]; ring

def transitionMaximumSmallThreshold (a κ q η₀ : ℝ) : ℝ :=
  (η₀ / transitionScaleFactor a κ ^ q) ^ (1 / q)

theorem transitionMaximumSmallThreshold_pos {a κ q η₀ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hη : 0 < η₀) :
    0 < transitionMaximumSmallThreshold a κ q η₀ :=
  Real.rpow_pos_of_pos (div_pos hη (Real.rpow_pos_of_pos (transitionScaleFactor_pos ha hκ) _)) _

/-- The finite corollary, as a consequence of the nearby-threshold rectangle
estimate on the same observation array. -/
theorem transitionMaximum_relative_of_rectangleInput
    {a κ c q C η₀ : ℝ} (hCmp : TransitionRectangleComparisonInput.{u} a c q C η₀)
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hq : 2 < q) (hC : 0 ≤ C) (hη : 0 < η₀)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X)
    (hGap : transitionTwoSidedGap (correlation μ X) c)
    (hMom : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ)
    {x : ℝ} (hx : 1 ≤ x) (hdim : a * dimensionLog d ≤ x ^ 2)
    (hsample : κ * dimensionLog n ≤ dimensionLog d)
    (hSmall : transitionNormalizedThreshold n q (transitionAverageEnvelopeMoment μ X q) x ≤
      transitionMaximumSmallThreshold a κ q η₀) (kind : MaximumKind) :
    |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
      (C * transitionScaleFactor a κ ^ q) * transitionMaximumRate n q (transitionAverageEnvelopeMoment μ X q) x := by
  let M := transitionAverageEnvelopeMoment μ X q
  let K := transitionScaleFactor a κ
  let I := kind.transitionFaces d
  let b : TransitionFace d → ℝ := fun _ => x
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  have hq₀ : 0 < q := by linarith
  have hM : 0 ≤ M := transitionAverageEnvelopeMoment_nonneg μ X q
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hK : 0 < K ^ q := Real.rpow_pos_of_pos (transitionScaleFactor_pos ha hκ) _
  have hBound := (transitionRectangleRate_comparable hn h.dimension ha hκ hq₀ hM hx hdim hsample).2
  have hPower : transitionMaximumSmallThreshold a κ q η₀ ^ q = η₀ / K ^ q := by
    unfold transitionMaximumSmallThreshold
    change ((η₀ / K ^ q) ^ (1 / q)) ^ q = _
    rw [← Real.rpow_mul (div_nonneg hη.le hK.le), one_div_mul_cancel hq₀.ne', Real.rpow_one]
  have hRq : transitionMaximumRate n q M x ≤ η₀ / K ^ q := by
    have hPow := Real.rpow_le_rpow (transitionNormalizedThreshold_nonneg n q hM hx₀) hSmall hq₀.le
    rwa [transitionNormalizedThreshold_rpow hn hq₀ hM hx₀, hPower] at hPow
  have hSmallRect : transitionRectangleRate n d q M x ≤ η₀ := by
    refine hBound.trans ?_
    change K ^ q * transitionMaximumRate n q M x ≤ η₀
    rw [mul_comm]
    exact (le_div_iff₀ hK).1 hRq
  have hRel := hCmp h hGap hMom hx hdim I b (kind.transitionFaces_nonempty h.dimension)
    (kind.transitionNearbyThresholds d hc.le hx₀) hSmallRect
  have hCarrier : (transitionRectangle I b).carrier = (kind.rectangle d x).carrier :=
    kind.transitionRectangle_carrier hx₀
  unfold gaussianExitProbability exitProbability at hRel
  rw [hCarrier] at hRel
  change |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ _
    at hRel
  exact hRel.trans ((mul_le_mul_of_nonneg_left hBound hC).trans_eq (mul_assoc _ _ _).symm)


/-- With the transition comparison constants fixed, the finite bound for
both maxima has constants independent of the sample size, dimension, and rows. -/
theorem transitionMaximum_relative_of_rectangleTheorem
    (hRectangle : TransitionRectangleTheorem.{u})
    {a κ c q : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hq : 2 < q) (hq₃ : q ≤ 3) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X),
        transitionTwoSidedGap (correlation μ X) c →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        ∀ {x : ℝ}, 1 ≤ x → a * dimensionLog d ≤ x ^ 2 → κ * dimensionLog n ≤ dimensionLog d →
          transitionNormalizedThreshold n q (transitionAverageEnvelopeMoment μ X q) x ≤ s →
          ∀ kind : MaximumKind,
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤
            C * transitionMaximumRate n q (transitionAverageEnvelopeMoment μ X q) x := by
  obtain ⟨C, η₀, hC, hη, hCmp⟩ := hRectangle ha hc hc₁ hq hq₃
  refine ⟨transitionMaximumSmallThreshold a κ q η₀, C * transitionScaleFactor a κ ^ q,
    transitionMaximumSmallThreshold_pos ha hκ hη,
    mul_pos hC (Real.rpow_pos_of_pos (transitionScaleFactor_pos ha hκ) _), ?_⟩
  intro Ω _ μ _ n d X h hGap hMom x hx hdim hsample hSmall kind
  exact transitionMaximum_relative_of_rectangleInput hCmp ha hκ hc hq hC.le hη
    h hGap hMom hx hdim hsample hSmall kind

private theorem isLittleO_nat_rpow_iff_tendsto_div {F : ℕ → ℝ} {r : ℝ} :
    ((F =o[atTop] fun n : ℕ => (n : ℝ) ^ r)) ↔
      Tendsto (fun n : ℕ => F n / (n : ℝ) ^ r) atTop (𝓝 0) := by
  constructor
  · exact fun h => h.tendsto_div_nhds_zero
  · intro h
    apply isLittleO_of_tendsto' ?_ h
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hz
    exact ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) r).ne' hz).elim

/-- At transition thresholds the two little-o formulations of the range
are equivalent, including a growing averaged moment envelope. -/
theorem transitionMaximum_littleO_iff_momentDimension
    {d : ℕ → ℕ} {M x : ℕ → ℝ} {q a A : ℝ} (ha : 0 < a) (_hA : 0 < A)
    (hM : ∀ᶠ n in atTop, 0 ≤ M n) (hx : ∀ᶠ n in atTop, 0 ≤ x n)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hScales : ∀ᶠ n in atTop, a * dimensionLog (d n) ≤ x n ^ 2 ∧
      x n ^ 2 ≤ A * dimensionLog (d n)) :
    ((fun n => M n * x n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (1 / 2 - 1 / q)) ↔
      ((fun n => M n ^ 2 * dimensionLog (d n)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (1 - 2 / q)) := by
  rw [isLittleO_nat_rpow_iff_tendsto_div, isLittleO_nat_rpow_iff_tendsto_div]
  let U (n : ℕ) := M n * x n / (n : ℝ) ^ (1 / 2 - 1 / q)
  let V (n : ℕ) := M n ^ 2 * dimensionLog (d n) / (n : ℝ) ^ (1 - 2 / q)
  change Tendsto U atTop (𝓝 0) ↔ Tendsto V atTop (𝓝 0)
  have hU₀ : ∀ᶠ n in atTop, 0 ≤ U n := by
    filter_upwards [hM, hx] with n hMn hxn
    exact div_nonneg (mul_nonneg hMn hxn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hV₀ : ∀ᶠ n in atTop, 0 ≤ V n := by
    filter_upwards [hd] with n hdn
    exact div_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans
      (show 1 ≤ dimensionLog (d n) from log_exp_mul_nat_ge_one hdn)))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hUV : ∀ᶠ n in atTop, a * V n ≤ U n ^ 2 ∧ U n ^ 2 ≤ A * V n := by
    filter_upwards [hScales] with n hSn
    have hId : U n ^ 2 = M n ^ 2 * x n ^ 2 / (n : ℝ) ^ (1 - 2 / q) := by
      unfold U
      rw [div_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      congr 2
      push_cast
      ring
    rw [hId]
    constructor
    · have h := mul_le_mul_of_nonneg_left hSn.1 (sq_nonneg (M n))
      unfold V
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      nlinarith only [h]
    · have h := mul_le_mul_of_nonneg_left hSn.2 (sq_nonneg (M n))
      unfold V
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      nlinarith only [h]
  constructor
  · intro h
    have hu : Tendsto (fun n => U n ^ 2) atTop (𝓝 0) := by simpa using h.pow 2
    have ht : Tendsto (fun n => U n ^ 2 / a) atTop (𝓝 0) := by simpa using hu.div_const a
    apply squeeze_zero' hV₀ _ ht
    filter_upwards [hUV] with n hn
    exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hn.1)
  · intro h
    have ht : Tendsto (fun n => A * V n) atTop (𝓝 0) := by simpa using h.const_mul A
    have hu : Tendsto (fun n => U n ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (hUV.mono fun _ hn => hn.2) ht
    have hs : Tendsto (fun n => Real.sqrt (U n ^ 2)) atTop (𝓝 0) := by simpa using hu.sqrt
    exact hs.congr' (hU₀.mono fun _ hn => Real.sqrt_sq hn)


/-- For a positive moving envelope, the normalized cutoff condition is
equivalent to absorbing the envelope into the numerator. -/
theorem transitionCutoff_littleO_iff_product {M b : ℕ → ℝ} {q : ℝ} (hq : 2 < q)
    (hM : ∀ᶠ n in atTop, 0 < M n) :
    (b =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / (2 * q)) / M n) ↔
      ((fun n => M n * b n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (1 / 2 - 1 / q)) := by
  have hq₀ : 0 < q := by linarith
  have hExp : (q - 2) / (2 * q) = (1 / 2 - 1 / q : ℝ) := by field_simp [hq₀.ne']
  rw [hExp, isLittleO_nat_rpow_iff_tendsto_div]
  have hRatio : (fun n : ℕ => b n / ((n : ℝ) ^ (1 / 2 - 1 / q) / M n)) =
      (fun n : ℕ => M n * b n / (n : ℝ) ^ (1 / 2 - 1 / q)) := by
    funext n
    rw [div_div_eq_mul_div, mul_comm]
  constructor
  · intro h
    simpa only [hRatio] using h.tendsto_div_nhds_zero
  · intro h
    apply isLittleO_of_tendsto' ?_ (by rwa [hRatio])
    filter_upwards [eventually_gt_atTop (0 : ℕ), hM] with n hn hMn hz
    exact ((div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) _) hMn).ne' hz).elim

/-- A moving envelope bound and the printed cutoff little-o condition give
a single sample-size threshold for all eligible dimensions, arrays, maxima,
and thresholds. -/
theorem eventually_transitionMaximum_relative_of_rectangleInput
    {a κ c q C η₀ : ℝ} (hCmp : TransitionRectangleComparisonInput.{u} a c q C η₀)
    (ha : 0 < a) (hκ : 0 < κ) (hc : 0 < c) (hq : 2 < q) (hC : 0 ≤ C) (hη : 0 < η₀)
    {M b : ℕ → ℝ} (hM : ∀ᶠ n in atTop, 0 ≤ M n)
    (hb : b =o[atTop] fun n : ℕ => (n : ℝ) ^ ((q - 2) / (2 * q)) / M n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ (d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → Vector d) (h : Observations μ X),
        transitionTwoSidedGap (correlation μ X) c →
        (∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) μ) →
        transitionAverageEnvelopeMoment μ X q ≤ M n →
        ∀ (kind : MaximumKind) (x : ℝ), 1 ≤ x → x ≤ b n →
          a * dimensionLog d ≤ x ^ 2 → κ * dimensionLog n ≤ dimensionLog d →
          |maximumExit kind μ (selfNormalizedSum X) x / maximumExit kind h.gaussianTarget id x - 1| ≤ ε := by
  let U (n : ℕ) := 2 * (M n * b n / (n : ℝ) ^ (1 / 2 - 1 / q))
  let K := C * transitionScaleFactor a κ ^ q
  have hq₀ : 0 < q := by linarith
  have hExp : (q - 2) / (2 * q) = (1 / 2 - 1 / q : ℝ) := by
    field_simp [hq₀.ne']
  rw [hExp] at hb
  have hLim : Tendsto (fun n : ℕ => M n * b n / (n : ℝ) ^ (1 / 2 - 1 / q)) atTop (𝓝 0) := by
    simpa only [div_div_eq_mul_div, mul_comm] using hb.tendsto_div_nhds_zero
  have hU : Tendsto U atTop (𝓝 0) := by simpa only [U, mul_zero] using hLim.const_mul 2
  have hPow : Tendsto (fun n => U n ^ q) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hq₀.ne'] using hU.rpow_const (Or.inr hq₀.le)
  have hK₀ : 0 ≤ K := mul_nonneg hC (Real.rpow_nonneg (transitionScaleFactor_pos ha hκ).le _)
  have hEnd : Tendsto (fun n => K * U n ^ q) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul K
  filter_upwards [hM, hU.eventually_le_const (transitionMaximumSmallThreshold_pos ha hκ (q := q) hη),
    hEnd.eventually_le_const hε] with n hMn hSmall hEndn
  intro d Ω _ μ _ X h hGap hMom hEnvelope kind x hx hxb hdim hsample
  let m := transitionAverageEnvelopeMoment μ X q
  have hm : 0 ≤ m := transitionAverageEnvelopeMoment_nonneg μ X q
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hArg : transitionNormalizedThreshold n q m x ≤ U n := by
    unfold transitionNormalizedThreshold U
    calc
      _ ≤ M n * (2 * b n) / (n : ℝ) ^ (1 / 2 - 1 / q) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hEnvelope (by linarith) (by positivity) hMn)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by ring
  have hRel := transitionMaximum_relative_of_rectangleInput hCmp ha hκ hc hq hC hη h hGap hMom
    hx hdim hsample (hArg.trans hSmall) kind
  refine hRel.trans ?_
  rw [← transitionNormalizedThreshold_rpow ((by decide : 0 < 2).trans_le h.sampleSize) hq₀ hm hx₀]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (transitionNormalizedThreshold_nonneg n q hm hx₀) hArg hq₀.le) hK₀).trans hEndn

end

end ModerateDeviations
