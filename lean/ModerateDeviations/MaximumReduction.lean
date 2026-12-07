import ModerateDeviations.Model
import GenericChaining.GaussianMinoration
import RectangleCLTCompanion.SubexponentialGaussian

/-!
# Coordinate restriction and the two branches of the maximum reduction

The reduction uses the actual Gaussian marginal of the smaller observation
array. The stochastic Slepian comparison is an explicit input. The tail
bound for the comparison law follows from the checked scalar Gaussian bounds.
-/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators NNReal

noncomputable section

inductive MaximumKind where
  | oneSided
  | absolute

def MaximumKind.value (kind : MaximumKind) {d : ℕ} (hd : 0 < d) (z : Vector d) : ℝ :=
  match kind with
  | .oneSided => oneSidedMaximum hd z
  | .absolute => absoluteMaximum z

def MaximumKind.rectangle (kind : MaximumKind) (d : ℕ) (x : ℝ) : ClosedRectangle d :=
  match kind with
  | .oneSided => oneSidedMaximumRectangle d x
  | .absolute => absoluteMaximumRectangle d x

theorem MaximumKind.mem_rectangle (kind : MaximumKind) {d : ℕ} (hd : 0 < d)
    (z : Vector d) (x : ℝ) :
    z ∈ (kind.rectangle d x).carrier ↔ kind.value hd z ≤ x := by
  cases kind
  · exact mem_oneSidedMaximumRectangle_iff hd z x
  · exact mem_absoluteMaximumRectangle_iff hd z x

theorem MaximumKind.coordinate_le (kind : MaximumKind) {d : ℕ} (hd : 0 < d)
    (z : Vector d) (j : Fin d) : z j ≤ kind.value hd z := by
  cases kind
  · exact Finset.le_sup' z (Finset.mem_univ j)
  · exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j)

theorem oneSidedMaximum_le_absoluteMaximum {d : ℕ} (hd : 0 < d) (z : Vector d) :
    oneSidedMaximum hd z ≤ absoluteMaximum z := by
  unfold oneSidedMaximum
  apply Finset.sup'_le
  intro j _
  exact MaximumKind.absolute.coordinate_le hd z j

def maximumExit {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (kind : MaximumKind) (μ : Measure Ω) (Y : Ω → Vector d) (x : ℝ) : ℝ :=
  exitProbability μ Y (kind.rectangle d x)

theorem maximumExit_eq_tail {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (kind : MaximumKind) (hd : 0 < d) (μ : Measure Ω) (Y : Ω → Vector d) (x : ℝ) :
    maximumExit kind μ Y x = μ.real {ω | x < kind.value hd (Y ω)} := by
  unfold maximumExit exitProbability
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_preimage, kind.mem_rectangle hd, not_le,
    Set.mem_setOf_eq]

def firstCoordinates {m d : ℕ} (hmd : m ≤ d) (z : Vector d) : Vector m :=
  fun j => z (Fin.castLE hmd j)

theorem measurable_firstCoordinates {m d : ℕ} (hmd : m ≤ d) : Measurable (firstCoordinates hmd) :=
  measurable_pi_iff.mpr (fun j => measurable_pi_apply (Fin.castLE hmd j))

theorem norm_firstCoordinates_le {m d : ℕ} (hmd : m ≤ d) (z : Vector d) :
    ‖firstCoordinates hmd z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    (fun j => norm_le_pi_norm z (Fin.castLE hmd j))

theorem maximum_firstCoordinates_le {m d : ℕ} (kind : MaximumKind)
    (hm : 0 < m) (hmd : m ≤ d) (z : Vector d) :
    kind.value hm (firstCoordinates hmd z) ≤ kind.value (hm.trans_le hmd) z := by
  cases kind
  · change oneSidedMaximum hm (firstCoordinates hmd z) ≤ oneSidedMaximum (hm.trans_le hmd) z
    unfold oneSidedMaximum
    apply Finset.sup'_le
    intro j _
    exact Finset.le_sup' z (Finset.mem_univ (Fin.castLE hmd j))
  · exact norm_firstCoordinates_le hmd z

theorem maximumExit_firstCoordinates_le {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (kind : MaximumKind) (hm : 0 < m) (hmd : m ≤ d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Vector d) (x : ℝ) :
    maximumExit kind μ (firstCoordinates hmd ∘ Y) x ≤ maximumExit kind μ Y x := by
  rw [maximumExit_eq_tail kind hm, maximumExit_eq_tail kind (hm.trans_le hmd)]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  exact lt_of_lt_of_le hω (maximum_firstCoordinates_le kind hm hmd (Y ω))

theorem maximumExit_oneSided_le_absolute {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Vector d) (x : ℝ) :
    maximumExit .oneSided μ Y x ≤ maximumExit .absolute μ Y x := by
  rw [maximumExit_eq_tail .oneSided hd, maximumExit_eq_tail .absolute hd]
  exact measureReal_mono (fun ω hω => lt_of_lt_of_le hω (oneSidedMaximum_le_absoluteMaximum hd (Y ω)))

def firstObservationArray {Ω : Type*} {n m d : ℕ} (hmd : m ≤ d)
    (X : Fin n → Ω → Vector d) : Fin n → Ω → Vector m :=
  fun i ω => firstCoordinates hmd (X i ω)

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
  {μ : Measure Ω} {X : Fin n → Ω → Vector d}

theorem firstObservations (h : Observations μ X) (hm : 0 < m) (hmd : m ≤ d) :
    Observations μ (firstObservationArray hmd X) where
  sampleSize := h.sampleSize
  dimension := hm
  measurable i := (measurable_firstCoordinates hmd).comp (h.measurable i)
  independent := h.independent.comp (fun _ => firstCoordinates hmd)
    (fun _ => measurable_firstCoordinates hmd)
  centered i j := h.centered i (Fin.castLE hmd j)
  squareIntegrable i j := h.squareIntegrable i (Fin.castLE hmd j)
  aggregateVariance j := h.aggregateVariance (Fin.castLE hmd j)

theorem firstObservations_bounded {B : ℝ}
    (hmd : m ≤ d) (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    ∀ i, ∀ᵐ ω ∂μ, ‖firstObservationArray hmd X i ω‖ ≤ B := by
  intro i
  filter_upwards [hEnvelope i] with ω hω
  exact (norm_firstCoordinates_le hmd (X i ω)).trans hω

theorem ordinarySum_firstObservations (hmd : m ≤ d) :
    ordinarySum (firstObservationArray hmd X) = firstCoordinates hmd ∘ ordinarySum X := by
  funext ω j
  simp only [ordinarySum, normalizedObservationSum, sumVector, firstObservationArray,
    firstCoordinates, Function.comp_apply, Pi.smul_apply, Finset.sum_apply]

theorem selfNormalizedSum_firstObservations (hmd : m ≤ d) :
    selfNormalizedSum (firstObservationArray hmd X) =
      firstCoordinates hmd ∘ selfNormalizedSum X := by
  funext ω j
  simp only [selfNormalizedSum, ordinarySum_firstObservations, Function.comp_apply,
    firstCoordinates, empiricalSecondMoment, firstObservationArray]

variable [IsProbabilityMeasure μ]

theorem correlation_firstObservations (h : Observations μ X) (hm : 0 < m) (hmd : m ≤ d)
    (j l : Fin m) :
    correlation μ (firstObservationArray hmd X) j l =
      correlation μ X (Fin.castLE hmd j) (Fin.castLE hmd l) := by
  rw [(h.firstObservations hm hmd).correlation_apply, h.correlation_apply]
  rfl

/-- Restriction of a singular Gaussian law is identified by its actual
marginal covariance, through a rectangular factor. -/
theorem gaussianTarget_firstObservations (h : Observations μ X) (hm : 0 < m) (hmd : m ≤ d) :
    h.gaussianTarget.map (firstCoordinates hmd) = (h.firstObservations hm hmd).gaussianTarget := by
  let D : Matrix (Fin m) (Fin d) ℝ := fun j l => h.gaussianFactor (Fin.castLE hmd j) l
  let h' := h.firstObservations hm hmd
  have hgram : D * D.transpose = h'.gaussianFactor * h'.gaussianFactor.transpose := by
    ext j l
    rw [h'.gaussianFactor_covariance, h.correlation_firstObservations hm hmd, ← h.gaussianFactor_covariance]
    simp only [D, Matrix.mul_apply, Matrix.transpose_apply]
  change ((standardGaussian d).map h.gaussianFactor.mulVec).map (firstCoordinates hmd) =
    gaussianLaw h'.gaussianFactor
  rw [Measure.map_map (measurable_firstCoordinates hmd) (measurable_mulVec h.gaussianFactor)]
  exact rectangularGaussianLaw_eq_gaussianLaw D h'.gaussianFactor hgram

theorem gaussianMaximumExit_firstObservations_le (h : Observations μ X)
    (hm : 0 < m) (hmd : m ≤ d) (kind : MaximumKind) (x : ℝ) :
    maximumExit kind (h.firstObservations hm hmd).gaussianTarget id x ≤
      maximumExit kind h.gaussianTarget id x := by
  have hmap : maximumExit kind (h.firstObservations hm hmd).gaussianTarget id x =
      maximumExit kind h.gaussianTarget (firstCoordinates hmd) x := by
    rw [← h.gaussianTarget_firstObservations hm hmd, maximumExit, maximumExit, exitProbability,
      exitProbability, Set.preimage_id]
    simp only [Measure.real, Measure.map_apply (measurable_firstCoordinates hmd)
      ((kind.rectangle m x).measurableSet_carrier.compl), Set.preimage_compl]
  rw [hmap]
  exact maximumExit_firstCoordinates_le kind hm hmd h.gaussianTarget id x

end Observations

/-- A standard normal marginal gives the small-dimension branch's Gaussian
tail floor for either maximum. -/
theorem gaussianMaximumExit_ge_standardUpperTail {d : ℕ} (hd : 0 < d)
    (kind : MaximumKind) (A : Matrix (Fin d) (Fin d) ℝ)
    (hdiag : ∀ j, (A * A.transpose) j j = 1) {x b : ℝ} (hxb : x ≤ b) :
    (gaussianReal 0 1).real (Set.Ioi b) ≤ maximumExit kind (gaussianLaw A) id x := by
  let j : Fin d := ⟨0, hd⟩
  rw [maximumExit_eq_tail kind hd]
  calc
    _ = ((gaussianLaw A).map (fun z => z j)).real (Set.Ioi b) := by
      rw [gaussianLaw_map_eval_eq_standard A j (hdiag j)]
    _ = (gaussianLaw A).real {z | b < z j} := by
      simp only [Measure.real, Measure.map_apply (measurable_pi_apply j) measurableSet_Ioi] <;> rfl
    _ ≤ _ := measureReal_mono (fun z hz =>
      lt_of_le_of_lt hxb (lt_of_lt_of_le hz (kind.coordinate_le hd z j)))

theorem standardUpperTail_pos {b : ℝ} (hb : 0 ≤ b) :
    0 < (gaussianReal 0 1).real (Set.Ioi b) := by
  have htail := GenericChaining.standardGaussian_upper_tail_exp_lower_bound
    (show 0 ≤ b + 1 by positivity)
  exact lt_of_lt_of_le (by positivity) (htail.trans (measureReal_mono
    (fun t ht => lt_of_lt_of_le (by linarith : b < b + 1) ht)))

/-- The scalar transfer in the large-dimension branch. Both full tails
dominate their restricted counterparts. -/
theorem maximum_relative_of_saturated_projection {p s p₀ s₀ δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (hε : 0 ≤ ε)
    (hSat : 1 - δ ≤ p₀) (hp₀ : p₀ ≤ p) (hs₀ : s₀ ≤ s) (hp : p ≤ 1) (hs : s ≤ 1)
    (hRel : |s₀ / p₀ - 1| ≤ ε) : |s / p - 1| ≤ 2 * (δ + ε) := by
  have hp₀pos : 0 < p₀ := by linarith
  have hppos : 0 < p := hp₀pos.trans_le hp₀
  have hL : (1 - ε) * p₀ ≤ s₀ := by
    apply (le_div_iff₀ hp₀pos).mp
    linarith [(abs_le.mp hRel).1]
  have hEp : ε * p₀ ≤ ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp₀.trans hp) hε
  have hsL : 1 - δ - ε ≤ s := by nlinarith only [hL, hEp, hSat, hs₀]
  have hAbs : |s - p| ≤ δ + ε := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show s / p - 1 = (s - p) / p by field_simp [hppos.ne'] <;> ring,
    abs_div, abs_of_pos hppos]
  apply (div_le_iff₀ hppos).mpr
  exact hAbs.trans (by nlinarith [mul_nonneg (add_nonneg hδ hε) (show 0 ≤ 2 * p - 1 by linarith)])

inductive MaximumStatistic where
  | ordinary
  | selfNormalized

def MaximumStatistic.vector (statistic : MaximumStatistic) {Ω : Type*} {n d : ℕ}
    (X : Fin n → Ω → Vector d) : Ω → Vector d :=
  match statistic with
  | .ordinary => ordinarySum X
  | .selfNormalized => selfNormalizedSum X

theorem MaximumStatistic.vector_firstObservations (statistic : MaximumStatistic)
    {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ} {X : Fin n → Ω → Vector d} (hmd : m ≤ d) :
    statistic.vector (firstObservationArray hmd X) = firstCoordinates hmd ∘ statistic.vector X := by
  cases statistic
  · exact Observations.ordinarySum_firstObservations hmd
  · exact Observations.selfNormalizedSum_firstObservations hmd

/-- Both branches of the dimension reduction. The rectangle input is used at
the scalar Gaussian tail level in small dimension and at one half on the
large-dimension projection. The conclusion covers both statistics and maxima. -/
theorem maximumExit_dimension_reduction {Ω : Type*} [MeasurableSpace Ω]
    {n d m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}
    (h : Observations μ X) (hm : 0 < m) (kind : MaximumKind) (statistic : MaximumStatistic)
    {x b ε δ : ℝ} (hxb : x ≤ b) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hRectangle : ∀ q : ℕ, ∀ (hq : 0 < q) (hqd : q ≤ d), q ≤ m →
      let hqObs := h.firstObservations hq hqd
      ∀ (R : ClosedRectangle q),
        (if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2) ≤
          gaussianExitProbability hqObs.gaussianTarget R →
        |exitProbability μ (statistic.vector (firstObservationArray hqd X)) R /
          gaussianExitProbability hqObs.gaussianTarget R - 1| ≤ ε)
    (hSaturation : ∀ hmd : m ≤ d, m < d →
      1 - δ ≤ maximumExit .oneSided (h.firstObservations hm hmd).gaussianTarget id x) :
    |maximumExit kind μ (statistic.vector X) x /
      maximumExit kind h.gaussianTarget id x - 1| ≤ 2 * (δ + ε) := by
  by_cases hdm : d ≤ m
  · have hTail := gaussianMaximumExit_ge_standardUpperTail h.dimension kind h.gaussianFactor
      (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal]) hxb
    have hSmall := hRectangle d h.dimension le_rfl hdm (kind.rectangle d x)
    change (if d ≤ m then (gaussianReal 0 1).real (Set.Ioi b) else 1 / 2) ≤
        maximumExit kind h.gaussianTarget id x →
      |maximumExit kind μ (statistic.vector X) x /
        maximumExit kind h.gaussianTarget id x - 1| ≤ ε at hSmall
    exact (hSmall (by simpa only [if_pos hdm] using hTail)).trans (by linarith)
  · have hlt : m < d := by omega
    let hmd : m ≤ d := hlt.le
    let hProj := h.firstObservations hm hmd
    have hSat : 1 - δ ≤ maximumExit kind hProj.gaussianTarget id x := by
      cases kind
      · exact hSaturation hmd hlt
      · exact (hSaturation hmd hlt).trans
          (maximumExit_oneSided_le_absolute hm hProj.gaussianTarget id x)
    have hFloor : 1 / 2 ≤ maximumExit kind hProj.gaussianTarget id x := by linarith
    have hRel := hRectangle m hm hmd le_rfl (kind.rectangle m x)
      (by simpa only [if_neg hdm, gaussianExitProbability, maximumExit] using hFloor)
    have hY : maximumExit kind μ (statistic.vector (firstObservationArray hmd X)) x ≤
        maximumExit kind μ (statistic.vector X) x := by
      rw [statistic.vector_firstObservations]
      exact maximumExit_firstCoordinates_le kind hm hmd μ (statistic.vector X) x
    have hP := h.gaussianMaximumExit_firstObservations_le hm hmd kind x
    have hP₁ : maximumExit kind h.gaussianTarget id x ≤ 1 := measureReal_le_one
    have hS₁ : maximumExit kind μ (statistic.vector X) x ≤ 1 := measureReal_le_one
    exact maximum_relative_of_saturated_projection hδ hδhalf hε hSat hP hY hP₁ hS₁ hRel

/-- The logarithmic upper bound for the inverse standard normal tail,
using a universal constant supplied by the pinned scalar tail theorem. -/
theorem log_inv_standardUpperTail_le {b : ℝ} (hb : 0 ≤ b) :
    Real.log (1 / (gaussianReal 0 1).real (Set.Ioi b)) ≤
      -Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) + (b + 1) ^ 2 := by
  let C := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : C * Real.exp (-(b + 1) ^ 2) ≤ (gaussianReal 0 1).real (Set.Ioi b) :=
    (GenericChaining.standardGaussian_upper_tail_exp_lower_bound (show 0 ≤ b + 1 by positivity)).trans
      (measureReal_mono (fun t ht => lt_of_lt_of_le (by linarith : b < b + 1) ht))
  have hlog := Real.log_le_log (mul_pos hC (Real.exp_pos _)) hbound
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  change _ ≤ -Real.log C + (b + 1) ^ 2
  linarith

/-- A common Gaussian scalar plus independent coordinate noise. -/
def equicorrelatedGaussianVector {m : ℕ} (c : ℝ) (z : ℝ × Vector m) : Vector m :=
  fun j => Real.sqrt (1 - c) * z.1 + Real.sqrt c * z.2 j

theorem measurable_equicorrelatedGaussianVector (m : ℕ) (c : ℝ) :
    Measurable (equicorrelatedGaussianVector (m := m) c) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_const.mul measurable_fst).add
    (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))

def equicorrelatedGaussianLaw (m : ℕ) (c : ℝ) : Measure (Vector m) :=
  (((gaussianReal 0 1).prod (standardGaussian m)).map (equicorrelatedGaussianVector c))

instance (m : ℕ) (c : ℝ) : IsProbabilityMeasure (equicorrelatedGaussianLaw m c) :=
  isProbabilityMeasure_map (measurable_equicorrelatedGaussianVector m c).aemeasurable

/-- The probability cost of the two bad events in the equicorrelated bound. -/
def equicorrelatedMissBound (m : ℕ) (a v : ℝ) : ℝ :=
  Real.exp (-a ^ 2 / 2) + Real.exp (-(m : ℝ) *
    (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) * Real.exp (-v ^ 2)))

private theorem standardGaussian_lower_tail_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Iio (-a)) ≤ Real.exp (-a ^ 2 / 2) := by
  have hmgf (t : ℝ) : mgf (fun z : ℝ => -z) (gaussianReal 0 1) t =
      Real.exp (((1 : ℝ≥0) : ℝ) ^ 2 * t ^ 2 / 2) := by
    change mgf (-(id : ℝ → ℝ)) (gaussianReal 0 1) t = _
    rw [mgf_neg, standardRealGaussian_mgf]
    simp only [neg_sq, NNReal.coe_one, one_pow, one_mul]
  have h := GenericChaining.gaussian_mgf_upper_tail (μ := gaussianReal 0 1)
    (Z := fun z : ℝ => -z) (1 : ℝ≥0) (by norm_num) hmgf ha
  have hsubset : Set.Iio (-a) ⊆ {z : ℝ | a ≤ -z} := fun z hz => by
    change a ≤ -z
    linarith [show z < -a from hz]
  exact (measureReal_mono hsubset).trans
    (by simpa only [NNReal.coe_one, one_pow, mul_one] using h)

/-- A finite Gaussian saturation bound for the actual equicorrelated law.
The threshold condition is the lower bound on the common and independent
terms on the two good events. -/
theorem maximumExit_equicorrelated_lower {m : ℕ} (hm : 0 < m)
    {c a v x : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hsep : x < Real.sqrt (1 - c) * (-a) + Real.sqrt c * v) :
    1 - equicorrelatedMissBound m a v ≤ maximumExit .oneSided (equicorrelatedGaussianLaw m c) id x := by
  let goodCommon := Set.Ici (-a)
  let goodIndependent : Set (Vector m) := {z | ∃ j, v ≤ z j}
  let P := (gaussianReal 0 1).prod (standardGaussian m)
  let F := (gaussianReal 0 1).real goodCommon
  let K := (standardGaussian m).real goodIndependent
  have hF : 1 - Real.exp (-a ^ 2 / 2) ≤ F := by
    have h := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
      (s := Set.Iio (-a)) measurableSet_Iio
    rw [Set.compl_Iio, measureReal_univ_eq_one] at h
    change _ ≤ (gaussianReal 0 1).real (Set.Ici (-a))
    linarith [standardGaussian_lower_tail_le ha]
  have hK : 1 - Real.exp (-(m : ℝ) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) * Real.exp (-v ^ 2))) ≤ K := by
    exact GenericChaining.standardGaussian_exists_ge_exp_lower_bound m hv
  have hF₁ : F ≤ 1 := measureReal_le_one
  have hK₁ : K ≤ 1 := measureReal_le_one
  have hprod : 1 - equicorrelatedMissBound m a v ≤ F * K := by
    unfold equicorrelatedMissBound
    nlinarith only [hF, hK, mul_nonneg (sub_nonneg.mpr hF₁) (sub_nonneg.mpr hK₁)]
  have hsubset : Set.prod goodCommon goodIndependent ⊆
      {z | x < MaximumKind.oneSided.value hm (equicorrelatedGaussianVector c z)} := by
    intro z hz
    obtain ⟨j, hj⟩ := hz.2
    exact hsep.trans_le ((add_le_add
      (mul_le_mul_of_nonneg_left (show -a ≤ z.1 from hz.1) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg _))).trans
      (MaximumKind.oneSided.coordinate_le hm (equicorrelatedGaussianVector c z) j))
  have hmeas : MeasurableSet {z : Vector m | x < MaximumKind.oneSided.value hm z} := by
    have hset : {z : Vector m | x < MaximumKind.oneSided.value hm z} =
        (MaximumKind.oneSided.rectangle m x).carrierᶜ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, MaximumKind.mem_rectangle .oneSided hm, not_le]
    rw [hset]
    exact (MaximumKind.oneSided.rectangle m x).measurableSet_carrier.compl
  rw [maximumExit_eq_tail .oneSided hm]
  calc
    _ ≤ F * K := hprod
    _ = P.real (Set.prod goodCommon goodIndependent) := (measureReal_prod_prod _ _).symm
    _ ≤ P.real {z | x < MaximumKind.oneSided.value hm (equicorrelatedGaussianVector c z)} :=
      measureReal_mono hsubset
    _ = _ := by
      change _ = (P.map (equicorrelatedGaussianVector c)).real
        {z | x < MaximumKind.oneSided.value hm z}
      simp only [Measure.real,
        Measure.map_apply (measurable_equicorrelatedGaussianVector m c) hmeas] <;> rfl

/-- The stochastic Slepian comparison needed by the large-dimension branch.
The public Gaussian width ordering compares expectations. Here the
required conclusion compares the tail probabilities at each threshold. -/
def SlepianEquicorrelatedInput : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {c : ℝ}, 0 < c → c ≤ 1 →
    ∀ A : Matrix (Fin m) (Fin m) ℝ,
      (∀ j, (A * A.transpose) j j = 1) →
      (∀ j l, j ≠ l → (A * A.transpose) j l ≤ 1 - c) →
      ∀ x : ℝ, maximumExit .oneSided (equicorrelatedGaussianLaw m c) id x ≤
        maximumExit .oneSided (gaussianLaw A) id x

/-- The large-dimension Gaussian input is reduced to a stochastic Slepian
comparison and a deterministic bound on the two Gaussian tail costs. -/
theorem Observations.maximumExit_firstObservations_saturation
    {Ω : Type*} [MeasurableSpace Ω] {n d m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → Vector d} (h : Observations μ X) (hm : 0 < m) (hmd : m ≤ d)
    (hSlepian : SlepianEquicorrelatedInput) {c a v x δ : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hgap : ∀ j l, j ≠ l → correlation μ X j l ≤ 1 - c)
    (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hsep : x < Real.sqrt (1 - c) * (-a) + Real.sqrt c * v)
    (hMiss : equicorrelatedMissBound m a v ≤ δ) :
    1 - δ ≤ maximumExit .oneSided (h.firstObservations hm hmd).gaussianTarget id x := by
  let h' := h.firstObservations hm hmd
  have hdiag (j : Fin m) : (h'.gaussianFactor * h'.gaussianFactor.transpose) j j = 1 := by
    rw [h'.gaussianFactor_covariance, h'.correlation_diagonal]
  have hgap' (j l : Fin m) (hjl : j ≠ l) :
      (h'.gaussianFactor * h'.gaussianFactor.transpose) j l ≤ 1 - c := by
    rw [h'.gaussianFactor_covariance, h.correlation_firstObservations hm hmd]
    exact hgap _ _ (fun hEq => hjl (Fin.castLE_injective hmd hEq))
  exact (sub_le_sub_left hMiss 1).trans
    ((maximumExit_equicorrelated_lower hm ha hv hsep).trans
      (hSlepian hm hc hc₁ h'.gaussianFactor hdiag hgap' x))

end

end ModerateDeviations
