import ModerateDeviations.CoordinateNet
import ModerateDeviations.BoundedRelative
import ModerateDeviations.Boundary
import ModerateDeviations.Quantiles
import RectangleCLTCompanion.SubexponentialGaussian
import Mathlib.Probability.Moments.SubGaussian

/-! Coordinate restriction, displacement, and the probability transfer in Appendix D. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory Set RectangleCLT RectangleCLT.Companion RectangleCLTArxivV1
open scoped BigOperators NNReal

noncomputable section

def netCoordinates {m d : ℕ} (select : Fin m → Fin d) (z : Vector d) : Vector m :=
  fun j => z (select j)

theorem measurable_netCoordinates {m d : ℕ} (select : Fin m → Fin d) :
    Measurable (netCoordinates select) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (select j)

theorem norm_netCoordinates_le {m d : ℕ} (select : Fin m → Fin d) (z : Vector d) :
    ‖netCoordinates select z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr (fun j => norm_le_pi_norm z (select j))

def netObservationArray {Ω : Type*} {m n d : ℕ} (select : Fin m → Fin d)
    (X : Fin n → Ω → Vector d) : Fin n → Ω → Vector m :=
  fun i ω => netCoordinates select (X i ω)

theorem ordinarySum_netObservationArray {Ω : Type*} {m n d : ℕ}
    (select : Fin m → Fin d) (X : Fin n → Ω → Vector d) :
    ordinarySum (netObservationArray select X) = netCoordinates select ∘ ordinarySum X := by
  funext ω j
  simp only [ordinarySum, normalizedObservationSum, sumVector, netObservationArray, netCoordinates,
    Function.comp_apply, Pi.smul_apply, Finset.sum_apply]

namespace Observations

variable {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
  {μ : Measure Ω} {X : Fin n → Ω → Vector d}

theorem netObservations (h : Observations μ X) (hm : 0 < m) (select : Fin m → Fin d) :
    Observations μ (netObservationArray select X) where
  sampleSize := h.sampleSize
  dimension := hm
  measurable i := (measurable_netCoordinates select).comp (h.measurable i)
  independent := h.independent.comp (fun _ => netCoordinates select)
    (fun _ => measurable_netCoordinates select)
  centered i j := h.centered i (select j)
  squareIntegrable i j := h.squareIntegrable i (select j)
  aggregateVariance j := h.aggregateVariance (select j)

theorem netObservations_bounded (select : Fin m → Fin d) {B : ℝ}
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B) :
    ∀ i, ∀ᵐ ω ∂μ, ‖netObservationArray select X i ω‖ ≤ B := by
  intro i
  filter_upwards [hEnvelope i] with ω hω
  exact (norm_netCoordinates_le select (X i ω)).trans hω

variable [IsProbabilityMeasure μ]

theorem correlation_netObservations (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) (j l : Fin m) :
    correlation μ (netObservationArray select X) j l = correlation μ X (select j) (select l) := by
  rw [(h.netObservations hm select).correlation_apply, h.correlation_apply]
  rfl

/-- The net target is the exact marginal of the original, possibly singular Gaussian. -/
theorem gaussianTarget_netObservations (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) :
    h.gaussianTarget.map (netCoordinates select) = (h.netObservations hm select).gaussianTarget := by
  let D : Matrix (Fin m) (Fin d) ℝ := fun j l => h.gaussianFactor (select j) l
  let hNet := h.netObservations hm select
  have hGram : D * D.transpose = hNet.gaussianFactor * hNet.gaussianFactor.transpose := by
    ext j l
    rw [hNet.gaussianFactor_covariance, h.correlation_netObservations hm select,
      ← h.gaussianFactor_covariance]
    simp only [D, Matrix.mul_apply, Matrix.transpose_apply]
  change ((standardGaussian d).map h.gaussianFactor.mulVec).map (netCoordinates select) =
    gaussianLaw hNet.gaussianFactor
  rw [Measure.map_map (measurable_netCoordinates select) (measurable_mulVec h.gaussianFactor)]
  exact rectangularGaussianLaw_eq_gaussianLaw D hNet.gaussianFactor hGram

theorem gaussianWidth_netObservations_le (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) : (h.netObservations hm select).gaussianWidth ≤ h.gaussianWidth := by
  have hNetMeas : Measurable (fun z : Vector d => ‖netCoordinates select z‖) :=
    (measurable_netCoordinates select).norm
  have hNorm : Integrable (fun z : Vector d => ‖z‖) h.gaussianTarget :=
    gaussianLaw_integrable_norm h.gaussianFactor
  have hNetNorm : Integrable (fun z : Vector d => ‖netCoordinates select z‖) h.gaussianTarget :=
    hNorm.mono' hNetMeas.aestronglyMeasurable (ae_of_all _ (fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg (netCoordinates select z))]
      exact norm_netCoordinates_le select z))
  have hMap : (∫ z : Vector m, ‖z‖ ∂(h.netObservations hm select).gaussianTarget) =
      ∫ z : Vector d, ‖netCoordinates select z‖ ∂h.gaussianTarget := by
    rw [← h.gaussianTarget_netObservations hm select]
    exact integral_map (measurable_netCoordinates select).aemeasurable
      measurable_norm.aestronglyMeasurable
  change (∫ z : Vector m, ‖z‖ ∂(h.netObservations hm select).gaussianTarget) ≤
    ∫ z : Vector d, ‖z‖ ∂h.gaussianTarget
  rw [hMap]
  exact integral_mono hNetNorm hNorm (norm_netCoordinates_le select)

end Observations

/-- Moving a vector by at most a second radius adds that radius to its rectangle shift. -/
theorem ClosedRectangle.mem_shiftedRect_add_of_distance {d : ℕ} (A : ClosedRectangle d)
    {x y : Vector d} {a b : ℝ}
    (hDistance : ∀ j, |x j - y j| ≤ b) (hx : x ∈ (A.shiftedRect a).carrier) :
    y ∈ (A.shiftedRect (a + b)).carrier := by
  rw [A.mem_shiftedRect] at hx ⊢
  intro j
  have hj := abs_le.mp (hDistance j)
  exact ⟨(hx j).1.trans (EReal.coe_le_coe_iff.mpr (by linarith [hj.2])),
    (EReal.coe_le_coe_iff.mpr (by linarith [hj.1])).trans (hx j).2⟩

/-- The displacement of the self-normalized statistic from a representative ordinary sum.
The numerator bound is only required at the representative. -/
theorem selfNormalized_net_displacement {Ω : Type*} {d n : ℕ}
    (X : Fin n → Ω → Vector d) (ω : Ω) (j s : Fin d) {q r w v : ℝ}
    (hWNet : |ordinarySum X ω s| ≤ q)
    (hVNet : |empiricalSecondMoment X ω s - 1| ≤ r)
    (hWOsc : |ordinarySum X ω j - ordinarySum X ω s| ≤ w)
    (hVOsc : |empiricalSecondMoment X ω j - empiricalSecondMoment X ω s| ≤ v)
    (hSmall : r + v ≤ 1 / 2) :
    |selfNormalizedSum X ω j - ordinarySum X ω s| ≤ 2 * w + 2 * q * (r + v) := by
  have hW : |ordinarySum X ω j| ≤ q + w := by
    rw [show ordinarySum X ω j =
      ordinarySum X ω s + (ordinarySum X ω j - ordinarySum X ω s) by ring]
    exact (abs_add_le _ _).trans (add_le_add hWNet hWOsc)
  have hV : |empiricalSecondMoment X ω j - 1| ≤ r + v := by
    rw [show empiricalSecondMoment X ω j - 1 =
      (empiricalSecondMoment X ω s - 1) +
        (empiricalSecondMoment X ω j - empiricalSecondMoment X ω s) by ring]
    exact (abs_add_le _ _).trans (add_le_add hVNet hVOsc)
  have hT := selfNormalizedSum_sub_le X ω j hW hV hSmall
  have hw : 0 ≤ w := (abs_nonneg _).trans hWOsc
  calc
    |selfNormalizedSum X ω j - ordinarySum X ω s| =
        |(selfNormalizedSum X ω j - ordinarySum X ω j) +
          (ordinarySum X ω j - ordinarySum X ω s)| := by
      congr 1
      ring
    _ ≤ 2 * (q + w) * (r + v) + w :=
      (abs_add_le _ _).trans (add_le_add hT hWOsc)
    _ ≤ 2 * w + 2 * q * (r + v) := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hSmall)]

section Chaining

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measureReal_abs_gt_le_subgaussian {U : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF U c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |U ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hNeg : HasSubgaussianMGF (fun ω => -U ω) c μ := by
    constructor
    · intro a
      simpa only [mul_neg, neg_mul] using h.integrable_exp_mul (-a)
    · intro a
      simpa only [mgf, mul_neg, neg_mul, neg_sq] using h.mgf_le (-a)
  have hSubset : {ω | t < |U ω|} ⊆ {ω | t ≤ U ω} ∪ {ω | t ≤ -U ω} := by
    intro ω hω
    change t < |U ω| at hω
    by_cases hU : 0 ≤ U ω
    · rw [abs_of_nonneg hU] at hω
      exact Or.inl hω.le
    · rw [abs_of_neg (lt_of_not_ge hU)] at hω
      exact Or.inr hω.le
  calc
    _ ≤ μ.real ({ω | t ≤ U ω} ∪ {ω | t ≤ -U ω}) :=
      measureReal_mono hSubset (measure_ne_top _ _)
    _ ≤ μ.real {ω | t ≤ U ω} + μ.real {ω | t ≤ -U ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith only [h.measure_ge_le ht, hNeg.measure_ge_le ht]

/-- Telescoping a finite coordinate chain charges each distinct link once
per level. The sub-Gaussian variance proxy can vary by level. -/
theorem finite_coordinate_chain_oscillation {d L : ℕ} (Z : Ω → Vector d)
    (representative : Fin d → Fin d) (chain : ℕ → Fin d → Fin d)
    (links : ℕ → Finset (Fin d × Fin d)) (radius : ℕ → ℝ) (variance : ℕ → ℝ≥0)
    (hStart : ∀ j, chain 0 j = representative j) (hEnd : ∀ j, chain L j = j)
    (hLinks : ∀ l ∈ Finset.range L, ∀ j, (chain (l + 1) j, chain l j) ∈ links l)
    (hRadius : ∀ l ∈ Finset.range L, 0 ≤ radius l)
    (hSubgaussian : ∀ l ∈ Finset.range L, ∀ e ∈ links l,
      HasSubgaussianMGF (fun ω => Z ω e.1 - Z ω e.2) (variance l) μ) :
    μ.real {ω | ∃ j, (∑ l ∈ Finset.range L, radius l) < |Z ω j - Z ω (representative j)|} ≤
      ∑ l ∈ Finset.range L, (links l).card * (2 * Real.exp
        (-(radius l) ^ 2 / (2 * (variance l : ℝ)))) := by
  let bad (l : ℕ) (e : Fin d × Fin d) : Set Ω :=
    {ω | radius l < |Z ω e.1 - Z ω e.2|}
  let badLevel (l : ℕ) : Set Ω := ⋃ e ∈ links l, bad l e
  let allBad : Set Ω := ⋃ l ∈ Finset.range L, badLevel l
  have hSubset :
      {ω | ∃ j, (∑ l ∈ Finset.range L, radius l) < |Z ω j - Z ω (representative j)|} ⊆ allBad := by
    intro ω hω
    obtain ⟨j, hj⟩ := hω
    by_contra hOutside
    have hStep (l : ℕ) (hl : l ∈ Finset.range L) :
        |Z ω (chain (l + 1) j) - Z ω (chain l j)| ≤ radius l := by
      apply le_of_not_gt
      intro hBad
      apply hOutside
      simp only [allBad, badLevel, mem_iUnion]
      exact ⟨l, hl, (chain (l + 1) j, chain l j), hLinks l hl j, hBad⟩
    have hTelescoped :
        (∑ l ∈ Finset.range L, (Z ω (chain (l + 1) j) - Z ω (chain l j))) =
          Z ω j - Z ω (representative j) := by
      rw [Finset.sum_range_sub (fun l => Z ω (chain l j)), hEnd j, hStart j]
    have hBound : |Z ω j - Z ω (representative j)| ≤ ∑ l ∈ Finset.range L, radius l := by
      rw [← hTelescoped]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hStep)
    exact (not_lt_of_ge hBound) hj
  refine (measureReal_mono hSubset (measure_ne_top μ allBad)).trans ?_
  refine (measureReal_biUnion_finset_le (μ := μ) (Finset.range L) badLevel).trans ?_
  apply Finset.sum_le_sum
  intro l hl
  refine (measureReal_biUnion_finset_le (μ := μ) (links l) (bad l)).trans ?_
  calc
    _ ≤ ∑ _e ∈ links l, 2 * Real.exp (-(radius l) ^ 2 / (2 * (variance l : ℝ))) :=
      Finset.sum_le_sum (fun e he =>
        measureReal_abs_gt_le_subgaussian (hSubgaussian l hl e he) (hRadius l hl))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

end Chaining

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d m n : ℕ} {X : Fin n → Ω → Vector d}

/-- Apply the sample/net and Gaussian/net sandwiches with the actual net law.
The two displacement probabilities are separate analytic inputs. -/
theorem coordinateNet_additive_of_rectangleDistance
    (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) (representative : Fin d → Fin m)
    (Y : Ω → Vector d) (A : ClosedRectangle d)
    {ηS ηG βS βG δ : ℝ} (hηS : 0 ≤ ηS) (hηG : 0 ≤ ηG)
    (hBadS : μ.real {ω | ∃ j, ηS < |Y ω j -
      ordinarySum X ω (select (representative j))|} ≤ βS)
    (hBadG : h.gaussianTarget.real {z | ∃ j, ηG < |z j - z (select (representative j))|} ≤ βG)
    (hNet : rectangleDistance μ (ordinarySum (netObservationArray select X))
      (h.netObservations hm select).gaussianFactor ≤ δ) :
    |μ.real (Y ⁻¹' A.carrier) - h.gaussianTarget.real A.carrier| ≤
      δ + βS + βG + 2 * (ηS + ηG) * h.gaussianWidth := by
  let hN := h.netObservations hm select
  let W := ordinarySum (netObservationArray select X)
  let N (t : ℝ) := (netPreimageRect representative (A.shiftedRect t)).carrier
  let netSample (t : ℝ) := W ⁻¹' N t
  let netGaussian (t : ℝ) := netCoordinates select ⁻¹' N t
  let accept := Y ⁻¹' A.carrier
  let badS : Set Ω := {ω | ∃ j, ηS < |Y ω j - ordinarySum X ω (select (representative j))|}
  let badG : Set (Vector d) := {z | ∃ j, ηG < |z j - z (select (representative j))|}
  let η := ηS + ηG
  let gaussLower := (A.shiftedRect (-η)).carrier
  let gaussUpper := (A.shiftedRect η).carrier
  have hApproxS (ω : Ω) (hω : ω ∉ badS) :
      ∀ j, |Y ω j - W ω (representative j)| ≤ ηS := by
    intro j
    dsimp only [W]
    rw [ordinarySum_netObservationArray]
    exact le_of_not_gt (fun hj => hω ⟨j, hj⟩)
  have hApproxG (z : Vector d) (hz : z ∉ badG) :
      ∀ j, |z j - (expandNetVector representative (netCoordinates select z)) j| ≤ ηG :=
    fun j => le_of_not_gt (fun hj => hz ⟨j, hj⟩)
  have hLower : netSample (-ηS) \ badS ⊆ accept := by
    intro ω hω
    exact (net_rectangle_sandwich representative A (hApproxS ω hω.2)).1 hω.1
  have hUpper : accept ⊆ netSample ηS ∪ badS := by
    intro ω hω
    by_cases hb : ω ∈ badS
    · exact Or.inr hb
    · exact Or.inl ((net_rectangle_sandwich representative A (hApproxS ω hb)).2 hω)
  have hSample := same_sample_event_probability_bounds μ hLower hUpper
  have hNetCompare (t : ℝ) : |μ.real (netSample t) - h.gaussianTarget.real (netGaussian t)| ≤ δ := by
    have hh : rectangleError μ W hN.gaussianFactor (netPreimageRect representative (A.shiftedRect t)) ≤ δ :=
      (rectangleError_le_rectangleDistance μ _ _ _).trans hNet
    change |μ.real (netSample t) - hN.gaussianTarget.real (N t)| ≤ δ at hh
    rw [← h.gaussianTarget_netObservations hm select,
      map_measureReal_apply (measurable_netCoordinates select)
        (netPreimageRect representative (A.shiftedRect t)).measurableSet_carrier] at hh
    exact hh
  have hGLower : gaussLower \ badG ⊆ netGaussian (-ηS) := by
    intro g hg
    change netCoordinates select g ∈ N (-ηS)
    apply (mem_netPreimageRect_iff _ _ _).mpr
    have hh := A.mem_shiftedRect_add_of_distance (a := -η) (b := ηG) (hApproxG g hg.2) hg.1
    rw [show -η + ηG = -ηS by dsimp [η]; ring] at hh
    exact hh
  have hGUpper : netGaussian ηS ⊆ gaussUpper ∪ badG := by
    intro g hg
    by_cases hb : g ∈ badG
    · exact Or.inr hb
    · have hMem := (mem_netPreimageRect_iff representative (A.shiftedRect ηS)
        (netCoordinates select g)).mp hg
      refine Or.inl (A.mem_shiftedRect_add_of_distance ?_ hMem)
      intro j
      rw [abs_sub_comm]
      exact hApproxG g hb j
  have hGL := (same_sample_event_probability_bounds h.gaussianTarget
    (minus := netGaussian (-ηS)) hGLower (fun _ hz => Or.inl hz)).1
  have hGU := (same_sample_event_probability_bounds h.gaussianTarget
    (plus := netGaussian ηS) (fun _ hz => hz.1) hGUpper).2
  have hη : 0 ≤ η := add_nonneg hηS hηG
  have hGLA : h.gaussianTarget.real gaussLower ≤ h.gaussianTarget.real A.carrier :=
    measureReal_mono (fun z hz => A.mem_of_mem_contracted (fun j => by simpa using hη) hz)
  have hGAU : h.gaussianTarget.real A.carrier ≤ h.gaussianTarget.real gaussUpper :=
    measureReal_mono (fun z hz => A.mem_expanded_of_mem (fun j => by simpa using hη) hz)
  have hShell : h.gaussianTarget.real gaussUpper - h.gaussianTarget.real gaussLower ≤
      2 * η * h.gaussianWidth := gaussianRectangleShift_probability_sub_le h A hη
  have hL := (abs_le.mp (hNetCompare (-ηS))).1
  have hU := (abs_le.mp (hNetCompare ηS)).2
  change μ.real badS ≤ βS at hBadS
  change h.gaussianTarget.real badG ≤ βG at hBadG
  change |μ.real accept - h.gaussianTarget.real A.carrier| ≤
    δ + βS + βG + 2 * η * h.gaussianWidth
  exact abs_le.mpr ⟨by linarith only [hSample.1, hL, hGL, hBadS, hBadG, hGAU, hShell],
    by linarith only [hSample.2, hU, hGU, hBadS, hBadG, hGLA, hShell]⟩

/-- The net's unrestricted bounded-array comparison uses its actual dimension
and a width no greater than the full Gaussian width. -/
theorem coordinateNet_additive (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) (representative : Fin d → Fin m)
    (Y : Ω → Vector d) (A : ClosedRectangle d)
    {B ηS ηG βS βG : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hηS : 0 ≤ ηS) (hηG : 0 ≤ ηG)
    (hBadS : μ.real {ω | ∃ j, ηS < |Y ω j -
      ordinarySum X ω (select (representative j))|} ≤ βS)
    (hBadG : h.gaussianTarget.real {z | ∃ j, ηG < |z j - z (select (representative j))|} ≤ βG) :
    |μ.real (Y ⁻¹' A.carrier) - h.gaussianTarget.real A.carrier| ≤
      intrinsicUniversalConstant *
        ((B * h.gaussianWidth * dimensionLog m / Real.sqrt (n : ℝ)) *
          Real.sqrt (dimensionLog n)) +
        βS + βG + 2 * (ηS + ηG) * h.gaussianWidth := by
  apply coordinateNet_additive_of_rectangleDistance h hm select representative Y A
    hηS hηG hBadS hBadG
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  have hD : 0 ≤ dimensionLog m := zero_le_one.trans (log_exp_mul_nat_ge_one hm)
  have hRate := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h.gaussianWidth_netObservations_le hm select) hB) hD)
        (Real.sqrt_nonneg (n : ℝ)))
      (Real.sqrt_nonneg (dimensionLog n)))
    intrinsicUniversalConstant_pos.le
  exact (boundedOrdinary_rectangleDistance (h.netObservations hm select)
    (Observations.netObservations_bounded select hEnvelope)).trans hRate

end Transfer

/-- Select the same net coordinates in every copy. -/
def copiedNetSelect {k m d : ℕ} (select : Fin m → Fin d) : Fin (k * m) → Fin (k * d) :=
  fun j => finProdFinEquiv ((finProdFinEquiv.symm j).1, select (finProdFinEquiv.symm j).2)

/-- Assign each copied coordinate its representative in the same copy. -/
def copiedNetRepresentative {k m d : ℕ} (representative : Fin d → Fin m) :
    Fin (k * d) → Fin (k * m) :=
  fun j => finProdFinEquiv ((finProdFinEquiv.symm j).1, representative (finProdFinEquiv.symm j).2)

/-- Concatenate copies of the sample statistic. -/
def copiedNetStatistic {Ω : Type*} {k d : ℕ} (Y : Ω → Vector d) (ω : Fin k → Ω) :
    Vector (k * d) :=
  fun j => copyCoordinates Y ω (finProdFinEquiv.symm j)

@[simp] theorem copiedNetStatistic_apply {Ω : Type*} {k d : ℕ}
    (Y : Ω → Vector d) (ω : Fin k → Ω) (r : Fin k) (j : Fin d) :
    copiedNetStatistic Y ω (finProdFinEquiv (r, j)) = Y (ω r) j := by
  simp [copiedNetStatistic, copyCoordinates]

section Relative

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m n : ℕ} {X : Fin n → Ω → Vector d}

private theorem copiedNetStatistic_survival {k : ℕ} (Y : Ω → Vector d) (hY : Measurable Y)
    (A : ClosedRectangle d) :
    (copyMeasure k μ).real (copiedNetStatistic (k := k) Y ⁻¹' (copyRectangle (k := k) A).carrier) =
      (1 - exitProbability μ Y A) ^ k := by
  have hSet : copiedNetStatistic (k := k) Y ⁻¹' (copyRectangle (k := k) A).carrier =
      {ω : Fin k → Ω | ∀ r, Y (ω r) ∈ A.carrier} := by
    ext ω
    simp only [mem_preimage, mem_copyRectangle, copiedNetStatistic_apply, mem_setOf_eq]
  rw [hSet]
  exact copy_survival_probability k μ hY A.measurableSet_carrier

/-- The probability transfer and root step in Appendix D, for either sample
statistic. The two copied oscillation bounds are explicit hypotheses. -/
theorem coordinateNet_relative (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) (representative : Fin d → Fin m)
    (Y : Ω → Vector d) (hY : Measurable Y) (A : ClosedRectangle d)
    {B α ηS ηG βS βG ε : ℝ} (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hα : 0 < α) (hTail : α ≤ gaussianExitProbability h.gaussianTarget A)
    (hηS : 0 ≤ ηS) (hηG : 0 ≤ ηG) (hSmall : ε ≤ 1 / 8)
    (hRate : intrinsicUniversalConstant *
          (boundedRelativeRate n m B h.gaussianWidth α * Real.sqrt (dimensionLog n)) +
        βS + βG + 2 * (ηS + ηG) * tailAdjustedWidth h.gaussianWidth α ≤ ε)
    (hOscillation :
      let k := replicationCount (gaussianExitProbability h.gaussianTarget A)
      ∀ hk : 0 < k,
        let hCopy := observations_copyArray (k := k) h hk
        let s := copiedNetSelect (k := k) select
        let p := copiedNetRepresentative (k := k) representative
        (copyMeasure k μ).real {ω | ∃ j, ηS < |copiedNetStatistic (k := k) Y ω j -
          ordinarySum (copyArray (k := k) X) ω (s (p j))|} ≤ βS ∧
        hCopy.gaussianTarget.real {g | ∃ j, ηG < |g j - g (s (p j))|} ≤ βG) :
    |exitProbability μ Y A / gaussianExitProbability h.gaussianTarget A - 1| ≤ 16 * ε := by
  let p := gaussianExitProbability h.gaussianTarget A
  let s := exitProbability μ Y A
  have hp : 0 < p := hα.trans_le hTail
  have hp₁ : p ≤ 1 := by
    simpa only [p, gaussianExitProbability, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := h.gaussianTarget) (Set.subset_univ (id ⁻¹' A.carrier)ᶜ))
  have hs₁ : s ≤ 1 := by
    simpa only [s, exitProbability, measureReal_univ_eq_one] using
      (measureReal_mono (μ := μ) (Set.subset_univ (Y ⁻¹' A.carrier)ᶜ))
  let k := replicationCount p
  have hk : 0 < k := replicationCount_pos hp hp₁
  have hK : (k : ℝ) ≤ 1 / α := replicationCount_le_inv hα hTail hp₁
  have hKReal : (0 : ℝ) < k := by exact_mod_cast hk
  let hCopy := observations_copyArray (k := k) h hk
  have hB : 0 ≤ B := zero_le_one.trans (boundedEnvelope_one_le h hEnvelope)
  obtain ⟨hBadS, hBadG⟩ := hOscillation hk
  have hComparison := coordinateNet_additive hCopy (Nat.mul_pos hk hm)
    (copiedNetSelect (k := k) select) (copiedNetRepresentative (k := k) representative)
    (copiedNetStatistic (k := k) Y) (copyRectangle (k := k) A)
    (ae_norm_copyArray_le (k := k) hB hEnvelope) hηS hηG hBadS hBadG
  have hLog := copied_dimensionLog_le ((by decide : 1 ≤ 2).trans h.sampleSize)
    hm hk hα hK
  have hWidth : hCopy.gaussianWidth ≤ tailAdjustedWidth h.gaussianWidth α := by
    refine (gaussianWidth_copyArray_le h hk).trans ?_
    exact add_le_add_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log hKReal hK) (by norm_num))) _
  have hProduct : B * hCopy.gaussianWidth * dimensionLog (k * m) ≤
      B * tailAdjustedWidth h.gaussianWidth α * rectangleLogScale n m α :=
    mul_le_mul (mul_le_mul_of_nonneg_left hWidth hB) hLog
      (zero_le_one.trans (log_exp_mul_nat_ge_one (Nat.mul_pos hk hm)))
      (mul_nonneg hB ((gaussianMaximumMean_nonneg hCopy.gaussianFactor).trans hWidth))
  have hNetRate :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hProduct (Real.sqrt_nonneg (n : ℝ)))
        (Real.sqrt_nonneg (dimensionLog n))) intrinsicUniversalConstant_pos.le
  change _ ≤ intrinsicUniversalConstant *
      (boundedRelativeRate n m B h.gaussianWidth α * Real.sqrt (dimensionLog n)) at hNetRate
  have hShell := mul_le_mul_of_nonneg_left hWidth
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hηS hηG))
  have hCopies := hComparison.trans (show _ ≤ ε by linarith only [hNetRate, hShell, hRate])
  rw [copiedNetStatistic_survival Y hY A, gaussianTarget_copyArray_survival h hk] at hCopies
  exact root hp hp₁ (show 0 ≤ s from measureReal_nonneg) hs₁ hSmall hCopies

end Relative

end
end ModerateDeviations
