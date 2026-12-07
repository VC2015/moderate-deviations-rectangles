import ModerateDeviations.IntrinsicRetainedRates

/-! Envelope bounds for the actual retained mixture in Theorem 3.1. The
remaining iid input is a width-sensitive expectation and concentration
bound for its standardized contrast and square class, at
`intrinsicRetainedEmpiricalRate n a (standardizedSignedContrastWidth P) u`.
The logarithmic envelope and the passage to the mixture are proved here. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 Set
open scoped BigOperators

noncomputable section

private theorem signedRetainedSelect_injective {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Fin d → E} {τ : ℝ} (reps : SignedRepresentatives g τ) :
    Function.Injective (signedRetainedSelect reps) := by
  intro i j hij
  apply (Fintype.equivFin {l // l ∈ reps.retained}).symm.injective
  exact Subtype.ext hij

private theorem signedRetainedSelect_mem {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Fin d → E} {τ : ℝ} (reps : SignedRepresentatives g τ)
    (j : Fin (Fintype.card {l // l ∈ reps.retained})) : signedRetainedSelect reps j ∈ reps.retained :=
  ((Fintype.equivFin {l // l ∈ reps.retained}).symm j).property

private theorem retained_net_sampleContrast_match
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d m : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) (hm : 0 < m)
    (select : Fin m → Fin d) (hInj : Function.Injective select)
    (v : Fin m × Fin m) (hv : v.1 ≠ v.2) :
    ∃ w : Fin d × Fin d, w.1 ≠ w.2 ∧
      (w.1 = select v.1 ∧ w.2 = select v.2 ∨ w.1 = select v.2 ∧ w.2 = select v.1) ∧
      sampleContrastVariance (correlation μ (netObservationArray select X)) v =
        sampleContrastVariance (correlation μ X) w ∧
      ∀ x : Vector d, |sampleContrast v (netCoordinates select x)| = |sampleContrast w x| := by
  let j := select v.1
  let k := select v.2
  have hjk : j ≠ k := fun hEq => hv (hInj hEq)
  have hVar (s : ℝ) :
      signedPairVariance (correlation μ (netObservationArray select X)) s v.1 v.2 =
        signedPairVariance (correlation μ X) s j k := by
    simp only [signedPairVariance, h.correlation_netObservations hm select, j, k]
  have hComm (s : ℝ) : signedPairVariance (correlation μ X) s j k =
      signedPairVariance (correlation μ X) s k j := by
    unfold signedPairVariance
    ring
  rcases lt_or_gt_of_ne hjk with hOrder | hOrder <;> by_cases hvOrder : v.1 < v.2
  · refine ⟨(j,k), hjk, Or.inl ⟨rfl,rfl⟩, ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, hjk, hOrder, if_true, if_false] using hVar 1
    · intro x
      simp only [sampleContrast, hv, hvOrder, hjk, hOrder, if_true, if_false, netCoordinates, j, k]
  · refine ⟨(k,j), hjk.symm, Or.inr ⟨rfl,rfl⟩, ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, hjk.symm, not_lt_of_ge hOrder.le, if_false]
        using (hVar (-1)).trans (hComm (-1))
    · intro x
      simpa only [sampleContrast, hv, hvOrder, hjk.symm, not_lt_of_ge hOrder.le, if_false, netCoordinates]
        using abs_sub_comm (x j) (x k)
  · refine ⟨(k,j), hjk.symm, Or.inr ⟨rfl,rfl⟩, ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, hjk.symm, hOrder, if_true, if_false]
        using (hVar 1).trans (hComm 1)
    · intro x
      simp only [sampleContrast, hv, hvOrder, hjk.symm, hOrder, if_true, if_false, netCoordinates]
      rw [add_comm]
  · refine ⟨(j,k), hjk, Or.inl ⟨rfl,rfl⟩, ?_, ?_⟩
    · simpa only [sampleContrastVariance, hv, hvOrder, hjk, not_lt_of_ge hOrder.le, if_false]
        using hVar (-1)
    · intro x
      simp only [sampleContrast, hv, hvOrder, hjk, not_lt_of_ge hOrder.le, if_false, netCoordinates, j, k]

/-- Off-diagonal contrasts of the actual selected observation array have
standard deviation above the signed representative resolution. -/
theorem Observations.retainedNet_sampleContrast_stdDev_gt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {τ : ℝ}
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τ)
    (v : Fin (Fintype.card {l // l ∈ reps.retained}) × Fin (Fintype.card {l // l ∈ reps.retained}))
    (hv : v.1 ≠ v.2) :
    τ < Real.sqrt (sampleContrastVariance (correlation μ (netObservationArray (signedRetainedSelect reps) X)) v) := by
  obtain ⟨w, hw, hIndices, hVar, _⟩ := retained_net_sampleContrast_match h
    (signedRetainedSelect_dimension_pos reps h.dimension) (signedRetainedSelect reps)
    (signedRetainedSelect_injective reps) v hv
  rw [hVar]
  apply h.retained_sampleContrast_stdDev_gt reps w hw
  · rcases hIndices with h | h <;> rw [h.1] <;> exact signedRetainedSelect_mem reps _
  · rcases hIndices with h | h <;> rw [h.2] <;> exact signedRetainedSelect_mem reps _

/-- The actual retained mixture inherits one common bound on its standardized
coordinate and pairwise contrasts. -/
theorem Observations.ae_retainedMixture_contrastMomentCoordinate_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B K a τ : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hτ : 0 < τ)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hContrastEnvelope : ∀ w : Fin d × Fin d, w.1 ≠ w.2 →
      0 < sampleContrastVariance (correlation μ X) w →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w)))
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) τ) :
    let select := signedRetainedSelect reps
    let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension) select
    ∀ᵐ y ∂hNet.contrastMomentMixture, ∀ v,
      |contrastMomentCoordinate (correlation μ (netObservationArray select X)) v y| ≤
        max B (K * Real.log (Real.exp 1 + 1 / τ) ^ a) := by
  let select := signedRetainedSelect reps
  let hm := signedRetainedSelect_dimension_pos reps h.dimension
  let hNet := h.netObservations hm select
  let R := correlation μ (netObservationArray select X)
  let L := max B (K * Real.log (Real.exp 1 + 1 / τ) ^ a)
  change ∀ᵐ y ∂hNet.contrastMomentMixture, ∀ v, |contrastMomentCoordinate R v y| ≤ L
  rw [ae_all_iff]
  intro v
  have hMeas : Measurable (contrastMomentCoordinate R v) := by
    apply Measurable.div_const
    unfold sampleContrast
    split_ifs
    · exact measurable_pi_apply _
    · exact (measurable_pi_apply _).add (measurable_pi_apply _)
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hSet : MeasurableSet {y | |contrastMomentCoordinate R v y| ≤ L} :=
    measurableSet_le hMeas.abs measurable_const
  have hRow (i : Fin n) : ∀ᵐ y ∂μ.map (netObservationArray select X i),
      |contrastMomentCoordinate R v y| ≤ L := by
    rw [ae_map_iff (hNet.measurable i).aemeasurable hSet]
    by_cases hv : v.1 = v.2
    · have hDiag : sampleContrastVariance R v = 1 := by
        simp only [sampleContrastVariance, hv, if_true, R, hNet.correlation_diagonal]
      filter_upwards [hEnvelope i] with ω hω
      have hCoord := (norm_le_pi_norm (X i ω) (select v.1)).trans hω
      exact (by simpa only [contrastMomentCoordinate, hDiag, Real.sqrt_one, div_one,
        sampleContrast, hv, if_true, netObservationArray, netCoordinates, Real.norm_eq_abs] using hCoord :
          |contrastMomentCoordinate R v (netObservationArray select X i ω)| ≤ B).trans (le_max_left ..)
    · obtain ⟨w, hw, hIndices, hVar, hMatch⟩ := retained_net_sampleContrast_match h hm select
        (signedRetainedSelect_injective reps) v hv
      have hw₁ : w.1 ∈ reps.retained := by
        rcases hIndices with h | h <;> rw [h.1] <;> exact signedRetainedSelect_mem reps _
      have hw₂ : w.2 ∈ reps.retained := by
        rcases hIndices with h | h <;> rw [h.2] <;> exact signedRetainedSelect_mem reps _
      filter_upwards [h.ae_retained_standardized_sampleContrast_le hK ha hτ reps w hw hw₁ hw₂ i
        (fun hp => hContrastEnvelope w hw hp i)] with ω hω
      unfold contrastMomentCoordinate standardizedSampleContrast at *
      rw [abs_div, show sampleContrastVariance R v = _ from hVar, netObservationArray, hMatch]
      rw [abs_div] at hω
      exact hω.trans (le_max_right ..)
  rw [ae_iff]
  change equalWeightMixture (fun i => μ.map (netObservationArray select X i)) _ = 0
  rw [equalWeightMixture_apply]
  simp_rw [ae_iff] at hRow
  simp only [hRow, Finset.sum_const_zero, mul_zero]


private theorem intrinsicRetained_log_argument_le {n : ℕ} (hn : 0 < n) :
    Real.log (Real.exp 1 + 1 / (1 / (n : ℝ)^2)) ≤ 2 * dimensionLog n := by
  let e := Real.exp 1
  let x : ℝ := n
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from hn)
  have he : 2 ≤ e := (show (2 : ℝ) = 1 + 1 by norm_num).trans_le (Real.add_one_le_exp 1)
  have he₀ : 0 < e := Real.exp_pos _
  rw [one_div_one_div]
  have hArg : e + x^2 ≤ (e*x)^2 := by
    calc
      _ ≤ (e + 1) * x^2 := by
        have hxSq : 1 ≤ x^2 := by simpa using pow_le_pow_left₀ zero_le_one hx 2
        nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr hxSq)]
      _ ≤ e^2 * x^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [he, mul_nonneg he₀.le (sub_nonneg.mpr he)]
      _ = _ := by ring
  exact (Real.log_le_log (by positivity) hArg).trans_eq (by rw [Real.log_pow]; rfl)

/-- Uniform bound for the actual retained mixture's standardized contrasts
at resolution `n⁻²`. -/
theorem Observations.ae_intrinsicRetainedMixture_contrastMomentCoordinate_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B K a : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hContrastEnvelope : ∀ w : Fin d × Fin d, w.1 ≠ w.2 →
      0 < sampleContrastVariance (correlation μ X) w →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w)))
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) (1 / (n : ℝ)^2)) :
    let select := signedRetainedSelect reps
    let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension) select
    let L := max B (K * (2 * dimensionLog n) ^ a)
    ∀ᵐ y ∂hNet.contrastMomentMixture, ∀ v,
      |contrastMomentCoordinate (correlation μ (netObservationArray select X)) v y| ≤ L := by
  let select := signedRetainedSelect reps
  let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension) select
  let R := correlation μ (netObservationArray select X)
  let τ := 1 / (n : ℝ)^2
  let L := max B (K * (2 * dimensionLog n) ^ a)
  change ∀ᵐ y ∂hNet.contrastMomentMixture, ∀ v, |contrastMomentCoordinate R v y| ≤ L
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hLog := intrinsicRetained_log_argument_le hn
  have hLog₀ : 0 ≤ Real.log (Real.exp 1 + 1 / τ) := Real.log_nonneg
    ((Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)).trans (le_add_of_nonneg_right (by positivity)))
  have hL : max B (K * Real.log (Real.exp 1 + 1 / τ)^a) ≤ L :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLog₀ hLog ha) hK)
  filter_upwards [h.ae_retainedMixture_contrastMomentCoordinate_le hK ha hτ hEnvelope hContrastEnvelope reps]
    with y hy v
  exact (hy v).trans hL

/-- Uniform bound for the actual retained mixture's finite class of
standardized contrasts and squares, at the manuscript's resolution `n⁻²`.
The bound for the contrasts is `max B (K (2 ℓ) ^ a)`. -/
theorem Observations.ae_intrinsicRetainedMixture_contrastMomentFeature_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B K a : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hContrastEnvelope : ∀ w : Fin d × Fin d, w.1 ≠ w.2 →
      0 < sampleContrastVariance (correlation μ X) w →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w)))
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) (1 / (n : ℝ)^2)) :
    let select := signedRetainedSelect reps
    let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension) select
    let L := max B (K * (2 * dimensionLog n) ^ a)
    ∀ᵐ y ∂hNet.contrastMomentMixture, ∀ i,
      |contrastMomentFeature (correlation μ (netObservationArray select X)) i y| ≤ max L (L^2) := by
  let select := signedRetainedSelect reps
  let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension) select
  let R := correlation μ (netObservationArray select X)
  let L := max B (K * (2 * dimensionLog n) ^ a)
  change ∀ᵐ y ∂hNet.contrastMomentMixture, ∀ i, |contrastMomentFeature R i y| ≤ max L (L^2)
  filter_upwards [h.ae_intrinsicRetainedMixture_contrastMomentCoordinate_le hK ha hEnvelope
    hContrastEnvelope reps] with y hy i
  unfold contrastMomentFeature
  dsimp only
  split_ifs
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (contrastMomentCoordinate R _ y)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hy _) 2).trans (le_max_right ..)
  · exact (hy _).trans (le_max_left ..)

/-- Radius for applying scalar Bernstein to a bounded finite class on an
actual iid sample, before charging for the number of features. -/
def iidBoundedClassBernsteinRadius (n : ℕ) (L u : ℝ) : ℝ :=
  (Real.sqrt u * (4 * L * Real.sqrt (n : ℝ)) + u * (4 * L)) / (n : ℝ)

/-- A finite class with a common bounded envelope satisfies a simultaneous
Bernstein bound on the iid product of its law. -/
theorem copyMeasure_empiricalClassDiscrepancy_bernstein
    {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {n m : ℕ} (hn : 0 < n) (F : Fin m → E → ℝ) (hF : ∀ a, Measurable (F a))
    {L u : ℝ} (hL : 0 ≤ L) (hu : 0 < u) (hBound : ∀ᵐ y ∂P, ∀ a, |F a y| ≤ L) :
    (copyMeasure n P).real {y | iidBoundedClassBernsteinRadius n L u < empiricalClassDiscrepancy P F y} ≤
      (m : ℝ) * (2 * Real.exp (-u)) := by
  let ν := copyMeasure n P
  let r := iidBoundedClassBernsteinRadius n L u
  let avg (a : Fin m) := ∫ z, F a z ∂P
  let Z (a : Fin m) (i : Fin n) (y : Fin n → E) := F a (y i) - avg a
  let Evt (a : Fin m) := {y : Fin n → E | r < |(n : ℝ)⁻¹ * (∑ i, F a (y i)) - avg a|}
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 ≤ r := by unfold r iidBoundedClassBernsteinRadius; positivity
  have hTail (a : Fin m) : ν.real (Evt a) ≤ 2 * Real.exp (-u) := by
    have hRow : ∀ᵐ z ∂P, |F a z| ≤ L := hBound.mono fun _ h => h a
    have hAvg : |avg a| ≤ L := by
      have hRowNorm : ∀ᵐ z ∂P, ‖F a z‖ ≤ L := by simpa only [Real.norm_eq_abs] using hRow
      simpa only [avg, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
        norm_integral_le_of_norm_le_const hRowNorm
    have hZm (i : Fin n) : Measurable (Z a i) :=
      ((hF a).comp (measurable_pi_apply i)).sub_const _
    have hInd : iIndepFun (Z a) ν :=
      (iIndepFun_copy_eval n P).comp (fun _ y => F a y - avg a) (fun _ => (hF a).sub_const _)
    have hMean (i : Fin n) : (∫ y, Z a i y ∂ν) = 0 := by
      rw [show (∫ y, Z a i y ∂ν) = ∫ z, F a z - avg a ∂P from
        integral_copy_eval n P i ((hF a).sub_const _)]
      rw [integral_sub (integrable_and_sq_of_ae_bound (F a) (hF a) L hL hRow).1
        (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul]
      exact sub_self _
    have hZBound (i : Fin n) : ∀ᵐ y ∂ν, |Z a i y| ≤ 2 * L := by
      have hSet : MeasurableSet {z | |F a z| ≤ L} := measurableSet_le (hF a).abs measurable_const
      have h := ae_map_iff (μ := ν) (measurable_pi_apply i).aemeasurable hSet
      rw [show ν.map (fun y : Fin n → E => y i) = P from map_copy_eval n P i] at h
      filter_upwards [h.mp hRow] with y hy
      exact (abs_sub _ _).trans ((add_le_add hy hAvg).trans_eq (by ring))
    let s : NNReal := ⟨2 * L * Real.sqrt (n : ℝ), by positivity⟩
    have hVar (i : Fin n) : (∫ y, Z a i y ^ 2 ∂ν) ≤ (2 * L)^2 := by
      have hSq : (fun y => Z a i y ^ 2) ≤ᵐ[ν] (fun _ => (2 * L)^2) := by
        filter_upwards [hZBound i] with y hy
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
      exact (integral_mono_ae (integrable_and_sq_of_ae_bound (Z a i) (hZm i) _ (by positivity)
        (hZBound i)).2 (integrable_const _) hSq).trans_eq
        (by rw [integral_const, measureReal_univ_eq_one, one_smul])
    have hVarSum : (∑ i, ∫ y, Z a i y ^ 2 ∂ν) ≤ (s : ℝ)^2 := by
      refine (Finset.sum_le_sum (fun i _ => hVar i)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        s, NNReal.coe_mk, mul_pow, Real.sq_sqrt hn'.le]
      ring
    have h := bounded_sum_abs_tail_of_bound (Z a) hZm hInd hMean (2 * L) (by positivity) s
      hZBound hVarSum hu
    have hNormalized (y : Fin n → E) :
        (n : ℝ)⁻¹ * (∑ i, F a (y i)) - avg a = (∑ i, Z a i y) / (n : ℝ) := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn'.ne']
    have hEvent : Evt a =
        {y | Real.sqrt u * (2 * (s : ℝ)) + u * (2 * (2 * L)) < |∑ i, Z a i y|} := by
      ext y
      simp only [Evt, Set.mem_setOf_eq, hNormalized, abs_div, abs_of_pos hn',
        r, iidBoundedClassBernsteinRadius, div_lt_div_iff_of_pos_right hn', s, NNReal.coe_mk]
      ring_nf
    rwa [hEvent]
  have hSubset : {y | r < empiricalClassDiscrepancy P F y} ⊆ ⋃ a, Evt a := by
    classical
    intro y hy
    apply Classical.byContradiction
    intro hNot
    have hAll (a : Fin m) : |(n : ℝ)⁻¹ * (∑ i, F a (y i)) - avg a| ≤ r := by
      apply le_of_not_gt
      exact fun h => hNot (Set.mem_iUnion.mpr ⟨a, h⟩)
    have hD : empiricalClassDiscrepancy P F y ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr
      (fun a => by simpa only [Real.norm_eq_abs] using hAll a)
    exact (not_lt_of_ge hD) hy
  calc
    _ ≤ ν.real (⋃ a, Evt a) := measureReal_mono hSubset
    _ ≤ ∑ a, ν.real (Evt a) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Fin m, 2 * Real.exp (-u) := Finset.sum_le_sum (fun a _ => hTail a)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A cardinality-based iid concentration bound for the actual retained
mixture, with failure probability `2 exp(-u)`. The radius uses the logarithm
of the number of retained features. -/
theorem Observations.intrinsicRetainedMixture_bernstein
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} {X : Fin n → Ω → Vector d} (h : Observations μ X) {B K a u : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hu : 0 < u)
    (hEnvelope : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hContrastEnvelope : ∀ w : Fin d × Fin d, w.1 ≠ w.2 →
      0 < sampleContrastVariance (correlation μ X) w →
      ∀ i, ∀ᵐ ω ∂μ, |sampleContrast w (X i ω)| ≤
        K * contrastLogScale a (Real.sqrt (sampleContrastVariance (correlation μ X) w)))
    (reps : SignedRepresentatives (clusterGaussianRow h.gaussianFactor) (1 / (n : ℝ)^2)) :
    let m := Fintype.card {j // j ∈ reps.retained}
    let count := Fintype.card (Bool × (Fin m × Fin m))
    let select := signedRetainedSelect reps
    let hNet := h.netObservations (signedRetainedSelect_dimension_pos reps h.dimension) select
    let L := max B (K * (2 * dimensionLog n) ^ a)
    let r := iidBoundedClassBernsteinRadius n (max L (L^2)) (u + Real.log (count : ℝ))
    (copyMeasure n hNet.contrastMomentMixture).real
      {y | r < hNet.empiricalContrastMomentDiscrepancy y} ≤ 2 * Real.exp (-u) := by
  let m := Fintype.card {j // j ∈ reps.retained}
  let count := Fintype.card (Bool × (Fin m × Fin m))
  let select := signedRetainedSelect reps
  let hm := signedRetainedSelect_dimension_pos reps h.dimension
  let hNet := h.netObservations hm select
  let P := hNet.contrastMomentMixture
  let L := max B (K * (2 * dimensionLog n) ^ a)
  let v := u + Real.log (count : ℝ)
  let F := contrastMomentFeature (correlation μ (netObservationArray select X))
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.sampleSize
  letI : NeZero n := ⟨hn.ne'⟩
  letI (i : Fin n) : IsProbabilityMeasure (μ.map (netObservationArray select X i)) :=
    isProbabilityMeasure_map (hNet.measurable i).aemeasurable
  letI : IsProbabilityMeasure P := instIsProbabilityMeasureEqualWeightMixture _
  have hCount : 0 < count := Fintype.card_pos_iff.mpr ⟨(false, ⟨0,hm⟩, ⟨0,hm⟩)⟩
  have hCount' : 0 < (count : ℝ) := Nat.cast_pos.mpr hCount
  have hv : 0 < v := hu.trans_le (le_add_of_nonneg_right (Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ count from hCount))))
  change (copyMeasure n P).real
    {y | iidBoundedClassBernsteinRadius n (max L (L^2)) v < empiricalClassDiscrepancy P F y} ≤ _
  refine (copyMeasure_empiricalClassDiscrepancy_bernstein P hn F
    (measurable_contrastMomentFeature _) ((sq_nonneg L).trans (le_max_right ..)) hv
    (h.ae_intrinsicRetainedMixture_contrastMomentFeature_le hK ha hEnvelope hContrastEnvelope reps)).trans_eq ?_
  unfold v
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (count : ℝ)), Real.exp_log hCount']
  calc
    _ = 2 * Real.exp (-u) * ((count : ℝ) * (count : ℝ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hCount'.ne', mul_one]

end

end ModerateDeviations
