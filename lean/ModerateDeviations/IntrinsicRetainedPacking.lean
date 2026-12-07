import ModerateDeviations.IntrinsicGaussianRestorationWidth
import GenericChaining.GaussianMinoration
import GenericChaining.GaussianComparison

/-! Local packing estimates for the retained coordinates. -/

namespace ModerateDeviations

open MeasureTheory GenericChaining RectangleCLT RectangleCLTArxivV1
open scoped BigOperators

noncomputable section

private theorem exists_separated_cover {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] (g : ι → E) (S : Finset ι) {r : ℝ} (hr : 0 ≤ r) :
    ∃ J ⊆ S, (∀ j ∈ J, ∀ k ∈ J, j ≠ k → r < ‖g j - g k‖) ∧
      (∀ j ∈ S, ∃ k ∈ J, ‖g j - g k‖ ≤ r) := by
  classical
  let separated (J : Finset ι) := ∀ j ∈ J, ∀ k ∈ J, j ≠ k → r < ‖g j - g k‖
  let packs := S.powerset.filter separated
  have hNonempty : packs.Nonempty := ⟨∅, by simp [packs, separated]⟩
  obtain ⟨J, hJ, hMax⟩ := Finset.exists_max_image packs Finset.card hNonempty
  have hSubset := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  have hSeparate := (Finset.mem_filter.mp hJ).2
  refine ⟨J, hSubset, hSeparate, ?_⟩
  intro j hj
  by_contra hNot
  have hFar (k : ι) (hk : k ∈ J) : r < ‖g j - g k‖ :=
    lt_of_not_ge (fun h => hNot ⟨k, hk, h⟩)
  have hjJ : j ∉ J := fun hjJ => not_lt_of_ge hr (by simpa using hFar j hjJ)
  have hInsert : separated (insert j J) := by
    intro k hk l hl hkl
    rcases Finset.mem_insert.mp hk with hkj | hkJ
    · rcases Finset.mem_insert.mp hl with hlj | hlJ
      · exact (hkl (hkj.trans hlj.symm)).elim
      · rw [hkj]
        exact hFar _ hlJ
    · rcases Finset.mem_insert.mp hl with hlj | hlJ
      · rw [hlj, norm_sub_rev]
        exact hFar _ hkJ
      · exact hSeparate _ hkJ _ hlJ hkl
  have hPack : insert j J ∈ packs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hj, hSubset⟩), hInsert⟩
  have hCard := hMax _ hPack
  rw [Finset.card_insert_of_not_mem hjJ] at hCard
  omega

private theorem packing_card_le_pow {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (g : ι → E) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hLocal : ∀ (J : Finset ι) (center : ι) {s : ℝ}, 0 < s →
      (∀ j ∈ J, ‖g j - g center‖ ≤ 2 * s) →
      (∀ j ∈ J, ∀ k ∈ J, j ≠ k → s < ‖g j - g k‖) → (J.card : ℝ) ≤ B) :
    ∀ (l : ℕ) (S : Finset ι) (center : ι),
      (∀ j ∈ S, ‖g j - g center‖ ≤ 2 ^ l * r) →
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → 2 * r < ‖g j - g k‖) →
      (S.card : ℝ) ≤ B ^ l := by
  classical
  intro l
  induction l with
  | zero =>
    intro S center hRadius hSep
    have hCard : S.card ≤ 1 := Finset.card_le_one.mpr (fun j hj k hk => by
      by_contra hne
      have hDist : ‖g j - g k‖ ≤ ‖g j - g center‖ + ‖g k - g center‖ := by
        rw [norm_sub_rev (g k) (g center)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hj' := hRadius j hj
      have hk' := hRadius k hk
      simp only [pow_zero, one_mul] at hj' hk'
      linarith only [hSep j hj k hk hne, hDist, hj', hk'])
    rw [pow_zero]
    exact_mod_cast hCard
  | succ l ih =>
    intro S center hRadius hSep
    let s : ℝ := 2 ^ l * r
    have hs : 0 < s := by dsimp [s]; positivity
    obtain ⟨J, hJS, hJsep, hCover⟩ := exists_separated_cover g S hs.le
    have hJ : (J.card : ℝ) ≤ B := hLocal J center hs (fun j hj => by
      have h := hRadius j (hJS hj)
      rw [pow_succ] at h
      convert h using 1; dsimp [s]; ring) hJsep
    let bucket (j : ι) := S.filter (fun k => ‖g k - g j‖ ≤ s)
    have hBuckets : S ⊆ J.biUnion bucket := by
      intro j hj
      obtain ⟨k, hk, hDist⟩ := hCover j hj
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hj, hDist⟩⟩
    have hEach (j : ι) : ((bucket j).card : ℝ) ≤ B ^ l :=
      ih (bucket j) j (fun k hk => (Finset.mem_filter.mp hk).2)
        (fun k hk q hq => hSep k (Finset.mem_filter.mp hk).1 q (Finset.mem_filter.mp hq).1)
    have hCount := le_trans (Finset.card_le_card hBuckets) Finset.card_biUnion_le
    calc
      (S.card : ℝ) ≤ ∑ j ∈ J, ((bucket j).card : ℝ) := by exact_mod_cast hCount
      _ ≤ ∑ _j ∈ J, B ^ l := Finset.sum_le_sum (fun j _ => hEach j)
      _ = (J.card : ℝ) * B ^ l := by simp
      _ ≤ B * B ^ l := mul_le_mul_of_nonneg_right hJ (pow_nonneg hB _)
      _ = B ^ (l + 1) := by rw [pow_succ, mul_comm]

private theorem gaussianLinear_row {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (j : Fin d) (g : Vector p) : gaussianLinear (clusterGaussianRow F j) g = F.mulVec g j := by
  simp only [gaussianLinear, clusterGaussianRow, WithLp.equiv_symm_pi_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem gaussianLinear_row_sub_le_contrastMaximum {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) (j k : Fin d) {r : ℝ} (hr : 0 ≤ r)
    (hDistance : ‖clusterGaussianRow F j - clusterGaussianRow F k‖ ≤ r)
    (g : Vector p) :
    gaussianLinear (clusterGaussianRow F j - clusterGaussianRow F k) g ≤
      r * gaussianMaximum (signedVectors (normalizedSignedContrastRows F)) g := by
  classical
  let rep (i : Fin d) := if i = j then k else i
  have hRows (i : Fin d) : ‖clusterGaussianRow F i -
      representativeValue false (clusterGaussianRow F (id (rep i)))‖ ≤ r := by
    by_cases h : i = j
    · simpa [representativeValue, rep, h] using hDistance
    · simpa [representativeValue, rep, h] using hr
  have h := signedRepresentative_displacement_le_contrastMaximum id rep (fun _ => false) F hr hRows g
  rw [gaussianLinear_sub, gaussianLinear_row, gaussianLinear_row]
  apply (le_abs_self _).trans
  apply le_trans _ h
  simpa [signedExpandNetVector, retainedGaussianCoordinates, representativeValue, rep, Real.norm_eq_abs]
    using norm_le_pi_norm
      (F.mulVec g - signedExpandNetVector rep (fun _ => false) (retainedGaussianCoordinates id F g)) j

/-- A separated cluster in a ball of twice the separation radius has
logarithmic cardinality controlled by the squared contrast width. -/
theorem intrinsic_localPacking_card_le {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (J : Finset (Fin d)) (center : Fin d) {r : ℝ} (hr : 0 < r)
    (hRadius : ∀ j ∈ J, ‖clusterGaussianRow F j - clusterGaussianRow F center‖ ≤ 2 * r)
    (hSep : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → r < ‖clusterGaussianRow F j - clusterGaussianRow F k‖) :
    (J.card : ℝ) ≤ Real.exp
      ((2 * Real.sqrt 2 /
        (1 - Real.exp (-(((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) / 2))) *
        standardizedSignedContrastWidth F) ^ 2) := by
  classical
  let q := 1 - Real.exp (-(((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) / 2))
  let w := standardizedSignedContrastWidth F
  change (J.card : ℝ) ≤ Real.exp ((2 * Real.sqrt 2 / q * w) ^ 2)
  have hq : 0 < q := standardGaussian_log_threshold_constant_pos
  have hw : 0 ≤ w := gaussianWidth_nonneg _
  by_cases hJ : J.card = 0
  · rw [hJ, Nat.cast_zero]
    exact Real.exp_nonneg _
  letI : NeZero J.card := ⟨hJ⟩
  let e : {j // j ∈ J} ≃ Fin J.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe J))
  let a (i : Fin J.card) := clusterGaussianRow F (e.symm i).val - clusterGaussianRow F center
  let c := r / Real.sqrt 2
  have hc : 0 < c := by dsimp [c]; positivity
  let b (i : Fin J.card) : EuclideanSpace ℝ (Fin J.card) := EuclideanSpace.single i c
  have hComp : gaussianWidth b ≤ gaussianWidth a := by
    apply gaussianWidth_mono_of_increment_le
    intro i j
    by_cases hij : i = j
    · subst j
      simp
    have hRowNe : (e.symm i).val ≠ (e.symm j).val :=
      fun h => hij (e.symm.injective (Subtype.ext h))
    have hDiff : a i - a j = clusterGaussianRow F (e.symm i).val -
        clusterGaussianRow F (e.symm j).val := by dsimp [a]; abel
    have hNorm : ‖b i - b j‖ ^ 2 = r ^ 2 := by
      rw [norm_sub_sq_real]
      simp only [b, EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs,
        EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, if_neg (Ne.symm hij), map_zero, mul_zero, sub_zero]
      dsimp [c]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hNorm, hDiff]
    exact pow_le_pow_left₀ hr.le
      (hSep _ (e.symm i).property _ (e.symm j).property hRowNe).le 2
  have hLinear (i : Fin J.card) (g : Vector J.card) : gaussianLinear (b i) g = c * g i := by
    rw [gaussianLinear_eq_inner]
    simp [b, EuclideanSpace.inner_single_right]
  have hLower : c * (q * Real.sqrt (Real.log (J.card : ℝ))) ≤ gaussianWidth b := by
    unfold gaussianWidth gaussianMaximum
    simp_rw [hLinear, ← Real.mul_iSup_of_nonneg hc.le]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left standardGaussian_iid_max_explicit_lower_bound hc.le
  have hUpper : gaussianWidth a ≤ (2 * r) * w := by
    unfold w standardizedSignedContrastWidth gaussianWidth
    rw [← integral_const_mul]
    apply integral_mono (gaussianMaximum_integrable _)
      ((gaussianMaximum_integrable _).const_mul _) (fun g => ?_)
    unfold gaussianMaximum at *
    apply ciSup_le
    intro i
    exact gaussianLinear_row_sub_le_contrastMaximum F (e.symm i).val center (by positivity)
      (hRadius _ (e.symm i).property) g
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hLinearBound := hLower.trans (hComp.trans hUpper)
  change (r / Real.sqrt 2) * (q * Real.sqrt (Real.log (J.card : ℝ))) ≤
    2 * r * w at hLinearBound
  have hCancel : q * Real.sqrt (Real.log (J.card : ℝ)) ≤ 2 * Real.sqrt 2 * w := by
    apply (mul_le_mul_left hr).mp
    have h' : r * (q * Real.sqrt (Real.log (J.card : ℝ))) / Real.sqrt 2 ≤ 2 * r * w := by
      simpa only [div_mul_eq_mul_div] using hLinearBound
    have h := (div_le_iff₀ hsqrt).mp h'
    convert h using 1; ring
  have hSqrt : Real.sqrt (Real.log (J.card : ℝ)) ≤ 2 * Real.sqrt 2 / q * w := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq).mpr
    linarith only [hCancel]
  have hJone : (1 : ℝ) ≤ J.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ
  have hJpos : (0 : ℝ) < J.card := zero_lt_one.trans_le hJone
  apply (Real.log_le_iff_le_exp hJpos).mp
  have hSquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 2
  rwa [Real.sq_sqrt (Real.log_nonneg hJone)] at hSquare

/-- A separated family of retained unit rows at resolution `n⁻²` has
logarithmic cardinality controlled by the original squared contrast width
times `log(e n)`. -/
theorem intrinsic_retained_log_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {d p n : ℕ}, 0 < d → 0 < n →
      ∀ (F : Matrix (Fin d) (Fin p) ℝ),
      (∀ i, (F * F.transpose) i i = 1) →
      ∀ reps : SignedRepresentatives (clusterGaussianRow F) (1 / (n : ℝ) ^ 2),
        Real.log (reps.retained.card : ℝ) ≤
          C * standardizedSignedContrastWidth F ^ 2 * dimensionLog n := by
  let q := 1 - Real.exp (-(((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)) / 2))
  let K := 2 * Real.sqrt 2 / q
  let L := 3 + 2 / Real.log 2
  have hq : 0 < q := standardGaussian_log_threshold_constant_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L * K ^ 2, by positivity, ?_⟩
  intro d p n hd hn F hUnit reps
  let center : Fin d := ⟨0, hd⟩
  let x : ℝ := n
  let r := 1 / (2 * x ^ 2)
  let w := standardizedSignedContrastWidth F
  let depth := ⌈2 * Real.log (2 * x) / Real.log 2⌉₊
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr hn
  have hr : 0 < r := by dsimp [r]; positivity
  have hDepthLower : 2 * Real.log (2 * x) ≤ (depth : ℝ) * Real.log 2 :=
    (div_le_iff₀ hLogTwo).mp (Nat.le_ceil _)
  have hBig : 4 * x ^ 2 ≤ (2 : ℝ) ^ depth := by
    calc
      4 * x ^ 2 = (2 * x) ^ 2 := by ring
      _ = Real.exp (2 * Real.log (2 * x)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        rw [Real.exp_log (by positivity)]
      _ ≤ Real.exp ((depth : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hDepthLower
      _ = 2 ^ depth := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hRad : 2 ≤ (2 : ℝ) ^ depth * r := by
    dsimp [r]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith only [hBig]
  have hRow (j : Fin d) : ‖clusterGaussianRow F j‖ = 1 := by
    have h : ‖clusterGaussianRow F j‖ ^ 2 = 1 := by
      simpa [signedContrastCoefficient, sampleContrastVariance, hUnit] using
        signedContrastCoefficient_norm_sq F (j, j)
    nlinarith only [h, norm_nonneg (clusterGaussianRow F j)]
  have hRadii (j : Fin d) (_ : j ∈ reps.retained) :
      ‖clusterGaussianRow F j - clusterGaussianRow F center‖ ≤ 2 ^ depth * r := by
    calc
      _ ≤ ‖clusterGaussianRow F j‖ + ‖clusterGaussianRow F center‖ := norm_sub_le _ _
      _ = 2 := by rw [hRow, hRow]; norm_num
      _ ≤ _ := hRad
  have hSep (j : Fin d) (hj : j ∈ reps.retained) (k : Fin d) (hk : k ∈ reps.retained)
      (hne : j ≠ k) : 2 * r < ‖clusterGaussianRow F j - clusterGaussianRow F k‖ := by
    have h := (reps.separated j hj k hk hne).trans_le (min_le_left _ _)
    have he : 2 * r = 1 / (n : ℝ) ^ 2 := by dsimp [r, x]; field_simp
    exact he ▸ h
  have hCard : (reps.retained.card : ℝ) ≤ Real.exp ((K * w) ^ 2) ^ depth := by
    apply packing_card_le_pow (clusterGaussianRow F) hr (Real.exp_nonneg _) _ depth reps.retained center
      hRadii hSep
    intro J k s hs hRadius hSep
    exact intrinsic_localPacking_card_le F J k hs hRadius hSep
  have hCardPos : (0 : ℝ) < reps.retained.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, (reps.representative center).property⟩)
  have hLogCard := Real.log_le_log hCardPos hCard
  rw [Real.log_pow, Real.log_exp] at hLogCard
  have hLogX : 0 ≤ Real.log x := Real.log_nonneg hn1
  have hDimLog : dimensionLog n = 1 + Real.log x := by
    unfold dimensionLog
    rw [Real.log_mul (Real.exp_ne_zero _) hx.ne', Real.log_exp]
  have hDepthUpper : (depth : ℝ) ≤ L * dimensionLog n := by
    have hDepth := (Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (2 * x) / Real.log 2 by
      apply div_nonneg _ hLogTwo.le
      apply mul_nonneg (by norm_num)
      exact Real.log_nonneg (by linarith))).le
    change (depth : ℝ) ≤ 2 * Real.log (2 * x) / Real.log 2 + 1 at hDepth
    rw [Real.log_mul (by norm_num) hx.ne', mul_add, add_div] at hDepth
    have hTwo : 2 * Real.log 2 / Real.log 2 = 2 := by field_simp
    rw [hTwo] at hDepth
    rw [hDimLog]
    have hLe := div_le_div_of_nonneg_right (show 2 * Real.log x ≤ 2 * (1 + Real.log x) by linarith)
      hLogTwo.le
    dsimp only [L]
    rw [add_mul, div_mul_eq_mul_div]
    linarith only [hDepth, hLe, hLogX]
  calc
    _ ≤ (depth : ℝ) * (K * w) ^ 2 := hLogCard
    _ ≤ (L * dimensionLog n) * (K * w) ^ 2 := mul_le_mul_of_nonneg_right hDepthUpper (sq_nonneg _)
    _ = _ := by dsimp [w]; ring

end

end ModerateDeviations
