import ModerateDeviations.Model
import GenericChaining.GaussianChaining

/-! A dimension-independent Gaussian width bound from polynomial coordinate covers. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLTArxivV1 GenericChaining
open scoped ENNReal NNReal

noncomputable section

/-- The Euclidean row distance equals the canonical distance of the Gaussian coordinates. -/
def gaussianCoordinateDistance {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) : ℝ :=
  ‖factorRows A j - factorRows A k‖

theorem gaussianCoordinateDistance_eq_sqrt_moment {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (j k : Fin d) :
    gaussianCoordinateDistance A j k =
      Real.sqrt (∫ z, (z j - z k) ^ 2 ∂gaussianLaw A) := by
  have hMeas : Measurable (fun z : Vector d => (z j - z k) ^ 2) :=
    ((measurable_pi_apply j).sub (measurable_pi_apply k)).pow_const _
  unfold gaussianLaw
  rw [integral_map (measurable_mulVec A).aemeasurable hMeas.aestronglyMeasurable]
  change ‖factorRows A j - factorRows A k‖ = Real.sqrt
    (∫ g, ((A.mulVec g) j - (A.mulVec g) k) ^ 2 ∂GenericChaining.standardGaussian d)
  simp_rw [← gaussianLinear_factorRows, ← gaussianLinear_sub]
  rw [gaussianLinear_integral_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private def signedCenters {d : ℕ} (S : Finset (Fin d)) : Finset (SignedIndex d) :=
  insert none ((Finset.univ.product S).image some)

private theorem signedCenters_card_le {d : ℕ} (S : Finset (Fin d)) :
    (signedCenters S).card ≤ 2 * S.card + 1 := by
  unfold signedCenters
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1)

private theorem signedCenters_cover {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j, ∃ k ∈ S, gaussianCoordinateDistance A j k ≤ t) :
    ∀ j : SignedIndex d, ∃ k ∈ signedCenters S,
      ‖signedVectors (factorRows A) j - signedVectors (factorRows A) k‖ ≤ t := by
  intro j
  cases j with
  | none => exact ⟨none, Finset.mem_insert_self _ _, by simpa⟩
  | some p =>
    obtain ⟨s, j⟩ := p
    obtain ⟨k, hk, hr⟩ := h j
    have hm : some (s, k) ∈ signedCenters S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨Finset.mem_univ s, hk⟩))
    refine ⟨some (s, k), hm, ?_⟩
    cases s with
    | false =>
      simp only [signedVectors_neg, neg_sub_neg]
      rw [norm_sub_rev]
      exact hr
    | true => exact hr

private def polynomialChainingStart (A v : ℝ) : ℕ :=
  ⌈A⌉₊ * ⌈v⌉₊ + ⌈v⌉₊ + 2

private theorem polynomialChainingStart_pos (A v : ℝ) : 0 < polynomialChainingStart A v := by
  unfold polynomialChainingStart
  omega

private theorem polynomial_cover_card_le {A v : ℝ} (hA : 1 ≤ A) {S : ℕ} (j : ℕ)
    (h : (S : ℝ) ≤ (A / ((1 / 2 : ℝ) ^ j)) ^ v) :
    S ≤ 2 ^ ((⌈A⌉₊ + j) * ⌈v⌉₊) := by
  have hA' : A ≤ (2 : ℝ) ^ ⌈A⌉₊ := (Nat.le_ceil A).trans (by
    exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A⌉₊)).le)
  have hBase : 1 ≤ A / ((1 / 2 : ℝ) ^ j) :=
    (one_le_div (by positivity)).mpr (le_trans (pow_le_one₀ (by norm_num) (by norm_num)) hA)
  have hUpper : A / ((1 / 2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (⌈A⌉₊ + j) := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, pow_add]
    exact mul_le_mul_of_nonneg_right hA' (by positivity)
  have hS : (S : ℝ) ≤ (2 : ℝ) ^ ((⌈A⌉₊ + j) * ⌈v⌉₊) := calc
    _ ≤ (A / ((1 / 2 : ℝ) ^ j)) ^ v := h
    _ ≤ (A / ((1 / 2 : ℝ) ^ j)) ^ (⌈v⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hBase (Nat.le_ceil v)
    _ ≤ ((2 : ℝ) ^ (⌈A⌉₊ + j)) ^ ⌈v⌉₊ := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (zero_le_one.trans hBase) hUpper _
    _ = _ := (pow_mul ..).symm
  exact_mod_cast hS

private theorem signed_cover_card_le_capacity {A v : ℝ} (hA : 1 ≤ A) {S : ℕ} {k : ℕ}
    (hk : polynomialChainingStart A v ≤ k)
    (h : (S : ℝ) ≤ (A / ((1 / 2 : ℝ) ^ (k - polynomialChainingStart A v))) ^ v) :
    2 * S + 1 ≤ capacity k := by
  let a := ⌈A⌉₊
  let b := ⌈v⌉₊
  let L := polynomialChainingStart A v
  let j := k - L
  have hkEq : L + j = k := Nat.add_sub_of_le hk
  have hCap : capacity k = 2 ^ (2 ^ k) := by
    have hkPos := (polynomialChainingStart_pos A v).trans_le hk
    cases k with
    | zero => omega
    | succ k => rfl
  have hS : S ≤ 2 ^ ((a + j) * b) := polynomial_cover_card_le hA j h
  have hE : (a + j) * b + 2 ≤ 2 ^ k := by
    have hL : a * b + 2 ≤ L := by
      change a * b + 2 ≤ a * b + b + 2
      omega
    have hB : b ≤ L := by
      change b ≤ a * b + b + 2
      omega
    calc
      (a + j) * b + 2 = (a * b + 2) + j * b := by ring
      _ ≤ L + j * L := Nat.add_le_add hL (Nat.mul_le_mul_left j hB)
      _ = L * (j + 1) := by ring
      _ ≤ 2 ^ L * 2 ^ j := Nat.mul_le_mul (Nat.lt_two_pow_self (n := L)).le
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j)))
      _ = _ := by rw [← pow_add, hkEq]
  calc
    2 * S + 1 ≤ 2 ^ ((a + j) * b + 2) := by
      rw [pow_add]
      have hPos : 0 < 2 ^ ((a + j) * b) := Nat.pow_pos (by decide)
      norm_num
      omega
    _ ≤ capacity k := hCap ▸ Nat.pow_le_pow_right (by decide) hE

private theorem gamma2_le_of_geometric_nets {T E : Type*} [SeminormedAddCommGroup E]
    (a : T → E) (C : ℝ) (hC : 0 ≤ C) (net : FiniteNets T)
    (hCover : ∀ k t, ∃ s ∈ net.centers k, ‖a t - a s‖ ≤ C * (1 / 2 : ℝ) ^ k) :
    gamma2 (fun i j => (canonicalDist a i j : ℝ≥0∞)) ≤ ENNReal.ofReal (4 * C) := by
  unfold gamma2
  rw [gamma_eq_finset]
  refine (iInf_le _ net).trans (iSup_le fun t => ?_)
  have hDist (k : ℕ) :
      (⨅ s : net.centers k, (canonicalDist a t s : ℝ≥0∞)) ≤
        ENNReal.ofReal (C * (1 / 2 : ℝ) ^ k) := by
    obtain ⟨s, hs, h⟩ := hCover k t
    refine (iInf_le _ ⟨s, hs⟩).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * (3 / 4 : ℝ) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine (mul_le_mul_left' (hDist k) _).trans ?_
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hs : Real.sqrt 2 * (1 / 2 : ℝ) ≤ 3 / 4 := by
        have h : Real.sqrt 2 ≤ 3 / 2 := by norm_num [Real.sqrt_le_iff]
        linarith only [h]
      calc
        _ = C * (Real.sqrt 2 * (1 / 2 : ℝ)) ^ k := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) hC
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4)
          (by norm_num : (3/4 : ℝ) < 1)).mul_left C), tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) < 1)]
      congr 1
      ring

/-- A Gaussian width constant depending only on the polynomial-cover parameters. -/
def polynomialGaussianWidthConstant (A v : ℝ) : ℝ :=
  gaussianExpectationConstant * (4 * (2 : ℝ) ^ polynomialChainingStart A v)

theorem polynomialGaussianWidthConstant_pos (A v : ℝ) :
    0 < polynomialGaussianWidthConstant A v :=
  mul_pos gaussianExpectationConstant_pos (by positivity)

/-- In the canonical Gaussian coordinate metric, polynomial covers control the
expected absolute maximum uniformly in the number of coordinates. -/
theorem gaussianMaximumMean_le_polynomialCover {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (hUnit : ∀ j, (F * F.transpose) j j = 1) {A v : ℝ} (hA : 1 ≤ A)
    (hPoly : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ S : Finset (Fin d),
      (S.card : ℝ) ≤ (A / t) ^ v ∧
      ∀ j, ∃ k ∈ S, gaussianCoordinateDistance F j k ≤ t) :
    gaussianMaximumMean F ≤ polynomialGaussianWidthConstant A v := by
  classical
  let L := polynomialChainingStart A v
  let C := (2 : ℝ) ^ L
  let a := signedVectors (factorRows F)
  have hb : C * (1 / 2 : ℝ) ^ L = 1 := by
    unfold C
    rw [← mul_pow]
    norm_num
  have hRow (j : Fin d) : ‖factorRows F j‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [factorRows_norm_sq, hUnit]
    norm_num
  have hLevel (k : ℕ) : ∃ S : Finset (SignedIndex d), S.Nonempty ∧ S.card ≤ capacity k ∧
      ∀ t, ∃ s ∈ S, ‖a t - a s‖ ≤ C * (1 / 2 : ℝ) ^ k := by
    by_cases hk : L ≤ k
    · let j := k - L
      let ε := (1 / 2 : ℝ) ^ j
      have hε : ε ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      obtain ⟨S, hS, hCover⟩ := hPoly ε hε
      refine ⟨signedCenters S, ⟨none, Finset.mem_insert_self _ _⟩,
        (signedCenters_card_le S).trans (signed_cover_card_le_capacity hA hk hS), ?_⟩
      have hRadius : C * (1 / 2 : ℝ) ^ k = ε := by
        rw [← show L + j = k from Nat.add_sub_of_le hk, pow_add, ← mul_assoc, hb, one_mul]
      rw [hRadius]
      exact signedCenters_cover F S hε.1.le hCover
    · refine ⟨{none}, Finset.singleton_nonempty _, by simpa using capacity_pos k, ?_⟩
      have hRadius : 1 ≤ C * (1 / 2 : ℝ) ^ k := by
        calc
          1 = C * (1 / 2 : ℝ) ^ L := hb.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              (le_of_lt (lt_of_not_ge hk))) (by positivity)
      intro t
      refine ⟨none, Finset.mem_singleton_self _, le_trans ?_ hRadius⟩
      cases t with
      | none => simp [a, signedVectors]
      | some st =>
        obtain ⟨s, i⟩ := st
        cases s <;> simpa [a, signedVectors] using hRow i
  choose S hS using hLevel
  let net : FiniteNets (SignedIndex d) := ⟨S, fun k => (hS k).1, fun k => (hS k).2.1⟩
  have hΓ := gamma2_le_of_geometric_nets a C (by positivity) net (fun k => (hS k).2.2)
  have hΓ' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hΓ
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * C)] at hΓ'
  rw [← gaussianWidth_signedFactorRows]
  exact (gaussianWidth_le_gamma2 a).trans
    (mul_le_mul_of_nonneg_left hΓ' gaussianExpectationConstant_pos.le)

/-- The same dimension-free width cap for the observation model. -/
theorem Observations.gaussianWidth_le_polynomialCover {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → Vector d}
    (h : Observations μ X) {A v : ℝ} (hA : 1 ≤ A)
    (hPoly : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ S : Finset (Fin d),
      (S.card : ℝ) ≤ (A / t) ^ v ∧
      ∀ j, ∃ k ∈ S, gaussianCoordinateDistance h.gaussianFactor j k ≤ t) :
    h.gaussianWidth ≤ polynomialGaussianWidthConstant A v :=
  gaussianMaximumMean_le_polynomialCover h.gaussianFactor
    (fun j => by rw [h.gaussianFactor_covariance, h.correlation_diagonal j]) hA hPoly

end

end ModerateDeviations
