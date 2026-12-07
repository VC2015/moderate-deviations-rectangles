import ModerateDeviations.HeterogeneousScore
import ModerateDeviations.HeterogeneousLowBandCount

/-!
# Deterministic high-threshold estimates for the Gaussian band count

The score deficit controls the physical distance to the threshold. The
energy budget then sums the separate high-band count estimates.
-/

noncomputable section

namespace ModerateDeviations

/-- The score increment satisfies the quadratic growth condition (5.32)
of Su and Zhao on the nonnegative real line. -/
theorem replacementScore_sub_ge_sq_sub_half {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y ^ 2 - x ^ 2) / 2 ≤ replacementScore y - replacementScore x := by
  have hs (z : ℝ) : replacementScore z - z ^ 2 / 2 =
      1 / 4 + z * Real.sqrt (1 + z ^ 2) / 2 := by
    unfold replacementScore
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + z ^ 2)]
  have hroot : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + y ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ hx hxy 2) 1)
  have hp : x * Real.sqrt (1 + x ^ 2) ≤ y * Real.sqrt (1 + y ^ 2) :=
    mul_le_mul hxy hroot (Real.sqrt_nonneg _) (hx.trans hxy)
  linarith only [hs x, hs y, hp]

/-- A face in the high-threshold part of a score band lies within
`2*r/b` of its physical threshold `b`. -/
theorem replacementScore_highThreshold_deficit_le {b x r : ℝ} (hr : 0 ≤ r)
    (hb : 4 * Real.sqrt (1 + r) < b) (hxb : x ≤ b)
    (hDeficit : replacementScore b - replacementScore x ≤ r) :
    b / 2 < x ∧ 0 ≤ b - x ∧ b - x ≤ 2 * r / b := by
  have hb₀ : 0 < b := (by positivity : 0 ≤ 4 * Real.sqrt (1 + r)).trans_lt hb
  have hb₂ : 16 * (1 + r) < b ^ 2 := by
    have h := pow_lt_pow_left₀ hb (by positivity : 0 ≤ 4 * Real.sqrt (1 + r))
      (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by linarith only [hr])] at h
    norm_num at h ⊢
    exact h
  have hx : b / 2 < x := by
    by_contra! h
    have hm := replacementScore_monotone h
    have hq := replacementScore_sub_ge_sq_sub_half (x := b / 2) (y := b)
      (by positivity) (by linarith only [hb₀])
    nlinarith only [hb₂, hm, hq, hDeficit, hr]
  refine ⟨hx, sub_nonneg.mpr hxb, (le_div_iff₀ hb₀).mpr ?_⟩
  have hx₀ : 0 ≤ x := (half_pos hb₀).le.trans hx.le
  have hq := replacementScore_sub_ge_sq_sub_half hx₀ hxb
  nlinarith only [hq, hDeficit, mul_nonneg (sub_nonneg.mpr hxb) hx₀]

/-- Summing the separate near-threshold counts only increases the universal
coefficient. Each nonempty high band spends a definite fraction of the total
energy budget, and its own count uses its share of the budget. -/
theorem gaussianBandCount_aggregate {ι : Type*} (bands : Finset ι)
    (count energy : ι → ℝ) (low : ℝ) {D a w V ell : ℝ}
    (hD : 1 ≤ D) (ha : 0 < a) (ha₁ : a ≤ 1) (hw : 0 ≤ w)
    (hV : 0 ≤ V) (hell : 0 ≤ ell)
    (hLow : low ≤ Real.exp ((D / a) * (w + ell)))
    (hEnergy : (∑ i ∈ bands, energy i) ≤ V)
    (hCost : ∀ i ∈ bands, Real.exp (-(D * w)) ≤ energy i)
    (hHigh : ∀ i ∈ bands, count i ≤ Real.exp ((D / a) * (w + energy i))) :
    low + ∑ i ∈ bands, count i ≤ Real.exp ((2 * D / a) * (w + V + ell)) := by
  let K := D / a
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDK : D ≤ K := (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hD₀ ha₁)
  have hK : 1 ≤ K := hD.trans hDK
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hE (i : ι) (hi : i ∈ bands) : energy i ≤ V :=
    (Finset.single_le_sum (fun j hj => (Real.exp_nonneg _).trans (hCost j hj)) hi).trans hEnergy
  have hSize : (bands.card : ℝ) * Real.exp (-(D * w)) ≤ V := calc
    _ = ∑ _i ∈ bands, Real.exp (-(D * w)) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ bands, energy i := Finset.sum_le_sum hCost
    _ ≤ _ := hEnergy
  have hNumBand : (bands.card : ℝ) ≤ V * Real.exp (D * w) := calc
    _ ≤ V / Real.exp (-(D * w)) := (le_div_iff₀ (Real.exp_pos _)).mpr hSize
    _ = _ := by rw [Real.exp_neg, div_inv_eq_mul]
  have hHighSum : (∑ i ∈ bands, count i) ≤ V * (Real.exp (D * w) * Real.exp (K * (w + V))) := calc
    _ ≤ ∑ _i ∈ bands, Real.exp (K * (w + V)) :=
      Finset.sum_le_sum fun i hi => (hHigh i hi).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (add_le_add_left (hE i hi) w) hK₀))
    _ = (bands.card : ℝ) * Real.exp (K * (w + V)) := by simp [nsmul_eq_mul]
    _ ≤ (V * Real.exp (D * w)) * Real.exp (K * (w + V)) :=
      mul_le_mul_of_nonneg_right hNumBand (Real.exp_nonneg _)
    _ = _ := mul_assoc ..
  have hHighExp :
      Real.exp (D * w) * Real.exp (K * (w + V)) ≤ Real.exp (K * (2 * w + V + ell)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hDK hw, mul_nonneg hK₀ hell])
  have hLowExp : low ≤ Real.exp (K * (2 * w + V + ell)) :=
    hLow.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hw, hV]) hK₀))
  calc
    _ ≤ Real.exp (K * (2 * w + V + ell)) + V * Real.exp (K * (2 * w + V + ell)) :=
      add_le_add hLowExp (hHighSum.trans (mul_le_mul_of_nonneg_left hHighExp hV))
    _ = (1 + V) * Real.exp (K * (2 * w + V + ell)) := by ring
    _ ≤ Real.exp V * Real.exp (K * (2 * w + V + ell)) :=
      mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp V) (Real.exp_nonneg _)
    _ = Real.exp (V + K * (2 * w + V + ell)) := (Real.exp_add ..).symm
    _ ≤ Real.exp ((2 * K) * (w + V + ell)) :=
      Real.exp_le_exp.mpr (by nlinarith only
        [mul_le_mul_of_nonneg_right hK hV, mul_nonneg hK₀ hell])
    _ = _ := by dsimp only [K]; congr 1; ring

open MeasureTheory ProbabilityTheory RectangleCLT

/-- The squared positive excess of the Gaussian maximum in the high-band
energy estimate of Su and Zhao. -/
def gaussianHighBandExcessSquared {m : ℕ} (hm : 0 < m) (w : ℝ) (z : Vector m) : ℝ :=
  max (oneSidedMaximum hm z / 2 - 5 * Real.sqrt w) 0 ^ 2

theorem integrable_gaussianHighBandExcessSquared {m : ℕ} (hm : 0 < m) (w : ℝ)
    (F : Matrix (Fin m) (Fin m) ℝ) :
    Integrable (gaussianHighBandExcessSquared hm w) (gaussianLaw F) := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hMax : Measurable (oneSidedMaximum hm) := by
    have h := Finset.measurable_sup' hs (f := fun j (z : Vector m) => z j)
      (fun j _ => measurable_pi_apply j)
    convert h using 1
    funext z
    exact (Finset.sup'_apply hs (fun j (x : Vector m) => x j) z).symm
  have hf : Measurable (gaussianHighBandExcessSquared hm w) :=
    (((hMax.div_const 2).sub_const _).max measurable_const).pow_const 2
  have hDom : Integrable (fun z : Vector m => ∑ j, z j ^ 2) (gaussianLaw F) :=
    integrable_finset_sum _ (fun j _ => by simpa only [pow_two] using
      gaussianLaw_integrable_coordinate_product F j j)
  refine hDom.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  obtain ⟨j, hj, hMaxEq⟩ := Finset.exists_mem_eq_sup' hs z
  have hM : oneSidedMaximum hm z = z j := hMaxEq
  have hmagnitude : max (z j / 2 - 5 * Real.sqrt w) 0 ≤ |z j| := by
    apply max_le
    · linarith only [Real.sqrt_nonneg w, le_abs_self (z j), abs_nonneg (z j)]
    · exact abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), gaussianHighBandExcessSquared, hM]
  calc
    _ ≤ |z j| ^ 2 := (sq_le_sq₀ (le_max_right _ _) (abs_nonneg _)).mpr hmagnitude
    _ = z j ^ 2 := sq_abs _
    _ ≤ _ := Finset.single_le_sum (fun i _ => sq_nonneg (z i)) hj

/-- If one high band supplies the squared-excess contribution from the
heat-kernel argument, it has both a nonzero energy cost and a logarithmic
cardinality bound. The energy input is the sole hypothesis here involving
the conditioned Gaussian drift. -/
theorem gaussianHighBand_cost_and_log_count {m : ℕ} (hm : 0 < m)
    (F : Matrix (Fin m) (Fin m) ℝ) (hUnit : ∀ j, (F * F.transpose) j j = 1)
    {a w V : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hGap : ∀ j l, j ≠ l → (F * F.transpose) j l ≤ 1 - a) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (hEnergy : Real.log 2 * (∫ z, gaussianHighBandExcessSquared hm w z ∂gaussianLaw F) ≤ V) :
    (gaussianTailLowerConstant / 2) * Real.exp (-(144 * w)) ≤ V ∧
      Real.log (m : ℝ) ≤ maximumCutoffConstant a * (216 * w + 32 * V) := by
  let μ := gaussianLaw F
  let f := gaussianHighBandExcessSquared hm w
  let M := oneSidedMaximum hm
  let E := ∫ z, f z ∂μ
  have hf : Integrable f μ := integrable_gaussianHighBandExcessSquared hm w F
  have hf₀ (z : Vector m) : 0 ≤ f z := sq_nonneg _
  have hE₀ : 0 ≤ E := integral_nonneg hf₀
  have hLog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hE : E ≤ 2 * V := by
    change Real.log 2 * E ≤ V at hEnergy
    linarith only [mul_le_mul_of_nonneg_right hLog₂ hE₀, hEnergy]
  have hMarkov (u : ℝ) : u * μ.real {z | u ≤ f z} ≤ E :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf₀) hf u
  have hrootw : 0 ≤ Real.sqrt w := Real.sqrt_nonneg _
  have hrootw₂ : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt (zero_le_one.trans hw)
  constructor
  · let j : Fin m := ⟨0, hm⟩
    let b := 12 * Real.sqrt w
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hSub : {z : Vector m | b ≤ z j} ⊆ {z | 1 ≤ f z} := by
      intro z hz
      have hzM : b ≤ M z := hz.trans (MaximumKind.oneSided.coordinate_le hm z j)
      have hx : Real.sqrt w ≤ max (M z / 2 - 5 * Real.sqrt w) 0 := by
        apply le_max_of_le_left
        dsimp only [b] at hzM
        linarith only [hzM]
      have hs := (sq_le_sq₀ hrootw (le_max_right _ _)).mpr hx
      rw [hrootw₂] at hs
      exact hw.trans hs
    have hGauss :
        μ.real {z : Vector m | b ≤ z j} = (gaussianReal 0 1).real (Set.Ici b) := by
      change μ.real ((fun z : Vector m => z j) ⁻¹' Set.Ici b) = _
      rw [← map_measureReal_apply (measurable_pi_apply j) measurableSet_Ici]
      rw [gaussianLaw_map_eval_eq_standard F j (hUnit j)]
    have hb₂ : b ^ 2 = 144 * w := by dsimp only [b]; rw [mul_pow, hrootw₂]; norm_num
    have hCost : gaussianTailLowerConstant * Real.exp (-(144 * w)) ≤ E := calc
      _ ≤ (gaussianReal 0 1).real (Set.Ici b) := by
        rw [← hb₂]
        exact GenericChaining.standardGaussian_upper_tail_exp_lower_bound hb
      _ ≤ μ.real {z | 1 ≤ f z} := by rw [← hGauss]; exact measureReal_mono hSub
      _ ≤ E := by simpa only [one_mul] using hMarkov 1
    rw [show gaussianTailLowerConstant / 2 * Real.exp (-(144 * w)) =
      (gaussianTailLowerConstant * Real.exp (-(144 * w))) / 2 by ring]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hCost, hE])
  · let U := 4 * V + 1
    let b := 2 * (5 * Real.sqrt w + Real.sqrt U)
    have hU : 0 < U := by dsimp [U]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hSub : (oneSidedMaximumRectangle m b).carrierᶜ ⊆ {z | U ≤ f z} := by
      intro z hz
      have hzM : b < M z :=
        lt_of_not_ge (fun h => hz ((mem_oneSidedMaximumRectangle_iff hm z b).mpr h))
      have hx : Real.sqrt U ≤ max (M z / 2 - 5 * Real.sqrt w) 0 := by
        apply le_max_of_le_left
        dsimp only [b] at hzM
        linarith only [hzM]
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (le_max_right _ _)).mpr hx
      rwa [Real.sq_sqrt hU.le] at hs
    have hComplement : μ.real (oneSidedMaximumRectangle m b).carrierᶜ ≤ 1 / 2 := by
      apply (measureReal_mono hSub).trans
      apply (mul_le_mul_right hU).mp
      calc
        _ = U * μ.real {z | U ≤ f z} := mul_comm ..
        _ ≤ 2 * V := (hMarkov U).trans hE
        _ ≤ _ := by dsimp only [U]; linarith
    have hMass : (1 / 2 : ℝ) ≤ μ.real (oneSidedMaximumRectangle m b).carrier := by
      have h := measureReal_add_measureReal_compl (μ := μ) (oneSidedMaximumRectangle m b).measurableSet_carrier
      rw [measureReal_univ_eq_one] at h
      linarith only [h, hComplement]
    have hLog := gaussian_oneSidedMaximum_log_dimension_le hm F hUnit ha ha₁ hGap hb
      (by norm_num : (0 : ℝ) < 1 / 2) hMass
    have hb₂ : b ^ 2 ≤ 200 * w + 32 * V + 8 := by
      dsimp only [b]
      nlinarith only [sq_nonneg (5 * Real.sqrt w - Real.sqrt U), hrootw₂, Real.sq_sqrt hU.le,
        show U = 4 * V + 1 from rfl]
    have hLog₈ : Real.log 8 ≤ 7 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hCoef : 0 ≤ maximumCutoffConstant a :=
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) ha.le).trans (le_max_left _ _)
    refine hLog.trans (mul_le_mul_of_nonneg_left ?_ hCoef)
    rw [show (4 / (1 / 2 : ℝ)) = 8 by norm_num]
    linarith only [hb₂, hLog₈, hw]

/-- The positive slack of a normalized face outside the conditioning set
is bounded by the drift energy if the drift shifts the point into its
halfspace. This is the geometric part of Su and Zhao's (5.35). -/
theorem gaussianBand_faceSlack_sq_le_driftEnergy {d : ℕ} (v y drift : Vector d)
    {s b : ℝ} (hs : 0 ≤ s) (hUnit : (∑ j, v j ^ 2) = 1)
    (hMean : v ⬝ᵥ (y + s • drift) ≤ b) :
    max (v ⬝ᵥ y - b) 0 ^ 2 ≤ s ^ 2 * ∑ j, drift j ^ 2 := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hMean
  have hSlack : max (v ⬝ᵥ y - b) 0 ≤ s * |v ⬝ᵥ drift| := by
    apply max_le
    · calc
        _ ≤ -(s * (v ⬝ᵥ drift)) := by linarith only [hMean]
        _ = s * (-(v ⬝ᵥ drift)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_abs _) hs
    · exact mul_nonneg hs (abs_nonneg _)
  have hCS : (v ⬝ᵥ drift) ^ 2 ≤ ∑ j, drift j ^ 2 := by
    simpa only [dotProduct, hUnit, one_mul] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v drift)
  calc
    _ ≤ (s * |v ⬝ᵥ drift|) ^ 2 :=
      (sq_le_sq₀ (le_max_right _ _) (mul_nonneg hs (abs_nonneg _))).mpr hSlack
    _ = s ^ 2 * (v ⬝ᵥ drift) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)

/-- The normalized drift from a high-threshold band is at most
`5 * sqrt (1 + r)` on its time slab. The scale is `2^ℓ` in the dyadic
partition and `z` is the square root of time. -/
theorem gaussianBand_normalized_bridge_shift_le {r b x scale z : ℝ}
    (hr : 0 ≤ r) (hb : 4 * Real.sqrt (1 + r) < b)
    (hxb : x ≤ b) (hDeficit : replacementScore b - replacementScore x ≤ r)
    (hLo : 4 * scale * Real.sqrt (1 + r) ≤ b) (hHi : b ≤ 8 * scale * Real.sqrt (1 + r))
    (hz : 0 < z) (ht₁ : 1 / 4 ≤ scale * z) (ht₂ : scale * z ≤ 3 / 8) :
    (b - x) / z + z * x ≤ 5 * Real.sqrt (1 + r) := by
  let W := Real.sqrt (1 + r)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hW₂ : W ^ 2 = 1 + r := Real.sq_sqrt (by linarith only [hr])
  have hb₀ : 0 < b := (by positivity : 0 ≤ 4 * Real.sqrt (1 + r)).trans_lt hb
  have hDef := (replacementScore_highThreshold_deficit_le hr hb hxb hDeficit).2.2
  have hDef' := (le_div_iff₀ hb₀).mp hDef
  have hClock : W ≤ b * z := calc
    W = (4 * (1 / 4 : ℝ)) * W := by norm_num
    _ ≤ (4 * (scale * z)) * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₁ (by norm_num)) hW
    _ = (4 * scale * W) * z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hLo hz.le
  have hFirst : (b - x) / z ≤ 2 * W := by
    apply (div_le_iff₀ hz).mpr
    apply (mul_le_mul_right hb₀).mp
    calc
      _ ≤ 2 * r := hDef'
      _ ≤ 2 * W ^ 2 := by rw [hW₂]; linarith
      _ = (2 * W) * W := by ring
      _ ≤ (2 * W) * (b * z) := mul_le_mul_of_nonneg_left hClock (by positivity)
      _ = _ := by ring
  have hSecond : z * x ≤ 3 * W := calc
    _ ≤ z * b := mul_le_mul_of_nonneg_left hxb hz.le
    _ ≤ z * (8 * scale * W) := mul_le_mul_of_nonneg_left hHi hz.le
    _ = (8 * (scale * z)) * W := by ring
    _ ≤ (8 * (3 / 8 : ℝ)) * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ (by norm_num)) hW
    _ = _ := by norm_num
  have h := add_le_add hFirst hSecond
  linarith only [h]

/-- The dyadic time interval assigned to the `k`-th high-threshold band. -/
def gaussianHighBandTime (k : ℕ) : Set ℝ :=
  Set.Icc (((4 : ℝ) ^ k)⁻¹ / 16) (((4 : ℝ) ^ k)⁻¹ / 8)

/-- On its assigned time interval the high band has precisely the scaled
square-root bounds needed to estimate the bridge shift. -/
theorem gaussianHighBandTime_bounds {k : ℕ} {t : ℝ} (ht : t ∈ gaussianHighBandTime k) :
    0 < t ∧ 1 / 4 ≤ (2 : ℝ) ^ k * Real.sqrt t ∧
      (2 : ℝ) ^ k * Real.sqrt t ≤ 3 / 8 ∧ 1 / 2 ≤ Real.sqrt (1 - t) := by
  let K := (4 : ℝ) ^ k
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hInv₁ : K⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hK).mpr (by simpa only [one_mul] using hK₁)
  have htlo : K⁻¹ / 16 ≤ t := ht.1
  have hthi : t ≤ K⁻¹ / 8 := ht.2
  have htpos : 0 < t := (by positivity : 0 < K⁻¹ / 16).trans_le htlo
  have ht₁ : t ≤ 1 / 8 := hthi.trans (div_le_div_of_nonneg_right hInv₁ (by norm_num))
  have hScale : ((2 : ℝ) ^ k) ^ 2 = K := by
    rw [pow_two ((2 : ℝ) ^ k), ← mul_pow]
    norm_num [K]
  have htLower : 1 / 4 ≤ (2 : ℝ) ^ k * Real.sqrt t := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow, hScale, Real.sq_sqrt htpos.le, mul_comm K t]
    calc
      _ = (K⁻¹ / 16) * K := by rw [div_mul_eq_mul_div, inv_mul_cancel₀ hK.ne']; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right htlo hK.le
  have htUpper : (2 : ℝ) ^ k * Real.sqrt t ≤ 3 / 8 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow, hScale, Real.sq_sqrt htpos.le, mul_comm K t]
    calc
      _ ≤ (K⁻¹ / 8) * K := mul_le_mul_of_nonneg_right hthi hK.le
      _ = 1 / 8 := by rw [div_mul_eq_mul_div, inv_mul_cancel₀ hK.ne']
      _ ≤ _ := by norm_num
  refine ⟨htpos, htLower, htUpper, (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Real.sq_sqrt (by linarith only [ht₁])]
  linarith only [ht₁]

private theorem gaussianHighBandTime_disjoint_of_lt {k l : ℕ} (hkl : k < l) :
    Disjoint (gaussianHighBandTime k) (gaussianHighBandTime l) := by
  have hpow : (4 : ℝ) ^ (k + 1) ≤ 4 ^ l :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hkl)
  have hNext : ((4 : ℝ) ^ l)⁻¹ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) hpow
  have hk : 0 < ((4 : ℝ) ^ k)⁻¹ := by positivity
  have hSep : ((4 : ℝ) ^ l)⁻¹ / 8 < ((4 : ℝ) ^ k)⁻¹ / 16 := calc
    _ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ / 8 := div_le_div_of_nonneg_right hNext (by norm_num)
    _ = ((4 : ℝ) ^ k)⁻¹ / 32 := by rw [pow_succ, mul_inv_rev]; ring
    _ < _ := by linarith only [hk]
  exact Set.disjoint_left.mpr (fun _ hx hy => (not_le_of_gt hSep) (hx.1.trans hy.2))

/-- Distinct high bands spend energy on disjoint time intervals. -/
theorem gaussianHighBandTime_pairwise_disjoint :
    Pairwise (fun k l => Disjoint (gaussianHighBandTime k) (gaussianHighBandTime l)) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact gaussianHighBandTime_disjoint_of_lt h
  · exact (gaussianHighBandTime_disjoint_of_lt h).symm

end ModerateDeviations
