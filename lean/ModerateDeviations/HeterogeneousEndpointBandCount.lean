import ModerateDeviations.HeterogeneousBridgeBandEnergy
import ModerateDeviations.HeterogeneousLowBandCount

/-! Pointwise high-band counting with energy allocated at a terminal point. -/

namespace ModerateDeviations

open MeasureTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Matrix

noncomputable section

/-- For a terminal point in the score sublevel, each nonempty high band
consumes a positive share of its conditional-on-terminal energy. The
same share bounds the logarithm of the number of faces in the band. -/
theorem gaussianHighBand_card_cost_of_endpoint {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ) (hUnit : ∀ j, (F * F.transpose) j j = 1)
    (sites : Finset (Fin d)) (hm : sites.Nonempty) (sign b x : Vector d)
    (hSign : ∀ j ∈ sites, |sign j| = 1)
    {K : Set (Vector d)} (hK : MeasurableSet K) (hx : x ∈ K)
    (hK₀ : standardGaussian d K ≠ 0)
    (hFace : ∀ j ∈ sites, ∀ z ∈ K, sign j * F.mulVec z j ≤ b j)
    {a r t V : ℝ} {k : ℕ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hr : 0 ≤ r) (hV : 0 ≤ V)
    (hGap : ∀ j ∈ sites, ∀ l ∈ sites, j ≠ l →
      sign j * sign l * (F * F.transpose) j l ≤ 1 - a)
    (ht : t ∈ gaussianHighBandTime k)
    (hLarge : ∀ j ∈ sites, 4 * Real.sqrt (1 + r) < b j)
    (hLo : ∀ j ∈ sites, 4 * (2 : ℝ) ^ k * Real.sqrt (1 + r) ≤ b j)
    (hHi : ∀ j ∈ sites, b j ≤ 8 * (2 : ℝ) ^ k * Real.sqrt (1 + r))
    (hNear : ∀ j ∈ sites, replacementScore (b j) -
      replacementScore (sign j * F.mulVec x j) ≤ r)
    (hEnergy : (∫⁻ g, ENNReal.ofReal (t * ∑ i, gaussianBridgeDrift
      ((1 - t) • x + Real.sqrt (t * (1 - t)) • g) t K i ^ 2) ∂standardGaussian d) ≤
        ENNReal.ofReal V) :
    (gaussianTailLowerConstant / 2) * Real.exp (-(144 * (1 + r))) ≤ Real.log 2 * V ∧
      Real.log (sites.card : ℝ) ≤ maximumCutoffConstant a * (216 * (1 + r) + 32 * (Real.log 2 * V)) := by
  let m := sites.card
  let e : Fin m ≃ ↥sites := sites.equivFin.symm
  let R : Matrix (Fin m) (Fin d) ℝ := fun j i => sign (e j) * F (e j) i
  let H : Vector m := fun j => b (e j)
  let W := 1 + r
  have hm' : 0 < m := Finset.card_pos.mpr hm
  have hPSD : (R * R.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose R
  obtain ⟨G, hG⟩ := gaussianComparison_factor_exists hPSD
  have hGram (j l : Fin m) : (G * G.transpose) j l =
      sign (e j) * sign (e l) * (F * F.transpose) (e j) (e l) := by
    rw [hG]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [R]
    ring
  have hGunit (j : Fin m) : (G * G.transpose) j j = 1 := by
    rw [hGram, hUnit, mul_one, ← pow_two, ← sq_abs (sign (e j)), hSign _ (e j).2, one_pow]
  have hGgap (j l : Fin m) (hjl : j ≠ l) : (G * G.transpose) j l ≤ 1 - a := by
    rw [hGram]
    exact hGap _ (e j).2 _ (e l).2 (fun h => hjl (e.injective (Subtype.ext h)))
  have hR (g : Vector d) (j : Fin m) : faceDot (R j) g = sign (e j) * F.mulVec g (e j) := by
    simp only [faceDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [R]
    ring
  have hRunit (j : Fin m) : vectorNormSq (R j) = 1 := by
    rw [show vectorNormSq (R j) = (R * R.transpose) j j from by
      simp only [vectorNormSq, Matrix.mul_apply, Matrix.transpose_apply, pow_two],
      ← hG, hGunit]
  have ht₀ := (gaussianHighBandTime_bounds ht).1
  let f := gaussianHighBandExcessSquared hm' W
  have hL : rectangularGaussianLaw R = gaussianLaw G :=
    rectangularGaussianLaw_eq_gaussianLaw R G hG.symm
  have hInt : Integrable f (rectangularGaussianLaw R) := by
    rw [hL]
    exact integrable_gaussianHighBandExcessSquared hm' W G
  have hMap := measurable_rectangular_mulVec R
  have hInt' : Integrable (fun g => f (R.mulVec g)) (standardGaussian d) :=
    (integrable_map_measure hInt.aestronglyMeasurable hMap.aemeasurable).mp hInt
  have hPoint (g : Vector d) : f (R.mulVec g) ≤
      t * ∑ i, gaussianBridgeDrift ((1 - t) • x + Real.sqrt (t * (1 - t)) • g) t K i ^ 2 := by
    exact gaussianHighBand_bridge_excess_sq_le_energy hm' R H x g hK hx
      (fun j z hz => by rw [hR]; exact hFace _ (e j).2 z hz) hRunit ht hr
      (fun j => hLarge _ (e j).2) (fun j => hLo _ (e j).2) (fun j => hHi _ (e j).2)
      (fun j => by rw [hR]; exact hNear _ (e j).2)
      (shifted_scaled_standardGaussian_ne_zero _ (Real.sqrt_pos.mpr ht₀) hK hK₀)
  have hLInt : (∫⁻ g, ENNReal.ofReal (f (R.mulVec g)) ∂standardGaussian d) ≤ ENNReal.ofReal V :=
    (lintegral_mono (fun g => ENNReal.ofReal_le_ofReal (hPoint g))).trans hEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal hInt'
    (ae_of_all _ (fun g => sq_nonneg _)), ← integral_map hMap.aemeasurable hInt.aestronglyMeasurable] at hLInt
  change ENNReal.ofReal (∫ z, f z ∂rectangularGaussianLaw R) ≤ ENNReal.ofReal V at hLInt
  rw [hL] at hLInt
  have hE : (∫ z, f z ∂gaussianLaw G) ≤ V := (ENNReal.ofReal_le_ofReal_iff hV).mp hLInt
  exact gaussianHighBand_cost_and_log_count hm' G hGunit ha ha₁ hGgap
    (le_add_of_nonneg_right hr) (mul_nonneg (Real.log_nonneg (by norm_num)) hV)
    (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (by norm_num)))

end

end ModerateDeviations
