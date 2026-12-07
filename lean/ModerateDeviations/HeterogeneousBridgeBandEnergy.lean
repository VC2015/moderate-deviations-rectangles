import ModerateDeviations.HeterogeneousBridgeReverse
import ModerateDeviations.HeterogeneousGaussianPositive
import ModerateDeviations.HeterogeneousHighBandCount

/-! A high threshold band's contribution to the terminal-conditioned bridge energy. -/

namespace ModerateDeviations

open MeasureTheory ProbabilityTheory RectangleCLT RectangleCLT.Companion
open scoped BigOperators ENNReal Matrix

noncomputable section

/-- A band of near-terminal faces forces the stated energy at any time of
its dyadic interval. The reverse bridge position is sampled from the
actual terminal vector and a fresh standard Gaussian innovation. -/
theorem gaussianHighBand_bridge_excess_sq_le_energy {m d : ℕ} (hm : 0 < m)
    (v : Fin m → Vector d) (b : Vector m) (x g : Vector d)
    {K : Set (Vector d)} (hK : MeasurableSet K) (hx : x ∈ K)
    (hFace : ∀ j z, z ∈ K → faceDot (v j) z ≤ b j)
    (hUnit : ∀ j, vectorNormSq (v j) = 1)
    {k : ℕ} {t r : ℝ} (ht : t ∈ gaussianHighBandTime k) (hr : 0 ≤ r)
    (hLarge : ∀ j, 4 * Real.sqrt (1 + r) < b j)
    (hLo : ∀ j, 4 * (2 : ℝ) ^ k * Real.sqrt (1 + r) ≤ b j)
    (hHi : ∀ j, b j ≤ 8 * (2 : ℝ) ^ k * Real.sqrt (1 + r))
    (hNear : ∀ j, replacementScore (b j) - replacementScore (faceDot (v j) x) ≤ r)
    (hMass : let y := (1 - t) • x + Real.sqrt (t * (1 - t)) • g
      ((standardGaussian d).map (fun z => y + Real.sqrt t • z)) K ≠ 0) :
    let y := (1 - t) • x + Real.sqrt (t * (1 - t)) • g
    gaussianHighBandExcessSquared hm (1 + r) (fun j => faceDot (v j) g) ≤
      t * ∑ i, gaussianBridgeDrift y t K i ^ 2 := by
  let y := (1 - t) • x + Real.sqrt (t * (1 - t)) • g
  let G (j : Fin m) := faceDot (v j) g
  let M := oneSidedMaximum hm G
  let W := Real.sqrt (1 + r)
  let drift := gaussianBridgeDrift y t K
  obtain ⟨ht₀, htLo, htHi, htRemaining⟩ := gaussianHighBandTime_bounds ht
  have ht₁ : 0 ≤ 1 - t := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at htRemaining
    norm_num at htRemaining
  have hRoot : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht₀
  have hNonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hNonempty G
  change M = G j at hj
  have hLower :
      (b j - faceDot (v j) x) / Real.sqrt t + Real.sqrt t * faceDot (v j) x ≤ 5 * W :=
    gaussianBand_normalized_bridge_shift_le hr (hLarge j) (hFace j x hx) (hNear j)
      (hLo j) (hHi j) hRoot htLo htHi
  have hDrift : max (faceDot (v j) y - b j) 0 ^ 2 ≤
      t ^ 2 * ∑ i, drift i ^ 2 :=
    gaussianBand_faceSlack_sq_le_driftEnergy (v j) y drift ht₀.le (hUnit j)
      (gaussianBridge_drift_faceDot_le y (v j) ht₀ hK hMass (hFace j))
  have hFaceEq : faceDot (v j) y - b j = Real.sqrt t *
      (Real.sqrt (1 - t) * M -
        ((b j - faceDot (v j) x) / Real.sqrt t + Real.sqrt t * faceDot (v j) x)) := by
    change v j ⬝ᵥ ((1 - t) • x + Real.sqrt (t * (1 - t)) • g) - b j = _
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, Real.sqrt_mul ht₀.le, hj]
    change (1 - t) * faceDot (v j) x + (Real.sqrt t * Real.sqrt (1 - t)) * G j - b j =
      Real.sqrt t * (Real.sqrt (1 - t) * G j -
        ((b j - faceDot (v j) x) / Real.sqrt t + Real.sqrt t * faceDot (v j) x))
    have hSimp : Real.sqrt t * ((b j - faceDot (v j) x) / Real.sqrt t +
        Real.sqrt t * faceDot (v j) x) = b j - faceDot (v j) x + t * faceDot (v j) x := by
      rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hRoot.ne',
        ← mul_assoc, ← pow_two, Real.sq_sqrt ht₀.le]
    rw [mul_sub, hSimp]
    ring
  change max (M / 2 - 5 * W) 0 ^ 2 ≤ t * ∑ i, drift i ^ 2
  by_cases hPos : 0 < M / 2 - 5 * W
  · have hM : 0 ≤ M := by linarith [Real.sqrt_nonneg (1 + r)]
    have hFac : M / 2 ≤ Real.sqrt (1 - t) * M := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm M] using mul_le_mul_of_nonneg_right htRemaining hM
    have hSlack : Real.sqrt t * max (M / 2 - 5 * W) 0 ≤ max (faceDot (v j) y - b j) 0 := by
      rw [max_eq_left hPos.le, hFaceEq]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hFac hLower) hRoot.le).trans (le_max_left _ _)
    have hSq := pow_le_pow_left₀
      (mul_nonneg hRoot.le (le_max_right (M / 2 - 5 * W) 0)) hSlack 2
    rw [mul_pow, Real.sq_sqrt ht₀.le] at hSq
    apply (mul_le_mul_left ht₀).mp
    calc
      _ ≤ _ := hSq.trans hDrift
      _ = _ := by ring
  · rw [max_eq_right (le_of_not_gt hPos), zero_pow (by decide)]
    exact mul_nonneg ht₀.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Averaging the high-band inequality over the terminal conditional law
and the Gaussian innovation retains its full one-time lower bound. -/
theorem gaussianHighBand_bridge_energy_lintegral {m d : ℕ} (hm : 0 < m)
    (v : Fin m → Vector d) (b : Vector m) {K : Set (Vector d)}
    (hK : MeasurableSet K) (hK₀ : standardGaussian d K ≠ 0)
    (hFace : ∀ j z, z ∈ K → faceDot (v j) z ≤ b j)
    (hUnit : ∀ j, vectorNormSq (v j) = 1)
    {k : ℕ} {t r : ℝ} (ht : t ∈ gaussianHighBandTime k) (hr : 0 ≤ r)
    (hLarge : ∀ j, 4 * Real.sqrt (1 + r) < b j)
    (hLo : ∀ j, 4 * (2 : ℝ) ^ k * Real.sqrt (1 + r) ≤ b j)
    (hHi : ∀ j, b j ≤ 8 * (2 : ℝ) ^ k * Real.sqrt (1 + r))
    (hNear : ∀ x ∈ K, ∀ j, replacementScore (b j) - replacementScore (faceDot (v j) x) ≤ r) :
    let γ := standardGaussian d
    (∫⁻ g, ENNReal.ofReal (gaussianHighBandExcessSquared hm (1 + r) (fun j => faceDot (v j) g)) ∂γ) ≤
      ∫⁻ x, (∫⁻ g, ENNReal.ofReal (t * ∑ i, gaussianBridgeDrift
        ((1 - t) • x + Real.sqrt (t * (1 - t)) • g) t K i ^ 2) ∂γ) ∂(γ[|K]) := by
  let γ := standardGaussian d
  have hMass (y : Vector d) :
      ((standardGaussian d).map (fun z => y + Real.sqrt t • z)) K ≠ 0 :=
    shifted_scaled_standardGaussian_ne_zero y (Real.sqrt_pos.mpr (gaussianHighBandTime_bounds ht).1)
      hK hK₀
  let U := ∫⁻ g, ENNReal.ofReal
    (gaussianHighBandExcessSquared hm (1 + r) (fun j => faceDot (v j) g)) ∂γ
  haveI : IsProbabilityMeasure (γ[|K]) := cond_isProbabilityMeasure hK₀
  change U ≤ _
  have hU : (∫⁻ _ : Vector d, U ∂(γ[|K])) = U := by simp
  rw [← hU]
  apply lintegral_mono_ae
  filter_upwards [ae_cond_mem (μ := γ) hK] with x hx
  apply lintegral_mono
  intro g
  exact ENNReal.ofReal_le_ofReal (gaussianHighBand_bridge_excess_sq_le_energy hm v b x g
    hK hx hFace hUnit ht hr hLarge hLo hHi (hNear x hx) (hMass _))

/-- Under the actual law at the right endpoint of the dyadic time interval,
the remaining-time weight times the squared drift dominates the Gaussian
band excess in expectation. -/
theorem gaussianHighBand_firstPoint_excess_sq_le_energy {m d : ℕ} (hm : 0 < m)
    (v : Fin m → Vector d) (b : Vector m) {K : Set (Vector d)}
    (hK : MeasurableSet K) (hK₀ : standardGaussian d K ≠ 0)
    (hFace : ∀ j z, z ∈ K → faceDot (v j) z ≤ b j)
    (hUnit : ∀ j, vectorNormSq (v j) = 1)
    {k : ℕ} {t r : ℝ} (ht : t ∈ gaussianHighBandTime k) (hr : 0 ≤ r)
    (hLarge : ∀ j, 4 * Real.sqrt (1 + r) < b j)
    (hLo : ∀ j, 4 * (2 : ℝ) ^ k * Real.sqrt (1 + r) ≤ b j)
    (hHi : ∀ j, b j ≤ 8 * (2 : ℝ) ^ k * Real.sqrt (1 + r))
    (hNear : ∀ x ∈ K, ∀ j, replacementScore (b j) - replacementScore (faceDot (v j) x) ≤ r) :
    (∫⁻ g, ENNReal.ofReal (gaussianHighBandExcessSquared hm (1 + r) (fun j => faceDot (v j) g))
      ∂standardGaussian d) ≤
      ∫⁻ y, ENNReal.ofReal (t * ∑ i, gaussianBridgeDrift y t K i ^ 2)
        ∂gaussianBridgeFirstPoint (0 : Vector d) (1 - t) t K := by
  obtain ⟨ht₀, _, _, hRoot⟩ := gaussianHighBandTime_bounds ht
  have ht₁ : t ≤ 1 := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h.le)] at hRoot
    norm_num at hRoot
  rw [gaussianBridge_firstPoint_lintegral_reverse ht₀.le ht₁ hK _
    (measurable_gaussianBridgeDrift_energy t hK)]
  exact gaussianHighBand_bridge_energy_lintegral hm v b hK hK₀ hFace hUnit
    ht hr hLarge hLo hHi hNear

end

end ModerateDeviations
