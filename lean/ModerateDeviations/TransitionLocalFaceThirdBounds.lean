import ModerateDeviations.TransitionLocalFace
import ModerateDeviations.TransitionLocalFaceRidgeRegularity

/-! Absolute sums of the actual repeated Gaussian threshold derivatives. -/

namespace ModerateDeviations

open Filter MeasureTheory ProbabilityTheory
open RectangleCLT RectangleCLT.Companion.SplitV4 RectangleCLT.Companion.SignedSurface RectangleCLTArxivV1
open scoped BigOperators Topology

noncomputable section

/-- The actual third derivative in three threshold coordinates. -/
def localFaceThirdDerivative {m r : ℕ} (u : Fin m → Vector r)
    (b : Vector m) (j l k : Fin m) : ℝ :=
  deriv (fun t => gaussianThresholdMixed u (Function.update b k t) j l) (b k)

private theorem localFace_abs_correlation_le_one {m r : ℕ}
    (u : Fin m → Vector r) (hu : ∀ j, vectorNormSq (u j) = 1) (j l : Fin m) :
    |faceDot (u j) (u l)| ≤ 1 := by
  refine (abs_faceDot_le_euclidean_norm _ _).trans ?_
  rw [thresholdEuclideanNormal_unit _ (hu j), thresholdEuclideanNormal_unit _ (hu l), mul_one]

/-- Repeated derivatives cost only one additional first derivative,
the threshold-weighted Hessian and twice the pair derivatives. -/
theorem localFace_sum_abs_third_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m)
    (hu : ∀ j, vectorNormSq (u j) = 1)
    (hreg : ∀ j, ResidualThresholdRegularity u b j)
    (hPair : LocalFacePairResidualRegularity u b)
    {B : ℝ} (hb : ∀ j, |b j| ≤ B) :
    (∑ j, ∑ l, ∑ k, |localFaceThirdDerivative u b j l k|) ≤
      (∑ j, |gaussianThresholdFirst u b j|) +
      B * (∑ j, ∑ k, |gaussianThresholdMixed u b j k|) +
      2 * (∑ j, ∑ l, ∑ k, |localFaceResidualDensitySlope u b (Pi.single k 1) j l|) := by
  let S := fun j l k => |localFaceResidualDensitySlope u b (Pi.single k 1) j l|
  let M := fun j k => |gaussianThresholdMixed u b j k|
  let G := fun j => |gaussianThresholdFirst u b j|
  have hLocal := localFace_thresholdRegularity_of_residual hreg
  have hRow (j k : Fin m) : (∑ l, |localFaceThirdDerivative u b j l k|) ≤
      ((if j = k then G j else 0) + B * M j k) + 2 * (∑ l, S j l k) := by
    calc
      _ ≤ ∑ l, (S j l k + (if l = j then
          (if j = k then G j else 0) + B * M j k + ∑ p, S j p k else 0)) := by
        apply Finset.sum_le_sum
        intro l _
        rw [localFaceThirdDerivative, (hasDerivAt_localFace_third u b j l k hu hreg hPair).deriv]
        by_cases h : l = j
        · subst l
          simp only [if_pos rfl, if_true]
          have hE : (∑ p, localFaceHessianEntry u b j p * (Pi.single k (1 : ℝ) : Vector m) p) =
              gaussianThresholdMixed u b j k := by
            rw [gaussianThresholdMixed_eq_localFaceHessianEntry u b j k (hu j) hLocal (hreg j)]
            simp [Pi.single_apply, mul_ite]
          rw [hE]
          refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_).trans
            (le_add_of_nonneg_left (abs_nonneg _)))
          · rw [abs_mul, abs_neg]
            by_cases h : j = k
            · subst j
              simp [G, Pi.single_eq_same]
            · simp [G, Pi.single_eq_of_ne h, h]
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply Finset.sum_le_sum
            intro p _
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (localFace_abs_correlation_le_one u hu p j)
        · simp [S, h, Ne.symm h]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
  calc
    _ = ∑ j, ∑ k, ∑ l, |localFaceThirdDerivative u b j l k| := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ ≤ ∑ j, ∑ k, (((if j = k then G j else 0) + B * M j k) + 2 * (∑ l, S j l k)) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hRow j k))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have hSum (j : Fin m) : (∑ k, ∑ l, S j l k) = ∑ l, ∑ k, S j l k := Finset.sum_comm
      simp_rw [hSum]
      rfl

/-- Differentiating a pair density in all coordinate directions costs
its radius times the pair density plus the true third-face densities. -/
theorem localFace_sum_abs_ridgeSlope_le {m n : ℕ}
    (u : Fin m → Vector (n + 1)) (b : Vector m) (j l : Fin m)
    (hu : ∀ k, vectorNormSq (u k) = 1)
    (hreg : ∀ k, ResidualThresholdRegularity u b k)
    (hPair : LocalFacePairResidualRegularity u b) {B c : ℝ}
    (hB : 0 ≤ B) (hb : ∀ k, |b k| ≤ B) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hGap : LocalFacePairGap u c) :
    (∑ p, |localFaceResidualDensitySlope u b (Pi.single p 1) j l|) ≤
      (8 * B / c ^ 2) * hardFacetResidualDensity u b j l +
        (1 + 4 / c) * (∑ k, localFaceTripleDensity u b j l k) := by
  have hZero (h : faceDot (u j) (u l) ^ 2 = 1) (hr : hardFacetResidualDensity u b j l = 0) :
      (∑ p, |localFaceResidualDensitySlope u b (Pi.single p 1) j l|) ≤
        (8 * B / c ^ 2) * hardFacetResidualDensity u b j l +
          (1 + 4 / c) * (∑ k, localFaceTripleDensity u b j l k) := by
    simp [localFaceResidualDensitySlope, localFaceTripleDensity, hardGaussianRidgeDensity, h, hr]
  by_cases hjl : j = l
  · subst l
    have hSelf : faceDot (u j) (u j) = 1 := by simpa only [faceDot, vectorNormSq, pow_two] using hu j
    apply hZero (by rw [hSelf, one_pow])
    unfold hardFacetResidualDensity
    rw [gaussianFiniteThresholdFirst_outside _ _ _ _ (by simp), mul_zero]
  rcases hGap j l hjl with hOpp | hCorr
  · have hDot : faceDot (u j) (u l) = -1 := by
      have hSelf : faceDot (u j) (u j) = 1 := by simpa only [faceDot, vectorNormSq, pow_two] using hu j
      rw [hOpp, show (-u j) = (-1 : ℝ) • u j by simp, threshold_faceDot_smul_right, hSelf, mul_one]
    apply hZero (by rw [hDot]; norm_num)
    have hOppE : projectionEuclideanVector (u j) + projectionEuclideanVector (u l) = 0 := by
      rw [hOpp]
      ext k
      change u j k + -u j k = 0
      exact add_neg_cancel _
    have hProj := (gaussianNormalProjection_pair_zero_of_parallel_unit u j l (hu j) (hu l) (Or.inl hOppE)).1
    exact hardFacetResidualDensity_zero_of_parallel_slack u b j l hjl hProj
      (((hreg j l (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ _⟩)).1).resolve_left
        (not_not.mpr hProj))
  · obtain ⟨hPlus, hMinus, _⟩ := localFace_pair_frame_gap hc hc₁ (hu j) (hu l) hCorr
    have hp := norm_pos_iff.mp (hc.trans_le hPlus)
    have hm := norm_pos_iff.mp (hc.trans_le hMinus)
    let e := thresholdPairBisector u j l
    let f := thresholdPairDifference u j l
    let a := thresholdPairFirstLevel u b j l
    let d := thresholdPairSecondLevel u b j l
    let A := fun p : Fin m => thresholdPairFirstLevel u (Pi.single p 1) j l
    let D := fun p : Fin m => thresholdPairSecondLevel u (Pi.single p 1) j l
    let W := fun p : Fin m => (Pi.single p (1 : ℝ) : Vector m)
    let Q := localFaceTripleDensity u b j l
    let R := hardFacetResidualDensity u b j l
    have hR : 0 ≤ R := hardFacetResidualDensity_nonneg u b j l (hreg j)
    have hREq : hardGaussianRidgeDensity u b j l = R :=
      (hardFacetResidualDensity_eq_ridgeDensity u b j l hjl (hu j) (hu l) hp hm (hreg j)).symm
    have hQ (k : Fin m) : 0 ≤ Q k := by
      unfold Q localFaceTripleDensity
      exact div_nonneg (hardGaussianPairThirdBoundaryDensity_nonneg _ _ _ _ _ _ _ _
        (hPair j l hp hm) ) (Real.sqrt_nonneg _)
    have hDot (k : Fin m) :
        |faceDot (u k) e| ≤ 1 ∧ |faceDot (u k) f| ≤ 1 := by
      constructor
      · refine (abs_faceDot_le_euclidean_norm _ _).trans ?_
        rw [thresholdEuclideanNormal_unit _ (hu k),
          thresholdEuclideanNormal_unit _ (thresholdPairBisector_unit u j l hp), one_mul]
      · refine (abs_faceDot_le_euclidean_norm _ _).trans ?_
        rw [thresholdEuclideanNormal_unit _ (hu k),
          thresholdEuclideanNormal_unit _ (thresholdPairDifference_unit u j l hm), one_mul]
    have ha : |a| ≤ 2 * B / c := by
      change |(b j + b l) / _| ≤ _
      rw [abs_div, abs_of_nonneg (norm_nonneg _)]
      exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
        (show |b j| + |b l| ≤ 2 * B by linarith only [hb j, hb l])) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hc hPlus)
    have hd : |d| ≤ 2 * B / c := by
      change |(b j - b l) / _| ≤ _
      rw [abs_div, abs_of_nonneg (norm_nonneg _)]
      exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (show |b j| + |b l| ≤ 2 * B by linarith only [hb j, hb l])) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hc hMinus)
    have hW (k : Fin m) : (∑ p, |W p k|) = 1 := by
      simp [W, Pi.single_apply, apply_ite, abs_one, abs_zero, Finset.sum_ite_eq']
    have hA (p : Fin m) : |A p| ≤ (|W p j| + |W p l|) / c := by
      change |(W p j + W p l) / _| ≤ _
      rw [abs_div, abs_of_nonneg (norm_nonneg _)]
      exact (div_le_div_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hc hPlus)
    have hD (p : Fin m) : |D p| ≤ (|W p j| + |W p l|) / c := by
      change |(W p j - W p l) / _| ≤ _
      rw [abs_div, abs_of_nonneg (norm_nonneg _)]
      exact (div_le_div_of_nonneg_right (abs_sub _ _) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hc hMinus)
    have hAS : (∑ p, |A p|) ≤ 2 / c := by
      calc
        _ ≤ ∑ p, (|W p j| + |W p l|) / c := Finset.sum_le_sum (fun p _ => hA p)
        _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hW, hW]; norm_num
    have hDS : (∑ p, |D p|) ≤ 2 / c := by
      calc
        _ ≤ ∑ p, (|W p j| + |W p l|) / c := Finset.sum_le_sum (fun p _ => hD p)
        _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hW, hW]; norm_num
    have hAD : (∑ p, (|A p| + |D p|)) ≤ 4 / c := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add hAS hDS).trans_eq (by ring)
    have hOne (p : Fin m) : |localFaceResidualDensitySlope u b (Pi.single p 1) j l| ≤
        (2 * B / c) * (|A p| + |D p|) * R +
          ∑ k, (|W p k| + |A p| + |D p|) * Q k := by
      change |-(a * A p + d * D p) * hardGaussianRidgeDensity u b j l +
        ∑ k, (W p k - A p * faceDot (u k) e - D p * faceDot (u k) f) * Q k| ≤ _
      rw [hREq]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul, abs_neg, abs_of_nonneg hR, mul_add]
        apply mul_le_mul_of_nonneg_right _ hR
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (hQ k)]
        apply mul_le_mul_of_nonneg_right _ (hQ k)
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
        · rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hDot k).1
        · rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hDot k).2
    have hSum (k : Fin m) : (∑ p, (|W p k| + |A p| + |D p|) * Q k) ≤ (1 + 4 / c) * Q k := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, hW]
      refine mul_le_mul_of_nonneg_right ?_ (hQ k)
      linarith only [hAS, hDS, show 2 / c + 2 / c = 4 / c by ring]
    calc
      _ ≤ ∑ p, ((2 * B / c) * (|A p| + |D p|) * R +
          ∑ k, (|W p k| + |A p| + |D p|) * Q k) := Finset.sum_le_sum (fun p _ => hOne p)
      _ = (2 * B / c) * (∑ p, (|A p| + |D p|)) * R +
          ∑ k, ∑ p, (|W p k| + |A p| + |D p|) * Q k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 * B / c) * (4 / c) * R + ∑ k, (1 + 4 / c) * Q k :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAD (by positivity)) hR)
          (Finset.sum_le_sum (fun k _ => hSum k))
      _ = _ := by
        rw [← Finset.mul_sum]
        dsimp only [Q, R]
        ring

end

end ModerateDeviations
