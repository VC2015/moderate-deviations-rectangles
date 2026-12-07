import ModerateDeviations.Model
import ModerateDeviations.Replication
import Mathlib.Tactic

namespace ModerateDeviations

open RectangleCLT

noncomputable section

/-- The quadratic form of the signed contrast eᵢ + s eⱼ for s ∈ {-1, 1}. -/
def signedPairVariance {ι : Type*} (M : ι → ι → ℝ) (s : ℝ) (i j : ι) : ℝ :=
  M i i + M j j + s * (M i j + M j i)

/-- A candidate relative distortion bound for every coordinate and signed
pairwise contrast. The inequality also covers zero population variance. -/
structure SignedContrastError {ι : Type*} (S R : ι → ι → ℝ) (δ : ℝ) : Prop where
  coordinate : ∀ i, |S i i - R i i| ≤ δ * R i i
  pair : ∀ i j, i ≠ j → ∀ s : ℝ, (s = -1 ∨ s = 1) →
    |signedPairVariance S s i j - signedPairVariance R s i j| ≤
      δ * signedPairVariance R s i j

/-- Replication preserves the admissible signed-contrast error thresholds.
In different blocks the signed contrast is a sum of marginal variances. -/
theorem signedContrastError_blockDiagonal_iff {ι : Type*} {k : ℕ} (hk : 0 < k)
    (S R : ι → ι → ℝ) (δ : ℝ) :
    SignedContrastError (blockDiagonal k S) (blockDiagonal k R) δ ↔
      SignedContrastError S R δ := by
  let r : Fin k := ⟨0, hk⟩
  constructor
  · intro h
    constructor
    · intro i
      simpa only [blockDiagonal, if_pos rfl] using h.coordinate (r, i)
    · intro i j hij s hs
      have hne : (r, i) ≠ (r, j) := fun hEq => hij (congrArg Prod.snd hEq)
      simpa only [signedPairVariance, blockDiagonal, if_pos rfl] using
        h.pair (r, i) (r, j) hne s hs
  · intro h
    constructor
    · rintro ⟨t, i⟩
      simpa only [blockDiagonal, if_pos rfl] using h.coordinate i
    · rintro ⟨b, i⟩ ⟨t, j⟩ hne s hs
      by_cases hrt : b = t
      · subst t
        have hij : i ≠ j := fun heq => hne (by simp [heq])
        simpa only [signedPairVariance, blockDiagonal, if_pos rfl] using h.pair i j hij s hs
      · have htr : t ≠ b := Ne.symm hrt
        have hAdd : |(S i i + S j j) - (R i i + R j j)| ≤ δ * (R i i + R j j) := by
          rw [show (S i i + S j j) - (R i i + R j j) =
            (S i i - R i i) + (S j j - R j j) by ring, mul_add]
          exact (abs_add_le _ _).trans (add_le_add (h.coordinate i) (h.coordinate j))
        simpa only [signedPairVariance, blockDiagonal, if_true, if_pos rfl,
          if_neg hrt, if_neg htr, add_zero, mul_zero] using hAdd

/-- The signed-contrast Gaussian comparison used before replication in
equation (3.1). This proposition is a separate open input to the manuscript. -/
def SignedContrastGaussianInput (C : ℝ) : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) (population comparison : Matrix (Fin d) (Fin d) ℝ)
    (δ : ℝ), 0 ≤ δ → (∀ i, (population * population.transpose) i i = 1) →
    SignedContrastError (comparison * comparison.transpose) (population * population.transpose) δ →
    RectangleCLT.Companion.rectangleDistance (gaussianLaw comparison) id population ≤
      C * (RectangleCLTArxivV1.gaussianMaximumMean population) ^ 2 * δ

end

end ModerateDeviations
