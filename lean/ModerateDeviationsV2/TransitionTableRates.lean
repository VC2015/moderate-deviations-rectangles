import ModerateDeviations.TransitionTableRates
import ModerateDeviationsV2.OrliczSelfNormalized
import ModerateDeviationsV2.EnvelopeMaximum
import ModerateDeviationsV2.Bounded

/-! The three rows for arbitrary covariance now use the smaller rates. The old scalar inequalities apply without a gap once the comparison coefficients have been replaced. -/

namespace ModerateDeviations.V2

open Asymptotics Filter RectangleCLT
open scoped Topology

noncomputable section

theorem transitionTable_bounded_rectangle_rates {n d : ℕ} {B g α K : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hg : g ≤ 2 * Real.sqrt (dimensionLog d))
    (hH : 0 < rectangleLogScale n d α) (hBound : rectangleLogScale n d α ≤ K * dimensionLog n) :
    boundedRelativeRate n d B g α ≤
        (4 * B * K ^ (3 / 2 : ℝ)) * transitionTableRate n (3 / 2) (1 / 2) :=
  (ModerateDeviations.transitionTable_bounded_rectangle_rates hn hd hα hα₁ hB hK hg hH hBound).1

theorem transitionTable_orlicz_rates {n : ℕ} {K H γ : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hH : 0 < H) (hγ : 1 ≤ γ)
    (hBound : H ≤ K * dimensionLog n) :
    orliczSelfNormalizedRate n γ H 1 ≤
        (K ^ (3 / 2 : ℝ) + 1 + K ^ (1 + 2 / γ)) * transitionTableRate n (3 / 2 + 1 / γ) (1 / 2) :=
  (ModerateDeviations.transitionTable_orlicz_rates hn hK hH hγ hBound).1

theorem transitionTable_uniformEnvelope_rates {n : ℕ} {K H : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hH : 0 ≤ H) (hBound : H ≤ K * dimensionLog n) :
    finiteEnvelopeRate n H 3 + 1 / (n : ℝ) ^ 2 ≤
        (K ^ (7 / 6 : ℝ) + 1) * transitionTableRate n (7 / 6) (1 / 6) :=
  (ModerateDeviations.transitionTable_uniformEnvelope_rates hn hK hH hBound).2

end
end ModerateDeviations.V2
