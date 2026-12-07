# Manuscript correspondence

The [December 6, 2026 PDF](../paper/Moderate_Deviations_One_Sided_Gap_DC.pdf) has 21 numbered theorems, lemmas, propositions, and corollaries. The links below open their groups of Lean declarations. Page numbers refer to the first page of each statement. The coordinate-net theorem and polynomial-covering corollary from the preceding draft have been omitted from this edition. The nearby-threshold theorem and its maximum corollary retain numbers 2.12 and 2.13.

| Manuscript | Page | Mathematical content |
| --- | ---: | --- |
| [Lemma 2.1](PaperAudit.lean#L11) | 7 | Replication for a single rectangle |
| [Theorem 2.2](PaperAudit.lean#L13) | 8 | Bounded ordinary sums, with arbitrary covariance or a fixed one-sided gap |
| [Theorem 2.3](PaperAudit.lean#L16) | 8 | Bounded self-normalized sums in both covariance regimes |
| [Corollary 2.4](PaperAudit.lean#L19) | 9 | One-sided and absolute maxima of both bounded statistics |
| [Theorem 2.5](PaperAudit.lean#L22) | 12 | Ordinary and self-normalized sums with marginal sub-Weibull bounds |
| [Corollary 2.6](PaperAudit.lean#L25) | 13 | Fixed-gap sub-Weibull rectangles and both maxima |
| [Theorem 2.7](PaperAudit.lean#L31) | 14 | Self-normalized rectangles and maxima under a finite envelope moment |
| [Theorem 2.8](PaperAudit.lean#L36) | 14 | Marginal moments under one global gap or a prescribed partition |
| [Corollary 2.9](PaperAudit.lean#L43) | 15 | Finite-envelope maxima under a fixed one-sided gap |
| [Lemma 2.10](PaperAudit.lean#L46) | 17 | Gaussian rectangle hazard at unequal thresholds |
| [Theorem 2.12](PaperAudit.lean#L48) | 19 | Relative rectangle error at nearby positive thresholds |
| [Corollary 2.13](PaperAudit.lean#L51) | 19 | Relative error for both maxima at the transition |
| [Theorem 3.1](PaperAudit.lean#L55) | 22 | Intrinsic multiplier comparison for four conditional laws |
| [Theorem 3.2](PaperAudit.lean#L57) | 23 | Prescribed-rectangle bootstrap under boundedness or a finite envelope moment |
| [Theorem 3.3](PaperAudit.lean#L60) | 23 | Prescribed-rectangle bootstrap with sub-Weibull marginals |
| [Theorem 3.4](PaperAudit.lean#L62) | 24 | Same-sample critical values in the three stated regimes |
| [Corollary 3.6](PaperAudit.lean#L66) | 26 | Dimension-uniform multiplier tails under a fixed gap |
| [Corollary 4.1](PaperAudit.lean#L69) | 27 | Ordinary and face-wise self-normalized statistics, with multiplier laws on the projected observations |
| [Proposition B.1](PaperAudit.lean#L88) | 32 | Fixed-gap conditional bound on one event for four multiplier variants |
| [Lemma D.1](PaperAudit.lean#L90) | 43 | Three Gaussian derivative bounds and finite differences at singular covariance |
| [Lemma D.2](PaperAudit.lean#L96) | 45 | Bounded-row replacement and Gaussian covariance interpolation |

For Corollary 4.1, the comparison under marginal moments and the bootstrap conclusions use the rectangle theorems on the standardized face observations. The projection identities identify the sample and population events. Self-normalization takes place after projection, separately for each face. For Lemma D.1 the entrywise derivatives concern positive-definite unsigned covariance. Taylor and finite-difference estimates pass to singular covariance. The additional groups in [PaperAudit.lean](PaperAudit.lean) cover Table 1, sharpness examples, the comparison steps in the appendices, and the inferential reductions in Section 5. The BH bound uses independence of each true-null p-value from the remaining p-values and calibration at the positive BH grid levels.

## Two details in the reviewed PDF

On page 24 the paragraph following (3.3) extends the quantile argument to general nested rectangle families. A continuous, strictly decreasing population tail does not ensure that the conditional tail crosses the nominal level strictly. For example, take the rectangles `A(x) = (−∞, x] × (−∞, max(x,q)]` on the positive half-line and the conditional Gaussian vector `(0,Z)`, with `P(Z>q) = α` and `q>0`. The conditional exit probability equals α throughout `0 < x ≤ q`. Its left quantile is zero. A nonsingular Gaussian population with correlation sufficiently close to one has a strictly decreasing tail and can have its lower population bracket inside this flat interval. The two-point relative error premise permits equality at that bracket. A separate [Lean example](ModerateDeviations/NestedBrackets.lean) exhibits the same logical failure for explicit monotone tails.

For the general nested-family extension, choose a bracketing tolerance ε with δ < ε < 1/4, where δ bounds the bootstrap relative error. Choose the population brackets at α/(1−ε) and α/(1+ε), and require the two error estimates there. The conditional tail then exceeds α strictly at the lower bracket. The positive-domain quantile lemma and the same-sample size bound implement this repair. For the maxima in Theorem 3.4 the printed proof establishes strict conditional decrease on positive thresholds. [Quantiles.lean](ModerateDeviations/Quantiles.lean) · [SameSampleCalibration.lean](ModerateDeviations/SameSampleCalibration.lean)

On page 37 the intermediate expression in Appendix C.1, Step 5 divides by the sum of squares of the appended entries in a given column. That sum can vanish even when rows were discarded on another coordinate. On the good denominator event the retained sum of squares is positive. If the appended sum of squares is zero, the appended sum is zero as well. The asserted bound therefore holds directly. Equivalently, apply two-dimensional Cauchy–Schwarz to the retained positive part and the bound on the appended sum. The resulting inequality holds for every nonnegative appended sum of squares. [FiniteMoment.lean](ModerateDeviations/FiniteMoment.lean)

The proof sources were imported from the development at commit `ab08a48bb48ec0cd51a7b3ac9b205f52b19189c3`. The manuscript audit adds the literal floor formulation of Lemma 2.1 and the nested-tail example. A successful build checks the formal statements and their axioms. The paper-to-Lean identification, including equations in prose, remains a mathematical reading of the two texts.
