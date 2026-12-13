# Manuscript correspondence for the December 12 revision

The [manuscript](../paper/v2/Moderate_Deviations_v2.pdf) keeps all 21 result numbers. The audit checks the declarations in each group against Lean’s three standard axioms. For the seven stronger statements it also checks that each new endpoint depends on the sharp comparison and on the published Lean proof of Corollary 1. The first two regimes of Theorem 3.4 are unchanged.

| Result | Page | Statement | Scope |
| --- | ---: | --- | --- |
| [Lemma 2.1](PaperAuditV2.lean#L15) | 7 | Unchanged | Replication for a single rectangle |
| [Theorem 2.2](PaperAuditV2.lean#L17) | 8 | Stronger | Bounded ordinary sums under arbitrary covariance |
| [Theorem 2.3](PaperAuditV2.lean#L19) | 8 | Stronger | Bounded self-normalized sums under arbitrary covariance |
| [Corollary 2.4](PaperAuditV2.lean#L21) | 9 | Unchanged | One-sided and absolute maxima of both bounded statistics |
| [Theorem 2.5](PaperAuditV2.lean#L24) | 11 | Stronger | Ordinary and self-normalized sums with marginal sub-Weibull bounds |
| [Corollary 2.6](PaperAuditV2.lean#L27) | 12 | Unchanged | Fixed-gap sub-Weibull rectangles and both maxima |
| [Theorem 2.7](PaperAuditV2.lean#L33) | 13 | Stronger | Self-normalized rectangles and maxima under a finite envelope moment |
| [Theorem 2.8](PaperAuditV2.lean#L38) | 14 | Unchanged | Marginal moments under one global gap or a prescribed partition |
| [Corollary 2.9](PaperAuditV2.lean#L45) | 15 | Unchanged | Finite-envelope maxima under a fixed one-sided gap |
| [Lemma 2.10](PaperAuditV2.lean#L48) | 16 | Unchanged | Gaussian rectangle hazard at unequal thresholds |
| [Theorem 2.12](PaperAuditV2.lean#L50) | 18 | Unchanged | Relative rectangle error at nearby positive thresholds |
| [Corollary 2.13](PaperAuditV2.lean#L53) | 18 | Unchanged | Relative error for both maxima at the transition |
| [Theorem 3.1](PaperAuditV2.lean#L57) | 21 | Unchanged | Intrinsic multiplier comparison for four conditional laws |
| [Theorem 3.2](PaperAuditV2.lean#L59) | 22 | Stronger | Prescribed-rectangle bootstrap under boundedness or a finite envelope moment |
| [Theorem 3.3](PaperAuditV2.lean#L66) | 22 | Stronger | Prescribed-rectangle bootstrap with sub-Weibull marginals |
| [Theorem 3.4](PaperAuditV2.lean#L68) | 23 | Stronger | Same-sample critical values. Only the sub-Weibull contrast regime changes. |
| [Corollary 3.6](PaperAuditV2.lean#L72) | 25 | Unchanged | Dimension-uniform multiplier tails under a fixed gap |
| [Corollary 4.1](PaperAuditV2.lean#L75) | 26 | Unchanged | Ordinary and face-wise self-normalized statistics, with multiplier laws on the projected observations |
| [Proposition B.1](PaperAuditV2.lean#L94) | 31 | Unchanged | Fixed-gap conditional bound on one event for four multiplier variants |
| [Lemma D.1](PaperAuditV2.lean#L96) | 42 | Unchanged | Three Gaussian derivative bounds and finite differences at singular covariance |
| [Lemma D.2](PaperAuditV2.lean#L102) | 44 | Unchanged | Bounded-row replacement and Gaussian covariance interpolation |

For Corollary 4.1, the comparison under marginal moments and the bootstrap conclusions use the rectangle theorems on the standardized face observations. The projection identities identify the sample and population events. Self-normalization takes place after projection, separately for each face. For Lemma D.1 the entrywise derivatives concern positive-definite unsigned covariance. Taylor and finite-difference estimates pass to singular covariance. The additional groups in [PaperAuditV2.lean](PaperAuditV2.lean) cover Table 1, sharpness examples, the comparison steps in the appendices, and the inferential reductions in Section 5. The BH bound uses independence of each true-null p-value from the remaining p-values and calibration at the positive BH grid levels.

For nested rectangles in Section 3.3, choosing a bracketing tolerance larger than the conditional relative error gives strict excess above the nominal level at the lower bracket. The [quantile lemma](ModerateDeviations/Quantiles.lean) gives the bracket, and the [same-sample size bound](ModerateDeviations/SameSampleCalibration.lean) translates it into a rejection-probability bound. In Appendix C.1, Step 5, the [appended-observations inequality](ModerateDeviations/FiniteMoment.lean) bounds the change in a self-normalized column for every nonnegative appended sum of squares.

The [fingerprints](../paper/v2/statements.tsv) identify the exact TeX statements. Their interpretation and the matching of notation to Lean types require human review. The kernel checks the formal proofs.
