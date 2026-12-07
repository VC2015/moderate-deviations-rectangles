# Manuscript correspondence

The [December 6, 2026 manuscript](../paper/Moderate_Deviations_One_Sided_Gap_DC.pdf) has 21 numbered theorems, lemmas, propositions, and corollaries. The links below open their groups of Lean declarations. Page numbers refer to the first page of each statement.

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
| [Theorem 3.4](PaperAudit.lean#L62) | 25 | Same-sample critical values in the three stated regimes |
| [Corollary 3.6](PaperAudit.lean#L66) | 26 | Dimension-uniform multiplier tails under a fixed gap |
| [Corollary 4.1](PaperAudit.lean#L69) | 27 | Ordinary and face-wise self-normalized statistics, with multiplier laws on the projected observations |
| [Proposition B.1](PaperAudit.lean#L88) | 32 | Fixed-gap conditional bound on one event for four multiplier variants |
| [Lemma D.1](PaperAudit.lean#L90) | 43 | Three Gaussian derivative bounds and finite differences at singular covariance |
| [Lemma D.2](PaperAudit.lean#L96) | 45 | Bounded-row replacement and Gaussian covariance interpolation |

For Corollary 4.1, the comparison under marginal moments and the bootstrap conclusions use the rectangle theorems on the standardized face observations. The projection identities identify the sample and population events. Self-normalization takes place after projection, separately for each face. For Lemma D.1 the entrywise derivatives concern positive-definite unsigned covariance. Taylor and finite-difference estimates pass to singular covariance. The additional groups in [PaperAudit.lean](PaperAudit.lean) cover Table 1, sharpness examples, the comparison steps in the appendices, and the inferential reductions in Section 5. The BH bound uses independence of each true-null p-value from the remaining p-values and calibration at the positive BH grid levels.

For nested rectangles in Section 3.3, choosing a bracketing tolerance larger than the conditional relative error gives strict excess above the nominal level at the lower bracket. The [quantile lemma](ModerateDeviations/Quantiles.lean) gives the bracket, and the [same-sample size bound](ModerateDeviations/SameSampleCalibration.lean) translates it into a rejection-probability bound. In Appendix C.1, Step 5, the [appended-observations inequality](ModerateDeviations/FiniteMoment.lean) bounds the change in a self-normalized column for every nonnegative appended sum of squares.

The verification command checks each numbered statement against its [TeX fingerprint](../paper/statements.tsv) and its group in [PaperAudit.lean](PaperAudit.lean). The [checksums](../paper/SHA256SUMS) identify the complete source and PDF, including definitions and assumptions outside the numbered statements.
