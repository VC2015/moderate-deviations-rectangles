# Manuscript correspondence

The [corrected December 6, 2026 PDF](../paper/Moderate_Deviations_One_Sided_Gap_DC.pdf) has 21 numbered theorems, lemmas, propositions, and corollaries. The links below open their groups of Lean declarations. Page numbers refer to the first page of each statement. The coordinate-net theorem and polynomial-covering corollary from the preceding draft have been omitted from this edition. The nearby-threshold theorem and its maximum corollary retain numbers 2.12 and 2.13.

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

## Proof details in this edition

After (3.3) in Section 3.3, the argument for a general nested family uses brackets at $\alpha/(1-\varepsilon)$ and $\alpha/(1+\varepsilon)$, where $\delta<\varepsilon<1/4$ and $\delta$ bounds the conditional relative error at both rectangles. The conditional tail then exceeds $\alpha$ strictly at the lower bracket. The [quantile lemma](ModerateDeviations/Quantiles.lean) and the [same-sample size bound](ModerateDeviations/SameSampleCalibration.lean) give the stated conclusion. The [flat-tail example](ModerateDeviations/NestedBrackets.lean) explains why the generalization needs this slack. Theorem 3.4 uses strict conditional decrease for the two maxima.

In Appendix C.1, Step 5, the good denominator event gives $Q_{\mathrm{old}}\ge Q_{c,j}>0$. When $Q_{\mathrm{new}}=0$, every appended entry in that column vanishes. When $Q_{\mathrm{new}}>0$, the displayed Cauchy–Schwarz bound applies. The proof also uses positivity of the retained numerator when decreasing its denominator. The [Lean inequality](ModerateDeviations/FiniteMoment.lean) covers both cases in one statement.

The [statement fingerprints](../paper/statements.tsv) come from the December 6 source before these two repairs. All 21 numbered statement environments have identical TeX in the corrected paper. The verification command checks their labels, order, content and correspondence to the numbered Lean audit groups. Since a paper can also change a definition or an assumption outside a theorem, the [checksums](../paper/SHA256SUMS) identify the complete source and PDF reviewed here.

The proof sources were imported from the development at commit `ab08a48bb48ec0cd51a7b3ac9b205f52b19189c3`. The manuscript audit adds the literal floor formulation of Lemma 2.1 and the nested-tail example. A successful build checks the formal statements and their axioms. The paper-to-Lean identification, including equations in prose, remains a mathematical reading of the two texts.
