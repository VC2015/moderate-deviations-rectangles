# High-Dimensional Moderate Deviations and Gaussian Bootstrap over Rectangles

Victor Chernozhukov and Denis Chetverikov

The [December 12, 2026 revision](paper/v2/Moderate_Deviations_v2.pdf) uses Corollary 1 of the revised [rectangle CLT](https://vc2015.github.io/rectangle-clt-singular/Rectangle_CLT_arxiv-v2.pdf) to remove the factor $\sqrt{\log(en)}$ from the bounded comparison under arbitrary covariance. For self-normalized sums with a uniformly bounded $q$th envelope moment, $q>2$, the resulting range $H=o(n^{(q-2)/(3q-2)})$ matches the lower bound. We also sharpen the corresponding Gaussian multiplier bootstrap bounds.

[PDF](paper/v2/Moderate_Deviations_v2.pdf) · [LaTeX](paper/v2/main.tex) · [arXiv source ZIP](paper/v2/moderate-deviations-arxiv-v2.zip) · [SHA-256 digests](paper/v2/SHA256SUMS) · [arXiv record](https://arxiv.org/abs/2612.11551)

The [revised correspondence table](lean/CORRESPONDENCE_V2.md) links all 21 numbered results to [their Lean proofs](lean/PaperAuditV2.lean). Theorems 2.2, 2.3, 2.5, 2.7, 3.2, 3.3 and part (iii) of Theorem 3.4 use the sharper comparison. For each of these conclusions, the audit checks that the proof depends on [Corollary 1 of the published rectangle CLT](https://github.com/VC2015/rectangle-clt-singular/tree/9f41a96c1ec3720e2c9aa3b561b1a1ac98a300f5/lean-rectangle-clt-arxiv-v2) and uses only the three standard Lean axioms. The [comparison proof](lean/ModerateDeviationsV2/Comparison.lean) explains how one universal constant suffices for all sample spaces.

To check both editions with Python 3.9 or later and [Elan](https://github.com/leanprover/elan), run the following command from the repository root.

```sh
bash lean/scripts/verify_v2.sh
```

This command runs the first-edition checks below, builds the sharp CLT at the pinned release, then compiles the 38 new modules in a fresh directory. It checks the exact [numbered TeX statements](paper/v2/statements.tsv) against their reviewed fingerprints. Matching the mathematical meaning of these statements to the formal definitions remains a matter of human review.

## First version and Lean verification

The [correspondence table](lean/CORRESPONDENCE.md) links each of the 21 numbered results in the December 6, 2026 manuscript to the Lean theorems that implement it. The [manuscript PDF](paper/Moderate_Deviations_One_Sided_Gap_DC.pdf), [LaTeX source](paper/Moderate_Deviations_One_Sided_Gap_DC.tex), and [SHA-256 digests](paper/SHA256SUMS) identify the edition. The verification script checks each numbered statement against the text reviewed in Lean before it builds the proofs.

With Python 3 and [Elan](https://github.com/leanprover/elan) installed, run the following command from the repository root.

```sh
bash lean/scripts/verify.sh
```

The script uses Lean 4.19.0 and checks out the [public rectangle CLT release](https://github.com/VC2015/rectangle-clt-singular/tree/d54a236fd0d1579dd3770a46e05e1a120d1e26c8) at a fixed commit. The [Lake manifest](lean/lake-manifest.json) pins mathlib, generic chaining, and the other public packages. A clean build requires network access to GitHub and to mathlib’s binary cache. No private dependency or access token is required after cloning this repository.

[PaperAudit.lean](lean/PaperAudit.lean) groups the formal theorems in manuscript order and checks their transitive axioms. [Audit.lean](lean/Audit.lean) also inspects the supporting declarations. Both accept only propositional extensionality, classical choice and quotient soundness. The comparison between printed mathematics and Lean types is documented separately from these kernel checks.

## Code license

The [Apache License, Version 2.0](LICENSE) applies only to the original software in this repository, including the Lean proofs, verification scripts, and build configuration.
