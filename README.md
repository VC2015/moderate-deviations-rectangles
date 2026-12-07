# High-Dimensional Moderate Deviations and Gaussian Bootstrap over Rectangles

Victor Chernozhukov and Denis Chetverikov

This repository accompanies the December 6, 2026 manuscript. The [correspondence table](lean/CORRESPONDENCE.md) links each of its 21 numbered results to the Lean theorems that implement it. The [manuscript PDF](paper/Moderate_Deviations_One_Sided_Gap_DC.pdf), [LaTeX source](paper/Moderate_Deviations_One_Sided_Gap_DC.tex), and [SHA-256 digests](paper/SHA256SUMS) identify the edition. The verification script checks each numbered statement against the text reviewed in Lean before it builds the proofs.

With Python 3 and [Elan](https://github.com/leanprover/elan) installed, run the following command from the repository root.

```sh
bash lean/scripts/verify.sh
```

The script uses Lean 4.19.0 and checks out the [public rectangle CLT release](https://github.com/VC2015/rectangle-clt-singular/tree/d54a236fd0d1579dd3770a46e05e1a120d1e26c8) at a fixed commit. The [Lake manifest](lean/lake-manifest.json) pins mathlib, generic chaining, and the other public packages. A clean build requires network access to GitHub and to mathlib’s binary cache. No private dependency or access token is required after cloning this repository.

[PaperAudit.lean](lean/PaperAudit.lean) groups the formal theorems in manuscript order and checks their transitive axioms. [Audit.lean](lean/Audit.lean) also inspects the supporting declarations. Both accept only propositional extensionality, classical choice and quotient soundness. The comparison between printed mathematics and Lean types is documented separately from these kernel checks.

## Code license

The [Apache License, Version 2.0](LICENSE) applies only to the original software in this repository, including the Lean proofs, verification scripts, and build configuration.
