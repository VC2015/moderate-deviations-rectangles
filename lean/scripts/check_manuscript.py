"""Check that the numbered statements still match the edition reviewed in Lean."""

import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / "paper"
STATEMENT = re.compile(
    rb"^\\begin\{(theorem|lemma|corollary|proposition)\}.*?^\\end\{\1\}",
    re.MULTILINE | re.DOTALL,
)
AUDIT_GROUP = re.compile(r'^    \("((?:Theorem|Lemma|Corollary|Proposition) [\dA-Z]+\.\d+)",', re.MULTILINE)


def main():
    source = (PAPER / "Moderate_Deviations_One_Sided_Gap_DC.tex").read_bytes()
    expected = [line.split("\t") for line in (PAPER / "statements.tsv").read_text().splitlines()]
    if not expected:
        raise SystemExit("The reviewed statement list is empty.")
    blocks = list(STATEMENT.finditer(source))
    if len(blocks) != len(expected):
        raise SystemExit(f"Expected {len(expected)} statement blocks, found {len(blocks)}.")
    audit = (ROOT / "lean" / "PaperAudit.lean").read_text()
    if AUDIT_GROUP.findall(audit) != [entry[0] for entry in expected]:
        raise SystemExit("The numbered groups in PaperAudit.lean differ from the statement list.")
    for block, (number, label, digest) in zip(blocks, expected):
        heading = re.search(rb"\\label\{([^}]+)\}", block[0])
        if (not heading or heading[1].decode() != label
                or block[1].decode().capitalize() != number.split()[0]
                or hashlib.sha256(block[0]).hexdigest() != digest):
            raise SystemExit(f"Review the manuscript-to-Lean correspondence for {number} ({label}).")
    print(f"All {len(expected)} numbered TeX statements match the reviewed Lean inventory.")


if __name__ == "__main__":
    main()
