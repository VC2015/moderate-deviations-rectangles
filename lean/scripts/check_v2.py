"""Match each v2 statement with the reviewed inventory and order the Lean files."""
import argparse
import hashlib
import re
from graphlib import TopologicalSorter
from pathlib import Path

from check_manuscript import ROOT, PAPER, STATEMENT, AUDIT_GROUP

LEAN = ROOT / "lean"
V2 = PAPER / "v2"
CHANGED = ["Theorem " + n for n in "2.2 2.3 2.5 2.7 3.2 3.3 3.4".split()]


def check_statements():
    old, new = ([line.split("\t") for line in (d / "statements.tsv").read_text().splitlines()]
                for d in (PAPER, V2))
    blocks = list(STATEMENT.finditer((V2 / "main.tex").read_bytes()))
    if not len(old) == len(new) == len(blocks) == 21:
        raise SystemExit("Expected 21 numbered statements in each edition.")
    audit = (LEAN / "PaperAuditV2.lean").read_text()
    if AUDIT_GROUP.findall(audit) != [row[0] for row in new]:
        raise SystemExit("The numbered audit groups differ from the reviewed statements.")
    if [row[0] for prev, row in zip(old, new) if prev[2] != row[2]] != CHANGED:
        raise SystemExit("Unexpected change in the set of revised statements.")
    for prev, (number, label, digest), block in zip(old, new, blocks):
        heading = re.search(rb"\\label\{([^}]+)\}", block[0])
        if (prev[:2] != [number, label] or not heading or heading[1].decode() != label
                or block[1].decode().capitalize() != number.split()[0]
                or hashlib.sha256(block[0]).hexdigest() != digest):
            raise SystemExit(f"Review the v2 correspondence for {number} ({label}).")


def module_order():
    files = sorted((LEAN / "ModerateDeviationsV2").glob("*.lean"))
    imports = re.compile(r"^import ModerateDeviationsV2\.(\w+)$", re.MULTILINE)
    graph = {}
    for path in files:
        src = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src):
            raise SystemExit(f"Review the proof source in {path.name}.")
        graph[path.stem] = imports.findall(src)
    roots = imports.findall((LEAN / "ModerateDeviationsV2.lean").read_text())
    if not graph or sorted(roots) != sorted(graph):
        raise SystemExit("The v2 root module must import every v2 source exactly once.")
    order = list(TopologicalSorter(graph).static_order())
    if set(order) != set(graph):
        raise SystemExit("Unresolved v2 imports.")
    return order


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", action="store_true")
    args = parser.parse_args()
    check_statements()
    order = module_order()
    if args.order:
        print(*order, sep="\n")
    else:
        print(f"Matched all 21 statements, including 7 revised theorems. Found {len(order)} v2 modules.")
