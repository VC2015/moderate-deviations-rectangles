#!/usr/bin/env bash
set -euo pipefail

package_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
checkout="$package_dir/../.deps/public-rectangle-clt"
release_url="https://github.com/VC2015/rectangle-clt-singular.git"
release_commit="d54a236fd0d1579dd3770a46e05e1a120d1e26c8"

if [[ ! -e "$checkout" ]]; then
  mkdir -p "$(dirname -- "$checkout")"
  git init -q "$checkout"
  git -C "$checkout" remote add origin "$release_url"
fi

if [[ "$(git -C "$checkout" remote get-url origin)" != "$release_url" ]]; then
  echo "Unexpected repository at $checkout" >&2
  exit 1
fi

if ! git -C "$checkout" cat-file -e "$release_commit^{commit}"; then
  git -C "$checkout" fetch --depth 1 origin "$release_commit"
fi

if [[ "$(git -C "$checkout" rev-parse --verify HEAD 2>/dev/null || true)" != "$release_commit" ]] ||
   [[ ! -d "$checkout/lean-rectangle-clt-arxiv-v1" ]]; then
  git -C "$checkout" checkout --detach "$release_commit"
fi

if [[ -n "$(git -C "$checkout" status --porcelain --untracked-files=no)" ]]; then
  echo "Tracked files in the pinned dependency checkout have local changes." >&2
  exit 1
fi

(cd "$package_dir/.." && sha256sum -c paper/SHA256SUMS)
python3 "$package_dir/scripts/check_manuscript.py"

cd -- "$package_dir"
lake exe cache get

if [[ "${1:-}" == "--prepare-only" ]]; then
  exit 0
fi

lake build
lake env lean PaperAudit.lean
lake env lean Audit.lean
lake build RectangleCLTArxivV1
