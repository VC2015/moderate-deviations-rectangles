#!/usr/bin/env bash
# Check the original development, the published sharp CLT, and the revised statements.
set -euo pipefail
pkg=$(cd -- "$(dirname -- "$0")/.." && pwd)
root=$(cd "$pkg/.." && pwd)
url=https://github.com/VC2015/rectangle-clt-singular.git
pin=9f41a96c1ec3720e2c9aa3b561b1a1ac98a300f5
clt=lean-rectangle-clt-arxiv-v2
repo=$root/.deps/sharp-rectangle-clt
cd "$root"
sha256sum -c paper/v2/SHA256SUMS
python3 -B lean/scripts/check_v2.py
bash lean/scripts/verify.sh
if [[ ! -d "$repo" ]]; then
  git init -q --bare "$repo"
  git -C "$repo" remote add origin "$url"
fi
[[ $(git -C "$repo" remote get-url origin) == "$url" ]] || {
  echo "Unexpected repository at $repo" >&2
  exit 1
}
if ! git -C "$repo" cat-file -e "$pin^{commit}" 2>/dev/null; then
  git -C "$repo" fetch --no-tags --depth=1 origin "$pin"
fi
[[ $(git -C "$repo" rev-parse "$pin:$clt/SharpV9") == e822bb2778600deb324872555d3c2fc6fbd6405a ]]
cd "$pkg"
mkdir -p .build
out=$(mktemp -d "$pkg/.build/v2-XXXXXXXX")
echo "Writing replay logs to $out"
mkdir -p "$out/SharpV9" "$out/ModerateDeviationsV2"
git -C "$repo" archive "$pin" "$clt" | tar -xf - -C "$out"
lean_bin="$(lake env lean --print-prefix)/bin/lean"
search_path=$(lake env printenv LEAN_PATH | python3 -c \
  'import os,sys; print(os.pathsep.join(map(os.path.abspath,sys.stdin.read().strip().split(os.pathsep))))')
export LEAN_PATH="$out:$search_path"
(
  cd "$out/$clt"
  while read -r m; do
    echo "Checking SharpV9.$m"
    "$lean_bin" -j2 -o "$out/SharpV9/$m.olean" "SharpV9/$m.lean"
  done < modules.txt
  "$lean_bin" -j2 CheckRoute.lean | tee "$out/clt-route.log"
)
python3 -B scripts/check_v2.py --order > "$out/modules.txt"
while read -r m; do
  echo "Checking ModerateDeviationsV2.$m"
  "$lean_bin" -j2 -o "$out/ModerateDeviationsV2/$m.olean" "ModerateDeviationsV2/$m.lean"
done < "$out/modules.txt"
"$lean_bin" -j2 -o "$out/ModerateDeviationsV2.olean" ModerateDeviationsV2.lean
"$lean_bin" -j2 PaperAuditV2.lean | tee "$out/paper-v2.log"
