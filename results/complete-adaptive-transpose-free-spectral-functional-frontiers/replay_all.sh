#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for d in operator-even-p-and-known-spectrum-obstructions unconditional-noneven-and-conditioning polynomial-degree-complete-functional-characterization; do
  echo "== $d =="
  (cd "$d" && bash replay.sh)
done
